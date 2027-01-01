import Submission.Bounds
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter


 theorem trace5_block23 {p : Nat} (hp0 : 0 < p) (hkp : 5 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 5) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 5 regions)
    (pcstart : s.pc = 0x1410)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 5))
    (dimstart : s.getReg .x12 = word 5)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 41158 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr1 : s.getReg .x1 = (BitVec.ofInt 64 (basis 3 0)))
    (hr3 : s.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr4 : s.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr5 : s.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr6 : s.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr7 : s.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr8 : s.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr9 : s.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr13 : s.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))))
    (hr14 : s.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))))
    (hr15 : s.getReg .x15 = (BitVec.ofInt 64 (basis 4 3)))
    (hr16 : s.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))))
    (hr17 : s.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))))
    (hr18 : s.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))))
    (hr28 : s.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64))) :
    ∃ finish, GuardedRuns regions image s finish 4 6 ∧ finish.pc = 0x1420 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 5) ∧ finish.getReg .x12 = word 5 ∧ finish.mem = (riscvDimensionInitial p image basis S 41158 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x1 = ((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) ∧ finish.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))) ∧ finish.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))) ∧ finish.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))) ∧ finish.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))) ∧ finish.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))) ∧ finish.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x30 = ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 0))) := by
  let s0 := execInstrBr s ((.MUL .x1 .x1 .x15))
  have pc0 : s0.pc = 0x1414 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have q3_0 : s0.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x3 = _; exact hr3
  have q4_0 : s0.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x4 = _; exact hr4
  have q5_0 : s0.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x5 = _; exact hr5
  have q6_0 : s0.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x6 = _; exact hr6
  have q7_0 : s0.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s.getReg .x7 = _; exact hr7
  have q8_0 : s0.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s.getReg .x8 = _; exact hr8
  have q9_0 : s0.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s.getReg .x9 = _; exact hr9
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 5) := by
    change s.getReg .x12 = _; exact dimstart
  have q13_0 : s0.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s.getReg .x13 = _; exact hr13
  have q14_0 : s0.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s.getReg .x14 = _; exact hr14
  have q16_0 : s0.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))) := by
    change s.getReg .x16 = _; exact hr16
  have q17_0 : s0.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s.getReg .x17 = _; exact hr17
  have q18_0 : s0.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s.getReg .x18 = _; exact hr18
  have q28_0 : s0.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x28 = _; exact hr28
  have q29_0 : s0.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x29 = _; exact hr29
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x1 = ((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) := by
    change s.getReg .x1  *  s.getReg .x15 = _
    rw [hr1, hr15]
  have run0 : GuardedRuns regions image s s0 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 260 (.base (.MUL .x1 .x1 .x15)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.LD .x30 .x10 152))
  have pc1 : s1.pc = 0x1418 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have q1_1 : s1.getReg .x1 = ((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) := by
    change s0.getReg .x1 = _; exact r0
  have q3_1 : s1.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x3 = _; exact q3_0
  have q4_1 : s1.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x4 = _; exact q4_0
  have q5_1 : s1.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x5 = _; exact q5_0
  have q6_1 : s1.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x6 = _; exact q6_0
  have q7_1 : s1.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s0.getReg .x7 = _; exact q7_0
  have q8_1 : s1.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s0.getReg .x8 = _; exact q8_0
  have q9_1 : s1.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s0.getReg .x9 = _; exact q9_0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 5) := by
    change s0.getReg .x12 = _; exact dim0
  have q13_1 : s1.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s0.getReg .x13 = _; exact q13_0
  have q14_1 : s1.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s0.getReg .x14 = _; exact q14_0
  have q16_1 : s1.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))) := by
    change s0.getReg .x16 = _; exact q16_0
  have q17_1 : s1.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s0.getReg .x17 = _; exact q17_0
  have q18_1 : s1.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s0.getReg .x18 = _; exact q18_0
  have q28_1 : s1.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x28 = _; exact q28_0
  have q29_1 : s1.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x29 = _; exact q29_0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x30 = (BitVec.ofInt 64 (basis 3 3)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 152) = _
    rw [base0]
    change s0.mem (word (source 5 3 3)) = _
    rw [mem0]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 5 3 3)) = _
    exact initial_entry hkp hp_basis basis S ⟨3, by decide⟩ ⟨3, by decide⟩
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 261 (.base (.LD .x30 .x10 152)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + signExtend12 152).toNat 8 false = true
      rw [base0]
      change regions.permits image (word 0x200098).toNat 8 false = true
      exact access.inputAddress ⟨3, by decide⟩ ⟨3, by decide⟩
    · change (if accessValid (s0.getReg .x10 + signExtend12 152) 8 then some s1 else none) = some s1
      rw [base0]
      change (if accessValid (word 0x200098) 8 then some s1 else none) = some s1
      rw [access_word (by decide) (by decide)]; rfl
  let s2 := execInstrBr s1 ((.LD .x31 .x10 168))
  have pc2 : s2.pc = 0x141c := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have q1_2 : s2.getReg .x1 = ((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) := by
    change s1.getReg .x1 = _; exact q1_1
  have q3_2 : s2.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x3 = _; exact q3_1
  have q4_2 : s2.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x4 = _; exact q4_1
  have q5_2 : s2.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x5 = _; exact q5_1
  have q6_2 : s2.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x6 = _; exact q6_1
  have q7_2 : s2.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s1.getReg .x7 = _; exact q7_1
  have q8_2 : s2.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s1.getReg .x8 = _; exact q8_1
  have q9_2 : s2.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s1.getReg .x9 = _; exact q9_1
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 5) := by
    change s1.getReg .x12 = _; exact dim1
  have q13_2 : s2.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s1.getReg .x13 = _; exact q13_1
  have q14_2 : s2.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s1.getReg .x14 = _; exact q14_1
  have q16_2 : s2.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))) := by
    change s1.getReg .x16 = _; exact q16_1
  have q17_2 : s2.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s1.getReg .x17 = _; exact q17_1
  have q18_2 : s2.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s1.getReg .x18 = _; exact q18_1
  have q28_2 : s2.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x28 = _; exact q28_1
  have q29_2 : s2.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x29 = _; exact q29_1
  have q30_2 : s2.getReg .x30 = (BitVec.ofInt 64 (basis 3 3)) := by
    change s1.getReg .x30 = _; exact r1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x31 = (BitVec.ofInt 64 (basis 4 0)) := by
    change s1.getMem (s1.getReg .x10 + signExtend12 168) = _
    rw [base1]
    change s1.mem (word (source 5 4 0)) = _
    rw [mem1]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 5 4 0)) = _
    exact initial_entry hkp hp_basis basis S ⟨4, by decide⟩ ⟨0, by decide⟩
  have run2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 262 (.base (.LD .x31 .x10 168)) (by decide) pc1 rfl)
    · change regions.permits image (s1.getReg .x10 + signExtend12 168).toNat 8 false = true
      rw [base1]
      change regions.permits image (word 0x2000a8).toNat 8 false = true
      exact access.inputAddress ⟨4, by decide⟩ ⟨0, by decide⟩
    · change (if accessValid (s1.getReg .x10 + signExtend12 168) 8 then some s2 else none) = some s2
      rw [base1]
      change (if accessValid (word 0x2000a8) 8 then some s2 else none) = some s2
      rw [access_word (by decide) (by decide)]; rfl
  let s3 := execInstrBr s2 ((.MUL .x30 .x30 .x31))
  have pc3 : s3.pc = 0x1420 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have q1_3 : s3.getReg .x1 = ((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) := by
    change s2.getReg .x1 = _; exact q1_2
  have q3_3 : s3.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x3 = _; exact q3_2
  have q4_3 : s3.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x4 = _; exact q4_2
  have q5_3 : s3.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x5 = _; exact q5_2
  have q6_3 : s3.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x6 = _; exact q6_2
  have q7_3 : s3.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s2.getReg .x7 = _; exact q7_2
  have q8_3 : s3.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s2.getReg .x8 = _; exact q8_2
  have q9_3 : s3.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s2.getReg .x9 = _; exact q9_2
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 5) := by
    change s2.getReg .x12 = _; exact dim2
  have q13_3 : s3.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s2.getReg .x13 = _; exact q13_2
  have q14_3 : s3.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s2.getReg .x14 = _; exact q14_2
  have q16_3 : s3.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))) := by
    change s2.getReg .x16 = _; exact q16_2
  have q17_3 : s3.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s2.getReg .x17 = _; exact q17_2
  have q18_3 : s3.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s2.getReg .x18 = _; exact q18_2
  have q28_3 : s3.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x28 = _; exact q28_2
  have q29_3 : s3.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x29 = _; exact q29_2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x30 = ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 0))) := by
    change s2.getReg .x30  *  s2.getReg .x31 = _
    rw [q30_2, r2]
  have run3 : GuardedRuns regions image s2 s3 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 263 (.base (.MUL .x30 .x30 .x31)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 6 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 q1_3 q3_3 q4_3 q5_3 q6_3 q7_3 q8_3 q9_3 q13_3 q14_3 q16_3 q17_3 q18_3 q28_3 q29_3 r3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, q1_3, q3_3, q4_3, q5_3, q6_3, q7_3, q8_3, q9_3, q13_3, q14_3, q16_3, q17_3, q18_3, q28_3, q29_3, r3⟩


 theorem trace5_block24 {p : Nat} (hp0 : 0 < p) (hkp : 5 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 5) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 5 regions)
    (pcstart : s.pc = 0x1420)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 5))
    (dimstart : s.getReg .x12 = word 5)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 41158 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr1 : s.getReg .x1 = ((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))))
    (hr3 : s.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr4 : s.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr5 : s.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr6 : s.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr7 : s.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr8 : s.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr9 : s.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr13 : s.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))))
    (hr14 : s.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))))
    (hr16 : s.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))))
    (hr17 : s.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))))
    (hr18 : s.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))))
    (hr28 : s.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr30 : s.getReg .x30 = ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 0)))) :
    ∃ finish, GuardedRuns regions image s finish 4 5 ∧ finish.pc = 0x1430 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 5) ∧ finish.getReg .x12 = word 5 ∧ finish.mem = (riscvDimensionInitial p image basis S 41158 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x1 = ((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) ∧ finish.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))) ∧ finish.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))) ∧ finish.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))) ∧ finish.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))) ∧ finish.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))) ∧ finish.getReg .x19 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 0)))) ∧ finish.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
  let s0 := execInstrBr s ((.SUB .x19 .x1 .x30))
  have pc0 : s0.pc = 0x1424 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have q3_0 : s0.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x3 = _; exact hr3
  have q4_0 : s0.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x4 = _; exact hr4
  have q5_0 : s0.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x5 = _; exact hr5
  have q6_0 : s0.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x6 = _; exact hr6
  have q7_0 : s0.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s.getReg .x7 = _; exact hr7
  have q8_0 : s0.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s.getReg .x8 = _; exact hr8
  have q9_0 : s0.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s.getReg .x9 = _; exact hr9
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 5) := by
    change s.getReg .x12 = _; exact dimstart
  have q13_0 : s0.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s.getReg .x13 = _; exact hr13
  have q14_0 : s0.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s.getReg .x14 = _; exact hr14
  have q16_0 : s0.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))) := by
    change s.getReg .x16 = _; exact hr16
  have q17_0 : s0.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s.getReg .x17 = _; exact hr17
  have q18_0 : s0.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s.getReg .x18 = _; exact hr18
  have q28_0 : s0.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x28 = _; exact hr28
  have q29_0 : s0.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x29 = _; exact hr29
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x19 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s.getReg .x1  -  s.getReg .x30 = _
    rw [hr1, hr30]
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 264 (.base (.SUB .x19 .x1 .x30)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.LD .x1 .x10 128))
  have pc1 : s1.pc = 0x1428 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have q3_1 : s1.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x3 = _; exact q3_0
  have q4_1 : s1.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x4 = _; exact q4_0
  have q5_1 : s1.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x5 = _; exact q5_0
  have q6_1 : s1.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x6 = _; exact q6_0
  have q7_1 : s1.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s0.getReg .x7 = _; exact q7_0
  have q8_1 : s1.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s0.getReg .x8 = _; exact q8_0
  have q9_1 : s1.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s0.getReg .x9 = _; exact q9_0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 5) := by
    change s0.getReg .x12 = _; exact dim0
  have q13_1 : s1.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s0.getReg .x13 = _; exact q13_0
  have q14_1 : s1.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s0.getReg .x14 = _; exact q14_0
  have q16_1 : s1.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))) := by
    change s0.getReg .x16 = _; exact q16_0
  have q17_1 : s1.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s0.getReg .x17 = _; exact q17_0
  have q18_1 : s1.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s0.getReg .x18 = _; exact q18_0
  have q19_1 : s1.getReg .x19 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s0.getReg .x19 = _; exact r0
  have q28_1 : s1.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x28 = _; exact q28_0
  have q29_1 : s1.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x29 = _; exact q29_0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x1 = (BitVec.ofInt 64 (basis 3 0)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 128) = _
    rw [base0]
    change s0.mem (word (source 5 3 0)) = _
    rw [mem0]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 5 3 0)) = _
    exact initial_entry hkp hp_basis basis S ⟨3, by decide⟩ ⟨0, by decide⟩
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 265 (.base (.LD .x1 .x10 128)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + signExtend12 128).toNat 8 false = true
      rw [base0]
      change regions.permits image (word 0x200080).toNat 8 false = true
      exact access.inputAddress ⟨3, by decide⟩ ⟨0, by decide⟩
    · change (if accessValid (s0.getReg .x10 + signExtend12 128) 8 then some s1 else none) = some s1
      rw [base0]
      change (if accessValid (word 0x200080) 8 then some s1 else none) = some s1
      rw [access_word (by decide) (by decide)]; rfl
  let s2 := execInstrBr s1 ((.LD .x15 .x10 200))
  have pc2 : s2.pc = 0x142c := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have q1_2 : s2.getReg .x1 = (BitVec.ofInt 64 (basis 3 0)) := by
    change s1.getReg .x1 = _; exact r1
  have q3_2 : s2.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x3 = _; exact q3_1
  have q4_2 : s2.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x4 = _; exact q4_1
  have q5_2 : s2.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x5 = _; exact q5_1
  have q6_2 : s2.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x6 = _; exact q6_1
  have q7_2 : s2.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s1.getReg .x7 = _; exact q7_1
  have q8_2 : s2.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s1.getReg .x8 = _; exact q8_1
  have q9_2 : s2.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s1.getReg .x9 = _; exact q9_1
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 5) := by
    change s1.getReg .x12 = _; exact dim1
  have q13_2 : s2.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s1.getReg .x13 = _; exact q13_1
  have q14_2 : s2.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s1.getReg .x14 = _; exact q14_1
  have q16_2 : s2.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))) := by
    change s1.getReg .x16 = _; exact q16_1
  have q17_2 : s2.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s1.getReg .x17 = _; exact q17_1
  have q18_2 : s2.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s1.getReg .x18 = _; exact q18_1
  have q19_2 : s2.getReg .x19 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s1.getReg .x19 = _; exact q19_1
  have q28_2 : s2.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x28 = _; exact q28_1
  have q29_2 : s2.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x29 = _; exact q29_1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x15 = (BitVec.ofInt 64 (basis 4 4)) := by
    change s1.getMem (s1.getReg .x10 + signExtend12 200) = _
    rw [base1]
    change s1.mem (word (source 5 4 4)) = _
    rw [mem1]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 5 4 4)) = _
    exact initial_entry hkp hp_basis basis S ⟨4, by decide⟩ ⟨4, by decide⟩
  have run2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 266 (.base (.LD .x15 .x10 200)) (by decide) pc1 rfl)
    · change regions.permits image (s1.getReg .x10 + signExtend12 200).toNat 8 false = true
      rw [base1]
      change regions.permits image (word 0x2000c8).toNat 8 false = true
      exact access.inputAddress ⟨4, by decide⟩ ⟨4, by decide⟩
    · change (if accessValid (s1.getReg .x10 + signExtend12 200) 8 then some s2 else none) = some s2
      rw [base1]
      change (if accessValid (word 0x2000c8) 8 then some s2 else none) = some s2
      rw [access_word (by decide) (by decide)]; rfl
  let s3 := execInstrBr s2 ((.MUL .x1 .x1 .x15))
  have pc3 : s3.pc = 0x1430 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have q3_3 : s3.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x3 = _; exact q3_2
  have q4_3 : s3.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x4 = _; exact q4_2
  have q5_3 : s3.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x5 = _; exact q5_2
  have q6_3 : s3.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x6 = _; exact q6_2
  have q7_3 : s3.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s2.getReg .x7 = _; exact q7_2
  have q8_3 : s3.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s2.getReg .x8 = _; exact q8_2
  have q9_3 : s3.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s2.getReg .x9 = _; exact q9_2
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 5) := by
    change s2.getReg .x12 = _; exact dim2
  have q13_3 : s3.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s2.getReg .x13 = _; exact q13_2
  have q14_3 : s3.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s2.getReg .x14 = _; exact q14_2
  have q16_3 : s3.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))) := by
    change s2.getReg .x16 = _; exact q16_2
  have q17_3 : s3.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s2.getReg .x17 = _; exact q17_2
  have q18_3 : s3.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s2.getReg .x18 = _; exact q18_2
  have q19_3 : s3.getReg .x19 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s2.getReg .x19 = _; exact q19_2
  have q28_3 : s3.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x28 = _; exact q28_2
  have q29_3 : s3.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x29 = _; exact q29_2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x1 = ((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) := by
    change s2.getReg .x1  *  s2.getReg .x15 = _
    rw [q1_2, r2]
  have run3 : GuardedRuns regions image s2 s3 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 267 (.base (.MUL .x1 .x1 .x15)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 5 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 r3 q3_3 q4_3 q5_3 q6_3 q7_3 q8_3 q9_3 q13_3 q14_3 q16_3 q17_3 q18_3 q19_3 q28_3 q29_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, r3, q3_3, q4_3, q5_3, q6_3, q7_3, q8_3, q9_3, q13_3, q14_3, q16_3, q17_3, q18_3, q19_3, q28_3, q29_3⟩


 theorem trace5_block25 {p : Nat} (hp0 : 0 < p) (hkp : 5 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 5) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 5 regions)
    (pcstart : s.pc = 0x1430)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 5))
    (dimstart : s.getReg .x12 = word 5)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 41158 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr1 : s.getReg .x1 = ((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))))
    (hr3 : s.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr4 : s.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr5 : s.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr6 : s.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr7 : s.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr8 : s.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr9 : s.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr13 : s.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))))
    (hr14 : s.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))))
    (hr16 : s.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))))
    (hr17 : s.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))))
    (hr18 : s.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))))
    (hr19 : s.getReg .x19 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 0)))))
    (hr28 : s.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64))) :
    ∃ finish, GuardedRuns regions image s finish 4 5 ∧ finish.pc = 0x1440 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 5) ∧ finish.getReg .x12 = word 5 ∧ finish.mem = (riscvDimensionInitial p image basis S 41158 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))) ∧ finish.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))) ∧ finish.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))) ∧ finish.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))) ∧ finish.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))) ∧ finish.getReg .x19 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 0)))) ∧ finish.getReg .x20 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 0)))) ∧ finish.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
  let s0 := execInstrBr s ((.LD .x30 .x10 160))
  have pc0 : s0.pc = 0x1434 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have q1_0 : s0.getReg .x1 = ((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) := by
    change s.getReg .x1 = _; exact hr1
  have q3_0 : s0.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x3 = _; exact hr3
  have q4_0 : s0.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x4 = _; exact hr4
  have q5_0 : s0.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x5 = _; exact hr5
  have q6_0 : s0.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x6 = _; exact hr6
  have q7_0 : s0.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s.getReg .x7 = _; exact hr7
  have q8_0 : s0.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s.getReg .x8 = _; exact hr8
  have q9_0 : s0.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s.getReg .x9 = _; exact hr9
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 5) := by
    change s.getReg .x12 = _; exact dimstart
  have q13_0 : s0.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s.getReg .x13 = _; exact hr13
  have q14_0 : s0.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s.getReg .x14 = _; exact hr14
  have q16_0 : s0.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))) := by
    change s.getReg .x16 = _; exact hr16
  have q17_0 : s0.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s.getReg .x17 = _; exact hr17
  have q18_0 : s0.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s.getReg .x18 = _; exact hr18
  have q19_0 : s0.getReg .x19 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s.getReg .x19 = _; exact hr19
  have q28_0 : s0.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x28 = _; exact hr28
  have q29_0 : s0.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x29 = _; exact hr29
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x30 = (BitVec.ofInt 64 (basis 3 4)) := by
    change s.getMem (s.getReg .x10 + signExtend12 160) = _
    rw [basestart]
    change s.mem (word (source 5 3 4)) = _
    rw [memstart]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 5 3 4)) = _
    exact initial_entry hkp hp_basis basis S ⟨3, by decide⟩ ⟨4, by decide⟩
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 268 (.base (.LD .x30 .x10 160)) (by decide) pcstart rfl)
    · change regions.permits image (s.getReg .x10 + signExtend12 160).toNat 8 false = true
      rw [basestart]
      change regions.permits image (word 0x2000a0).toNat 8 false = true
      exact access.inputAddress ⟨3, by decide⟩ ⟨4, by decide⟩
    · change (if accessValid (s.getReg .x10 + signExtend12 160) 8 then some s0 else none) = some s0
      rw [basestart]
      change (if accessValid (word 0x2000a0) 8 then some s0 else none) = some s0
      rw [access_word (by decide) (by decide)]; rfl
  let s1 := execInstrBr s0 ((.LD .x31 .x10 168))
  have pc1 : s1.pc = 0x1438 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have q1_1 : s1.getReg .x1 = ((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) := by
    change s0.getReg .x1 = _; exact q1_0
  have q3_1 : s1.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x3 = _; exact q3_0
  have q4_1 : s1.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x4 = _; exact q4_0
  have q5_1 : s1.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x5 = _; exact q5_0
  have q6_1 : s1.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x6 = _; exact q6_0
  have q7_1 : s1.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s0.getReg .x7 = _; exact q7_0
  have q8_1 : s1.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s0.getReg .x8 = _; exact q8_0
  have q9_1 : s1.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s0.getReg .x9 = _; exact q9_0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 5) := by
    change s0.getReg .x12 = _; exact dim0
  have q13_1 : s1.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s0.getReg .x13 = _; exact q13_0
  have q14_1 : s1.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s0.getReg .x14 = _; exact q14_0
  have q16_1 : s1.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))) := by
    change s0.getReg .x16 = _; exact q16_0
  have q17_1 : s1.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s0.getReg .x17 = _; exact q17_0
  have q18_1 : s1.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s0.getReg .x18 = _; exact q18_0
  have q19_1 : s1.getReg .x19 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s0.getReg .x19 = _; exact q19_0
  have q28_1 : s1.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x28 = _; exact q28_0
  have q29_1 : s1.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x29 = _; exact q29_0
  have q30_1 : s1.getReg .x30 = (BitVec.ofInt 64 (basis 3 4)) := by
    change s0.getReg .x30 = _; exact r0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x31 = (BitVec.ofInt 64 (basis 4 0)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 168) = _
    rw [base0]
    change s0.mem (word (source 5 4 0)) = _
    rw [mem0]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 5 4 0)) = _
    exact initial_entry hkp hp_basis basis S ⟨4, by decide⟩ ⟨0, by decide⟩
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 269 (.base (.LD .x31 .x10 168)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + signExtend12 168).toNat 8 false = true
      rw [base0]
      change regions.permits image (word 0x2000a8).toNat 8 false = true
      exact access.inputAddress ⟨4, by decide⟩ ⟨0, by decide⟩
    · change (if accessValid (s0.getReg .x10 + signExtend12 168) 8 then some s1 else none) = some s1
      rw [base0]
      change (if accessValid (word 0x2000a8) 8 then some s1 else none) = some s1
      rw [access_word (by decide) (by decide)]; rfl
  let s2 := execInstrBr s1 ((.MUL .x30 .x30 .x31))
  have pc2 : s2.pc = 0x143c := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have q1_2 : s2.getReg .x1 = ((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) := by
    change s1.getReg .x1 = _; exact q1_1
  have q3_2 : s2.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x3 = _; exact q3_1
  have q4_2 : s2.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x4 = _; exact q4_1
  have q5_2 : s2.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x5 = _; exact q5_1
  have q6_2 : s2.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x6 = _; exact q6_1
  have q7_2 : s2.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s1.getReg .x7 = _; exact q7_1
  have q8_2 : s2.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s1.getReg .x8 = _; exact q8_1
  have q9_2 : s2.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s1.getReg .x9 = _; exact q9_1
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 5) := by
    change s1.getReg .x12 = _; exact dim1
  have q13_2 : s2.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s1.getReg .x13 = _; exact q13_1
  have q14_2 : s2.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s1.getReg .x14 = _; exact q14_1
  have q16_2 : s2.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))) := by
    change s1.getReg .x16 = _; exact q16_1
  have q17_2 : s2.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s1.getReg .x17 = _; exact q17_1
  have q18_2 : s2.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s1.getReg .x18 = _; exact q18_1
  have q19_2 : s2.getReg .x19 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s1.getReg .x19 = _; exact q19_1
  have q28_2 : s2.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x28 = _; exact q28_1
  have q29_2 : s2.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x29 = _; exact q29_1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x30 = ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 0))) := by
    change s1.getReg .x30  *  s1.getReg .x31 = _
    rw [q30_1, r1]
  have run2 : GuardedRuns regions image s1 s2 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 270 (.base (.MUL .x30 .x30 .x31)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.SUB .x20 .x1 .x30))
  have pc3 : s3.pc = 0x1440 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have q3_3 : s3.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x3 = _; exact q3_2
  have q4_3 : s3.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x4 = _; exact q4_2
  have q5_3 : s3.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x5 = _; exact q5_2
  have q6_3 : s3.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x6 = _; exact q6_2
  have q7_3 : s3.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s2.getReg .x7 = _; exact q7_2
  have q8_3 : s3.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s2.getReg .x8 = _; exact q8_2
  have q9_3 : s3.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s2.getReg .x9 = _; exact q9_2
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 5) := by
    change s2.getReg .x12 = _; exact dim2
  have q13_3 : s3.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s2.getReg .x13 = _; exact q13_2
  have q14_3 : s3.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))) := by
    change s2.getReg .x14 = _; exact q14_2
  have q16_3 : s3.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))) := by
    change s2.getReg .x16 = _; exact q16_2
  have q17_3 : s3.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s2.getReg .x17 = _; exact q17_2
  have q18_3 : s3.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s2.getReg .x18 = _; exact q18_2
  have q19_3 : s3.getReg .x19 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s2.getReg .x19 = _; exact q19_2
  have q28_3 : s3.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x28 = _; exact q28_2
  have q29_3 : s3.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x29 = _; exact q29_2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x20 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s2.getReg .x1  -  s2.getReg .x30 = _
    rw [q1_2, r2]
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 271 (.base (.SUB .x20 .x1 .x30)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 5 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 q3_3 q4_3 q5_3 q6_3 q7_3 q8_3 q9_3 q13_3 q14_3 q16_3 q17_3 q18_3 q19_3 r3 q28_3 q29_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, q3_3, q4_3, q5_3, q6_3, q7_3, q8_3, q9_3, q13_3, q14_3, q16_3, q17_3, q18_3, q19_3, r3, q28_3, q29_3⟩

end HermiteSVP.RiscvChallenge
