import Submission.Bounds
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter


 theorem trace5_block40 {p : Nat} (hp0 : 0 < p) (hkp : 5 ≤ p) (hp_basis : p ≤ 6)
    (basis : Basis 5) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 5 regions)
    (pcstart : s.pc = 0x1520)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 5))
    (dimstart : s.getReg .x12 = word 5)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 69241 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr4 : s.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr5 : s.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr6 : s.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr7 : s.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr8 : s.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr9 : s.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr13 : s.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))))
    (hr14 : s.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))))
    (hr15 : s.getReg .x15 = (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2))))))) then 1 else 0))
    (hr16 : s.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))))
    (hr17 : s.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))))
    (hr18 : s.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))))
    (hr19 : s.getReg .x19 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 0)))))
    (hr20 : s.getReg .x20 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 0)))))
    (hr21 : s.getReg .x21 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 1)))))
    (hr22 : s.getReg .x22 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 1)))))
    (hr23 : s.getReg .x23 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 1)))))
    (hr24 : s.getReg .x24 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))
    (hr25 : s.getReg .x25 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))
    (hr26 : s.getReg .x26 = (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3)))))
    (hr28 : s.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = (((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2))))))))) :
    ∃ finish, GuardedRuns regions image s finish 4 5 ∧ finish.pc = 0x1530 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 5) ∧ finish.getReg .x12 = word 5 ∧ finish.mem = (riscvDimensionInitial p image basis S 69241 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x1 = ((BitVec.ofInt 64 (basis 2 1)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) ∧ finish.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))) ∧ finish.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))) ∧ finish.getReg .x15 = (BitVec.ofInt 64 (basis 2 3)) ∧ finish.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))) ∧ finish.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))) ∧ finish.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))) ∧ finish.getReg .x19 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 0)))) ∧ finish.getReg .x20 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 0)))) ∧ finish.getReg .x21 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 1)))) ∧ finish.getReg .x22 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 1)))) ∧ finish.getReg .x23 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 1)))) ∧ finish.getReg .x24 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))) ∧ finish.getReg .x25 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))) ∧ finish.getReg .x26 = (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3)))) ∧ finish.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2))))))) then 1 else 0)) := by
  let s0 := execInstrBr s ((.ADD .x29 .x29 .x15))
  have pc0 : s0.pc = 0x1524 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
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
  have q20_0 : s0.getReg .x20 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s.getReg .x20 = _; exact hr20
  have q21_0 : s0.getReg .x21 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s.getReg .x21 = _; exact hr21
  have q22_0 : s0.getReg .x22 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s.getReg .x22 = _; exact hr22
  have q23_0 : s0.getReg .x23 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s.getReg .x23 = _; exact hr23
  have q24_0 : s0.getReg .x24 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))) := by
    change s.getReg .x24 = _; exact hr24
  have q25_0 : s0.getReg .x25 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))) := by
    change s.getReg .x25 = _; exact hr25
  have q26_0 : s0.getReg .x26 = (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3)))) := by
    change s.getReg .x26 = _; exact hr26
  have q28_0 : s0.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (0 : BitVec 64)) := by
    change s.getReg .x28 = _; exact hr28
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2))))))) then 1 else 0)) := by
    change s.getReg .x29  +  s.getReg .x15 = _
    rw [hr29, hr15]
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 328 (.base (.ADD .x29 .x29 .x15)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.LD .x1 .x10 96))
  have pc1 : s1.pc = 0x1528 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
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
  have q20_1 : s1.getReg .x20 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s0.getReg .x20 = _; exact q20_0
  have q21_1 : s1.getReg .x21 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s0.getReg .x21 = _; exact q21_0
  have q22_1 : s1.getReg .x22 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s0.getReg .x22 = _; exact q22_0
  have q23_1 : s1.getReg .x23 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s0.getReg .x23 = _; exact q23_0
  have q24_1 : s1.getReg .x24 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))) := by
    change s0.getReg .x24 = _; exact q24_0
  have q25_1 : s1.getReg .x25 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))) := by
    change s0.getReg .x25 = _; exact q25_0
  have q26_1 : s1.getReg .x26 = (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3)))) := by
    change s0.getReg .x26 = _; exact q26_0
  have q28_1 : s1.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (0 : BitVec 64)) := by
    change s0.getReg .x28 = _; exact q28_0
  have q29_1 : s1.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2))))))) then 1 else 0)) := by
    change s0.getReg .x29 = _; exact r0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x1 = (BitVec.ofInt 64 (basis 2 1)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 96) = _
    rw [base0]
    change s0.mem (word (source 5 2 1)) = _
    rw [mem0]
    change (riscvDimensionInitial p image basis S 69241 1).getMem (word (source 5 2 1)) = _
    exact initial_entry hkp hp_basis basis S ⟨2, by decide⟩ ⟨1, by decide⟩
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 329 (.base (.LD .x1 .x10 96)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + signExtend12 96).toNat 8 false = true
      rw [base0]
      change regions.permits image (word 0x200060).toNat 8 false = true
      exact access.inputAddress ⟨2, by decide⟩ ⟨1, by decide⟩
    · change (if accessValid (s0.getReg .x10 + signExtend12 96) 8 then some s1 else none) = some s1
      rw [base0]
      change (if accessValid (word 0x200060) 8 then some s1 else none) = some s1
      rw [access_word (by decide) (by decide)]; rfl
  let s2 := execInstrBr s1 ((.MUL .x1 .x1 .x26))
  have pc2 : s2.pc = 0x152c := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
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
  have q20_2 : s2.getReg .x20 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s1.getReg .x20 = _; exact q20_1
  have q21_2 : s2.getReg .x21 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s1.getReg .x21 = _; exact q21_1
  have q22_2 : s2.getReg .x22 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s1.getReg .x22 = _; exact q22_1
  have q23_2 : s2.getReg .x23 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s1.getReg .x23 = _; exact q23_1
  have q24_2 : s2.getReg .x24 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))) := by
    change s1.getReg .x24 = _; exact q24_1
  have q25_2 : s2.getReg .x25 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))) := by
    change s1.getReg .x25 = _; exact q25_1
  have q26_2 : s2.getReg .x26 = (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3)))) := by
    change s1.getReg .x26 = _; exact q26_1
  have q28_2 : s2.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (0 : BitVec 64)) := by
    change s1.getReg .x28 = _; exact q28_1
  have q29_2 : s2.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2))))))) then 1 else 0)) := by
    change s1.getReg .x29 = _; exact q29_1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x1 = ((BitVec.ofInt 64 (basis 2 1)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) := by
    change s1.getReg .x1  *  s1.getReg .x26 = _
    rw [r1, q26_1]
  have run2 : GuardedRuns regions image s1 s2 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 330 (.base (.MUL .x1 .x1 .x26)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.LD .x15 .x10 112))
  have pc3 : s3.pc = 0x1530 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have q1_3 : s3.getReg .x1 = ((BitVec.ofInt 64 (basis 2 1)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) := by
    change s2.getReg .x1 = _; exact r2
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
  have q20_3 : s3.getReg .x20 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s2.getReg .x20 = _; exact q20_2
  have q21_3 : s3.getReg .x21 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s2.getReg .x21 = _; exact q21_2
  have q22_3 : s3.getReg .x22 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s2.getReg .x22 = _; exact q22_2
  have q23_3 : s3.getReg .x23 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s2.getReg .x23 = _; exact q23_2
  have q24_3 : s3.getReg .x24 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))) := by
    change s2.getReg .x24 = _; exact q24_2
  have q25_3 : s3.getReg .x25 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))) := by
    change s2.getReg .x25 = _; exact q25_2
  have q26_3 : s3.getReg .x26 = (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3)))) := by
    change s2.getReg .x26 = _; exact q26_2
  have q28_3 : s3.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (0 : BitVec 64)) := by
    change s2.getReg .x28 = _; exact q28_2
  have q29_3 : s3.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2))))))) then 1 else 0)) := by
    change s2.getReg .x29 = _; exact q29_2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x15 = (BitVec.ofInt 64 (basis 2 3)) := by
    change s2.getMem (s2.getReg .x10 + signExtend12 112) = _
    rw [base2]
    change s2.mem (word (source 5 2 3)) = _
    rw [mem2]
    change (riscvDimensionInitial p image basis S 69241 1).getMem (word (source 5 2 3)) = _
    exact initial_entry hkp hp_basis basis S ⟨2, by decide⟩ ⟨3, by decide⟩
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 331 (.base (.LD .x15 .x10 112)) (by decide) pc2 rfl)
    · change regions.permits image (s2.getReg .x10 + signExtend12 112).toNat 8 false = true
      rw [base2]
      change regions.permits image (word 0x200070).toNat 8 false = true
      exact access.inputAddress ⟨2, by decide⟩ ⟨3, by decide⟩
    · change (if accessValid (s2.getReg .x10 + signExtend12 112) 8 then some s3 else none) = some s3
      rw [base2]
      change (if accessValid (word 0x200070) 8 then some s3 else none) = some s3
      rw [access_word (by decide) (by decide)]; rfl
  have composed : GuardedRuns regions image s s3 4 5 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 q1_3 q4_3 q5_3 q6_3 q7_3 q8_3 q9_3 q13_3 q14_3 r3 q16_3 q17_3 q18_3 q19_3 q20_3 q21_3 q22_3 q23_3 q24_3 q25_3 q26_3 q28_3 q29_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, q1_3, q4_3, q5_3, q6_3, q7_3, q8_3, q9_3, q13_3, q14_3, r3, q16_3, q17_3, q18_3, q19_3, q20_3, q21_3, q22_3, q23_3, q24_3, q25_3, q26_3, q28_3, q29_3⟩


 theorem trace5_block41 {p : Nat} (hp0 : 0 < p) (hkp : 5 ≤ p) (hp_basis : p ≤ 6)
    (basis : Basis 5) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 5 regions)
    (pcstart : s.pc = 0x1530)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 5))
    (dimstart : s.getReg .x12 = word 5)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 69241 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr1 : s.getReg .x1 = ((BitVec.ofInt 64 (basis 2 1)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))))
    (hr4 : s.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr5 : s.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr6 : s.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr7 : s.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr8 : s.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr9 : s.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr13 : s.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))))
    (hr14 : s.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))))
    (hr15 : s.getReg .x15 = (BitVec.ofInt 64 (basis 2 3)))
    (hr16 : s.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))))
    (hr17 : s.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))))
    (hr18 : s.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))))
    (hr19 : s.getReg .x19 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 0)))))
    (hr20 : s.getReg .x20 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 0)))))
    (hr21 : s.getReg .x21 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 1)))))
    (hr22 : s.getReg .x22 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 1)))))
    (hr23 : s.getReg .x23 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 1)))))
    (hr24 : s.getReg .x24 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))
    (hr25 : s.getReg .x25 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))
    (hr26 : s.getReg .x26 = (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3)))))
    (hr28 : s.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2))))))) then 1 else 0))) :
    ∃ finish, GuardedRuns regions image s finish 4 6 ∧ finish.pc = 0x1540 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 5) ∧ finish.getReg .x12 = word 5 ∧ finish.mem = (riscvDimensionInitial p image basis S 69241 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x1 = (((BitVec.ofInt 64 (basis 2 1)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 1)))))) ∧ finish.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x13 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 2)))) ∧ finish.getReg .x14 = (((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 2)))) ∧ finish.getReg .x15 = ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 1))))) ∧ finish.getReg .x16 = (((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 3)))) ∧ finish.getReg .x17 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 1))) - ((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 0)))) ∧ finish.getReg .x18 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 0)))) ∧ finish.getReg .x19 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 0)))) ∧ finish.getReg .x20 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 0)))) ∧ finish.getReg .x21 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 1)))) ∧ finish.getReg .x22 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 1)))) ∧ finish.getReg .x23 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 1)))) ∧ finish.getReg .x24 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))) ∧ finish.getReg .x25 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))) ∧ finish.getReg .x26 = (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3)))) ∧ finish.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2))))))) then 1 else 0)) := by
  let s0 := execInstrBr s ((.MUL .x15 .x15 .x23))
  have pc0 : s0.pc = 0x1534 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have q1_0 : s0.getReg .x1 = ((BitVec.ofInt 64 (basis 2 1)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) := by
    change s.getReg .x1 = _; exact hr1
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
  have q20_0 : s0.getReg .x20 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s.getReg .x20 = _; exact hr20
  have q21_0 : s0.getReg .x21 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s.getReg .x21 = _; exact hr21
  have q22_0 : s0.getReg .x22 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s.getReg .x22 = _; exact hr22
  have q23_0 : s0.getReg .x23 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s.getReg .x23 = _; exact hr23
  have q24_0 : s0.getReg .x24 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))) := by
    change s.getReg .x24 = _; exact hr24
  have q25_0 : s0.getReg .x25 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))) := by
    change s.getReg .x25 = _; exact hr25
  have q26_0 : s0.getReg .x26 = (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3)))) := by
    change s.getReg .x26 = _; exact hr26
  have q28_0 : s0.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (0 : BitVec 64)) := by
    change s.getReg .x28 = _; exact hr28
  have q29_0 : s0.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2))))))) then 1 else 0)) := by
    change s.getReg .x29 = _; exact hr29
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x15 = ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 1))))) := by
    change s.getReg .x15  *  s.getReg .x23 = _
    rw [hr15, hr23]
  have run0 : GuardedRuns regions image s s0 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 332 (.base (.MUL .x15 .x15 .x23)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.SUB .x1 .x1 .x15))
  have pc1 : s1.pc = 0x1538 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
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
  have q20_1 : s1.getReg .x20 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s0.getReg .x20 = _; exact q20_0
  have q21_1 : s1.getReg .x21 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s0.getReg .x21 = _; exact q21_0
  have q22_1 : s1.getReg .x22 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s0.getReg .x22 = _; exact q22_0
  have q23_1 : s1.getReg .x23 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s0.getReg .x23 = _; exact q23_0
  have q24_1 : s1.getReg .x24 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))) := by
    change s0.getReg .x24 = _; exact q24_0
  have q25_1 : s1.getReg .x25 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))) := by
    change s0.getReg .x25 = _; exact q25_0
  have q26_1 : s1.getReg .x26 = (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3)))) := by
    change s0.getReg .x26 = _; exact q26_0
  have q28_1 : s1.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (0 : BitVec 64)) := by
    change s0.getReg .x28 = _; exact q28_0
  have q29_1 : s1.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2))))))) then 1 else 0)) := by
    change s0.getReg .x29 = _; exact q29_0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x1 = (((BitVec.ofInt 64 (basis 2 1)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 1)))))) := by
    change s0.getReg .x1  -  s0.getReg .x15 = _
    rw [q1_0, r0]
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 333 (.base (.SUB .x1 .x1 .x15)) (by decide) pc0 rfl)
    · rfl
    · rfl
  let s2 := execInstrBr s1 ((.LD .x15 .x10 120))
  have pc2 : s2.pc = 0x153c := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have q1_2 : s2.getReg .x1 = (((BitVec.ofInt 64 (basis 2 1)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 1)))))) := by
    change s1.getReg .x1 = _; exact r1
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
  have q20_2 : s2.getReg .x20 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s1.getReg .x20 = _; exact q20_1
  have q21_2 : s2.getReg .x21 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s1.getReg .x21 = _; exact q21_1
  have q22_2 : s2.getReg .x22 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s1.getReg .x22 = _; exact q22_1
  have q23_2 : s2.getReg .x23 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s1.getReg .x23 = _; exact q23_1
  have q24_2 : s2.getReg .x24 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))) := by
    change s1.getReg .x24 = _; exact q24_1
  have q25_2 : s2.getReg .x25 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))) := by
    change s1.getReg .x25 = _; exact q25_1
  have q26_2 : s2.getReg .x26 = (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3)))) := by
    change s1.getReg .x26 = _; exact q26_1
  have q28_2 : s2.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (0 : BitVec 64)) := by
    change s1.getReg .x28 = _; exact q28_1
  have q29_2 : s2.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2))))))) then 1 else 0)) := by
    change s1.getReg .x29 = _; exact q29_1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x15 = (BitVec.ofInt 64 (basis 2 4)) := by
    change s1.getMem (s1.getReg .x10 + signExtend12 120) = _
    rw [base1]
    change s1.mem (word (source 5 2 4)) = _
    rw [mem1]
    change (riscvDimensionInitial p image basis S 69241 1).getMem (word (source 5 2 4)) = _
    exact initial_entry hkp hp_basis basis S ⟨2, by decide⟩ ⟨4, by decide⟩
  have run2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 334 (.base (.LD .x15 .x10 120)) (by decide) pc1 rfl)
    · change regions.permits image (s1.getReg .x10 + signExtend12 120).toNat 8 false = true
      rw [base1]
      change regions.permits image (word 0x200078).toNat 8 false = true
      exact access.inputAddress ⟨2, by decide⟩ ⟨4, by decide⟩
    · change (if accessValid (s1.getReg .x10 + signExtend12 120) 8 then some s2 else none) = some s2
      rw [base1]
      change (if accessValid (word 0x200078) 8 then some s2 else none) = some s2
      rw [access_word (by decide) (by decide)]; rfl
  let s3 := execInstrBr s2 ((.MUL .x15 .x15 .x22))
  have pc3 : s3.pc = 0x1540 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have q1_3 : s3.getReg .x1 = (((BitVec.ofInt 64 (basis 2 1)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 1)))))) := by
    change s2.getReg .x1 = _; exact q1_2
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
  have q20_3 : s3.getReg .x20 = (((BitVec.ofInt 64 (basis 3 0)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 0)))) := by
    change s2.getReg .x20 = _; exact q20_2
  have q21_3 : s3.getReg .x21 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 2))) - ((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s2.getReg .x21 = _; exact q21_2
  have q22_3 : s3.getReg .x22 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s2.getReg .x22 = _; exact q22_2
  have q23_3 : s3.getReg .x23 = (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 1)))) := by
    change s2.getReg .x23 = _; exact q23_2
  have q24_3 : s3.getReg .x24 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))) := by
    change s2.getReg .x24 = _; exact q24_2
  have q25_3 : s3.getReg .x25 = (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))) := by
    change s2.getReg .x25 = _; exact q25_2
  have q26_3 : s3.getReg .x26 = (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3)))) := by
    change s2.getReg .x26 = _; exact q26_2
  have q28_3 : s3.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (0 : BitVec 64)) := by
    change s2.getReg .x28 = _; exact q28_2
  have q29_3 : s3.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2)))))))) ((((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) * ((((BitVec.ofInt 64 (basis 2 2)) * (((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 3))))) - ((BitVec.ofInt 64 (basis 2 3)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 4))) - ((BitVec.ofInt 64 (basis 3 4)) * (BitVec.ofInt 64 (basis 4 2)))))) + ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 2)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 2))))))) then 1 else 0)) := by
    change s2.getReg .x29 = _; exact q29_2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x15 = ((BitVec.ofInt 64 (basis 2 4)) * (((BitVec.ofInt 64 (basis 3 1)) * (BitVec.ofInt 64 (basis 4 3))) - ((BitVec.ofInt 64 (basis 3 3)) * (BitVec.ofInt 64 (basis 4 1))))) := by
    change s2.getReg .x15  *  s2.getReg .x22 = _
    rw [r2, q22_2]
  have run3 : GuardedRuns regions image s2 s3 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 335 (.base (.MUL .x15 .x15 .x22)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 6 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 q1_3 q4_3 q5_3 q6_3 q7_3 q8_3 q9_3 q13_3 q14_3 r3 q16_3 q17_3 q18_3 q19_3 q20_3 q21_3 q22_3 q23_3 q24_3 q25_3 q26_3 q28_3 q29_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, q1_3, q4_3, q5_3, q6_3, q7_3, q8_3, q9_3, q13_3, q14_3, r3, q16_3, q17_3, q18_3, q19_3, q20_3, q21_3, q22_3, q23_3, q24_3, q25_3, q26_3, q28_3, q29_3⟩

end HermiteSVP.RiscvChallenge
