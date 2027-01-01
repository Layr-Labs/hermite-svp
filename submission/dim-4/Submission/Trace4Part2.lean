import Submission.Bounds
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter


 theorem trace4_block10 {p : Nat} (hp0 : 0 < p) (hkp : 4 ≤ p) (hp_basis : p ≤ 4)
    (basis : Basis 4) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 4 regions)
    (pcstart : s.pc = 0x112c)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 4))
    (dimstart : s.getReg .x12 = word 4)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 11586 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr15 : s.getReg .x15 = (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0))
    (hr28 : s.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = (((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))))) :
    ∃ finish, GuardedRuns regions image s finish 4 4 ∧ finish.pc = 0x113c ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 4) ∧ finish.getReg .x12 = word 4 ∧ finish.mem = (riscvDimensionInitial p image basis S 11586 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) ∧ finish.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) ∧ finish.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) ∧ finish.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
  let s0 := execInstrBr s ((.ADD .x29 .x29 .x15))
  have pc0 : s0.pc = 0x1130 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 4) := by
    change s.getReg .x12 = _; exact dimstart
  have q28_0 : s0.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) := by
    change s.getReg .x28 = _; exact hr28
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
    change s.getReg .x29  +  s.getReg .x15 = _
    rw [hr29, hr15]
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 75 (.base (.ADD .x29 .x29 .x15)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.LD .x18 .x10 40))
  have pc1 : s1.pc = 0x1134 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 4) := by
    change s0.getReg .x12 = _; exact dim0
  have q28_1 : s1.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) := by
    change s0.getReg .x28 = _; exact q28_0
  have q29_1 : s1.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
    change s0.getReg .x29 = _; exact r0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 40) = _
    rw [base0]
    change s0.mem (word (source 4 1 0)) = _
    rw [mem0]
    change (riscvDimensionInitial p image basis S 11586 1).getMem (word (source 4 1 0)) = _
    exact initial_entry hkp hp_basis basis S ⟨1, by decide⟩ ⟨0, by decide⟩
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 76 (.base (.LD .x18 .x10 40)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + signExtend12 40).toNat 8 false = true
      rw [base0]
      change regions.permits image (word 0x200028).toNat 8 false = true
      exact access.inputAddress ⟨1, by decide⟩ ⟨0, by decide⟩
    · change (if accessValid (s0.getReg .x10 + signExtend12 40) 8 then some s1 else none) = some s1
      rw [base0]
      change (if accessValid (word 0x200028) 8 then some s1 else none) = some s1
      rw [access_word (by decide) (by decide)]; rfl
  let s2 := execInstrBr s1 ((.LD .x19 .x10 56))
  have pc2 : s2.pc = 0x1138 := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 4) := by
    change s1.getReg .x12 = _; exact dim1
  have q18_2 : s2.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) := by
    change s1.getReg .x18 = _; exact r1
  have q28_2 : s2.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) := by
    change s1.getReg .x28 = _; exact q28_1
  have q29_2 : s2.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
    change s1.getReg .x29 = _; exact q29_1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s1.getMem (s1.getReg .x10 + signExtend12 56) = _
    rw [base1]
    change s1.mem (word (source 4 1 2)) = _
    rw [mem1]
    change (riscvDimensionInitial p image basis S 11586 1).getMem (word (source 4 1 2)) = _
    exact initial_entry hkp hp_basis basis S ⟨1, by decide⟩ ⟨2, by decide⟩
  have run2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 77 (.base (.LD .x19 .x10 56)) (by decide) pc1 rfl)
    · change regions.permits image (s1.getReg .x10 + signExtend12 56).toNat 8 false = true
      rw [base1]
      change regions.permits image (word 0x200038).toNat 8 false = true
      exact access.inputAddress ⟨1, by decide⟩ ⟨2, by decide⟩
    · change (if accessValid (s1.getReg .x10 + signExtend12 56) 8 then some s2 else none) = some s2
      rw [base1]
      change (if accessValid (word 0x200038) 8 then some s2 else none) = some s2
      rw [access_word (by decide) (by decide)]; rfl
  let s3 := execInstrBr s2 ((.LD .x20 .x10 64))
  have pc3 : s3.pc = 0x113c := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 4) := by
    change s2.getReg .x12 = _; exact dim2
  have q18_3 : s3.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) := by
    change s2.getReg .x18 = _; exact q18_2
  have q19_3 : s3.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s2.getReg .x19 = _; exact r2
  have q28_3 : s3.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) := by
    change s2.getReg .x28 = _; exact q28_2
  have q29_3 : s3.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
    change s2.getReg .x29 = _; exact q29_2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s2.getMem (s2.getReg .x10 + signExtend12 64) = _
    rw [base2]
    change s2.mem (word (source 4 1 3)) = _
    rw [mem2]
    change (riscvDimensionInitial p image basis S 11586 1).getMem (word (source 4 1 3)) = _
    exact initial_entry hkp hp_basis basis S ⟨1, by decide⟩ ⟨3, by decide⟩
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 78 (.base (.LD .x20 .x10 64)) (by decide) pc2 rfl)
    · change regions.permits image (s2.getReg .x10 + signExtend12 64).toNat 8 false = true
      rw [base2]
      change regions.permits image (word 0x200040).toNat 8 false = true
      exact access.inputAddress ⟨1, by decide⟩ ⟨3, by decide⟩
    · change (if accessValid (s2.getReg .x10 + signExtend12 64) 8 then some s3 else none) = some s3
      rw [base2]
      change (if accessValid (word 0x200040) 8 then some s3 else none) = some s3
      rw [access_word (by decide) (by decide)]; rfl
  have composed : GuardedRuns regions image s s3 4 4 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 q18_3 q19_3 r3 q28_3 q29_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, q18_3, q19_3, r3, q28_3, q29_3⟩


 theorem trace4_block11 {p : Nat} (hp0 : 0 < p) (hkp : 4 ≤ p) (hp_basis : p ≤ 4)
    (basis : Basis 4) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 4 regions)
    (pcstart : s.pc = 0x113c)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 4))
    (dimstart : s.getReg .x12 = word 4)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 11586 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr18 : s.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)))
    (hr19 : s.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)))
    (hr20 : s.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)))
    (hr28 : s.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0))) :
    ∃ finish, GuardedRuns regions image s finish 4 4 ∧ finish.pc = 0x114c ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 4) ∧ finish.getReg .x12 = word 4 ∧ finish.mem = (riscvDimensionInitial p image basis S 11586 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) ∧ finish.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) ∧ finish.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) ∧ finish.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) ∧ finish.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) ∧ finish.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) ∧ finish.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)) ∧ finish.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
  let s0 := execInstrBr s ((.LD .x21 .x10 72))
  have pc0 : s0.pc = 0x1140 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 4) := by
    change s.getReg .x12 = _; exact dimstart
  have q18_0 : s0.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) := by
    change s.getReg .x18 = _; exact hr18
  have q19_0 : s0.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s.getReg .x19 = _; exact hr19
  have q20_0 : s0.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s.getReg .x20 = _; exact hr20
  have q28_0 : s0.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) := by
    change s.getReg .x28 = _; exact hr28
  have q29_0 : s0.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
    change s.getReg .x29 = _; exact hr29
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) := by
    change s.getMem (s.getReg .x10 + signExtend12 72) = _
    rw [basestart]
    change s.mem (word (source 4 2 0)) = _
    rw [memstart]
    change (riscvDimensionInitial p image basis S 11586 1).getMem (word (source 4 2 0)) = _
    exact initial_entry hkp hp_basis basis S ⟨2, by decide⟩ ⟨0, by decide⟩
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 79 (.base (.LD .x21 .x10 72)) (by decide) pcstart rfl)
    · change regions.permits image (s.getReg .x10 + signExtend12 72).toNat 8 false = true
      rw [basestart]
      change regions.permits image (word 0x200048).toNat 8 false = true
      exact access.inputAddress ⟨2, by decide⟩ ⟨0, by decide⟩
    · change (if accessValid (s.getReg .x10 + signExtend12 72) 8 then some s0 else none) = some s0
      rw [basestart]
      change (if accessValid (word 0x200048) 8 then some s0 else none) = some s0
      rw [access_word (by decide) (by decide)]; rfl
  let s1 := execInstrBr s0 ((.LD .x22 .x10 88))
  have pc1 : s1.pc = 0x1144 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 4) := by
    change s0.getReg .x12 = _; exact dim0
  have q18_1 : s1.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) := by
    change s0.getReg .x18 = _; exact q18_0
  have q19_1 : s1.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s0.getReg .x19 = _; exact q19_0
  have q20_1 : s1.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s0.getReg .x20 = _; exact q20_0
  have q21_1 : s1.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) := by
    change s0.getReg .x21 = _; exact r0
  have q28_1 : s1.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) := by
    change s0.getReg .x28 = _; exact q28_0
  have q29_1 : s1.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
    change s0.getReg .x29 = _; exact q29_0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 88) = _
    rw [base0]
    change s0.mem (word (source 4 2 2)) = _
    rw [mem0]
    change (riscvDimensionInitial p image basis S 11586 1).getMem (word (source 4 2 2)) = _
    exact initial_entry hkp hp_basis basis S ⟨2, by decide⟩ ⟨2, by decide⟩
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 80 (.base (.LD .x22 .x10 88)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + signExtend12 88).toNat 8 false = true
      rw [base0]
      change regions.permits image (word 0x200058).toNat 8 false = true
      exact access.inputAddress ⟨2, by decide⟩ ⟨2, by decide⟩
    · change (if accessValid (s0.getReg .x10 + signExtend12 88) 8 then some s1 else none) = some s1
      rw [base0]
      change (if accessValid (word 0x200058) 8 then some s1 else none) = some s1
      rw [access_word (by decide) (by decide)]; rfl
  let s2 := execInstrBr s1 ((.LD .x23 .x10 96))
  have pc2 : s2.pc = 0x1148 := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 4) := by
    change s1.getReg .x12 = _; exact dim1
  have q18_2 : s2.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) := by
    change s1.getReg .x18 = _; exact q18_1
  have q19_2 : s2.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s1.getReg .x19 = _; exact q19_1
  have q20_2 : s2.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s1.getReg .x20 = _; exact q20_1
  have q21_2 : s2.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) := by
    change s1.getReg .x21 = _; exact q21_1
  have q22_2 : s2.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s1.getReg .x22 = _; exact r1
  have q28_2 : s2.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) := by
    change s1.getReg .x28 = _; exact q28_1
  have q29_2 : s2.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
    change s1.getReg .x29 = _; exact q29_1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) := by
    change s1.getMem (s1.getReg .x10 + signExtend12 96) = _
    rw [base1]
    change s1.mem (word (source 4 2 3)) = _
    rw [mem1]
    change (riscvDimensionInitial p image basis S 11586 1).getMem (word (source 4 2 3)) = _
    exact initial_entry hkp hp_basis basis S ⟨2, by decide⟩ ⟨3, by decide⟩
  have run2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 81 (.base (.LD .x23 .x10 96)) (by decide) pc1 rfl)
    · change regions.permits image (s1.getReg .x10 + signExtend12 96).toNat 8 false = true
      rw [base1]
      change regions.permits image (word 0x200060).toNat 8 false = true
      exact access.inputAddress ⟨2, by decide⟩ ⟨3, by decide⟩
    · change (if accessValid (s1.getReg .x10 + signExtend12 96) 8 then some s2 else none) = some s2
      rw [base1]
      change (if accessValid (word 0x200060) 8 then some s2 else none) = some s2
      rw [access_word (by decide) (by decide)]; rfl
  let s3 := execInstrBr s2 ((.LD .x24 .x10 104))
  have pc3 : s3.pc = 0x114c := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 4) := by
    change s2.getReg .x12 = _; exact dim2
  have q18_3 : s3.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) := by
    change s2.getReg .x18 = _; exact q18_2
  have q19_3 : s3.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s2.getReg .x19 = _; exact q19_2
  have q20_3 : s3.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s2.getReg .x20 = _; exact q20_2
  have q21_3 : s3.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) := by
    change s2.getReg .x21 = _; exact q21_2
  have q22_3 : s3.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s2.getReg .x22 = _; exact q22_2
  have q23_3 : s3.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) := by
    change s2.getReg .x23 = _; exact r2
  have q28_3 : s3.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) := by
    change s2.getReg .x28 = _; exact q28_2
  have q29_3 : s3.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
    change s2.getReg .x29 = _; exact q29_2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)) := by
    change s2.getMem (s2.getReg .x10 + signExtend12 104) = _
    rw [base2]
    change s2.mem (word (source 4 3 0)) = _
    rw [mem2]
    change (riscvDimensionInitial p image basis S 11586 1).getMem (word (source 4 3 0)) = _
    exact initial_entry hkp hp_basis basis S ⟨3, by decide⟩ ⟨0, by decide⟩
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 82 (.base (.LD .x24 .x10 104)) (by decide) pc2 rfl)
    · change regions.permits image (s2.getReg .x10 + signExtend12 104).toNat 8 false = true
      rw [base2]
      change regions.permits image (word 0x200068).toNat 8 false = true
      exact access.inputAddress ⟨3, by decide⟩ ⟨0, by decide⟩
    · change (if accessValid (s2.getReg .x10 + signExtend12 104) 8 then some s3 else none) = some s3
      rw [base2]
      change (if accessValid (word 0x200068) 8 then some s3 else none) = some s3
      rw [access_word (by decide) (by decide)]; rfl
  have composed : GuardedRuns regions image s s3 4 4 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 q18_3 q19_3 q20_3 q21_3 q22_3 q23_3 r3 q28_3 q29_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, q18_3, q19_3, q20_3, q21_3, q22_3, q23_3, r3, q28_3, q29_3⟩


 theorem trace4_block12 {p : Nat} (hp0 : 0 < p) (hkp : 4 ≤ p) (hp_basis : p ≤ 4)
    (basis : Basis 4) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 4 regions)
    (pcstart : s.pc = 0x114c)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 4))
    (dimstart : s.getReg .x12 = word 4)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 11586 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr18 : s.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)))
    (hr19 : s.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)))
    (hr20 : s.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)))
    (hr21 : s.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))
    (hr22 : s.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))
    (hr23 : s.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))
    (hr24 : s.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)))
    (hr28 : s.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0))) :
    ∃ finish, GuardedRuns regions image s finish 4 6 ∧ finish.pc = 0x115c ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 4) ∧ finish.getReg .x12 = word 4 ∧ finish.mem = (riscvDimensionInitial p image basis S 11586 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) ∧ finish.getReg .x15 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) ∧ finish.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) ∧ finish.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) ∧ finish.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) ∧ finish.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) ∧ finish.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) ∧ finish.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) ∧ finish.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)) ∧ finish.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) ∧ finish.getReg .x26 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩)) ∧ finish.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
  let s0 := execInstrBr s ((.LD .x25 .x10 120))
  have pc0 : s0.pc = 0x1150 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 4) := by
    change s.getReg .x12 = _; exact dimstart
  have q18_0 : s0.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) := by
    change s.getReg .x18 = _; exact hr18
  have q19_0 : s0.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s.getReg .x19 = _; exact hr19
  have q20_0 : s0.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s.getReg .x20 = _; exact hr20
  have q21_0 : s0.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) := by
    change s.getReg .x21 = _; exact hr21
  have q22_0 : s0.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s.getReg .x22 = _; exact hr22
  have q23_0 : s0.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) := by
    change s.getReg .x23 = _; exact hr23
  have q24_0 : s0.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)) := by
    change s.getReg .x24 = _; exact hr24
  have q28_0 : s0.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) := by
    change s.getReg .x28 = _; exact hr28
  have q29_0 : s0.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
    change s.getReg .x29 = _; exact hr29
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by
    change s.getMem (s.getReg .x10 + signExtend12 120) = _
    rw [basestart]
    change s.mem (word (source 4 3 2)) = _
    rw [memstart]
    change (riscvDimensionInitial p image basis S 11586 1).getMem (word (source 4 3 2)) = _
    exact initial_entry hkp hp_basis basis S ⟨3, by decide⟩ ⟨2, by decide⟩
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 83 (.base (.LD .x25 .x10 120)) (by decide) pcstart rfl)
    · change regions.permits image (s.getReg .x10 + signExtend12 120).toNat 8 false = true
      rw [basestart]
      change regions.permits image (word 0x200078).toNat 8 false = true
      exact access.inputAddress ⟨3, by decide⟩ ⟨2, by decide⟩
    · change (if accessValid (s.getReg .x10 + signExtend12 120) 8 then some s0 else none) = some s0
      rw [basestart]
      change (if accessValid (word 0x200078) 8 then some s0 else none) = some s0
      rw [access_word (by decide) (by decide)]; rfl
  let s1 := execInstrBr s0 ((.LD .x26 .x10 128))
  have pc1 : s1.pc = 0x1154 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 4) := by
    change s0.getReg .x12 = _; exact dim0
  have q18_1 : s1.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) := by
    change s0.getReg .x18 = _; exact q18_0
  have q19_1 : s1.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s0.getReg .x19 = _; exact q19_0
  have q20_1 : s1.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s0.getReg .x20 = _; exact q20_0
  have q21_1 : s1.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) := by
    change s0.getReg .x21 = _; exact q21_0
  have q22_1 : s1.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s0.getReg .x22 = _; exact q22_0
  have q23_1 : s1.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) := by
    change s0.getReg .x23 = _; exact q23_0
  have q24_1 : s1.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)) := by
    change s0.getReg .x24 = _; exact q24_0
  have q25_1 : s1.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by
    change s0.getReg .x25 = _; exact r0
  have q28_1 : s1.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) := by
    change s0.getReg .x28 = _; exact q28_0
  have q29_1 : s1.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
    change s0.getReg .x29 = _; exact q29_0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x26 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 128) = _
    rw [base0]
    change s0.mem (word (source 4 3 3)) = _
    rw [mem0]
    change (riscvDimensionInitial p image basis S 11586 1).getMem (word (source 4 3 3)) = _
    exact initial_entry hkp hp_basis basis S ⟨3, by decide⟩ ⟨3, by decide⟩
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 84 (.base (.LD .x26 .x10 128)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + signExtend12 128).toNat 8 false = true
      rw [base0]
      change regions.permits image (word 0x200080).toNat 8 false = true
      exact access.inputAddress ⟨3, by decide⟩ ⟨3, by decide⟩
    · change (if accessValid (s0.getReg .x10 + signExtend12 128) 8 then some s1 else none) = some s1
      rw [base0]
      change (if accessValid (word 0x200080) 8 then some s1 else none) = some s1
      rw [access_word (by decide) (by decide)]; rfl
  let s2 := execInstrBr s1 ((.MUL .x1 .x22 .x26))
  have pc2 : s2.pc = 0x1158 := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 4) := by
    change s1.getReg .x12 = _; exact dim1
  have q18_2 : s2.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) := by
    change s1.getReg .x18 = _; exact q18_1
  have q19_2 : s2.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s1.getReg .x19 = _; exact q19_1
  have q20_2 : s2.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s1.getReg .x20 = _; exact q20_1
  have q21_2 : s2.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) := by
    change s1.getReg .x21 = _; exact q21_1
  have q22_2 : s2.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s1.getReg .x22 = _; exact q22_1
  have q23_2 : s2.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) := by
    change s1.getReg .x23 = _; exact q23_1
  have q24_2 : s2.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)) := by
    change s1.getReg .x24 = _; exact q24_1
  have q25_2 : s2.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by
    change s1.getReg .x25 = _; exact q25_1
  have q26_2 : s2.getReg .x26 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩)) := by
    change s1.getReg .x26 = _; exact r1
  have q28_2 : s2.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) := by
    change s1.getReg .x28 = _; exact q28_1
  have q29_2 : s2.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
    change s1.getReg .x29 = _; exact q29_1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) := by
    change s1.getReg .x22  *  s1.getReg .x26 = _
    rw [q22_1, r1]
  have run2 : GuardedRuns regions image s1 s2 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 85 (.base (.MUL .x1 .x22 .x26)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.MUL .x15 .x23 .x25))
  have pc3 : s3.pc = 0x115c := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have q1_3 : s3.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) := by
    change s2.getReg .x1 = _; exact r2
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 4) := by
    change s2.getReg .x12 = _; exact dim2
  have q18_3 : s3.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) := by
    change s2.getReg .x18 = _; exact q18_2
  have q19_3 : s3.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s2.getReg .x19 = _; exact q19_2
  have q20_3 : s3.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s2.getReg .x20 = _; exact q20_2
  have q21_3 : s3.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) := by
    change s2.getReg .x21 = _; exact q21_2
  have q22_3 : s3.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s2.getReg .x22 = _; exact q22_2
  have q23_3 : s3.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) := by
    change s2.getReg .x23 = _; exact q23_2
  have q24_3 : s3.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)) := by
    change s2.getReg .x24 = _; exact q24_2
  have q25_3 : s3.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by
    change s2.getReg .x25 = _; exact q25_2
  have q26_3 : s3.getReg .x26 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩)) := by
    change s2.getReg .x26 = _; exact q26_2
  have q28_3 : s3.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) := by
    change s2.getReg .x28 = _; exact q28_2
  have q29_3 : s3.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
    change s2.getReg .x29 = _; exact q29_2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x15 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) := by
    change s2.getReg .x23  *  s2.getReg .x25 = _
    rw [q23_2, q25_2]
  have run3 : GuardedRuns regions image s2 s3 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 86 (.base (.MUL .x15 .x23 .x25)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 6 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 q1_3 r3 q18_3 q19_3 q20_3 q21_3 q22_3 q23_3 q24_3 q25_3 q26_3 q28_3 q29_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, q1_3, r3, q18_3, q19_3, q20_3, q21_3, q22_3, q23_3, q24_3, q25_3, q26_3, q28_3, q29_3⟩


 theorem trace4_block13 {p : Nat} (hp0 : 0 < p) (hkp : 4 ≤ p) (hp_basis : p ≤ 4)
    (basis : Basis 4) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 4 regions)
    (pcstart : s.pc = 0x115c)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 4))
    (dimstart : s.getReg .x12 = word 4)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 11586 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr1 : s.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))))
    (hr15 : s.getReg .x15 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))
    (hr18 : s.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)))
    (hr19 : s.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)))
    (hr20 : s.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)))
    (hr21 : s.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))
    (hr22 : s.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))
    (hr23 : s.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))
    (hr24 : s.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)))
    (hr25 : s.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)))
    (hr26 : s.getReg .x26 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩)))
    (hr28 : s.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0))) :
    ∃ finish, GuardedRuns regions image s finish 4 7 ∧ finish.pc = 0x116c ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 4) ∧ finish.getReg .x12 = word 4 ∧ finish.mem = (riscvDimensionInitial p image basis S 11586 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) ∧ finish.getReg .x15 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩))) ∧ finish.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) ∧ finish.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) ∧ finish.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) ∧ finish.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) ∧ finish.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)) ∧ finish.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) ∧ finish.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) ∧ finish.getReg .x30 = ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) := by
  let s0 := execInstrBr s ((.SUB .x1 .x1 .x15))
  have pc0 : s0.pc = 0x1160 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 4) := by
    change s.getReg .x12 = _; exact dimstart
  have q18_0 : s0.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) := by
    change s.getReg .x18 = _; exact hr18
  have q19_0 : s0.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s.getReg .x19 = _; exact hr19
  have q20_0 : s0.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s.getReg .x20 = _; exact hr20
  have q21_0 : s0.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) := by
    change s.getReg .x21 = _; exact hr21
  have q22_0 : s0.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s.getReg .x22 = _; exact hr22
  have q23_0 : s0.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) := by
    change s.getReg .x23 = _; exact hr23
  have q24_0 : s0.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)) := by
    change s.getReg .x24 = _; exact hr24
  have q25_0 : s0.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by
    change s.getReg .x25 = _; exact hr25
  have q26_0 : s0.getReg .x26 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩)) := by
    change s.getReg .x26 = _; exact hr26
  have q28_0 : s0.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) := by
    change s.getReg .x28 = _; exact hr28
  have q29_0 : s0.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
    change s.getReg .x29 = _; exact hr29
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x1 = (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)))) := by
    change s.getReg .x1  -  s.getReg .x15 = _
    rw [hr1, hr15]
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 87 (.base (.SUB .x1 .x1 .x15)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.MUL .x30 .x18 .x1))
  have pc1 : s1.pc = 0x1164 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 4) := by
    change s0.getReg .x12 = _; exact dim0
  have q19_1 : s1.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s0.getReg .x19 = _; exact q19_0
  have q20_1 : s1.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s0.getReg .x20 = _; exact q20_0
  have q21_1 : s1.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) := by
    change s0.getReg .x21 = _; exact q21_0
  have q22_1 : s1.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s0.getReg .x22 = _; exact q22_0
  have q23_1 : s1.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) := by
    change s0.getReg .x23 = _; exact q23_0
  have q24_1 : s1.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)) := by
    change s0.getReg .x24 = _; exact q24_0
  have q25_1 : s1.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by
    change s0.getReg .x25 = _; exact q25_0
  have q26_1 : s1.getReg .x26 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩)) := by
    change s0.getReg .x26 = _; exact q26_0
  have q28_1 : s1.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) := by
    change s0.getReg .x28 = _; exact q28_0
  have q29_1 : s1.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
    change s0.getReg .x29 = _; exact q29_0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x30 = ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) := by
    change s0.getReg .x18  *  s0.getReg .x1 = _
    rw [q18_0, r0]
  have run1 : GuardedRuns regions image s0 s1 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 88 (.base (.MUL .x30 .x18 .x1)) (by decide) pc0 rfl)
    · rfl
    · rfl
  let s2 := execInstrBr s1 ((.MUL .x1 .x21 .x26))
  have pc2 : s2.pc = 0x1168 := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 4) := by
    change s1.getReg .x12 = _; exact dim1
  have q19_2 : s2.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s1.getReg .x19 = _; exact q19_1
  have q20_2 : s2.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s1.getReg .x20 = _; exact q20_1
  have q21_2 : s2.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) := by
    change s1.getReg .x21 = _; exact q21_1
  have q22_2 : s2.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s1.getReg .x22 = _; exact q22_1
  have q23_2 : s2.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) := by
    change s1.getReg .x23 = _; exact q23_1
  have q24_2 : s2.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)) := by
    change s1.getReg .x24 = _; exact q24_1
  have q25_2 : s2.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by
    change s1.getReg .x25 = _; exact q25_1
  have q28_2 : s2.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) := by
    change s1.getReg .x28 = _; exact q28_1
  have q29_2 : s2.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
    change s1.getReg .x29 = _; exact q29_1
  have q30_2 : s2.getReg .x30 = ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) := by
    change s1.getReg .x30 = _; exact r1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) := by
    change s1.getReg .x21  *  s1.getReg .x26 = _
    rw [q21_1, q26_1]
  have run2 : GuardedRuns regions image s1 s2 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 89 (.base (.MUL .x1 .x21 .x26)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.MUL .x15 .x23 .x24))
  have pc3 : s3.pc = 0x116c := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have q1_3 : s3.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) := by
    change s2.getReg .x1 = _; exact r2
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 4) := by
    change s2.getReg .x12 = _; exact dim2
  have q19_3 : s3.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s2.getReg .x19 = _; exact q19_2
  have q20_3 : s3.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s2.getReg .x20 = _; exact q20_2
  have q21_3 : s3.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) := by
    change s2.getReg .x21 = _; exact q21_2
  have q22_3 : s3.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s2.getReg .x22 = _; exact q22_2
  have q24_3 : s3.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)) := by
    change s2.getReg .x24 = _; exact q24_2
  have q25_3 : s3.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by
    change s2.getReg .x25 = _; exact q25_2
  have q28_3 : s3.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) := by
    change s2.getReg .x28 = _; exact q28_2
  have q29_3 : s3.getReg .x29 = ((((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0)) := by
    change s2.getReg .x29 = _; exact q29_2
  have q30_3 : s3.getReg .x30 = ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) := by
    change s2.getReg .x30 = _; exact q30_2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x15 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩))) := by
    change s2.getReg .x23  *  s2.getReg .x24 = _
    rw [q23_2, q24_2]
  have run3 : GuardedRuns regions image s2 s3 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 90 (.base (.MUL .x15 .x23 .x24)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 7 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 q1_3 r3 q19_3 q20_3 q21_3 q22_3 q24_3 q25_3 q28_3 q29_3 q30_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, q1_3, r3, q19_3, q20_3, q21_3, q22_3, q24_3, q25_3, q28_3, q29_3, q30_3⟩

end HermiteSVP.RiscvChallenge
