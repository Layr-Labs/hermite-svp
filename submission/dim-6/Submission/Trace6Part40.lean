import Submission.DetAccum6
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

 theorem trace6_block40 {p : Nat} (hp0 : 0 < p) (hkp : 6 ≤ p) (hp_basis : p ≤ 6)
   (basis : Basis 6) (S : Nat) (s : State) (regions : MemoryRegions)
   (access : StaticAccess 6 regions) (scratch : ScratchAccess6 p S regions)
   (pcstart : s.pc = 0x19dc)
   (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
   (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 6))
   (dimstart : s.getReg .x12 = word 6)
   (scrstart : s.getReg .x15 = word (scratchBase6 p))
   (memstart : MemPreserved6 p basis S s)
   (hr0 : s.getReg .x0 = (0 : BitVec 64))
   (hr7 : s.getReg .x7 = (BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)))
   (hr8 : s.getReg .x8 = (BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)))
   (hr17 : s.getReg .x17 = (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩)))
   (hr18 : s.getReg .x18 = (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩)))
   (hr20 : s.getReg .x20 = ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))))
   (hr21 : s.getReg .x21 = ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))))
   (hr28 : s.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)))
   (hr29 : s.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)))
   (hm0 : s.getMem (word (scratchBase6 p + 0)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))))
   (hm8 : s.getMem (word (scratchBase6 p + 8)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))))
   (hm16 : s.getMem (word (scratchBase6 p + 16)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))))
   (hm24 : s.getMem (word (scratchBase6 p + 24)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))))
   (hm32 : s.getMem (word (scratchBase6 p + 32)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))))
   (hm40 : s.getMem (word (scratchBase6 p + 40)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))))
   (hm48 : s.getMem (word (scratchBase6 p + 48)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))))
   (hm56 : s.getMem (word (scratchBase6 p + 56)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))))
   (hm64 : s.getMem (word (scratchBase6 p + 64)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))))
   (hm72 : s.getMem (word (scratchBase6 p + 72)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))))
   (hm80 : s.getMem (word (scratchBase6 p + 80)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))))
   (hm88 : s.getMem (word (scratchBase6 p + 88)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))))
   (hm96 : s.getMem (word (scratchBase6 p + 96)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))))
   (hm104 : s.getMem (word (scratchBase6 p + 104)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))))
   (hm112 : s.getMem (word (scratchBase6 p + 112)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩)))))
   (hm120 : s.getMem (word (scratchBase6 p + 120)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))))
   (hm128 : s.getMem (word (scratchBase6 p + 128)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))))
   (hm136 : s.getMem (word (scratchBase6 p + 136)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))))
   (hm144 : s.getMem (word (scratchBase6 p + 144)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))))
   (hm152 : s.getMem (word (scratchBase6 p + 152)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))))
   (hm160 : s.getMem (word (scratchBase6 p + 160)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))))
   (hm168 : s.getMem (word (scratchBase6 p + 168)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))))
   (hm176 : s.getMem (word (scratchBase6 p + 176)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))))
   (hm184 : s.getMem (word (scratchBase6 p + 184)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))))
   (hm192 : s.getMem (word (scratchBase6 p + 192)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩)))))
   (hm200 : s.getMem (word (scratchBase6 p + 200)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩)))))
   (hm208 : s.getMem (word (scratchBase6 p + 208)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩)))))
   (hm216 : s.getMem (word (scratchBase6 p + 216)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))))) :
    ∃ finish, GuardedRuns regions image s finish 4 6 ∧ finish.pc = 0x19ec ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 6) ∧ finish.getReg .x12 = word 6 ∧ finish.getReg .x15 = word (scratchBase6 p) ∧ MemPreserved6 p basis S finish ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x20 = ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) ∧ finish.getReg .x21 = ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) ∧ finish.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getMem (word (scratchBase6 p + 0)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 8)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 16)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 24)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 32)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 40)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 48)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 56)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 64)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 72)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 80)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 88)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 96)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 104)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 112)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 120)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 128)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 136)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 144)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 152)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 160)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 168)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 176)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 184)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 192)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 200)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 208)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 216)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩)))) ∧ finish.getMem (word (scratchBase6 p + 224)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩)))) := by
  let s0 := execInstrBr s ((.SUB .x20 .x20 .x21))
  have pc0 : s0.pc = 0x19e0 := by change s.pc + 4 = _; rw [pcstart]; rfl
  have base0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := by change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = word 6 := by change s.getReg .x12 = _; exact dimstart
  have scr0 : s0.getReg .x15 = word (scratchBase6 p) := by change s.getReg .x15 = _; exact scrstart
  have mem0 : MemPreserved6 p basis S s0 := by exact memPreserved6_of_mem (s := s) (t := s0) (by rfl) memstart
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by change s.getReg .x0 = _; exact hr0
  have q0_7 : s0.getReg .x7 = (BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) := by change s.getReg .x7 = _; exact hr7
  have q0_8 : s0.getReg .x8 = (BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) := by change s.getReg .x8 = _; exact hr8
  have q0_17 : s0.getReg .x17 = (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩)) := by change s.getReg .x17 = _; exact hr17
  have q0_18 : s0.getReg .x18 = (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩)) := by change s.getReg .x18 = _; exact hr18
  have q0_20 : s0.getReg .x20 = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩)))) := by
    change s.getReg .x20 - s.getReg .x21 = _
    rw [hr20, hr21]
  have q0_28 : s0.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by change s.getReg .x28 = _; exact hr28
  have q0_29 : s0.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by change s.getReg .x29 = _; exact hr29
  have m0_0 : s0.getMem (word (scratchBase6 p + 0)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 0)) = _
    exact hm0
  have m0_8 : s0.getMem (word (scratchBase6 p + 8)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 8)) = _
    exact hm8
  have m0_16 : s0.getMem (word (scratchBase6 p + 16)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 16)) = _
    exact hm16
  have m0_24 : s0.getMem (word (scratchBase6 p + 24)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 24)) = _
    exact hm24
  have m0_32 : s0.getMem (word (scratchBase6 p + 32)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 32)) = _
    exact hm32
  have m0_40 : s0.getMem (word (scratchBase6 p + 40)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 40)) = _
    exact hm40
  have m0_48 : s0.getMem (word (scratchBase6 p + 48)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 48)) = _
    exact hm48
  have m0_56 : s0.getMem (word (scratchBase6 p + 56)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 56)) = _
    exact hm56
  have m0_64 : s0.getMem (word (scratchBase6 p + 64)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 64)) = _
    exact hm64
  have m0_72 : s0.getMem (word (scratchBase6 p + 72)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 72)) = _
    exact hm72
  have m0_80 : s0.getMem (word (scratchBase6 p + 80)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 80)) = _
    exact hm80
  have m0_88 : s0.getMem (word (scratchBase6 p + 88)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 88)) = _
    exact hm88
  have m0_96 : s0.getMem (word (scratchBase6 p + 96)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 96)) = _
    exact hm96
  have m0_104 : s0.getMem (word (scratchBase6 p + 104)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 104)) = _
    exact hm104
  have m0_112 : s0.getMem (word (scratchBase6 p + 112)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 112)) = _
    exact hm112
  have m0_120 : s0.getMem (word (scratchBase6 p + 120)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 120)) = _
    exact hm120
  have m0_128 : s0.getMem (word (scratchBase6 p + 128)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 128)) = _
    exact hm128
  have m0_136 : s0.getMem (word (scratchBase6 p + 136)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 136)) = _
    exact hm136
  have m0_144 : s0.getMem (word (scratchBase6 p + 144)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 144)) = _
    exact hm144
  have m0_152 : s0.getMem (word (scratchBase6 p + 152)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 152)) = _
    exact hm152
  have m0_160 : s0.getMem (word (scratchBase6 p + 160)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 160)) = _
    exact hm160
  have m0_168 : s0.getMem (word (scratchBase6 p + 168)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 168)) = _
    exact hm168
  have m0_176 : s0.getMem (word (scratchBase6 p + 176)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 176)) = _
    exact hm176
  have m0_184 : s0.getMem (word (scratchBase6 p + 184)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 184)) = _
    exact hm184
  have m0_192 : s0.getMem (word (scratchBase6 p + 192)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 192)) = _
    exact hm192
  have m0_200 : s0.getMem (word (scratchBase6 p + 200)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 200)) = _
    exact hm200
  have m0_208 : s0.getMem (word (scratchBase6 p + 208)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 208)) = _
    exact hm208
  have m0_216 : s0.getMem (word (scratchBase6 p + 216)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 216)) = _
    exact hm216
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 631 (.base (.SUB .x20 .x20 .x21)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.SD .x15 .x20 (224)))
  have pc1 : s1.pc = 0x19e4 := by change s0.pc + 4 = _; rw [pc0]; rfl
  have base1 : s1.getReg .x10 = word DIMENSION_INPUT_BASE := by change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = word 6 := by change s0.getReg .x12 = _; exact dim0
  have scr1 : s1.getReg .x15 = word (scratchBase6 p) := by change s0.getReg .x15 = _; exact scr0
  have mem1 : MemPreserved6 p basis S s1 := by
    apply memPreserved6_of_mem (s := s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)) (t := s1) (by rfl)
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    exact memPreserved6_store mem0 224 (by decide) (by decide) _
  have q1_0 : s1.getReg .x0 = (0 : BitVec 64) := by change s0.getReg .x0 = _; exact q0_0
  have q1_7 : s1.getReg .x7 = (BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) := by change s0.getReg .x7 = _; exact q0_7
  have q1_8 : s1.getReg .x8 = (BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) := by change s0.getReg .x8 = _; exact q0_8
  have q1_17 : s1.getReg .x17 = (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩)) := by change s0.getReg .x17 = _; exact q0_17
  have q1_18 : s1.getReg .x18 = (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩)) := by change s0.getReg .x18 = _; exact q0_18
  have q1_28 : s1.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by change s0.getReg .x28 = _; exact q0_28
  have q1_29 : s1.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by change s0.getReg .x29 = _; exact q0_29
  have m1_0 : s1.getMem (word (scratchBase6 p + 0)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 0)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 0) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_0
  have m1_8 : s1.getMem (word (scratchBase6 p + 8)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 8)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 8) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_8
  have m1_16 : s1.getMem (word (scratchBase6 p + 16)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 16)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 16) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_16
  have m1_24 : s1.getMem (word (scratchBase6 p + 24)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 24)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 24) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_24
  have m1_32 : s1.getMem (word (scratchBase6 p + 32)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 32)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 32) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_32
  have m1_40 : s1.getMem (word (scratchBase6 p + 40)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 40)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 40) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_40
  have m1_48 : s1.getMem (word (scratchBase6 p + 48)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 48)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 48) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_48
  have m1_56 : s1.getMem (word (scratchBase6 p + 56)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 56)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 56) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_56
  have m1_64 : s1.getMem (word (scratchBase6 p + 64)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 64)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 64) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_64
  have m1_72 : s1.getMem (word (scratchBase6 p + 72)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 72)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 72) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_72
  have m1_80 : s1.getMem (word (scratchBase6 p + 80)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 80)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 80) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_80
  have m1_88 : s1.getMem (word (scratchBase6 p + 88)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 88)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 88) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_88
  have m1_96 : s1.getMem (word (scratchBase6 p + 96)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 96)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 96) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_96
  have m1_104 : s1.getMem (word (scratchBase6 p + 104)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 104)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 104) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_104
  have m1_112 : s1.getMem (word (scratchBase6 p + 112)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 112)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 112) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_112
  have m1_120 : s1.getMem (word (scratchBase6 p + 120)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 120)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 120) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_120
  have m1_128 : s1.getMem (word (scratchBase6 p + 128)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 128)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 128) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_128
  have m1_136 : s1.getMem (word (scratchBase6 p + 136)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 136)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 136) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_136
  have m1_144 : s1.getMem (word (scratchBase6 p + 144)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 144)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 144) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_144
  have m1_152 : s1.getMem (word (scratchBase6 p + 152)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 152)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 152) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_152
  have m1_160 : s1.getMem (word (scratchBase6 p + 160)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 160)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 160) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_160
  have m1_168 : s1.getMem (word (scratchBase6 p + 168)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 168)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 168) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_168
  have m1_176 : s1.getMem (word (scratchBase6 p + 176)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 176)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 176) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_176
  have m1_184 : s1.getMem (word (scratchBase6 p + 184)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 184)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 184) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_184
  have m1_192 : s1.getMem (word (scratchBase6 p + 192)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 192)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 192) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_192
  have m1_200 : s1.getMem (word (scratchBase6 p + 200)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 200)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 200) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_200
  have m1_208 : s1.getMem (word (scratchBase6 p + 208)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 208)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 208) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_208
  have m1_216 : s1.getMem (word (scratchBase6 p + 216)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 216)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 216) (b := 224) (by decide) (by decide) (by decide))]
    exact m0_216
  have m1_224 : s1.getMem (word (scratchBase6 p + 224)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩)))) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s0.getReg .x20)).getMem (word (scratchBase6 p + 224)) = _
    rw [scr0]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_pos rfl]
    exact q0_20
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 632 (.base (.SD .x15 .x20 (224))) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)).toNat 8 true = true
      rw [scr0]
      rw [scratchAddress6_word p 224 (by decide)]
      change regions.permits image (word (scratchBase6 p + 224)).toNat 8 true = true
      exact scratch.permit 224 (by decide) (by decide) true
    · change (if accessValid (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) 8 then some s1 else none) = some s1
      rw [scr0]
      rw [scratchAddress6_word p 224 (by decide)]
      change (if accessValid (word (scratchBase6 p + 224)) 8 then some s1 else none) = some s1
      rw [scratch.valid 224 (by decide) (by decide)]; rfl
  let s2 := execInstrBr s1 ((.MUL .x20 .x7 .x18))
  have pc2 : s2.pc = 0x19e8 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have base2 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = word 6 := by change s1.getReg .x12 = _; exact dim1
  have scr2 : s2.getReg .x15 = word (scratchBase6 p) := by change s1.getReg .x15 = _; exact scr1
  have mem2 : MemPreserved6 p basis S s2 := by exact memPreserved6_of_mem (s := s1) (t := s2) (by rfl) mem1
  have q2_0 : s2.getReg .x0 = (0 : BitVec 64) := by change s1.getReg .x0 = _; exact q1_0
  have q2_8 : s2.getReg .x8 = (BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) := by change s1.getReg .x8 = _; exact q1_8
  have q2_17 : s2.getReg .x17 = (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩)) := by change s1.getReg .x17 = _; exact q1_17
  have q2_20 : s2.getReg .x20 = ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) := by
    change s1.getReg .x7 * s1.getReg .x18 = _
    rw [q1_7, q1_18]
  have q2_28 : s2.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by change s1.getReg .x28 = _; exact q1_28
  have q2_29 : s2.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by change s1.getReg .x29 = _; exact q1_29
  have m2_0 : s2.getMem (word (scratchBase6 p + 0)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 0)) = _
    exact m1_0
  have m2_8 : s2.getMem (word (scratchBase6 p + 8)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 8)) = _
    exact m1_8
  have m2_16 : s2.getMem (word (scratchBase6 p + 16)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 16)) = _
    exact m1_16
  have m2_24 : s2.getMem (word (scratchBase6 p + 24)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 24)) = _
    exact m1_24
  have m2_32 : s2.getMem (word (scratchBase6 p + 32)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 32)) = _
    exact m1_32
  have m2_40 : s2.getMem (word (scratchBase6 p + 40)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 40)) = _
    exact m1_40
  have m2_48 : s2.getMem (word (scratchBase6 p + 48)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 48)) = _
    exact m1_48
  have m2_56 : s2.getMem (word (scratchBase6 p + 56)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 56)) = _
    exact m1_56
  have m2_64 : s2.getMem (word (scratchBase6 p + 64)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 64)) = _
    exact m1_64
  have m2_72 : s2.getMem (word (scratchBase6 p + 72)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 72)) = _
    exact m1_72
  have m2_80 : s2.getMem (word (scratchBase6 p + 80)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 80)) = _
    exact m1_80
  have m2_88 : s2.getMem (word (scratchBase6 p + 88)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 88)) = _
    exact m1_88
  have m2_96 : s2.getMem (word (scratchBase6 p + 96)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 96)) = _
    exact m1_96
  have m2_104 : s2.getMem (word (scratchBase6 p + 104)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 104)) = _
    exact m1_104
  have m2_112 : s2.getMem (word (scratchBase6 p + 112)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 112)) = _
    exact m1_112
  have m2_120 : s2.getMem (word (scratchBase6 p + 120)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 120)) = _
    exact m1_120
  have m2_128 : s2.getMem (word (scratchBase6 p + 128)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 128)) = _
    exact m1_128
  have m2_136 : s2.getMem (word (scratchBase6 p + 136)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 136)) = _
    exact m1_136
  have m2_144 : s2.getMem (word (scratchBase6 p + 144)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 144)) = _
    exact m1_144
  have m2_152 : s2.getMem (word (scratchBase6 p + 152)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 152)) = _
    exact m1_152
  have m2_160 : s2.getMem (word (scratchBase6 p + 160)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 160)) = _
    exact m1_160
  have m2_168 : s2.getMem (word (scratchBase6 p + 168)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 168)) = _
    exact m1_168
  have m2_176 : s2.getMem (word (scratchBase6 p + 176)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 176)) = _
    exact m1_176
  have m2_184 : s2.getMem (word (scratchBase6 p + 184)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 184)) = _
    exact m1_184
  have m2_192 : s2.getMem (word (scratchBase6 p + 192)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 192)) = _
    exact m1_192
  have m2_200 : s2.getMem (word (scratchBase6 p + 200)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 200)) = _
    exact m1_200
  have m2_208 : s2.getMem (word (scratchBase6 p + 208)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 208)) = _
    exact m1_208
  have m2_216 : s2.getMem (word (scratchBase6 p + 216)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 216)) = _
    exact m1_216
  have m2_224 : s2.getMem (word (scratchBase6 p + 224)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩)))) := by
    change s1.getMem (word (scratchBase6 p + 224)) = _
    exact m1_224
  have run2 : GuardedRuns regions image s1 s2 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 633 (.base (.MUL .x20 .x7 .x18)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.MUL .x21 .x8 .x17))
  have pc3 : s3.pc = 0x19ec := by change s2.pc + 4 = _; rw [pc2]; rfl
  have base3 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := by change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = word 6 := by change s2.getReg .x12 = _; exact dim2
  have scr3 : s3.getReg .x15 = word (scratchBase6 p) := by change s2.getReg .x15 = _; exact scr2
  have mem3 : MemPreserved6 p basis S s3 := by exact memPreserved6_of_mem (s := s2) (t := s3) (by rfl) mem2
  have q3_0 : s3.getReg .x0 = (0 : BitVec 64) := by change s2.getReg .x0 = _; exact q2_0
  have q3_20 : s3.getReg .x20 = ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) := by change s2.getReg .x20 = _; exact q2_20
  have q3_21 : s3.getReg .x21 = ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) := by
    change s2.getReg .x8 * s2.getReg .x17 = _
    rw [q2_8, q2_17]
  have q3_28 : s3.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by change s2.getReg .x28 = _; exact q2_28
  have q3_29 : s3.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by change s2.getReg .x29 = _; exact q2_29
  have m3_0 : s3.getMem (word (scratchBase6 p + 0)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 0)) = _
    exact m2_0
  have m3_8 : s3.getMem (word (scratchBase6 p + 8)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 8)) = _
    exact m2_8
  have m3_16 : s3.getMem (word (scratchBase6 p + 16)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 16)) = _
    exact m2_16
  have m3_24 : s3.getMem (word (scratchBase6 p + 24)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 24)) = _
    exact m2_24
  have m3_32 : s3.getMem (word (scratchBase6 p + 32)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 32)) = _
    exact m2_32
  have m3_40 : s3.getMem (word (scratchBase6 p + 40)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 40)) = _
    exact m2_40
  have m3_48 : s3.getMem (word (scratchBase6 p + 48)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 48)) = _
    exact m2_48
  have m3_56 : s3.getMem (word (scratchBase6 p + 56)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 56)) = _
    exact m2_56
  have m3_64 : s3.getMem (word (scratchBase6 p + 64)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 64)) = _
    exact m2_64
  have m3_72 : s3.getMem (word (scratchBase6 p + 72)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 72)) = _
    exact m2_72
  have m3_80 : s3.getMem (word (scratchBase6 p + 80)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 80)) = _
    exact m2_80
  have m3_88 : s3.getMem (word (scratchBase6 p + 88)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 88)) = _
    exact m2_88
  have m3_96 : s3.getMem (word (scratchBase6 p + 96)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 96)) = _
    exact m2_96
  have m3_104 : s3.getMem (word (scratchBase6 p + 104)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 104)) = _
    exact m2_104
  have m3_112 : s3.getMem (word (scratchBase6 p + 112)) = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 112)) = _
    exact m2_112
  have m3_120 : s3.getMem (word (scratchBase6 p + 120)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 120)) = _
    exact m2_120
  have m3_128 : s3.getMem (word (scratchBase6 p + 128)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 128)) = _
    exact m2_128
  have m3_136 : s3.getMem (word (scratchBase6 p + 136)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 136)) = _
    exact m2_136
  have m3_144 : s3.getMem (word (scratchBase6 p + 144)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 144)) = _
    exact m2_144
  have m3_152 : s3.getMem (word (scratchBase6 p + 152)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 152)) = _
    exact m2_152
  have m3_160 : s3.getMem (word (scratchBase6 p + 160)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 160)) = _
    exact m2_160
  have m3_168 : s3.getMem (word (scratchBase6 p + 168)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 168)) = _
    exact m2_168
  have m3_176 : s3.getMem (word (scratchBase6 p + 176)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 176)) = _
    exact m2_176
  have m3_184 : s3.getMem (word (scratchBase6 p + 184)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 184)) = _
    exact m2_184
  have m3_192 : s3.getMem (word (scratchBase6 p + 192)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 192)) = _
    exact m2_192
  have m3_200 : s3.getMem (word (scratchBase6 p + 200)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 200)) = _
    exact m2_200
  have m3_208 : s3.getMem (word (scratchBase6 p + 208)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 208)) = _
    exact m2_208
  have m3_216 : s3.getMem (word (scratchBase6 p + 216)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 216)) = _
    exact m2_216
  have m3_224 : s3.getMem (word (scratchBase6 p + 224)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨3, by decide⟩)))) := by
    change s2.getMem (word (scratchBase6 p + 224)) = _
    exact m2_224
  have run3 : GuardedRuns regions image s2 s3 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 634 (.base (.MUL .x21 .x8 .x17)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 6 := by exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 scr3 mem3 q3_0 q3_20 q3_21 q3_28 q3_29 m3_0 m3_8 m3_16 m3_24 m3_32 m3_40 m3_48 m3_56 m3_64 m3_72 m3_80 m3_88 m3_96 m3_104 m3_112 m3_120 m3_128 m3_136 m3_144 m3_152 m3_160 m3_168 m3_176 m3_184 m3_192 m3_200 m3_208 m3_216 m3_224
  exact ⟨finish, composed, pc3, base3, out3, dim3, scr3, mem3, q3_0, q3_20, q3_21, q3_28, q3_29, m3_0, m3_8, m3_16, m3_24, m3_32, m3_40, m3_48, m3_56, m3_64, m3_72, m3_80, m3_88, m3_96, m3_104, m3_112, m3_120, m3_128, m3_136, m3_144, m3_152, m3_160, m3_168, m3_176, m3_184, m3_192, m3_200, m3_208, m3_216, m3_224⟩

end HermiteSVP.RiscvChallenge
