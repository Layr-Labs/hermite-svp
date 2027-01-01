import Submission.Trace6Part163a
import Submission.Trace6Part163b
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

 theorem trace6_block163 {p : Nat} (hp0 : 0 < p) (hkp : 6 ≤ p) (hp_basis : p ≤ 6)
   (basis : Basis 6) (S : Nat) (s : State) (regions : MemoryRegions)
   (access : StaticAccess 6 regions) (scratch : ScratchAccess6 p S regions)
   (pcstart : s.pc = 0x218c)
   (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
   (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 6))
   (dimstart : s.getReg .x12 = word 6)
   (scrstart : s.getReg .x15 = word (scratchBase6 p))
   (memstart : MemPreserved6 p basis S s)
   (hr0 : s.getReg .x0 = (0 : BitVec 64))
   (hr28 : s.getReg .x28 = (acc6Lo20 basis))
   (hr29 : s.getReg .x29 = (acc6Hi20 basis))
   (hm0 : s.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64))
   (hm8 : s.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64))
   (hm16 : s.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64))
   (hm24 : s.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64))
   (hm32 : s.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64))
   (hm40 : s.getMem (word (scratchBase6 p + 40)) = (0 : BitVec 64))
   (hm48 : s.getMem (word (scratchBase6 p + 48)) = (0 : BitVec 64))
   (hm56 : s.getMem (word (scratchBase6 p + 56)) = (0 : BitVec 64))
   (hm64 : s.getMem (word (scratchBase6 p + 64)) = (0 : BitVec 64))
   (hm72 : s.getMem (word (scratchBase6 p + 72)) = (0 : BitVec 64))
   (hm80 : s.getMem (word (scratchBase6 p + 80)) = (0 : BitVec 64))
   (hm88 : s.getMem (word (scratchBase6 p + 88)) = (0 : BitVec 64))
   (hm96 : s.getMem (word (scratchBase6 p + 96)) = (0 : BitVec 64))
   (hm104 : s.getMem (word (scratchBase6 p + 104)) = (0 : BitVec 64))
   (hm112 : s.getMem (word (scratchBase6 p + 112)) = (0 : BitVec 64))
   (hm120 : s.getMem (word (scratchBase6 p + 120)) = (0 : BitVec 64))
   (hm128 : s.getMem (word (scratchBase6 p + 128)) = (0 : BitVec 64))
   (hm136 : s.getMem (word (scratchBase6 p + 136)) = (0 : BitVec 64))
   (hm144 : s.getMem (word (scratchBase6 p + 144)) = (0 : BitVec 64))
   (hm152 : s.getMem (word (scratchBase6 p + 152)) = (0 : BitVec 64))
   (hm160 : s.getMem (word (scratchBase6 p + 160)) = (0 : BitVec 64))
   (hm168 : s.getMem (word (scratchBase6 p + 168)) = (0 : BitVec 64))
   (hm176 : s.getMem (word (scratchBase6 p + 176)) = (0 : BitVec 64))
   (hm184 : s.getMem (word (scratchBase6 p + 184)) = (0 : BitVec 64)) :
    ∃ finish, GuardedRuns regions image s finish 4 4 ∧ finish.pc = 0x219c ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 6) ∧ finish.getReg .x12 = word 6 ∧ finish.getReg .x15 = word (scratchBase6 p) ∧ MemPreserved6 p basis S finish ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x28 = (acc6Lo20 basis) ∧ finish.getReg .x29 = (acc6Hi20 basis) ∧ finish.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 40)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 48)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 56)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 64)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 72)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 80)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 88)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 96)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 104)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 112)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 120)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 128)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 136)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 144)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 152)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 160)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 168)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 176)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 184)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 192)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 200)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 208)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 216)) = (0 : BitVec 64) := by
  obtain ⟨t, runa, pca, basea, outa, dima, scra, mema, hra0, hra28, hra29, hma0, hma8, hma16, hma24, hma32, hma40, hma48, hma56, hma64, hma72, hma80, hma88, hma96, hma104, hma112, hma120, hma128, hma136, hma144, hma152, hma160, hma168, hma176, hma184, hma192, hma200⟩ :=
    trace6_block163a hp0 hkp hp_basis basis S s regions access scratch pcstart basestart outstart dimstart scrstart memstart hr0 hr28 hr29 hm0 hm8 hm16 hm24 hm32 hm40 hm48 hm56 hm64 hm72 hm80 hm88 hm96 hm104 hm112 hm120 hm128 hm136 hm144 hm152 hm160 hm168 hm176 hm184
  obtain ⟨finish, runb, pcb, baseb, outb, dimb, scrb, memb, hrb0, hrb28, hrb29, hmb0, hmb8, hmb16, hmb24, hmb32, hmb40, hmb48, hmb56, hmb64, hmb72, hmb80, hmb88, hmb96, hmb104, hmb112, hmb120, hmb128, hmb136, hmb144, hmb152, hmb160, hmb168, hmb176, hmb184, hmb192, hmb200, hmb208, hmb216⟩ :=
    trace6_block163b hp0 hkp hp_basis basis S t regions access scratch pca basea outa dima scra mema hra0 hra28 hra29 hma0 hma8 hma16 hma24 hma32 hma40 hma48 hma56 hma64 hma72 hma80 hma88 hma96 hma104 hma112 hma120 hma128 hma136 hma144 hma152 hma160 hma168 hma176 hma184 hma192 hma200
  exact ⟨finish, runa.thenDo runb, pcb, baseb, outb, dimb, scrb, memb, hrb0, hrb28, hrb29, hmb0, hmb8, hmb16, hmb24, hmb32, hmb40, hmb48, hmb56, hmb64, hmb72, hmb80, hmb88, hmb96, hmb104, hmb112, hmb120, hmb128, hmb136, hmb144, hmb152, hmb160, hmb168, hmb176, hmb184, hmb192, hmb200, hmb208, hmb216⟩

end HermiteSVP.RiscvChallenge
