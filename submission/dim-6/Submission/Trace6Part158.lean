import Submission.Trace6Part158a
import Submission.Trace6Part158b
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

 theorem trace6_block158 {p : Nat} (hp0 : 0 < p) (hkp : 6 ≤ p) (hp_basis : p ≤ 6)
   (basis : Basis 6) (S : Nat) (s : State) (regions : MemoryRegions)
   (access : StaticAccess 6 regions) (scratch : ScratchAccess6 p S regions)
   (pcstart : s.pc = 0x213c)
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
   (hm24 : s.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64)) :
    ∃ finish, GuardedRuns regions image s finish 4 4 ∧ finish.pc = 0x214c ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 6) ∧ finish.getReg .x12 = word 6 ∧ finish.getReg .x15 = word (scratchBase6 p) ∧ MemPreserved6 p basis S finish ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x28 = (acc6Lo20 basis) ∧ finish.getReg .x29 = (acc6Hi20 basis) ∧ finish.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 40)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 48)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 56)) = (0 : BitVec 64) := by
  obtain ⟨t, runa, pca, basea, outa, dima, scra, mema, hra0, hra28, hra29, hma0, hma8, hma16, hma24, hma32, hma40⟩ :=
    trace6_block158a hp0 hkp hp_basis basis S s regions access scratch pcstart basestart outstart dimstart scrstart memstart hr0 hr28 hr29 hm0 hm8 hm16 hm24
  obtain ⟨finish, runb, pcb, baseb, outb, dimb, scrb, memb, hrb0, hrb28, hrb29, hmb0, hmb8, hmb16, hmb24, hmb32, hmb40, hmb48, hmb56⟩ :=
    trace6_block158b hp0 hkp hp_basis basis S t regions access scratch pca basea outa dima scra mema hra0 hra28 hra29 hma0 hma8 hma16 hma24 hma32 hma40
  exact ⟨finish, runa.thenDo runb, pcb, baseb, outb, dimb, scrb, memb, hrb0, hrb28, hrb29, hmb0, hmb8, hmb16, hmb24, hmb32, hmb40, hmb48, hmb56⟩

end HermiteSVP.RiscvChallenge
