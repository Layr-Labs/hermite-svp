import Submission.Step0.GenFPLovasz

/-!
# Relocatable Step-1 `ψ[i] := (ψ[i] - q · ψ[j]) mod p` Helper (`GenFPPsiMod`)

100% relocatable over `(regions, image, myBase)` via `SliceAt`, `Step0LeafBases`, and `Step0Mem`,
preserving ALL `IsCalleeSaved` registers, zero hardcoded PCs, zero bare `by simp`.
Used by `GenFPSizeRed` whenever `trackPsi = 1` (Step 1 `p · B_0` superlattice LLL) to maintain
the exact invariant `b_i ∈ p · L' ⇔ ψ[i] ≡ 0 (mod p)` across every size-reduction step!
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

private theorem psi_cs_notTemp {r : Reg} (h : IsCalleeSaved r) : IsNotTemp r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem psi_cs_mulPres {r : Reg} (h : IsCalleeSaved r) : MulPreserved r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem psi_lui_0B0 : ((BitVec.ofNat 20 0x0B0).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_DIVTMP := by decide
private theorem psi_lui_464 : ((BitVec.ofNat 20 0x464).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_P_LIMBS := by decide

private theorem psi_slli5 {n : Nat} (hn : 32 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< (5 : BitVec 6).toNat = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, show (5 : BitVec 6).toNat = 5 by decide,
      bv64_toNat_eq (by omega), bv64_toNat_eq hn, Nat.shiftLeft_eq]
  have : 2 ^ 5 = 32 := by decide
  rw [this, Nat.mul_comm, Nat.mod_eq_of_lt hn]

/-- Modified region of `fpPsiSubModCode`: `DIVTMP[96..304)`, `FP_TB[slot 3..12)`, and `psi[i]`. -/
def PsiSubMod (sb i a : Nat) : Prop :=
  (sb + OFF_DIVTMP + 96 < a + 8 ∧ a < sb + OFF_DIVTMP + 304) ∨
  (fpSlotAddr sb 3 < a + 8 ∧ a < fpSlotAddr sb 12) ∨
  (psiEntryAddr sb i ≤ a ∧ a < psiEntryAddr sb i + 32)

/-- Relocatable Step-1 `ψ` update (75 instrs): computes `psi[i] := (psi[i] - q * psi[j]) mod p`,
reading `q` (`7` signed limbs) from `fpSlotAddr sb 0` (leaving `slot 0..2` untouched!).
Args: `x10 = sb`, `x11 = i`, `x12 = j` (`i, j < 65`), `x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`! -/
def fpPsiSubModCode (myBase : Nat) (B : Step0LeafBases) : List Instruction :=
  -- Save ra, x18..x22 at sb + OFF_DIVTMP + 256..296 (0..7)
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0x0B0))                 -- 0:  OFF_DIVTMP
  , .base (.ADD  .x5  .x10 .x5)                                -- 1:  sb + OFF_DIVTMP
  , .base (.SD   .x5  .x1  (256 : BitVec 12))                  -- 2:  ra
  , .base (.SD   .x5  .x18 (264 : BitVec 12))                  -- 3:  x18
  , .base (.SD   .x5  .x19 (272 : BitVec 12))                  -- 4:  x19
  , .base (.SD   .x5  .x20 (280 : BitVec 12))                  -- 5:  x20
  , .base (.SD   .x5  .x21 (288 : BitVec 12))                  -- 6:  x21
  , .base (.SD   .x5  .x22 (296 : BitVec 12))                  -- 7:  x22
  -- Setup pointers: x18 = sb, x19 = slot 0, x20 = sb + OFF_P_LIMBS, x21 = psiEntryAddr sb i, x22 = psiEntryAddr sb j (8..19)
  , .base (.ADDI .x18 .x10 (0 : BitVec 12))                    -- 8:  x18 = sb
  , .base (.ADDI .x19 .x10 (256 : BitVec 12))                  -- 9:  x19 = fpSlotAddr sb 0
  , .base (.LUI  .x20 (BitVec.ofNat 20 0x464))                 -- 10: OFF_P_LIMBS
  , .base (.ADD  .x20 .x18 .x20)                               -- 11: x20 = sb + OFF_P_LIMBS
  , .base (.SLLI .x5  .x11 (5 : BitVec 6))                     -- 12: 32 * i
  , .base (.ADDI .x21 .x20 (32 : BitVec 12))                   -- 13: sb + OFF_PSI_ARR
  , .base (.ADD  .x21 .x21 .x5)                                -- 14: x21 = psiEntryAddr sb i
  , .base (.SLLI .x5  .x12 (5 : BitVec 6))                     -- 15: 32 * j
  , .base (.ADDI .x22 .x20 (32 : BitVec 12))                   -- 16: sb + OFF_PSI_ARR
  , .base (.ADD  .x22 .x22 .x5)                                -- 17: x22 = psiEntryAddr sb j
  -- Step 1: biSext(slot 3, psi[j], 4, 7) (18..22)
  , .base (.ADDI .x10 .x19 (336 : BitVec 12))                  -- 18: slot 3
  , .base (.ADDI .x11 .x22 (0 : BitVec 12))                    -- 19: psi[j]
  , .base (.ADDI .x12 .x0  (4 : BitVec 12))                    -- 20: 4
  , .base (.ADDI .x13 .x0  (7 : BitVec 12))                    -- 21: 7
  , .base (.JAL  .x1  (relJalOff (myBase + 22) B.bSext))       -- 22: biSext
  -- Step 2: biMulS(slot 4, slot 0, slot 3, 7) -> q * psi[j] (23..27)
  , .base (.ADDI .x10 .x19 (448 : BitVec 12))                  -- 23: slot 4
  , .base (.ADDI .x11 .x19 (0 : BitVec 12))                    -- 24: slot 0 (q)
  , .base (.ADDI .x12 .x19 (336 : BitVec 12))                  -- 25: slot 3 (psi[j])
  , .base (.ADDI .x13 .x0  (7 : BitVec 12))                    -- 26: 7
  , .base (.JAL  .x1  (relJalOff (myBase + 27) B.bMulS))       -- 27: biMulS
  -- Step 3: biSext(slot 6, psi[i], 4, 7) (28..32)
  , .base (.ADDI .x10 .x19 (672 : BitVec 12))                  -- 28: slot 6
  , .base (.ADDI .x11 .x21 (0 : BitVec 12))                    -- 29: psi[i]
  , .base (.ADDI .x12 .x0  (4 : BitVec 12))                    -- 30: 4
  , .base (.ADDI .x13 .x0  (7 : BitVec 12))                    -- 31: 7
  , .base (.JAL  .x1  (relJalOff (myBase + 32) B.bSext))       -- 32: biSext
  -- Step 4: biSub(slot 6, slot 6, slot 4, 7) -> diff = psi[i] - q * psi[j] (33..37)
  , .base (.ADDI .x10 .x19 (672 : BitVec 12))                  -- 33: slot 6
  , .base (.ADDI .x11 .x19 (672 : BitVec 12))                  -- 34: slot 6
  , .base (.ADDI .x12 .x19 (448 : BitVec 12))                  -- 35: slot 4
  , .base (.ADDI .x13 .x0  (7 : BitVec 12))                    -- 36: 7
  , .base (.JAL  .x1  (relJalOff (myBase + 37) B.bSub))        -- 37: biSub
  -- Step 5: biSext(slot 7, p_limbs, 4, 7) (38..42)
  , .base (.ADDI .x10 .x19 (784 : BitVec 12))                  -- 38: slot 7
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                    -- 39: p_limbs
  , .base (.ADDI .x12 .x0  (4 : BitVec 12))                    -- 40: 4
  , .base (.ADDI .x13 .x0  (7 : BitVec 12))                    -- 41: 7
  , .base (.JAL  .x1  (relJalOff (myBase + 42) B.bSext))       -- 42: biSext
  -- Step 6: biDivFloorS(slot 8, slot 9, slot 6, slot 7, 7, sb + OFF_DIVTMP + 96) -> q_p (43..51)
  , .base (.ADDI .x10 .x19 (896 : BitVec 12))                  -- 43: quot = slot 8
  , .base (.ADDI .x11 .x19 (1008 : BitVec 12))                 -- 44: rem = slot 9
  , .base (.ADDI .x12 .x19 (672 : BitVec 12))                  -- 45: num = slot 6 (diff)
  , .base (.ADDI .x13 .x19 (784 : BitVec 12))                  -- 46: den = slot 7 (p)
  , .base (.ADDI .x14 .x0  (7 : BitVec 12))                    -- 47: L = 7
  , .base (.LUI  .x15 (BitVec.ofNat 20 0x0B0))                 -- 48: OFF_DIVTMP
  , .base (.ADD  .x15 .x18 .x15)                               -- 49: sb + OFF_DIVTMP
  , .base (.ADDI .x15 .x15 (96 : BitVec 12))                   -- 50: sb + OFF_DIVTMP + 96
  , .base (.JAL  .x1  (relJalOff (myBase + 51) B.bDivS))       -- 51: biDivFloorS
  -- Step 7: biMulS(slot 10, slot 8, slot 7, 7) -> q_p * p (52..56)
  , .base (.ADDI .x10 .x19 (1120 : BitVec 12))                 -- 52: slot 10
  , .base (.ADDI .x11 .x19 (896 : BitVec 12))                  -- 53: slot 8 (q_p)
  , .base (.ADDI .x12 .x19 (784 : BitVec 12))                  -- 54: slot 7 (p)
  , .base (.ADDI .x13 .x0  (7 : BitVec 12))                    -- 55: 7
  , .base (.JAL  .x1  (relJalOff (myBase + 56) B.bMulS))       -- 56: biMulS
  -- Step 8: biSub(slot 6, slot 6, slot 10, 7) -> diff mod p (57..61)
  , .base (.ADDI .x10 .x19 (672 : BitVec 12))                  -- 57: slot 6
  , .base (.ADDI .x11 .x19 (672 : BitVec 12))                  -- 58: slot 6
  , .base (.ADDI .x12 .x19 (1120 : BitVec 12))                 -- 59: slot 10
  , .base (.ADDI .x13 .x0  (7 : BitVec 12))                    -- 60: 7
  , .base (.JAL  .x1  (relJalOff (myBase + 61) B.bSub))        -- 61: biSub
  -- Step 9: biCopy(psi[i], slot 6, 4) (62..65)
  , .base (.ADDI .x10 .x21 (0 : BitVec 12))                    -- 62: psi[i]
  , .base (.ADDI .x11 .x19 (672 : BitVec 12))                  -- 63: slot 6
  , .base (.ADDI .x12 .x0  (4 : BitVec 12))                    -- 64: 4
  , .base (.JAL  .x1  (relJalOff (myBase + 65) B.bCopy))       -- 65: biCopy
  -- Epilogue (66..74): restore ra, x18..x22 & ret
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x0B0))                 -- 66: OFF_DIVTMP
  , .base (.ADD  .x5  .x18 .x5)                                -- 67: sb + OFF_DIVTMP
  , .base (.LD   .x1  .x5  (256 : BitVec 12))                  -- 68: ra
  , .base (.LD   .x22 .x5  (296 : BitVec 12))                  -- 69: x22
  , .base (.LD   .x21 .x5  (288 : BitVec 12))                  -- 70: x21
  , .base (.LD   .x20 .x5  (280 : BitVec 12))                  -- 71: x20
  , .base (.LD   .x19 .x5  (272 : BitVec 12))                  -- 72: x19
  , .base (.LD   .x18 .x5  (264 : BitVec 12))                  -- 73: x18
  , .base (.JALR .x0  .x1  (0 : BitVec 12))                    -- 74: ret
  ]

theorem fpPsiSubModCode_len (myBase : Nat) (B : Step0LeafBases) :
    (fpPsiSubModCode myBase B).length = 75 := rfl

/-- Helper: unsigned `4`-limb value `< 2^255` equals signed `4`-limb `getS`. -/
theorem getS_eq_getU_of_lt_255 {s : State} {p : Nat} (h : getU s p 4 < 2 ^ 255) :
    getS s p 4 = (getU s p 4 : Int) := by
  have htop : (rdW s (p + 8 * 3)).toNat < 2 ^ 63 := by
    by_contra hge
    have hsp := getU_succ s p 3
    rw [show 64 * 3 = 192 by decide] at hsp
    have hpow : 2 ^ 255 = 2 ^ 63 * 2 ^ 192 := by rw [← Nat.pow_add]
    have hmul := Nat.mul_le_mul_right (2 ^ 192) (show 2 ^ 63 ≤ (rdW s (p + 8 * 3)).toNat by omega)
    linarith
  rw [getS_eq_getU_sub_sign s p 4 (by decide), show 4 - 1 = 3 by decide, ite_eq_left htop, Int.sub_zero]

/-- Complete relocatable specification of `fpPsiSubModCode` (75 instrs). -/
theorem fpPsiSubMod_spec {regions : MemoryRegions} {image : Image}
    {myBase sb i j ret : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (fpPsiSubModCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 75 < 2 ^ 17)
    (mem : Step0Mem regions image sb) (hi : i < 65) (hj : j < 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hp_pos : 0 < getU s0 (sb + OFF_P_LIMBS) 4)
    (hp_lt : getU s0 (sb + OFF_P_LIMBS) 4 < 2 ^ 144)
    (hpsi_i_lt : getU s0 (psiEntryAddr sb i) 4 < 2 ^ 144)
    (hpsi_j_lt : getU s0 (psiEntryAddr sb j) 4 < 2 ^ 144)
    (hq_fit : -(2 ^ 255 : Int) ≤ getS s0 (fpSlotAddr sb 0) 7 ∧ getS s0 (fpSlotAddr sb 0) 7 < 2 ^ 255)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 i)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 j) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf 160000 160000 ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (PsiSubMod sb i) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      getU sf (psiEntryAddr sb i) 4 =
        (((getU s0 (psiEntryAddr sb i) 4 : Int) -
          getS s0 (fpSlotAddr sb 0) 7 * (getU s0 (psiEntryAddr sb j) 4 : Int)) %
          (getU s0 (sb + OFF_P_LIMBS) 4 : Int)).toNat := by
  have hfl : ∀ k < 75, k < (fpPsiSubModCode myBase B).length := fun k hk => by rw [fpPsiSubModCode_len]; exact hk
  have hsb_lt := mem.hsb_lt
  have hpc0 : s0.pc = pcAt (myBase + 0) := hpc
  have hdt_buf : BufOk regions image (sb + OFF_DIVTMP) 40 true :=
    mem.sub_bufOk (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
  have hsl7 : ∀ idx, idx < 21 → BufOk regions image (fpSlotAddr sb idx) 7 true := fun idx hidx => by
    have h := (mem.fpSlot_ok hidx).sub (off := 0) (n := 7) (by decide)
    simpa only [Nat.mul_zero, Nat.add_zero] using h
  have hsl8 : ∀ idx, idx < 21 → BufOk regions image (fpSlotAddr sb idx) 8 true := fun idx hidx => by
    have h := (mem.fpSlot_ok hidx).sub (off := 0) (n := 8) (by decide)
    simpa only [Nat.mul_zero, Nat.add_zero] using h
  have hsl14 : ∀ idx, idx + 1 < 21 → BufOk regions image (fpSlotAddr sb idx) 14 true := fun idx hidx =>
    mem.fpSlot_ok (by omega)
  -- Prologue 0..7
  obtain ⟨p0, rp0, hpcp0, hmp0, hx5_p0, hrp0⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (hfl 0 (by decide)) hpc0) hpc0 (by decide)
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (hfl 1 (by decide)) hpcp0) hpcp0 (by decide)
  have h5_p1 : p1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := by
    rw [hx5_p1, hrp0 .x10 (by decide), hx10, hx5_p0, psi_lui_0B0, bv64_add]
  have ha_dt : ∀ off : Nat, 256 ≤ off → off ≤ 296 → off % 8 = 0 →
      BitVec.ofNat 64 (sb + OFF_DIVTMP) + signExtend12 (BitVec.ofNat 12 off) =
        BitVec.ofNat 64 (sb + OFF_DIVTMP + 8 * (off / 8)) := fun off hlo hhi ha => by
    have hse : signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 off := by
      have : off = 256 ∨ off = 264 ∨ off = 272 ∨ off = 280 ∨ off = 288 ∨ off = 296 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hse, bv64_add, show 8 * (off / 8) = off by omega]
  obtain ⟨s1, r1, hpc1, hw1, hf1, hr1⟩ := step_sd_buf_ex (regions := regions) (i := 32) (fetch_of_slice hslice (k := 2) (hfl 2 (by decide)) hpcp1) hpcp1 hdt_buf (by decide) (by rw [h5_p1]; exact ha_dt 256 (by decide) (by decide) (by decide))
  obtain ⟨s2, r2, hpc2, hw2, hf2, hr2⟩ := step_sd_buf_ex (regions := regions) (i := 33) (fetch_of_slice hslice (k := 3) (hfl 3 (by decide)) hpc1) hpc1 hdt_buf (by decide) (by rw [hr1 .x5, h5_p1]; exact ha_dt 264 (by decide) (by decide) (by decide))
  obtain ⟨s3, r3, hpc3, hw3, hf3, hr3⟩ := step_sd_buf_ex (regions := regions) (i := 34) (fetch_of_slice hslice (k := 4) (hfl 4 (by decide)) hpc2) hpc2 hdt_buf (by decide) (by rw [hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 272 (by decide) (by decide) (by decide))
  obtain ⟨s4, r4, hpc4, hw4, hf4, hr4⟩ := step_sd_buf_ex (regions := regions) (i := 35) (fetch_of_slice hslice (k := 5) (hfl 5 (by decide)) hpc3) hpc3 hdt_buf (by decide) (by rw [hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 280 (by decide) (by decide) (by decide))
  obtain ⟨s5, r5, hpc5, hw5, hf5, hr5⟩ := step_sd_buf_ex (regions := regions) (i := 36) (fetch_of_slice hslice (k := 6) (hfl 6 (by decide)) hpc4) hpc4 hdt_buf (by decide) (by rw [hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 288 (by decide) (by decide) (by decide))
  obtain ⟨s6, r6, hpc6, hw6, hf6, hr6⟩ := step_sd_buf_ex (regions := regions) (i := 37) (fetch_of_slice hslice (k := 7) (hfl 7 (by decide)) hpc5) hpc5 hdt_buf (by decide) (by rw [hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 296 (by decide) (by decide) (by decide))
  have hr_s6 : ∀ r, r ≠ .x5 → s6.getReg r = s0.getReg r := fun r hr =>
    (hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans ((hr1 r).trans ((hrp1 r hr).trans (hrp0 r hr)))))))
  have hme_s6 : MemExcept s0 s6 (fun a => sb + OFF_DIVTMP + 256 ≤ a ∧ a < sb + OFF_DIVTMP + 304) := fun a ha hnot => by
    rw [hf6 a ha (by omega), hf5 a ha (by omega), hf4 a ha (by omega),
        hf3 a ha (by omega), hf2 a ha (by omega), hf1 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hmp1, hmp0]
  have hsave_s6 : rdW s6 (sb + OFF_DIVTMP + 256) = s0.getReg .x1 ∧
      rdW s6 (sb + OFF_DIVTMP + 264) = s0.getReg .x18 ∧ rdW s6 (sb + OFF_DIVTMP + 272) = s0.getReg .x19 ∧
      rdW s6 (sb + OFF_DIVTMP + 280) = s0.getReg .x20 ∧ rdW s6 (sb + OFF_DIVTMP + 288) = s0.getReg .x21 ∧
      rdW s6 (sb + OFF_DIVTMP + 296) = s0.getReg .x22 := by
    have hdt_lt := hdt_buf.lt_pow64
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega),
          hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), show sb + OFF_DIVTMP + 256 = sb + OFF_DIVTMP + 8 * 32 by omega, hw1, hrp1 .x1 (by decide), hrp0 .x1 (by decide)]
    · rw [hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega),
          hf3 _ (by omega) (by omega), show sb + OFF_DIVTMP + 264 = sb + OFF_DIVTMP + 8 * 33 by omega, hw2, hr1 .x18, hrp1 .x18 (by decide), hrp0 .x18 (by decide)]
    · rw [hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega),
          show sb + OFF_DIVTMP + 272 = sb + OFF_DIVTMP + 8 * 34 by omega, hw3, hr2 .x19, hr1 .x19, hrp1 .x19 (by decide), hrp0 .x19 (by decide)]
    · rw [hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega),
          show sb + OFF_DIVTMP + 280 = sb + OFF_DIVTMP + 8 * 35 by omega, hw4, hr3 .x20, hr2 .x20, hr1 .x20, hrp1 .x20 (by decide), hrp0 .x20 (by decide)]
    · rw [hf6 _ (by omega) (by omega), show sb + OFF_DIVTMP + 288 = sb + OFF_DIVTMP + 8 * 36 by omega,
          hw5, hr4 .x21, hr3 .x21, hr2 .x21, hr1 .x21, hrp1 .x21 (by decide), hrp0 .x21 (by decide)]
    · rw [show sb + OFF_DIVTMP + 296 = sb + OFF_DIVTMP + 8 * 37 by omega,
          hw6, hr5 .x22, hr4 .x22, hr3 .x22, hr2 .x22, hr1 .x22, hrp1 .x22 (by decide), hrp0 .x22 (by decide)]
  -- Setup 8..17
  obtain ⟨u1, ru1, hpcu1, hmu1, hx18_1, hru1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 8) (hfl 8 (by decide)) hpc6) hpc6 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx19_2, hru2⟩ := step_addi_nat_ex (regions := regions) (off := 256) (fetch_of_slice hslice (k := 9) (hfl 9 (by decide)) hpcu1) hpcu1 (by decide) (by rw [hru1 .x10 (by decide), hr_s6 .x10 (by decide), hx10]) (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx20_3, hru3⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 10) (hfl 10 (by decide)) hpcu2) hpcu2 (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx20_4, hru4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 11) (hfl 11 (by decide)) hpcu3) hpcu3 (by decide)
  have h20_4 : u4.getReg .x20 = BitVec.ofNat 64 (sb + OFF_P_LIMBS) := by
    rw [hx20_4, hru3 .x18 (by decide), hru2 .x18 (by decide), hx18_1, hr_s6 .x10 (by decide), hx10, hx20_3, psi_lui_464, bv64_add]
  obtain ⟨u5, ru5, hpcu5, hmu5, hx5_5, hru5⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 12) (hfl 12 (by decide)) hpcu4) hpcu4 (by decide)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx21_6, hru6⟩ := step_addi_nat_ex (regions := regions) (off := 32) (fetch_of_slice hslice (k := 13) (hfl 13 (by decide)) hpcu5) hpcu5 (by decide) (by rw [hru5 .x20 (by decide), h20_4]) (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx21_7, hru7⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpcu6) hpcu6 (by decide)
  obtain ⟨u8, ru8, hpcu8, hmu8, hx5_8, hru8⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpcu7) hpcu7 (by decide)
  obtain ⟨u9, ru9, hpcu9, hmu9, hx22_9, hru9⟩ := step_addi_nat_ex (regions := regions) (off := 32) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpcu8) hpcu8 (by decide) (by rw [hru8 .x20 (by decide), hru7 .x20 (by decide), hru6 .x20 (by decide), hru5 .x20 (by decide), h20_4]) (by decide)
  obtain ⟨u10, ru10, hpcu10, hmu10, hx22_10, hru10⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpcu9) hpcu9 (by decide)
  have hmu10_6 : u10.mem = s6.mem :=
    hmu10.trans (hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))))))
  have hx18_10 : u10.getReg .x18 = BitVec.ofNat 64 sb := by
    rw [hru10 .x18 (by decide), hru9 .x18 (by decide), hru8 .x18 (by decide), hru7 .x18 (by decide), hru6 .x18 (by decide),
        hru5 .x18 (by decide), hru4 .x18 (by decide), hru3 .x18 (by decide), hru2 .x18 (by decide), hx18_1, hr_s6 .x10 (by decide), hx10]
  have hx19_10 : u10.getReg .x19 = BitVec.ofNat 64 (fpSlotAddr sb 0) := by
    rw [hru10 .x19 (by decide), hru9 .x19 (by decide), hru8 .x19 (by decide), hru7 .x19 (by decide), hru6 .x19 (by decide),
        hru5 .x19 (by decide), hru4 .x19 (by decide), hru3 .x19 (by decide), hx19_2]; unfold fpSlotAddr OFF_FP_TB; congr 1; try omega
  have hx20_10 : u10.getReg .x20 = BitVec.ofNat 64 (sb + OFF_P_LIMBS) := by
    rw [hru10 .x20 (by decide), hru9 .x20 (by decide), hru8 .x20 (by decide), hru7 .x20 (by decide), hru6 .x20 (by decide), hru5 .x20 (by decide), h20_4]
  have hx21_10 : u10.getReg .x21 = BitVec.ofNat 64 (psiEntryAddr sb i) := by
    have h5_5 : u5.getReg .x5 = BitVec.ofNat 64 (32 * i) := by
      rw [hx5_5, hru4 .x11 (by decide), hru3 .x11 (by decide), hru2 .x11 (by decide), hru1 .x11 (by decide), hr_s6 .x11 (by decide), hx11]; exact psi_slli5 (by omega)
    rw [hru10 .x21 (by decide), hru9 .x21 (by decide), hru8 .x21 (by decide), hx21_7, hx21_6, hru6 .x5 (by decide), h5_5, bv64_add]
    unfold psiEntryAddr OFF_P_LIMBS OFF_PSI_ARR; congr 1; try omega
  have hx22_10' : u10.getReg .x22 = BitVec.ofNat 64 (psiEntryAddr sb j) := by
    have h5_8 : u8.getReg .x5 = BitVec.ofNat 64 (32 * j) := by
      rw [hx5_8, hru7 .x12 (by decide), hru6 .x12 (by decide), hru5 .x12 (by decide), hru4 .x12 (by decide),
          hru3 .x12 (by decide), hru2 .x12 (by decide), hru1 .x12 (by decide), hr_s6 .x12 (by decide), hx12]; exact psi_slli5 (by omega)
    rw [hx22_10, hx22_9, hru9 .x5 (by decide), h5_8, bv64_add]
    unfold psiEntryAddr OFF_P_LIMBS OFF_PSI_ARR; congr 1; try omega
  have hreg_u10_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 →
      u10.getReg r = s0.getReg r := fun r hcs _ h18 h19 h20 h21 h22 => by
    have hnt := psi_cs_notTemp hcs
    exact (hru10 r h22).trans ((hru9 r h22).trans ((hru8 r hnt.1).trans ((hru7 r h21).trans ((hru6 r h21).trans
      ((hru5 r hnt.1).trans ((hru4 r h20).trans ((hru3 r h20).trans ((hru2 r h19).trans ((hru1 r h18).trans (hr_s6 r hnt.1))))))))))
  set Q := getS s0 (fpSlotAddr sb 0) 7
  set PI := (getU s0 (psiEntryAddr sb i) 4 : Int)
  set PJ := (getU s0 (psiEntryAddr sb j) 4 : Int)
  set P := (getU s0 (sb + OFF_P_LIMBS) 4 : Int)
  set B144 : Int := (2 : Int) ^ 144
  set B255 : Int := (2 : Int) ^ 255
  set B399 : Int := (2 : Int) ^ 399
  set B447 : Int := (2 : Int) ^ 447
  have hpos144 : (0 : Int) < B144 := by positivity
  have hpos255 : (0 : Int) < B255 := by positivity
  have hpos399 : (0 : Int) < B399 := by positivity
  have hpos447 : (0 : Int) < B447 := by positivity
  have hpow399 : B255 * B144 = B399 := by change (2 : Int) ^ 255 * (2 : Int) ^ 144 = (2 : Int) ^ 399; rw [← pow_add]
  have hpow144 : B144 ≤ B399 := pow_le_pow_right₀ (by decide) (by decide)
  have hpow401 : 4 * B399 < B447 := by
    change (4 : Int) * (2 : Int) ^ 399 < (2 : Int) ^ 447
    rw [show (4 : Int) = (2 : Int) ^ 2 by decide, ← pow_add]; exact pow_lt_pow_right₀ (by decide) (by decide)
  have hPI_lt : PI < B144 := by change (getU s0 (psiEntryAddr sb i) 4 : Int) < (2 : Int) ^ 144; exact_mod_cast hpsi_i_lt
  have hPJ_lt : PJ < B144 := by change (getU s0 (psiEntryAddr sb j) 4 : Int) < (2 : Int) ^ 144; exact_mod_cast hpsi_j_lt
  have hP_pos : 0 < P := by change (0 : Int) < (getU s0 (sb + OFF_P_LIMBS) 4 : Int); exact_mod_cast hp_pos
  have hP_lt : P < B144 := by change (getU s0 (sb + OFF_P_LIMBS) 4 : Int) < (2 : Int) ^ 144; exact_mod_cast hp_lt
  have hPI_nn : (0 : Int) ≤ PI := Int.natCast_nonneg _
  have hPJ_nn : (0 : Int) ≤ PJ := Int.natCast_nonneg _
  have hQ_lo : -B255 ≤ Q := hq_fit.1
  have hQ_hi : Q < B255 := hq_fit.2
  have hqP_bd : -B399 ≤ Q * PJ ∧ Q * PJ ≤ B399 := by
    have habs : |Q| ≤ B255 := abs_le.mpr ⟨hQ_lo, le_of_lt hQ_hi⟩
    have hmul : |Q * PJ| ≤ B399 := by
      rw [abs_mul, abs_of_nonneg hPJ_nn, ← hpow399]
      exact mul_le_mul habs (le_of_lt hPJ_lt) hPJ_nn (le_of_lt hpos255)
    exact abs_le.mp hmul
  have h1_447 : B399 < B447 :=
    lt_of_le_of_lt (le_mul_of_one_le_left hpos399.le (by decide)) hpow401
  have h2_447 : B399 + B144 < B447 := by
    have h1 : B399 + B144 ≤ B399 + B399 := add_le_add_left hpow144 B399
    have h2 : B399 + B399 = 2 * B399 := (two_mul B399).symm
    have h3 : 2 * B399 ≤ 4 * B399 := mul_le_mul_of_nonneg_right (by decide) hpos399.le
    exact lt_of_le_of_lt (h1.trans (h2.trans_le h3)) hpow401
  have hqP_fit : -B447 ≤ Q * PJ ∧ Q * PJ < B447 :=
    ⟨le_trans (neg_le_neg (le_of_lt h1_447)) hqP_bd.1, lt_of_le_of_lt hqP_bd.2 h1_447⟩
  have hdiff_fit : -B447 ≤ PI - Q * PJ ∧ PI - Q * PJ < B447 := by
    refine ⟨?_, ?_⟩
    · calc -B447 ≤ -B399 := neg_le_neg (le_of_lt h1_447)
        _ = 0 - B399 := (zero_sub B399).symm
        _ ≤ PI - Q * PJ := sub_le_sub hPI_nn hqP_bd.2
    · rw [sub_eq_add_neg]
      have hneg : -(Q * PJ) ≤ B399 := neg_le.mp hqP_bd.1
      calc PI + -(Q * PJ) < B144 + B399 := add_lt_add_of_lt_of_le hPI_lt hneg
        _ = B399 + B144 := add_comm B144 B399
        _ < B447 := h2_447
  have hqp_prod_fit : -B447 ≤ ((PI - Q * PJ) / P) * P ∧ ((PI - Q * PJ) / P) * P < B447 := by
    have hdm : ((PI - Q * PJ) / P) * P + (PI - Q * PJ) % P = PI - Q * PJ := by
      rw [mul_comm]; exact Int.mul_ediv_add_emod (PI - Q * PJ) P
    have hm0 := Int.emod_nonneg (PI - Q * PJ) hP_pos.ne'
    have hml := Int.emod_lt_of_pos (PI - Q * PJ) hP_pos
    have hqp_eq : ((PI - Q * PJ) / P) * P = (PI - Q * PJ) - (PI - Q * PJ) % P := eq_sub_of_add_eq hdm
    rw [hqp_eq]
    refine ⟨?_, ?_⟩
    · calc -B447 ≤ -(B399 + B144) := neg_le_neg (le_of_lt h2_447)
        _ = (0 - B399) - B144 := by rw [zero_sub, neg_add, sub_eq_add_neg]
        _ ≤ (PI - Q * PJ) - (PI - Q * PJ) % P := sub_le_sub (sub_le_sub hPI_nn hqP_bd.2) (le_of_lt (hml.trans hP_lt))
    · calc (PI - Q * PJ) - (PI - Q * PJ) % P ≤ PI - Q * PJ := sub_le_self _ hm0
        _ < B447 := hdiff_fit.2
  -- Step 1 (18..22): biSext(slot 3, psi[j], 4, 7)
  obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_addi_nat_ex (regions := regions) (off := 336) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpcu10) hpcu10 (by decide) hx19_10 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx11_a2, hra2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpca1) hpca1 (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx12_a3, hra3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpca2) hpca2 (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx13_a4, hra4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpca3) hpca3 (by decide)
  obtain ⟨ac, rjac, hpcac, hmac, hx1ac, hrac⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpca4) hpca4 (pcAt_jl_small (by omega) hB.hbSext) (by decide)
  have hmac_10 : ac.mem = u10.mem := hmac.trans (hma4.trans (hma3.trans (hma2.trans hma1)))
  have hreg_ac : ∀ r, IsCalleeSaved r → r ≠ .x1 → ac.getReg r = u10.getReg r := fun r hcs h1 => by
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrac r h1).trans ((hra4 r h13).trans ((hra3 r h12).trans ((hra2 r h11).trans (hra1 r h10))))
  obtain ⟨m1, rm1, hpcm1, hmemm1, hregm1, hvalm1⟩ :=
    biSext_spec hB.hSext (hsl7 3 (by decide)) (mem.psiEntry_ok hj).toRead
      (by decide) (by decide) (by decide)
      (Or.inr (Or.inl (by unfold fpSlotAddr psiEntryAddr OFF_FP_TB OFF_PSI_ARR; omega)))
      (by omega) hpcac hx1ac
      (by rw [hrac .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_a1]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrac .x11 (by decide), hra4 .x11 (by decide), hra3 .x11 (by decide), hx11_a2, hra1 .x22 (by decide), hx22_10'])
      (by rw [hrac .x12 (by decide), hra4 .x12 (by decide), hx12_a3]; decide)
      (by rw [hrac .x13 (by decide), hx13_a4]; decide)
  have hs3_val : getS m1 (fpSlotAddr sb 3) 7 = PJ := by
    have h1 : getS ac (psiEntryAddr sb j) 4 = getS s0 (psiEntryAddr sb j) 4 := getS_congr fun w hw => by
      have : rdW ac (psiEntryAddr sb j + 8 * w) = rdW s6 (psiEntryAddr sb j + 8 * w) := by unfold rdW MachineState.getMem; rw [hmac_10, hmu10_6]
      rw [this]; exact hme_s6 _ (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by unfold psiEntryAddr OFF_PSI_ARR OFF_DIVTMP; omega)
    rw [hvalm1, h1, getS_eq_getU_of_lt_255 (by omega)]
  have hreg_m1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m1.getReg r = u10.getReg r := fun r hcs h1 =>
    (hregm1 r hcs).trans (hreg_ac r hcs h1)
  -- Step 2 (23..27): biMulS(slot 4, slot 0, slot 3, 7)
  obtain ⟨b1, rb1, hpcb1, hmb1, hx10_b1, hrb1⟩ := step_addi_nat_ex (regions := regions) (off := 448) (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpcm1) hpcm1 (by decide) (by rw [hreg_m1 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hx11_b2, hrb2⟩ := step_addi_nat_ex (regions := regions) (off := 0) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpcb1) hpcb1 (by decide) (by rw [hrb1 .x19 (by decide), hreg_m1 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨b3, rb3, hpcb3, hmb3, hx12_b3, hrb3⟩ := step_addi_nat_ex (regions := regions) (off := 336) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpcb2) hpcb2 (by decide) (by rw [hrb2 .x19 (by decide), hrb1 .x19 (by decide), hreg_m1 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨b4, rb4, hpcb4, hmb4, hx13_b4, hrb4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 26) (hfl 26 (by decide)) hpcb3) hpcb3 (by decide)
  obtain ⟨bc, rjbc, hpcbc, hmbc, hx1bc, hrbc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpcb4) hpcb4 (pcAt_jl_small (by omega) hB.hbMulS) (by decide)
  have hmbc_1 : bc.mem = m1.mem := hmbc.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))
  have hreg_bc : ∀ r, IsCalleeSaved r → r ≠ .x1 → bc.getReg r = u10.getReg r := fun r hcs h1 => by
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrbc r h1).trans ((hrb4 r h13).trans ((hrb3 r h12).trans ((hrb2 r h11).trans ((hrb1 r h10).trans (hreg_m1 r hcs h1)))))
  obtain ⟨m2, rm2, hpcm2, hregm2, hmemm2, hvalm2⟩ :=
    biMulS_spec hB.hMulS (hsl14 4 (by decide)) (hsl7 0 (by decide)).toRead (hsl7 3 (by decide)).toRead
      (by right; unfold fpSlotAddr; omega) (by right; unfold fpSlotAddr; omega)
      (by decide) (by decide) (by omega) hpcbc hx1bc
      (by rw [hrbc .x10 (by decide), hrb4 .x10 (by decide), hrb3 .x10 (by decide), hrb2 .x10 (by decide), hx10_b1]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrbc .x11 (by decide), hrb4 .x11 (by decide), hrb3 .x11 (by decide), hx11_b2]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrbc .x12 (by decide), hrb4 .x12 (by decide), hx12_b3]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrbc .x13 (by decide), hx13_b4]; decide)
  have hq_bc : getS bc (fpSlotAddr sb 0) 7 = Q := getS_congr fun w hw => by
    have : rdW bc (fpSlotAddr sb 0 + 8 * w) = rdW m1 (fpSlotAddr sb 0 + 8 * w) := by unfold rdW MachineState.getMem; rw [hmbc_1]
    rw [this, hmemm1 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr; omega)]
    have : rdW ac (fpSlotAddr sb 0 + 8 * w) = rdW s6 (fpSlotAddr sb 0 + 8 * w) := by unfold rdW MachineState.getMem; rw [hmac_10, hmu10_6]
    rw [this]; exact hme_s6 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr OFF_FP_TB OFF_DIVTMP; omega)
  have hs3_bc : getS bc (fpSlotAddr sb 3) 7 = PJ := by rw [← hs3_val]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmbc_1]
  rw [hq_bc, hs3_bc] at hvalm2
  have hs4_val : getS m2 (fpSlotAddr sb 4) 7 = Q * PJ :=
    (getS_trunc_eq (by decide) (by decide) (fun _ _ => rfl) (hvalm2.symm ▸ hqP_fit.1) (hvalm2.symm ▸ hqP_fit.2)).trans hvalm2
  have hreg_m2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m2.getReg r = u10.getReg r := fun r hcs h1 =>
    (hregm2 r (psi_cs_mulPres hcs)).trans (hreg_bc r hcs h1)
  -- Step 3 (28..32): biSext(slot 6, psi[i], 4, 7)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_addi_nat_ex (regions := regions) (off := 672) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpcm2) hpcm2 (by decide) (by rw [hreg_m2 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx11_c2, hrc2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpcc1) hpcc1 (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx12_c3, hrc3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpcc2) hpcc2 (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx13_c4, hrc4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpcc3) hpcc3 (by decide)
  obtain ⟨cc, rjcc, hpccc, hmcc, hx1cc, hrcc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpcc4) hpcc4 (pcAt_jl_small (by omega) hB.hbSext) (by decide)
  have hmcc_2 : cc.mem = m2.mem := hmcc.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1)))
  have hreg_cc : ∀ r, IsCalleeSaved r → r ≠ .x1 → cc.getReg r = u10.getReg r := fun r hcs h1 => by
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrcc r h1).trans ((hrc4 r h13).trans ((hrc3 r h12).trans ((hrc2 r h11).trans ((hrc1 r h10).trans (hreg_m2 r hcs h1)))))
  obtain ⟨m3, rm3, hpcm3, hmemm3, hregm3, hvalm3⟩ :=
    biSext_spec hB.hSext (hsl7 6 (by decide)) (mem.psiEntry_ok hi).toRead
      (by decide) (by decide) (by decide)
      (Or.inr (Or.inl (by unfold fpSlotAddr psiEntryAddr OFF_FP_TB OFF_PSI_ARR; omega)))
      (by omega) hpccc hx1cc
      (by rw [hrcc .x10 (by decide), hrc4 .x10 (by decide), hrc3 .x10 (by decide), hrc2 .x10 (by decide), hx10_c1]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrcc .x11 (by decide), hrc4 .x11 (by decide), hrc3 .x11 (by decide), hx11_c2, hrc1 .x21 (by decide), hreg_m2 .x21 (by decide) (by decide), hx21_10])
      (by rw [hrcc .x12 (by decide), hrc4 .x12 (by decide), hx12_c3]; decide)
      (by rw [hrcc .x13 (by decide), hx13_c4]; decide)
  have hs6_m3 : getS m3 (fpSlotAddr sb 6) 7 = PI := by
    have h1 : getS cc (psiEntryAddr sb i) 4 = getS s0 (psiEntryAddr sb i) 4 := getS_congr fun w hw => by
      have : rdW cc (psiEntryAddr sb i + 8 * w) = rdW m2 (psiEntryAddr sb i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmcc_2]
      rw [this, hmemm2 _ (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by unfold fpSlotAddr psiEntryAddr OFF_FP_TB OFF_PSI_ARR; omega)]
      have : rdW bc (psiEntryAddr sb i + 8 * w) = rdW m1 (psiEntryAddr sb i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmbc_1]
      rw [this, hmemm1 _ (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by unfold fpSlotAddr psiEntryAddr OFF_FP_TB OFF_PSI_ARR; omega)]
      have : rdW ac (psiEntryAddr sb i + 8 * w) = rdW s6 (psiEntryAddr sb i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmac_10, hmu10_6]
      rw [this]; exact hme_s6 _ (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by unfold psiEntryAddr OFF_PSI_ARR OFF_DIVTMP; omega)
    rw [hvalm3, h1, getS_eq_getU_of_lt_255 (by omega)]
  have hreg_m3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m3.getReg r = u10.getReg r := fun r hcs h1 =>
    (hregm3 r hcs).trans (hreg_cc r hcs h1)
  -- Step 4 (33..37): biSub(slot 6, slot 6, slot 4, 7) -> diff
  obtain ⟨d1, rd1, hpcd1, hmd1, hx10_d1, hrd1⟩ := step_addi_nat_ex (regions := regions) (off := 672) (fetch_of_slice hslice (k := 33) (hfl 33 (by decide)) hpcm3) hpcm3 (by decide) (by rw [hreg_m3 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx11_d2, hrd2⟩ := step_addi_nat_ex (regions := regions) (off := 672) (fetch_of_slice hslice (k := 34) (hfl 34 (by decide)) hpcd1) hpcd1 (by decide) (by rw [hrd1 .x19 (by decide), hreg_m3 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx12_d3, hrd3⟩ := step_addi_nat_ex (regions := regions) (off := 448) (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpcd2) hpcd2 (by decide) (by rw [hrd2 .x19 (by decide), hrd1 .x19 (by decide), hreg_m3 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx13_d4, hrd4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 36) (hfl 36 (by decide)) hpcd3) hpcd3 (by decide)
  obtain ⟨dc, rjdc, hpcdc, hmdc, hx1dc, hrdc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpcd4) hpcd4 (pcAt_jl_small (by omega) hB.hbSub) (by decide)
  have hmdc_3 : dc.mem = m3.mem := hmdc.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1)))
  have hreg_dc : ∀ r, IsCalleeSaved r → r ≠ .x1 → dc.getReg r = u10.getReg r := fun r hcs h1 => by
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrdc r h1).trans ((hrd4 r h13).trans ((hrd3 r h12).trans ((hrd2 r h11).trans ((hrd1 r h10).trans (hreg_m3 r hcs h1)))))
  obtain ⟨m4, rm4, hpcm4, hregm4, hmemm4, _, hsub4⟩ :=
    biSub_spec hB.hSub (hsl7 6 (by decide)) (hsl7 6 (by decide)).toRead (hsl7 4 (by decide)).toRead
      (Or.inl rfl) (by right; unfold fpSlotAddr; omega)
      (by decide) (by omega) hpcdc hx1dc
      (by rw [hrdc .x10 (by decide), hrd4 .x10 (by decide), hrd3 .x10 (by decide), hrd2 .x10 (by decide), hx10_d1]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrdc .x11 (by decide), hrd4 .x11 (by decide), hrd3 .x11 (by decide), hx11_d2]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrdc .x12 (by decide), hrd4 .x12 (by decide), hx12_d3]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrdc .x13 (by decide), hx13_d4]; decide)
  have hs6_dc : getS dc (fpSlotAddr sb 6) 7 = PI := by rw [← hs6_m3]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmdc_3]
  have hs4_dc : getS dc (fpSlotAddr sb 4) 7 = Q * PJ := by
    rw [← hs4_val]; apply getS_congr; intro w hw
    have : rdW dc (fpSlotAddr sb 4 + 8 * w) = rdW m3 (fpSlotAddr sb 4 + 8 * w) := by unfold rdW MachineState.getMem; rw [hmdc_3]
    rw [this, hmemm3 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr; omega)]
    unfold rdW MachineState.getMem; rw [hmcc_2]
  have hdiff_val : getS m4 (fpSlotAddr sb 6) 7 = PI - Q * PJ := by
    have h := getS_sub_of_biSub (by decide) hsub4 (by rw [hs6_dc, hs4_dc]; exact hdiff_fit.1) (by rw [hs6_dc, hs4_dc]; exact hdiff_fit.2)
    rw [h, hs6_dc, hs4_dc]
  have hreg_m4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m4.getReg r = u10.getReg r := fun r hcs h1 =>
    (hregm4 r hcs).trans (hreg_dc r hcs h1)
  -- Step 5 (38..42): biSext(slot 7, p_limbs, 4, 7)
  obtain ⟨f1, rf1, hpcf1, hmf1, hx10_f1, hrf1⟩ := step_addi_nat_ex (regions := regions) (off := 784) (fetch_of_slice hslice (k := 38) (hfl 38 (by decide)) hpcm4) hpcm4 (by decide) (by rw [hreg_m4 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨f2, rf2, hpcf2, hmf2, hx11_f2, hrf2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 39) (hfl 39 (by decide)) hpcf1) hpcf1 (by decide)
  obtain ⟨f3, rf3, hpcf3, hmf3, hx12_f3, hrf3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl 40 (by decide)) hpcf2) hpcf2 (by decide)
  obtain ⟨f4, rf4, hpcf4, hmf4, hx13_f4, hrf4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 41) (hfl 41 (by decide)) hpcf3) hpcf3 (by decide)
  obtain ⟨fc, rjfc, hpcfc, hmfc, hx1fc, hrfc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 42) (hfl 42 (by decide)) hpcf4) hpcf4 (pcAt_jl_small (by omega) hB.hbSext) (by decide)
  have hmfc_4 : fc.mem = m4.mem := hmfc.trans (hmf4.trans (hmf3.trans (hmf2.trans hmf1)))
  have hreg_fc : ∀ r, IsCalleeSaved r → r ≠ .x1 → fc.getReg r = u10.getReg r := fun r hcs h1 => by
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrfc r h1).trans ((hrf4 r h13).trans ((hrf3 r h12).trans ((hrf2 r h11).trans ((hrf1 r h10).trans (hreg_m4 r hcs h1)))))
  obtain ⟨m5, rm5, hpcm5, hmemm5, hregm5, hvalm5⟩ :=
    biSext_spec hB.hSext (hsl7 7 (by decide)) mem.pLimbs_ok.toRead
      (by decide) (by decide) (by decide)
      (Or.inr (Or.inl (by unfold fpSlotAddr OFF_FP_TB OFF_P_LIMBS; omega)))
      (by omega) hpcfc hx1fc
      (by rw [hrfc .x10 (by decide), hrf4 .x10 (by decide), hrf3 .x10 (by decide), hrf2 .x10 (by decide), hx10_f1]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrfc .x11 (by decide), hrf4 .x11 (by decide), hrf3 .x11 (by decide), hx11_f2, hrf1 .x20 (by decide), hreg_m4 .x20 (by decide) (by decide), hx20_10])
      (by rw [hrfc .x12 (by decide), hrf4 .x12 (by decide), hx12_f3]; decide)
      (by rw [hrfc .x13 (by decide), hx13_f4]; decide)
  have hme_m5_s6 : ∀ a, a < 2 ^ 64 → (a < fpSlotAddr sb 3 ∨ fpSlotAddr sb 8 ≤ a) → rdW m5 a = rdW s6 a := fun a ha hd => by
    rw [hmemm5 a ha (by unfold fpSlotAddr at *; omega)]
    have : rdW fc a = rdW m4 a := by unfold rdW MachineState.getMem; rw [hmfc_4]
    rw [this, hmemm4 a ha (by unfold fpSlotAddr at *; omega)]
    have : rdW dc a = rdW m3 a := by unfold rdW MachineState.getMem; rw [hmdc_3]
    rw [this, hmemm3 a ha (by unfold fpSlotAddr at *; omega)]
    have : rdW cc a = rdW m2 a := by unfold rdW MachineState.getMem; rw [hmcc_2]
    rw [this, hmemm2 a ha (by unfold fpSlotAddr at *; omega)]
    have : rdW bc a = rdW m1 a := by unfold rdW MachineState.getMem; rw [hmbc_1]
    rw [this, hmemm1 a ha (by unfold fpSlotAddr at *; omega)]
    unfold rdW MachineState.getMem; rw [hmac_10, hmu10_6]
  have hs7_val : getS m5 (fpSlotAddr sb 7) 7 = P := by
    have h1 : getS fc (sb + OFF_P_LIMBS) 4 = getS s0 (sb + OFF_P_LIMBS) 4 := getS_congr fun w hw => by
      have : rdW fc (sb + OFF_P_LIMBS + 8 * w) = rdW m5 (sb + OFF_P_LIMBS + 8 * w) :=
        (hmemm5 _ (by unfold OFF_P_LIMBS; omega) (by unfold fpSlotAddr OFF_FP_TB OFF_P_LIMBS; omega)).symm
      rw [this, hme_m5_s6 _ (by unfold OFF_P_LIMBS; omega) (by unfold fpSlotAddr OFF_FP_TB OFF_P_LIMBS; omega)]
      exact hme_s6 _ (by unfold OFF_P_LIMBS; omega) (by unfold OFF_P_LIMBS OFF_DIVTMP; omega)
    rw [hvalm5, h1, getS_eq_getU_of_lt_255 (by omega)]
  have hs6_m5 : getS m5 (fpSlotAddr sb 6) 7 = PI - Q * PJ := by
    rw [← hdiff_val]; apply getS_congr; intro w hw
    rw [hmemm5 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr; omega)]
    unfold rdW MachineState.getMem; rw [hmfc_4]
  have hreg_m5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m5.getReg r = u10.getReg r := fun r hcs h1 =>
    (hregm5 r hcs).trans (hreg_fc r hcs h1)
  -- Step 6 (43..51): biDivFloorS(slot 8, slot 9, slot 6, slot 7, 7, sb + OFF_DIVTMP + 96)
  obtain ⟨g1, rg1, hpcg1, hmg1, hx10_g1, hrg1⟩ := step_addi_nat_ex (regions := regions) (off := 896) (fetch_of_slice hslice (k := 43) (hfl 43 (by decide)) hpcm5) hpcm5 (by decide) (by rw [hreg_m5 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨g2, rg2, hpcg2, hmg2, hx11_g2, hrg2⟩ := step_addi_nat_ex (regions := regions) (off := 1008) (fetch_of_slice hslice (k := 44) (hfl 44 (by decide)) hpcg1) hpcg1 (by decide) (by rw [hrg1 .x19 (by decide), hreg_m5 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨g3, rg3, hpcg3, hmg3, hx12_g3, hrg3⟩ := step_addi_nat_ex (regions := regions) (off := 672) (fetch_of_slice hslice (k := 45) (hfl 45 (by decide)) hpcg2) hpcg2 (by decide) (by rw [hrg2 .x19 (by decide), hrg1 .x19 (by decide), hreg_m5 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨g4, rg4, hpcg4, hmg4, hx13_g4, hrg4⟩ := step_addi_nat_ex (regions := regions) (off := 784) (fetch_of_slice hslice (k := 46) (hfl 46 (by decide)) hpcg3) hpcg3 (by decide) (by rw [hrg3 .x19 (by decide), hrg2 .x19 (by decide), hrg1 .x19 (by decide), hreg_m5 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨g5, rg5, hpcg5, hmg5, hx14_g5, hrg5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 47) (hfl 47 (by decide)) hpcg4) hpcg4 (by decide)
  obtain ⟨g6, rg6, hpcg6, hmg6, hx15_g6, hrg6⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 48) (hfl 48 (by decide)) hpcg5) hpcg5 (by decide)
  obtain ⟨g7, rg7, hpcg7, hmg7, hx15_g7, hrg7⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 49) (hfl 49 (by decide)) hpcg6) hpcg6 (by decide)
  have h15_g7 : g7.getReg .x15 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := by
    rw [hx15_g7, hrg6 .x18 (by decide), hrg5 .x18 (by decide), hrg4 .x18 (by decide), hrg3 .x18 (by decide),
        hrg2 .x18 (by decide), hrg1 .x18 (by decide), hreg_m5 .x18 (by decide) (by decide), hx18_10, hx15_g6, psi_lui_0B0, bv64_add]
  obtain ⟨g8, rg8, hpcg8, hmg8, hx15_g8, hrg8⟩ := step_addi_nat_ex (regions := regions) (off := 96) (fetch_of_slice hslice (k := 50) (hfl 50 (by decide)) hpcg7) hpcg7 (by decide) h15_g7 (by decide)
  obtain ⟨gc, rjgc, hpcgc, hmgc, hx1gc, hrgc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 51) (hfl 51 (by decide)) hpcg8) hpcg8 (pcAt_jl_small (by omega) (by have := hB.hbDivS; omega)) (by decide)
  have hmgc_5 : gc.mem = m5.mem := hmgc.trans (hmg8.trans (hmg7.trans (hmg6.trans (hmg5.trans (hmg4.trans (hmg3.trans (hmg2.trans hmg1)))))))
  have hreg_gc : ∀ r, IsCalleeSaved r → r ≠ .x1 → gc.getReg r = u10.getReg r := fun r hcs h1 => by
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h14 : r ≠ .x14 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h15 : r ≠ .x15 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrgc r h1).trans ((hrg8 r h15).trans ((hrg7 r h15).trans ((hrg6 r h15).trans ((hrg5 r h14).trans
      ((hrg4 r h13).trans ((hrg3 r h12).trans ((hrg2 r h11).trans ((hrg1 r h10).trans (hreg_m5 r hcs h1)))))))))
  have hdiv_scr : BufOk regions image (sb + OFF_DIVTMP + 96) 12 true := by
    have h := mem.sub_bufOk (byteOff := OFF_DIVTMP + 96) (words := 12)
      (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
    rwa [← Nat.add_assoc] at h
  have hs6_gc : getS gc (fpSlotAddr sb 6) 7 = PI - Q * PJ := by rw [← hs6_m5]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmgc_5]
  have hs7_gc : getS gc (fpSlotAddr sb 7) 7 = P := by rw [← hs7_val]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmgc_5]
  obtain ⟨m6, rm6, hpcm6, hmemm6, hregm6, hvalm6⟩ :=
    biDivFloorS_spec hB.hDivS hB.hDivU hB.hNeg
      ⟨by have := hB.hbDivS; have := hB.hbDivU; omega, by have := hB.hbDivS; have := hB.hbDivU; omega⟩
      ⟨by have := hB.hbDivS; have := hB.hbNeg; omega, by have := hB.hbDivS; have := hB.hbNeg; omega⟩
      ⟨by have := hB.hbDivS; have := hB.hbDivU; omega, by have := hB.hbDivS; have := hB.hbDivU; omega⟩
      ⟨by have := hB.hbDivS; have := hB.hbNeg; omega, by have := hB.hbDivS; have := hB.hbNeg; omega⟩
      (by have := hB.hbDivS; omega)
      (hsl7 8 (by decide)) (hsl8 9 (by decide)) (hsl7 6 (by decide)).toRead (hsl7 7 (by decide)).toRead hdiv_scr
      (by left; unfold fpSlotAddr; omega) (by right; unfold fpSlotAddr; omega) (by right; unfold fpSlotAddr; omega)
      (by right; unfold fpSlotAddr; omega) (by right; unfold fpSlotAddr; omega)
      (by right; unfold fpSlotAddr OFF_FP_TB OFF_DIVTMP; omega) (by right; unfold fpSlotAddr OFF_FP_TB OFF_DIVTMP; omega)
      (by right; unfold fpSlotAddr OFF_FP_TB OFF_DIVTMP; omega) (by right; unfold fpSlotAddr OFF_FP_TB OFF_DIVTMP; omega)
      (by decide) (by decide) (hs7_gc.symm ▸ hP_pos) (by omega) hpcgc hx1gc
      (by rw [hrgc .x10 (by decide), hrg8 .x10 (by decide), hrg7 .x10 (by decide), hrg6 .x10 (by decide), hrg5 .x10 (by decide), hrg4 .x10 (by decide), hrg3 .x10 (by decide), hrg2 .x10 (by decide), hx10_g1]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrgc .x11 (by decide), hrg8 .x11 (by decide), hrg7 .x11 (by decide), hrg6 .x11 (by decide), hrg5 .x11 (by decide), hrg4 .x11 (by decide), hrg3 .x11 (by decide), hx11_g2]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrgc .x12 (by decide), hrg8 .x12 (by decide), hrg7 .x12 (by decide), hrg6 .x12 (by decide), hrg5 .x12 (by decide), hrg4 .x12 (by decide), hx12_g3]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrgc .x13 (by decide), hrg8 .x13 (by decide), hrg7 .x13 (by decide), hrg6 .x13 (by decide), hrg5 .x13 (by decide), hx13_g4]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrgc .x14 (by decide), hrg8 .x14 (by decide), hrg7 .x14 (by decide), hrg6 .x14 (by decide), hx14_g5]; decide)
      (by rw [hrgc .x15 (by decide), hx15_g8])
  rw [hs6_gc, hs7_gc] at hvalm6
  have hreg_m6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m6.getReg r = u10.getReg r := fun r hcs h1 =>
    (hregm6 r hcs).trans (hreg_gc r hcs h1)
  -- Step 7 (52..56): biMulS(slot 10, slot 8, slot 7, 7) -> q_p * p
  obtain ⟨k1, rk1, hpck1, hmk1, hx10_k1, hrk1⟩ := step_addi_nat_ex (regions := regions) (off := 1120) (fetch_of_slice hslice (k := 52) (hfl 52 (by decide)) hpcm6) hpcm6 (by decide) (by rw [hreg_m6 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨k2, rk2, hpck2, hmk2, hx11_k2, hrk2⟩ := step_addi_nat_ex (regions := regions) (off := 896) (fetch_of_slice hslice (k := 53) (hfl 53 (by decide)) hpck1) hpck1 (by decide) (by rw [hrk1 .x19 (by decide), hreg_m6 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨k3, rk3, hpck3, hmk3, hx12_k3, hrk3⟩ := step_addi_nat_ex (regions := regions) (off := 784) (fetch_of_slice hslice (k := 54) (hfl 54 (by decide)) hpck2) hpck2 (by decide) (by rw [hrk2 .x19 (by decide), hrk1 .x19 (by decide), hreg_m6 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨k4, rk4, hpck4, hmk4, hx13_k4, hrk4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 55) (hfl 55 (by decide)) hpck3) hpck3 (by decide)
  obtain ⟨kc, rjkc, hpckc, hmkc, hx1kc, hrkc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 56) (hfl 56 (by decide)) hpck4) hpck4 (pcAt_jl_small (by omega) hB.hbMulS) (by decide)
  have hmkc_6 : kc.mem = m6.mem := hmkc.trans (hmk4.trans (hmk3.trans (hmk2.trans hmk1)))
  have hreg_kc : ∀ r, IsCalleeSaved r → r ≠ .x1 → kc.getReg r = u10.getReg r := fun r hcs h1 => by
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrkc r h1).trans ((hrk4 r h13).trans ((hrk3 r h12).trans ((hrk2 r h11).trans ((hrk1 r h10).trans (hreg_m6 r hcs h1)))))
  obtain ⟨m7, rm7, hpcm7, hregm7, hmemm7, hvalm7⟩ :=
    biMulS_spec hB.hMulS (hsl14 10 (by decide)) (hsl7 8 (by decide)).toRead (hsl7 7 (by decide)).toRead
      (by right; unfold fpSlotAddr; omega) (by right; unfold fpSlotAddr; omega)
      (by decide) (by decide) (by omega) hpckc hx1kc
      (by rw [hrkc .x10 (by decide), hrk4 .x10 (by decide), hrk3 .x10 (by decide), hrk2 .x10 (by decide), hx10_k1]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrkc .x11 (by decide), hrk4 .x11 (by decide), hrk3 .x11 (by decide), hx11_k2]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrkc .x12 (by decide), hrk4 .x12 (by decide), hx12_k3]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrkc .x13 (by decide), hx13_k4]; decide)
  have hs8_kc : getS kc (fpSlotAddr sb 8) 7 = (PI - Q * PJ) / P := by rw [← hvalm6]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmkc_6]
  have hs7_kc : getS kc (fpSlotAddr sb 7) 7 = P := by
    rw [← hs7_gc]; apply getS_congr; intro w hw
    have : rdW kc (fpSlotAddr sb 7 + 8 * w) = rdW m6 (fpSlotAddr sb 7 + 8 * w) := by unfold rdW MachineState.getMem; rw [hmkc_6]
    rw [this, hmemm6 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr; omega) (by unfold fpSlotAddr; omega) (by unfold fpSlotAddr OFF_FP_TB OFF_DIVTMP; omega)]
  rw [hs8_kc, hs7_kc] at hvalm7
  have hs10_val : getS m7 (fpSlotAddr sb 10) 7 = ((PI - Q * PJ) / P) * P :=
    (getS_trunc_eq (by decide) (by decide) (fun _ _ => rfl) (hvalm7.symm ▸ hqp_prod_fit.1) (hvalm7.symm ▸ hqp_prod_fit.2)).trans hvalm7
  have hreg_m7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m7.getReg r = u10.getReg r := fun r hcs h1 =>
    (hregm7 r (psi_cs_mulPres hcs)).trans (hreg_kc r hcs h1)
  -- Step 8 (57..61): biSub(slot 6, slot 6, slot 10, 7) -> diff mod p
  obtain ⟨l1, rl1, hpcl1, hml1, hx10_l1, hrl1⟩ := step_addi_nat_ex (regions := regions) (off := 672) (fetch_of_slice hslice (k := 57) (hfl 57 (by decide)) hpcm7) hpcm7 (by decide) (by rw [hreg_m7 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨l2, rl2, hpcl2, hml2, hx11_l2, hrl2⟩ := step_addi_nat_ex (regions := regions) (off := 672) (fetch_of_slice hslice (k := 58) (hfl 58 (by decide)) hpcl1) hpcl1 (by decide) (by rw [hrl1 .x19 (by decide), hreg_m7 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨l3, rl3, hpcl3, hml3, hx12_l3, hrl3⟩ := step_addi_nat_ex (regions := regions) (off := 1120) (fetch_of_slice hslice (k := 59) (hfl 59 (by decide)) hpcl2) hpcl2 (by decide) (by rw [hrl2 .x19 (by decide), hrl1 .x19 (by decide), hreg_m7 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨l4, rl4, hpcl4, hml4, hx13_l4, hrl4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 60) (hfl 60 (by decide)) hpcl3) hpcl3 (by decide)
  obtain ⟨lc, rjlc, hpclc, hmlc, hx1lc, hrlc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 61) (hfl 61 (by decide)) hpcl4) hpcl4 (pcAt_jl_small (by omega) hB.hbSub) (by decide)
  have hmlc_7 : lc.mem = m7.mem := hmlc.trans (hml4.trans (hml3.trans (hml2.trans hml1)))
  have hreg_lc : ∀ r, IsCalleeSaved r → r ≠ .x1 → lc.getReg r = u10.getReg r := fun r hcs h1 => by
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrlc r h1).trans ((hrl4 r h13).trans ((hrl3 r h12).trans ((hrl2 r h11).trans ((hrl1 r h10).trans (hreg_m7 r hcs h1)))))
  obtain ⟨m8, rm8, hpcm8, hregm8, hmemm8, _, hsub8⟩ :=
    biSub_spec hB.hSub (hsl7 6 (by decide)) (hsl7 6 (by decide)).toRead (hsl7 10 (by decide)).toRead
      (Or.inl rfl) (by right; left; unfold fpSlotAddr; omega)
      (by decide) (by omega) hpclc hx1lc
      (by rw [hrlc .x10 (by decide), hrl4 .x10 (by decide), hrl3 .x10 (by decide), hrl2 .x10 (by decide), hx10_l1]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrlc .x11 (by decide), hrl4 .x11 (by decide), hrl3 .x11 (by decide), hx11_l2]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrlc .x12 (by decide), hrl4 .x12 (by decide), hx12_l3]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrlc .x13 (by decide), hx13_l4]; decide)
  have hs6_lc : getS lc (fpSlotAddr sb 6) 7 = PI - Q * PJ := by
    rw [← hs6_gc]; apply getS_congr; intro w hw
    have : rdW lc (fpSlotAddr sb 6 + 8 * w) = rdW m7 (fpSlotAddr sb 6 + 8 * w) := by unfold rdW MachineState.getMem; rw [hmlc_7]
    rw [this, hmemm7 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr; omega)]
    have : rdW kc (fpSlotAddr sb 6 + 8 * w) = rdW m6 (fpSlotAddr sb 6 + 8 * w) := by unfold rdW MachineState.getMem; rw [hmkc_6]
    rw [this, hmemm6 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr; omega) (by unfold fpSlotAddr; omega) (by unfold fpSlotAddr OFF_FP_TB OFF_DIVTMP; omega)]
  have hs10_lc : getS lc (fpSlotAddr sb 10) 7 = ((PI - Q * PJ) / P) * P := by rw [← hs10_val]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmlc_7]
  have hmod_val : getS m8 (fpSlotAddr sb 6) 7 = (PI - Q * PJ) % P := by
    have hdm := Int.mul_ediv_add_emod (PI - Q * PJ) P
    have hm0 := Int.emod_nonneg (PI - Q * PJ) hP_pos.ne'
    have hml := Int.emod_lt_of_pos (PI - Q * PJ) hP_pos
    have hsub_eq : (PI - Q * PJ) - ((PI - Q * PJ) / P) * P = (PI - Q * PJ) % P := by linarith
    have h144_447 : B144 < B447 := pow_lt_pow_right₀ (by decide) (by decide)
    have h := getS_sub_of_biSub (by decide) hsub8
      (by rw [hs6_lc, hs10_lc, hsub_eq, show 64 * 7 - 1 = 447 by decide]; exact (neg_nonpos.mpr hpos447.le).trans hm0)
      (by rw [hs6_lc, hs10_lc, hsub_eq, show 64 * 7 - 1 = 447 by decide]; exact hml.trans (hP_lt.trans h144_447))
    rw [h, hs6_lc, hs10_lc, hsub_eq]
  have hmod_u4 : getU m8 (fpSlotAddr sb 6) 4 = ((PI - Q * PJ) % P).toNat := by
    have hm0 := Int.emod_nonneg (PI - Q * PJ) hP_pos.ne'
    have hml := Int.emod_lt_of_pos (PI - Q * PJ) hP_pos
    have htop7 : (rdW m8 (fpSlotAddr sb 6 + 8 * 6)).toNat < 2 ^ 63 := by
      by_contra hge
      have h1 := getS_eq_getU_sub_sign m8 (fpSlotAddr sb 6) 7 (by decide)
      rw [show 7 - 1 = 6 by decide, show 64 * 7 = 448 by decide, ite_eq_right hge, hmod_val] at h1
      have hlt : (getU m8 (fpSlotAddr sb 6) 7 : Int) < (2 : Int) ^ 448 := by
        have := getU_lt m8 (fpSlotAddr sb 6) 7
        rw [show 64 * 7 = 448 by decide] at this; exact_mod_cast this
      exact not_lt.mpr hm0 (h1 ▸ sub_neg.mpr hlt)
    have hu7 : getU m8 (fpSlotAddr sb 6) 7 = ((PI - Q * PJ) % P).toNat := by
      have h1 := getS_eq_getU_sub_sign m8 (fpSlotAddr sb 6) 7 (by decide)
      rw [show 7 - 1 = 6 by decide, ite_eq_left htop7, Int.sub_zero, hmod_val] at h1
      have : ((getU m8 (fpSlotAddr sb 6) 7 : Int)) = (((PI - Q * PJ) % P).toNat : Int) := by
        rw [← h1, Int.toNat_of_nonneg hm0]
      exact Int.ofNat.inj this
    have hsp := getU_split_at m8 (fpSlotAddr sb 6) 7 4 (by decide)
    rw [show 7 - 4 = 3 by decide, show 64 * 4 = 256 by decide, hu7] at hsp
    have hlt256 : ((PI - Q * PJ) % P).toNat < 2 ^ 256 := by
      have h144_256 : (2 : Int) ^ 144 < (2 : Int) ^ 256 := pow_lt_pow_right₀ (by decide) (by decide)
      have : ((((PI - Q * PJ) % P).toNat : Int)) < (2 ^ 256 : Nat) := by
        rw [Int.toNat_of_nonneg hm0]; push_cast; linarith
      exact Int.ofNat_lt.mp this
    have hhi0 : getU m8 (fpSlotAddr sb 6 + 8 * 4) 3 = 0 := by
      by_contra hne
      have : 2 ^ 256 ≤ getU m8 (fpSlotAddr sb 6 + 8 * 4) 3 * 2 ^ 256 := Nat.le_mul_of_pos_left _ (by omega)
      linarith
    rw [hhi0, Nat.zero_mul, Nat.add_zero] at hsp; exact hsp.symm
  have hreg_m8 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m8.getReg r = u10.getReg r := fun r hcs h1 =>
    (hregm8 r hcs).trans (hreg_lc r hcs h1)
  -- Step 9 (62..65): biCopy(psi[i], slot 6, 4)
  obtain ⟨n1, rn1, hpcn1, hmn1, hx10_n1, hrn1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 62) (hfl 62 (by decide)) hpcm8) hpcm8 (by decide)
  obtain ⟨n2, rn2, hpcn2, hmn2, hx11_n2, hrn2⟩ := step_addi_nat_ex (regions := regions) (off := 672) (fetch_of_slice hslice (k := 63) (hfl 63 (by decide)) hpcn1) hpcn1 (by decide) (by rw [hrn1 .x19 (by decide), hreg_m8 .x19 (by decide) (by decide), hx19_10]) (by decide)
  obtain ⟨n3, rn3, hpcn3, hmn3, hx12_n3, hrn3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 64) (hfl 64 (by decide)) hpcn2) hpcn2 (by decide)
  obtain ⟨nc, rjnc, hpcnc, hmnc, hx1nc, hrnc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 65) (hfl 65 (by decide)) hpcn3) hpcn3 (pcAt_jl_small (by omega) hB.hbCopy) (by decide)
  have hmnc_8 : nc.mem = m8.mem := hmnc.trans (hmn3.trans (hmn2.trans hmn1))
  have hreg_nc : ∀ r, IsCalleeSaved r → r ≠ .x1 → nc.getReg r = u10.getReg r := fun r hcs h1 => by
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrnc r h1).trans ((hrn3 r h12).trans ((hrn2 r h11).trans ((hrn1 r h10).trans (hreg_m8 r hcs h1))))
  have hsl4_6 : BufOk regions image (fpSlotAddr sb 6) 4 false := by
    have h := (mem.fpSlot_ok (idx := 6) (by decide)).toRead.sub (off := 0) (n := 4) (by decide)
    simpa only [Nat.mul_zero, Nat.add_zero] using h
  obtain ⟨e0, rcp, hpce0, hrege0, hmeme0, hcp⟩ :=
    biCopy_spec hB.hCopy (mem.psiEntry_ok hi) hsl4_6
      (by right; right; unfold fpSlotAddr psiEntryAddr OFF_FP_TB OFF_PSI_ARR; omega)
      (by decide) (by omega) hpcnc hx1nc
      (by rw [hrnc .x10 (by decide), hrn3 .x10 (by decide), hrn2 .x10 (by decide), hx10_n1, hreg_m8 .x21 (by decide) (by decide), hx21_10])
      (by rw [hrnc .x11 (by decide), hrn3 .x11 (by decide), hx11_n2]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrnc .x12 (by decide), hx12_n3]; decide)
  have hme_e0_s6 : ∀ a, a < 2 ^ 64 →
      (a + 8 ≤ sb + OFF_DIVTMP + 96 ∨ sb + OFF_DIVTMP + 192 ≤ a) →
      (a + 8 ≤ fpSlotAddr sb 3 ∨ fpSlotAddr sb 12 ≤ a) →
      (a < psiEntryAddr sb i ∨ psiEntryAddr sb i + 32 ≤ a) → rdW e0 a = rdW s6 a := fun a ha hdt hsl hpi => by
    rw [hmeme0 a ha (by omega)]
    have : rdW nc a = rdW m8 a := by unfold rdW MachineState.getMem; rw [hmnc_8]
    rw [this, hmemm8 a ha (by unfold fpSlotAddr at *; omega)]
    have : rdW lc a = rdW m7 a := by unfold rdW MachineState.getMem; rw [hmlc_7]
    rw [this, hmemm7 a ha (by unfold fpSlotAddr at *; omega)]
    have : rdW kc a = rdW m6 a := by unfold rdW MachineState.getMem; rw [hmkc_6]
    rw [this, hmemm6 a ha (by unfold fpSlotAddr at *; omega) (by unfold fpSlotAddr at *; omega) (by omega)]
    have : rdW gc a = rdW m5 a := by unfold rdW MachineState.getMem; rw [hmgc_5]
    rw [this]; exact hme_m5_s6 a ha (by unfold fpSlotAddr at *; omega)
  -- Epilogue 66..74
  obtain ⟨e1, re1, hpce1, hme1, hx5_e1, hre1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 66) (hfl 66 (by decide)) hpce0) hpce0 (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx5_e2, hre2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 67) (hfl 67 (by decide)) hpce1) hpce1 (by decide)
  have h5_e2 : e2.getReg .x5 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := by
    rw [hx5_e2, hre1 .x18 (by decide), hrege0 .x18 (by decide), hreg_nc .x18 (by decide) (by decide), hx18_10, hx5_e1, psi_lui_0B0, bv64_add]
  obtain ⟨e3, re3, hpce3, hme3, hx1_e3, hre3⟩ := step_ld_buf_ex (regions := regions) (i := 32) (fetch_of_slice hslice (k := 68) (hfl 68 (by decide)) hpce2) hpce2 hdt_buf.toRead (by decide) (by rw [h5_e2]; exact ha_dt 256 (by decide) (by decide) (by decide)) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx22_e4, hre4⟩ := step_ld_buf_ex (regions := regions) (i := 37) (fetch_of_slice hslice (k := 69) (hfl 69 (by decide)) hpce3) hpce3 hdt_buf.toRead (by decide) (by rw [hre3 .x5 (by decide), h5_e2]; exact ha_dt 296 (by decide) (by decide) (by decide)) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx21_e5, hre5⟩ := step_ld_buf_ex (regions := regions) (i := 36) (fetch_of_slice hslice (k := 70) (hfl 70 (by decide)) hpce4) hpce4 hdt_buf.toRead (by decide) (by rw [hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 288 (by decide) (by decide) (by decide)) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx20_e6, hre6⟩ := step_ld_buf_ex (regions := regions) (i := 35) (fetch_of_slice hslice (k := 71) (hfl 71 (by decide)) hpce5) hpce5 hdt_buf.toRead (by decide) (by rw [hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 280 (by decide) (by decide) (by decide)) (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx19_e7, hre7⟩ := step_ld_buf_ex (regions := regions) (i := 34) (fetch_of_slice hslice (k := 72) (hfl 72 (by decide)) hpce6) hpce6 hdt_buf.toRead (by decide) (by rw [hre6 .x5 (by decide), hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 272 (by decide) (by decide) (by decide)) (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx18_e8, hre8⟩ := step_ld_buf_ex (regions := regions) (i := 33) (fetch_of_slice hslice (k := 73) (hfl 73 (by decide)) hpce7) hpce7 hdt_buf.toRead (by decide) (by rw [hre7 .x5 (by decide), hre6 .x5 (by decide), hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 264 (by decide) (by decide) (by decide)) (by decide)
  have hdt_pres : ∀ off, 256 ≤ off → off < 304 → rdW e0 (sb + OFF_DIVTMP + off) = rdW s6 (sb + OFF_DIVTMP + off) := fun off hlo hhi =>
    hme_e0_s6 _ (by unfold OFF_DIVTMP; omega) (by omega) (by unfold fpSlotAddr OFF_FP_TB OFF_DIVTMP; omega) (by unfold psiEntryAddr OFF_PSI_ARR OFF_DIVTMP; omega)
  have hx1_e8 : e8.getReg .x1 = pcAt ret := by
    rw [hre8 .x1 (by decide), hre7 .x1 (by decide), hre6 .x1 (by decide), hre5 .x1 (by decide), hre4 .x1 (by decide), hx1_e3]
    have : rdW e2 (sb + OFF_DIVTMP + 8 * 32) = rdW e0 (sb + OFF_DIVTMP + 256) := by unfold rdW MachineState.getMem; rw [hme2, hme1]
    rw [this, hdt_pres 256 (by decide) (by decide), hsave_s6.1, hra]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 74) (hfl 74 (by decide)) hpce8) hpce8 hx1_e8 hret
  have hmf_e0 : sf.mem = e0.mem := hmf.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))
  have rd_e0 : ∀ st : State, st.mem = e0.mem → ∀ a, rdW st a = rdW e0 a := fun _ hm a => by unfold rdW MachineState.getMem; rw [hm]
  have rpro := (((((((rp0.thenDo rp1).thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)
  have rset := (((((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9).thenDo ru10)
  have rA := (((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo rjac
  have rB := (((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rjbc
  have rC := (((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rjcc
  have rD := (((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rjdc
  have rF := (((rf1.thenDo rf2).thenDo rf3).thenDo rf4).thenDo rjfc
  have rG := (((((((rg1.thenDo rg2).thenDo rg3).thenDo rg4).thenDo rg5).thenDo rg6).thenDo rg7).thenDo rg8).thenDo rjgc
  have rK := (((rk1.thenDo rk2).thenDo rk3).thenDo rk4).thenDo rjkc
  have rL := (((rl1.thenDo rl2).thenDo rl3).thenDo rl4).thenDo rjlc
  have rN := ((rn1.thenDo rn2).thenDo rn3).thenDo rjnc
  have rE := (((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo rf
  have rtot :=
    ((((((((((((((((((GuardedRunsLe.of_exact (rpro.thenDo rset)).thenDo (GuardedRunsLe.of_exact rA)).thenDo (GuardedRunsLe.of_exact rm1)).thenDo
      (GuardedRunsLe.of_exact rB)).thenDo rm2).thenDo (GuardedRunsLe.of_exact rC)).thenDo (GuardedRunsLe.of_exact rm3)).thenDo
      (GuardedRunsLe.of_exact rD)).thenDo rm4).thenDo (GuardedRunsLe.of_exact rF)).thenDo (GuardedRunsLe.of_exact rm5)).thenDo
      (GuardedRunsLe.of_exact rG)).thenDo rm6).thenDo (GuardedRunsLe.of_exact rK)).thenDo rm7).thenDo
      (GuardedRunsLe.of_exact rL)).thenDo rm8).thenDo (GuardedRunsLe.of_exact rN)).thenDo rcp |>.thenDo (GuardedRunsLe.of_exact rE)
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf,
    fun a ha hnot => by
      rw [rd_e0 sf hmf_e0 a, hme_e0_s6 a ha (by unfold PsiSubMod at hnot; omega) (by unfold PsiSubMod at hnot; omega) (by unfold PsiSubMod at hnot; omega)]
      exact hme_s6 a ha (by unfold PsiSubMod at hnot; omega),
    fun r hcs => by
      by_cases h1 : r = .x1
      · subst h1; rw [hrf .x1, hx1_e8, hra]
      · by_cases h18 : r = .x18
        · subst h18; rw [hrf .x18, hx18_e8, rd_e0 e7 (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))),
            show sb + OFF_DIVTMP + 8 * 33 = sb + OFF_DIVTMP + 264 by omega, hdt_pres 264 (by decide) (by decide), hsave_s6.2.1]
        · by_cases h19 : r = .x19
          · subst h19; rw [hrf .x19, hre8 .x19 (by decide), hx19_e7, rd_e0 e6 (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))),
              show sb + OFF_DIVTMP + 8 * 34 = sb + OFF_DIVTMP + 272 by omega, hdt_pres 272 (by decide) (by decide), hsave_s6.2.2.1]
          · by_cases h20 : r = .x20
            · subst h20; rw [hrf .x20, hre8 .x20 (by decide), hre7 .x20 (by decide), hx20_e6, rd_e0 e5 (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))),
                show sb + OFF_DIVTMP + 8 * 35 = sb + OFF_DIVTMP + 280 by omega, hdt_pres 280 (by decide) (by decide), hsave_s6.2.2.2.1]
            · by_cases h21 : r = .x21
              · subst h21; rw [hrf .x21, hre8 .x21 (by decide), hre7 .x21 (by decide), hre6 .x21 (by decide), hx21_e5, rd_e0 e4 (hme4.trans (hme3.trans (hme2.trans hme1))),
                  show sb + OFF_DIVTMP + 8 * 36 = sb + OFF_DIVTMP + 288 by omega, hdt_pres 288 (by decide) (by decide), hsave_s6.2.2.2.2.1]
              · by_cases h22 : r = .x22
                · subst h22; rw [hrf .x22, hre8 .x22 (by decide), hre7 .x22 (by decide), hre6 .x22 (by decide), hre5 .x22 (by decide), hx22_e4, rd_e0 e3 (hme3.trans (hme2.trans hme1)),
                    show sb + OFF_DIVTMP + 8 * 37 = sb + OFF_DIVTMP + 296 by omega, hdt_pres 296 (by decide) (by decide), hsave_s6.2.2.2.2.2]
                · exact (hrf r).trans ((hre8 r h18).trans ((hre7 r h19).trans ((hre6 r h20).trans
                    ((hre5 r h21).trans ((hre4 r h22).trans ((hre3 r h1).trans ((hre2 r (psi_cs_notTemp hcs).1).trans
                      ((hre1 r (psi_cs_notTemp hcs).1).trans ((hrege0 r (psi_cs_notTemp hcs)).trans
                        ((hreg_nc r hcs h1).trans (hreg_u10_cs r hcs h1 h18 h19 h20 h21 h22))))))))))),
    by
      rw [← hmod_u4]; apply getU_congr_ptr; intro w hw
      rw [rd_e0 sf hmf_e0 _, hcp w hw]; unfold rdW MachineState.getMem; rw [hmnc_8]⟩

end Submission.Step0
