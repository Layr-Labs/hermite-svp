import Submission.Step0.GenFPCholSub

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

private theorem chol_sll5_nat {a : Nat} (hlt : a * 32 < 2 ^ 64) :
    BitVec.ofNat 64 a <<< (5 : BitVec 6).toNat = BitVec.ofNat 64 (32 * a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega : a < 2 ^ 64),
      show (5 : BitVec 6).toNat = 5 from rfl, Nat.shiftLeft_eq,
      show 2 ^ 5 = 32 from rfl, Nat.mod_eq_of_lt hlt, bv64_toNat_eq (by omega), Nat.mul_comm]

-- =====================================================================
-- Section 4: Headline `fpCholRow_spec` Theorem
-- =====================================================================

/-- **Headline Verified 384-bit Shifted Cholesky Row Specification (`fpCholRow_spec`):**
Computes exact `R_row[0..i+mode-1] = fpCholRShift G MU D i` and `MU_row[0..i-1] = fpCholMUShift G MU D i`
for BOTH Step 0 (`sh2 = 0`) and Step 1 (`sh2 = 2 * s_p ≤ 384`), rectangular `m × k` bases (`1 ≤ k ≤ 65`),
preserving ALL `IsCalleeSaved` and writing ONLY inside `CholMod sb`, in `≤ 4000000 * (i + mode) + 100` cycles! -/
theorem fpCholRow_spec {regions : MemoryRegions} {image : Image}
    {myBase bGram sb k i mode sh2 ret : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (fpCholRowCode myBase B bGram))
    (hGram : SliceAt image bGram (fpGramShiftCode bGram B))
    (hB : B.SlicesOk image) (hmy : myBase + 127 < 2 ^ 17) (hbGram : bGram + 60 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hi : i < 65) (hmode : mode ≤ 1) (him : i + mode ≤ 65) (hsh2 : sh2 ≤ 384)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (G : Nat → Nat → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (hG_eq : ∀ j < i + mode, G i j =
      rowGram4 s0 (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ (384 - sh2))
    (hMU_eq : ∀ a < i, ∀ b < a, getS s0 (muTriAddr sb a b) 7 = MU a b)
    (hD_eq : ∀ j < i, getS s0 (dEntryAddr sb j) 14 = D j)
    (hD_pos : ∀ j < i, 0 < D j)
    (hG_fit : ∀ j < i + mode, -(2 ^ 895 : Int) ≤ G i j ∧ G i j < 2 ^ 895)
    (hTerm_fit : ∀ j < i + mode, ∀ l < j,
      let fac := if j < i then MU j l else fpCholMUShift G MU D i l;
      let trm := (fac * fpCholRShift G MU D i l) / (2 : Int) ^ FP_P;
      -(2 ^ 895 : Int) ≤ trm ∧ trm < 2 ^ 895)
    (hPart_fit : ∀ j < i + mode, ∀ l ≤ j,
      -(2 ^ 895 : Int) ≤ fpCholPart G MU D i j l ∧ fpCholPart G MU D i j l < 2 ^ 895)
    (hMU_fit : ∀ j < i,
      -(2 ^ 895 : Int) ≤ fpCholMUShift G MU D i j ∧ fpCholMUShift G MU D i j < 2 ^ 895)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 i)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 mode)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 sh2) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (4000000 * (i + mode) + 100) (4000000 * (i + mode) + 100) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (CholMod sb) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      (∀ j < i + mode, getS sf (rRowAddr sb j) 14 = fpCholRShift G MU D i j) ∧
      (∀ j < i, getS sf (muRowAddr sb j) 14 = fpCholMUShift G MU D i j) := by
  have hpc0 : s0.pc = pcAt (myBase + 0) := hpc
  have hw_buf : BufOk regions image (sb + OFF_DIVTMP) 240 true := by
    have h := mem.sub_bufOk (byteOff := OFF_DIVTMP) (words := 240)
      (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
    exact h
  have hsb_lt := mem.hsb_lt
  -- Prologue 0..12: compute w = sb + OFF_DIVTMP and save ra, x18..x27
  obtain ⟨p0, rp0, hpcp0, hmp0, hx5_p0, hrp0⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by rw [fpCholRowCode_length]; decide) hpc0) hpc0 (by decide)
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by rw [fpCholRowCode_length]; decide) hpcp0) hpcp0 (by decide)
  have h5_p1 : p1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := by
    rw [hx5_p1, hrp0 .x10 (by decide), hx10, hx5_p0, lui_val_0B0, bv64_add]
  have hs_a : ∀ off : Nat, off ≤ 80 → off % 8 = 0 →
      BitVec.ofNat 64 (sb + OFF_DIVTMP) + signExtend12 (BitVec.ofNat 12 off) =
        BitVec.ofNat 64 (sb + OFF_DIVTMP + 8 * (off / 8)) := fun off ho ha => by
    have hse : signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 off := by
      have : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨
          off = 48 ∨ off = 56 ∨ off = 64 ∨ off = 72 ∨ off = 80 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hse, bv64_add, show 8 * (off / 8) = off by omega]
  obtain ⟨s1, r1, hpc1, hw1, hf1, hr1⟩ := step_sd_buf_ex (regions := regions) (i := 0)
    (fetch_of_slice hslice (k := 2) (by rw [fpCholRowCode_length]; decide) hpcp1) hpcp1 hw_buf (by decide) (by rw [h5_p1]; exact hs_a 0 (by decide) (by decide))
  obtain ⟨s2, r2, hpc2, hw2, hf2, hr2⟩ := step_sd_buf_ex (regions := regions) (i := 1)
    (fetch_of_slice hslice (k := 3) (by rw [fpCholRowCode_length]; decide) hpc1) hpc1 hw_buf (by decide) (by rw [hr1 .x5, h5_p1]; exact hs_a 8 (by decide) (by decide))
  obtain ⟨s3, r3, hpc3, hw3, hf3, hr3⟩ := step_sd_buf_ex (regions := regions) (i := 2)
    (fetch_of_slice hslice (k := 4) (by rw [fpCholRowCode_length]; decide) hpc2) hpc2 hw_buf (by decide) (by rw [hr2 .x5, hr1 .x5, h5_p1]; exact hs_a 16 (by decide) (by decide))
  obtain ⟨s4, r4, hpc4, hw4, hf4, hr4⟩ := step_sd_buf_ex (regions := regions) (i := 3)
    (fetch_of_slice hslice (k := 5) (by rw [fpCholRowCode_length]; decide) hpc3) hpc3 hw_buf (by decide)
    (by rw [hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact hs_a 24 (by decide) (by decide))
  obtain ⟨s5, r5, hpc5, hw5, hf5, hr5⟩ := step_sd_buf_ex (regions := regions) (i := 4)
    (fetch_of_slice hslice (k := 6) (by rw [fpCholRowCode_length]; decide) hpc4) hpc4 hw_buf (by decide)
    (by rw [hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact hs_a 32 (by decide) (by decide))
  obtain ⟨s6, r6, hpc6, hw6, hf6, hr6⟩ := step_sd_buf_ex (regions := regions) (i := 5)
    (fetch_of_slice hslice (k := 7) (by rw [fpCholRowCode_length]; decide) hpc5) hpc5 hw_buf (by decide)
    (by rw [hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact hs_a 40 (by decide) (by decide))
  obtain ⟨s7, r7, hpc7, hw7, hf7, hr7⟩ := step_sd_buf_ex (regions := regions) (i := 6)
    (fetch_of_slice hslice (k := 8) (by rw [fpCholRowCode_length]; decide) hpc6) hpc6 hw_buf (by decide)
    (by rw [hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact hs_a 48 (by decide) (by decide))
  obtain ⟨s8, r8, hpc8, hw8, hf8, hr8⟩ := step_sd_buf_ex (regions := regions) (i := 7)
    (fetch_of_slice hslice (k := 9) (by rw [fpCholRowCode_length]; decide) hpc7) hpc7 hw_buf (by decide)
    (by rw [hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact hs_a 56 (by decide) (by decide))
  obtain ⟨s9, r9, hpc9, hw9, hf9, hr9⟩ := step_sd_buf_ex (regions := regions) (i := 8)
    (fetch_of_slice hslice (k := 10) (by rw [fpCholRowCode_length]; decide) hpc8) hpc8 hw_buf (by decide)
    (by rw [hr8 .x5, hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact hs_a 64 (by decide) (by decide))
  obtain ⟨s10, r10, hpc10, hw10, hf10, hr10⟩ := step_sd_buf_ex (regions := regions) (i := 9)
    (fetch_of_slice hslice (k := 11) (by rw [fpCholRowCode_length]; decide) hpc9) hpc9 hw_buf (by decide)
    (by rw [hr9 .x5, hr8 .x5, hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact hs_a 72 (by decide) (by decide))
  obtain ⟨s11, r11, hpc11, hw11, hf11, hr11⟩ := step_sd_buf_ex (regions := regions) (i := 10)
    (fetch_of_slice hslice (k := 12) (by rw [fpCholRowCode_length]; decide) hpc10) hpc10 hw_buf (by decide)
    (by rw [hr10 .x5, hr9 .x5, hr8 .x5, hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact hs_a 80 (by decide) (by decide))
  have hr_s11 : ∀ r, s11.getReg r = p1.getReg r := fun r =>
    (hr11 r).trans ((hr10 r).trans ((hr9 r).trans ((hr8 r).trans ((hr7 r).trans
      ((hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r))))))))))
  have hr_p1_ne5 : ∀ r, r ≠ .x5 → p1.getReg r = s0.getReg r := fun r hr => (hrp1 r hr).trans (hrp0 r hr)
  -- Setup x18..x24, x27 (13..24)
  obtain ⟨q1, rq1, hpcq1, hmq1, hx18_q1, hrq1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by rw [fpCholRowCode_length]; decide) hpc11) hpc11 (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx19_q2, hrq2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by rw [fpCholRowCode_length]; decide) hpcq1) hpcq1 (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx20_q3, hrq3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by rw [fpCholRowCode_length]; decide) hpcq2) hpcq2 (by decide)
  obtain ⟨q4, rq4, hpcq4, hmq4, hx21_q4, hrq4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by rw [fpCholRowCode_length]; decide) hpcq3) hpcq3 (by decide)
  obtain ⟨q5, rq5, hpcq5, hmq5, hx22_q5, hrq5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by rw [fpCholRowCode_length]; decide) hpcq4) hpcq4 (by decide)
  obtain ⟨q6, rq6, hpcq6, hmq6, hx23_q6, hrq6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by rw [fpCholRowCode_length]; decide) hpcq5) hpcq5 (by decide)
  obtain ⟨q7, rq7, hpcq7, hmq7, hx5_q7, hrq7⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by rw [fpCholRowCode_length]; decide) hpcq6) hpcq6 (by decide)
  obtain ⟨q8, rq8, hpcq8, hmq8, hx5_q8, hrq8⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by rw [fpCholRowCode_length]; decide) hpcq7) hpcq7 (by decide)
  obtain ⟨q9, rq9, hpcq9, hmq9, hx6_q9, hrq9⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by rw [fpCholRowCode_length]; decide) hpcq8) hpcq8 (by decide)
  obtain ⟨q10, rq10, hpcq10, hmq10, hx6_q10, hrq10⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by rw [fpCholRowCode_length]; decide) hpcq9) hpcq9 (by decide)
  obtain ⟨q11, rq11, hpcq11, hmq11, hx27_q11, hrq11⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by rw [fpCholRowCode_length]; decide) hpcq10) hpcq10 (by decide)
  obtain ⟨q12, rq12, hpcq12, hmq12, hx24_q12, hrq12⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by rw [fpCholRowCode_length]; decide) hpcq11) hpcq11 (by decide)
  have hmq12 : q12.mem = s11.mem :=
    hmq12.trans (hmq11.trans (hmq10.trans (hmq9.trans (hmq8.trans (hmq7.trans
      (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1))))))))))
  have h18_q12 : q12.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) :=
    (hrq12 .x18 (by decide)).trans ((hrq11 .x18 (by decide)).trans ((hrq10 .x18 (by decide)).trans
      ((hrq9 .x18 (by decide)).trans ((hrq8 .x18 (by decide)).trans ((hrq7 .x18 (by decide)).trans
        ((hrq6 .x18 (by decide)).trans ((hrq5 .x18 (by decide)).trans ((hrq4 .x18 (by decide)).trans
          ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans (hx18_q1.trans ((hr_s11 .x5).trans h5_p1))))))))))))
  have h19_q12 : q12.getReg .x19 = BitVec.ofNat 64 sb :=
    (hrq12 .x19 (by decide)).trans ((hrq11 .x19 (by decide)).trans ((hrq10 .x19 (by decide)).trans
      ((hrq9 .x19 (by decide)).trans ((hrq8 .x19 (by decide)).trans ((hrq7 .x19 (by decide)).trans
        ((hrq6 .x19 (by decide)).trans ((hrq5 .x19 (by decide)).trans ((hrq4 .x19 (by decide)).trans
          ((hrq3 .x19 (by decide)).trans (hx19_q2.trans ((hrq1 .x10 (by decide)).trans
            ((hr_s11 .x10).trans ((hr_p1_ne5 .x10 (by decide)).trans hx10)))))))))))))
  have h20_q12 : q12.getReg .x20 = BitVec.ofNat 64 k :=
    (hrq12 .x20 (by decide)).trans ((hrq11 .x20 (by decide)).trans ((hrq10 .x20 (by decide)).trans
      ((hrq9 .x20 (by decide)).trans ((hrq8 .x20 (by decide)).trans ((hrq7 .x20 (by decide)).trans
        ((hrq6 .x20 (by decide)).trans ((hrq5 .x20 (by decide)).trans ((hrq4 .x20 (by decide)).trans
          (hx20_q3.trans ((hrq2 .x11 (by decide)).trans ((hrq1 .x11 (by decide)).trans
            ((hr_s11 .x11).trans ((hr_p1_ne5 .x11 (by decide)).trans hx11)))))))))))))
  have h21_q12 : q12.getReg .x21 = BitVec.ofNat 64 i :=
    (hrq12 .x21 (by decide)).trans ((hrq11 .x21 (by decide)).trans ((hrq10 .x21 (by decide)).trans
      ((hrq9 .x21 (by decide)).trans ((hrq8 .x21 (by decide)).trans ((hrq7 .x21 (by decide)).trans
        ((hrq6 .x21 (by decide)).trans ((hrq5 .x21 (by decide)).trans (hx21_q4.trans
          ((hrq3 .x12 (by decide)).trans ((hrq2 .x12 (by decide)).trans ((hrq1 .x12 (by decide)).trans
            ((hr_s11 .x12).trans ((hr_p1_ne5 .x12 (by decide)).trans hx12)))))))))))))
  have h22_q12 : q12.getReg .x22 = BitVec.ofNat 64 (i + mode) := by
    rw [hrq12 .x22 (by decide), hrq11 .x22 (by decide), hrq10 .x22 (by decide), hrq9 .x22 (by decide),
        hrq8 .x22 (by decide), hrq7 .x22 (by decide), hrq6 .x22 (by decide), hx22_q5,
        hrq4 .x12 (by decide), hrq3 .x12 (by decide), hrq2 .x12 (by decide), hrq1 .x12 (by decide),
        hr_s11 .x12, hr_p1_ne5 .x12 (by decide), hx12,
        hrq4 .x13 (by decide), hrq3 .x13 (by decide), hrq2 .x13 (by decide), hrq1 .x13 (by decide),
        hr_s11 .x13, hr_p1_ne5 .x13 (by decide), hx13, bv64_add]
  have h23_q12 : q12.getReg .x23 = BitVec.ofNat 64 sh2 :=
    (hrq12 .x23 (by decide)).trans ((hrq11 .x23 (by decide)).trans ((hrq10 .x23 (by decide)).trans
      ((hrq9 .x23 (by decide)).trans ((hrq8 .x23 (by decide)).trans ((hrq7 .x23 (by decide)).trans
        (hx23_q6.trans ((hrq5 .x14 (by decide)).trans ((hrq4 .x14 (by decide)).trans
          ((hrq3 .x14 (by decide)).trans ((hrq2 .x14 (by decide)).trans ((hrq1 .x14 (by decide)).trans
            ((hr_s11 .x14).trans ((hr_p1_ne5 .x14 (by decide)).trans hx14)))))))))))))
  have h27_q12 : q12.getReg .x27 = BitVec.ofNat 64 (bEntryAddr sb k i 0) := by
    have hmul_ik : i * k < 2 ^ 59 := by have : i * k ≤ 64 * 65 := Nat.mul_le_mul (by omega) hk65; omega
    have h5_q7 : q7.getReg .x5 = BitVec.ofNat 64 (i * k) := by
      rw [hx5_q7, hrq6 .x21 (by decide), hrq5 .x21 (by decide), hx21_q4, hrq3 .x12 (by decide),
          hrq2 .x12 (by decide), hrq1 .x12 (by decide), hr_s11 .x12, hr_p1_ne5 .x12 (by decide), hx12,
          hrq6 .x20 (by decide), hrq5 .x20 (by decide), hrq4 .x20 (by decide), hx20_q3,
          hrq2 .x11 (by decide), hrq1 .x11 (by decide), hr_s11 .x11, hr_p1_ne5 .x11 (by decide), hx11,
          ← BitVec.ofNat_mul]
    have h5_q8 : q8.getReg .x5 = BitVec.ofNat 64 (32 * (i * k)) := by
      rw [hx5_q8, h5_q7]; exact chol_sll5_nat (by omega)
    rw [hrq12 .x27 (by decide), hx27_q11, hx6_q10, hrq9 .x19 (by decide), hrq8 .x19 (by decide),
        hrq7 .x19 (by decide), hrq6 .x19 (by decide), hrq5 .x19 (by decide), hrq4 .x19 (by decide),
        hrq3 .x19 (by decide), hx19_q2, hrq1 .x10 (by decide), hr_s11 .x10, hr_p1_ne5 .x10 (by decide), hx10,
        hx6_q9, lui_val_001, bv64_add, hrq10 .x5 (by decide), hrq9 .x5 (by decide), h5_q8, bv64_add]
    unfold bEntryAddr; rw [Nat.add_zero]
  have h24_q12 : q12.getReg .x24 = BitVec.ofNat 64 0 := hx24_q12.trans sext12_zero
  -- Saved-frame preservation on q12
  have hmem_s11 : MemOnlyIn s0 s11 (sb + OFF_DIVTMP) (sb + OFF_DIVTMP + 88) := fun a ha hd => by
    rw [hf11 a ha (by omega), hf10 a ha (by omega), hf9 a ha (by omega), hf8 a ha (by omega),
        hf7 a ha (by omega), hf6 a ha (by omega), hf5 a ha (by omega), hf4 a ha (by omega),
        hf3 a ha (by omega), hf2 a ha (by omega), hf1 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hmp1, hmp0]
  have hmem_q12 : MemOnlyIn s0 q12 (sb + OFF_DIVTMP) (sb + OFF_DIVTMP + 88) := fun a ha hd => by
    have : rdW q12 a = rdW s11 a := by unfold rdW MachineState.getMem; rw [hmq12]
    rw [this]; exact hmem_s11 a ha hd
  -- Outer loop induction `j = 0 .. i + mode`
  have houter : ∀ j ≤ i + mode,
      ∃ sj : State, GuardedRunsLe regions image q12 sj (4000000 * j) (4000000 * j) ∧
        sj.pc = pcAt (myBase + 25) ∧
        (∀ a, a < 2 ^ 64 → ¬(InRange a (sb + OFF_R_ROW - 8) (sb + OFF_MU) ∨
            InRange a (sb + OFF_DIVTMP + 120) (sb + OFF_DIVTMP + 1920)) → rdW sj a = rdW q12 a) ∧
        sj.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) ∧
        sj.getReg .x19 = BitVec.ofNat 64 sb ∧ sj.getReg .x20 = BitVec.ofNat 64 k ∧
        sj.getReg .x21 = BitVec.ofNat 64 i ∧ sj.getReg .x22 = BitVec.ofNat 64 (i + mode) ∧
        sj.getReg .x23 = BitVec.ofNat 64 sh2 ∧ sj.getReg .x24 = BitVec.ofNat 64 j ∧
        sj.getReg .x27 = BitVec.ofNat 64 (bEntryAddr sb k i 0) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 →
          r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → r ≠ .x26 → r ≠ .x27 → sj.getReg r = s0.getReg r) ∧
        (∀ t < j, getS sj (rRowAddr sb t) 14 = fpCholRShift G MU D i t) ∧
        (∀ t < j, t < i → getS sj (muRowAddr sb t) 14 = fpCholMUShift G MU D i t) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨q12, GuardedRunsLe.zero _ _ _, hpcq12, fun _ _ _ => rfl,
        h18_q12, h19_q12, h20_q12, h21_q12, h22_q12, h23_q12, h24_q12, h27_q12,
        fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 =>
          (hrq12 r h24).trans ((hrq11 r h27).trans ((hrq10 r (cs_ne_temp hr h1).2.2.1).trans
            ((hrq9 r (cs_ne_temp hr h1).2.2.1).trans ((hrq8 r (cs_ne_temp hr h1).2.1).trans
              ((hrq7 r (cs_ne_temp hr h1).2.1).trans ((hrq6 r h23).trans ((hrq5 r h22).trans
                ((hrq4 r h21).trans ((hrq3 r h20).trans ((hrq2 r h19).trans ((hrq1 r h18).trans
                  ((hr_s11 r).trans (hr_p1_ne5 r (cs_ne_temp hr h1).2.1))))))))))))),
        fun _ ht => absurd ht (Nat.not_lt_zero _), fun _ ht _ => absurd ht (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj1
      obtain ⟨sj, rj, hpcsj, hmemsj, h18j, h19j, h20j, h21j, h22j, h23j, h24j, h27j, hcsj, hRj, hMUj⟩ := ih (by omega)
      have hlt_j : (sj.getReg .x24).toNat < (sj.getReg .x22).toNat := by
        rw [h24j, h22j, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      -- 25..41: compute rCur, rowJ and call fpGramShift
      obtain ⟨g0, rg0, hpcg0, hmg0, hrg0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by rw [fpCholRowCode_length]; decide) hpcsj) hpcsj hlt_j
      obtain ⟨g1, rg1, hpcg1, hmg1, hx5_g1, hrg1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by rw [fpCholRowCode_length]; decide) hpcg0) hpcg0 (by decide)
      obtain ⟨g2, rg2, hpcg2, hmg2, hx5_g2, hrg2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by rw [fpCholRowCode_length]; decide) hpcg1) hpcg1 (by decide)
      obtain ⟨g3, rg3, hpcg3, hmg3, hx6_g3, hrg3⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by rw [fpCholRowCode_length]; decide) hpcg2) hpcg2 (by decide)
      obtain ⟨g4, rg4, hpcg4, hmg4, hx6_g4, hrg4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by rw [fpCholRowCode_length]; decide) hpcg3) hpcg3 (by decide)
      obtain ⟨g5, rg5, hpcg5, hmg5, hx26_g5, hrg5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by rw [fpCholRowCode_length]; decide) hpcg4) hpcg4 (by decide)
      obtain ⟨g6, rg6, hpcg6, hmg6, hx5_g6, hrg6⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by rw [fpCholRowCode_length]; decide) hpcg5) hpcg5 (by decide)
      obtain ⟨g7, rg7, hpcg7, hmg7, hx5_g7, hrg7⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by rw [fpCholRowCode_length]; decide) hpcg6) hpcg6 (by decide)
      obtain ⟨g8, rg8, hpcg8, hmg8, hx6_g8, hrg8⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by rw [fpCholRowCode_length]; decide) hpcg7) hpcg7 (by decide)
      obtain ⟨g9, rg9, hpcg9, hmg9, hx6_g9, hrg9⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by rw [fpCholRowCode_length]; decide) hpcg8) hpcg8 (by decide)
      obtain ⟨g10, rg10, hpcg10, hmg10, hx12_g10, hrg10⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by rw [fpCholRowCode_length]; decide) hpcg9) hpcg9 (by decide)
      obtain ⟨g11, rg11, hpcg11, hmg11, hx10_g11, hrg11⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 36) (by rw [fpCholRowCode_length]; decide) hpcg10) hpcg10 (by decide)
      obtain ⟨g12, rg12, hpcg12, hmg12, hx11_g12, hrg12⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 37) (by rw [fpCholRowCode_length]; decide) hpcg11) hpcg11 (by decide)
      obtain ⟨g13, rg13, hpcg13, hmg13, hx13_g13, hrg13⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 38) (by rw [fpCholRowCode_length]; decide) hpcg12) hpcg12 (by decide)
      obtain ⟨g14, rg14, hpcg14, hmg14, hx14_g14, hrg14⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 39) (by rw [fpCholRowCode_length]; decide) hpcg13) hpcg13 (by decide)
      obtain ⟨g15, rg15, hpcg15, hmg15, hx15_g15, hrg15⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 40) (by rw [fpCholRowCode_length]; decide) hpcg14) hpcg14 (by decide)
      obtain ⟨g16, rg16, hpcg16, hmg16, hx1_g16, hrg16⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by rw [fpCholRowCode_length]; decide) hpcg15) hpcg15
        (chol_pcAt_jl_small (by omega) (by omega) (by omega)) (by decide)
      have hmg16 : g16.mem = sj.mem :=
        hmg16.trans (hmg15.trans (hmg14.trans (hmg13.trans (hmg12.trans (hmg11.trans (hmg10.trans (hmg9.trans
          (hmg8.trans (hmg7.trans (hmg6.trans (hmg5.trans (hmg4.trans (hmg3.trans (hmg2.trans (hmg1.trans hmg0)))))))))))))))
      have hcsg16 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x26 → g16.getReg r = sj.getReg r := fun r hr h1 h26 =>
        (hrg16 r (cs_ne_temp hr h1).1).trans ((hrg15 r (cs_ne_temp hr h1).2.2.2.2.2.2.2.2.2).trans
          ((hrg14 r (cs_ne_temp hr h1).2.2.2.2.2.2.2.2.1).trans ((hrg13 r (cs_ne_temp hr h1).2.2.2.2.2.2.2.1).trans
            ((hrg12 r (cs_ne_temp hr h1).2.2.2.2.2.1).trans ((hrg11 r (cs_ne_temp hr h1).2.2.2.2.1).trans
              ((hrg10 r (cs_ne_temp hr h1).2.2.2.2.2.2.1).trans ((hrg9 r (cs_ne_temp hr h1).2.2.1).trans
                ((hrg8 r (cs_ne_temp hr h1).2.2.1).trans ((hrg7 r (cs_ne_temp hr h1).2.1).trans
                  ((hrg6 r (cs_ne_temp hr h1).2.1).trans ((hrg5 r h26).trans ((hrg4 r (cs_ne_temp hr h1).2.2.1).trans
                    ((hrg3 r (cs_ne_temp hr h1).2.2.1).trans ((hrg2 r (cs_ne_temp hr h1).2.1).trans
                      ((hrg1 r (cs_ne_temp hr h1).2.1).trans (hrg0 r))))))))))))))))
      have h26_g5 : g5.getReg .x26 = BitVec.ofNat 64 (rRowAddr sb j) := by
        have h5_2 : g2.getReg .x5 = BitVec.ofNat 64 (112 * j) := by
          rw [hx5_g2, hrg1 .x24 (by decide), hrg0 .x24, h24j, hx5_g1,
              show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, ← BitVec.ofNat_mul, Nat.mul_comm]
        rw [hx26_g5, hx6_g4, hrg3 .x19 (by decide), hrg2 .x19 (by decide), hrg1 .x19 (by decide),
            hrg0 .x19, h19j, hx6_g3, lui_val_055, bv64_add, hrg4 .x5 (by decide), hrg3 .x5 (by decide), h5_2, bv64_add]
      have h26_g16 : g16.getReg .x26 = BitVec.ofNat 64 (rRowAddr sb j) :=
        (hrg16 .x26 (by decide)).trans ((hrg15 .x26 (by decide)).trans ((hrg14 .x26 (by decide)).trans
          ((hrg13 .x26 (by decide)).trans ((hrg12 .x26 (by decide)).trans ((hrg11 .x26 (by decide)).trans
            ((hrg10 .x26 (by decide)).trans ((hrg9 .x26 (by decide)).trans ((hrg8 .x26 (by decide)).trans
              ((hrg7 .x26 (by decide)).trans ((hrg6 .x26 (by decide)).trans h26_g5))))))))))
      have hrowA_buf : BufOk regions image (bEntryAddr sb k i 0) (4 * k) false := by
        have hmul : i * k + k ≤ 65 * 65 := by have : (i + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65; linarith
        have h := (mem.sub_bufOk (byteOff := OFF_PB0 + 32 * (i * k)) (words := 4 * k)
          (by unfold OFF_PB0; omega) (by unfold OFF_PB0 REGION_AB_BYTES; omega)).toRead
        rwa [show sb + (OFF_PB0 + 32 * (i * k)) = bEntryAddr sb k i 0 by unfold bEntryAddr; omega] at h
      have hrowB_buf : BufOk regions image (bEntryAddr sb k j 0) (4 * k) false := by
        have hmul : j * k + k ≤ 65 * 65 := by have : (j + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65; linarith
        have h := (mem.sub_bufOk (byteOff := OFF_PB0 + 32 * (j * k)) (words := 4 * k)
          (by unfold OFF_PB0; omega) (by unfold OFF_PB0 REGION_AB_BYTES; omega)).toRead
        rwa [show sb + (OFF_PB0 + 32 * (j * k)) = bEntryAddr sb k j 0 by unfold bEntryAddr; omega] at h
      have hgwork_buf : BufOk regions image (sb + OFF_DIVTMP + 128) 41 true := by
        have h := mem.sub_bufOk (byteOff := OFF_DIVTMP + 128) (words := 41)
          (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
        rwa [show sb + (OFF_DIVTMP + 128) = sb + OFF_DIVTMP + 128 by omega] at h
      have hgram_eq_g16 : rowGram4 g16 (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k =
          rowGram4 s0 (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k := by
        unfold rowGram4
        refine Finset.sum_congr rfl fun c hc => ?_
        have hc' : c < k := Finset.mem_range.mp hc
        have hba : getS g16 (bEntryAddr sb k i 0 + 32 * c) 4 = getS s0 (bEntryAddr sb k i 0 + 32 * c) 4 :=
          getS_congr fun t ht => by
            have ha_lt : bEntryAddr sb k i 0 + 32 * c + 8 * t < 2 ^ 64 := by
              have := hrowA_buf.lt_pow64; omega
            have hbound : bEntryAddr sb k i 0 + 32 * c + 8 * t < sb + OFF_B_ORIG := by
              unfold bEntryAddr OFF_PB0 OFF_B_ORIG; have : i * k + c < 65 * 65 := by nlinarith
              omega
            have : rdW g16 (bEntryAddr sb k i 0 + 32 * c + 8 * t) = rdW sj (bEntryAddr sb k i 0 + 32 * c + 8 * t) := by
              unfold rdW MachineState.getMem; rw [hmg16]
            rw [this, hmemsj _ ha_lt (by unfold InRange OFF_R_ROW OFF_MU OFF_DIVTMP OFF_B_ORIG at *; omega),
                hmem_q12 _ ha_lt (by unfold OFF_DIVTMP OFF_B_ORIG at *; omega)]
        have hbb : getS g16 (bEntryAddr sb k j 0 + 32 * c) 4 = getS s0 (bEntryAddr sb k j 0 + 32 * c) 4 :=
          getS_congr fun t ht => by
            have ha_lt : bEntryAddr sb k j 0 + 32 * c + 8 * t < 2 ^ 64 := by
              have := hrowB_buf.lt_pow64; omega
            have hbound : bEntryAddr sb k j 0 + 32 * c + 8 * t < sb + OFF_B_ORIG := by
              unfold bEntryAddr OFF_PB0 OFF_B_ORIG; have : j * k + c < 65 * 65 := by nlinarith
              omega
            have : rdW g16 (bEntryAddr sb k j 0 + 32 * c + 8 * t) = rdW sj (bEntryAddr sb k j 0 + 32 * c + 8 * t) := by
              unfold rdW MachineState.getMem; rw [hmg16]
            rw [this, hmemsj _ ha_lt (by unfold InRange OFF_R_ROW OFF_MU OFF_DIVTMP OFF_B_ORIG at *; omega),
                hmem_q12 _ ha_lt (by unfold OFF_DIVTMP OFF_B_ORIG at *; omega)]
        rw [hba, hbb]
      have h12_g16 : g16.getReg .x12 = BitVec.ofNat 64 (bEntryAddr sb k j 0) := by
        have hmul_jk : j * k < 2 ^ 59 := by have : j * k ≤ 64 * 65 := Nat.mul_le_mul (by omega) hk65; omega
        have h5_g6 : g6.getReg .x5 = BitVec.ofNat 64 (j * k) := by
          rw [hx5_g6, hrg5 .x24 (by decide), hrg4 .x24 (by decide), hrg3 .x24 (by decide),
              hrg2 .x24 (by decide), hrg1 .x24 (by decide), hrg0 .x24, h24j,
              hrg5 .x20 (by decide), hrg4 .x20 (by decide), hrg3 .x20 (by decide),
              hrg2 .x20 (by decide), hrg1 .x20 (by decide), hrg0 .x20, h20j, ← BitVec.ofNat_mul]
        have h5_g7 : g7.getReg .x5 = BitVec.ofNat 64 (32 * (j * k)) := by
          rw [hx5_g7, h5_g6]; exact chol_sll5_nat (by omega)
        rw [hrg16 .x12 (by decide), hrg15 .x12 (by decide), hrg14 .x12 (by decide), hrg13 .x12 (by decide),
            hrg12 .x12 (by decide), hrg11 .x12 (by decide), hx12_g10, hx6_g9,
            hrg8 .x19 (by decide), hrg7 .x19 (by decide), hrg6 .x19 (by decide), hrg5 .x19 (by decide),
            hrg4 .x19 (by decide), hrg3 .x19 (by decide), hrg2 .x19 (by decide), hrg1 .x19 (by decide),
            hrg0 .x19, h19j, hx6_g8, lui_val_001, bv64_add, hrg9 .x5 (by decide), hrg8 .x5 (by decide),
            h5_g7, bv64_add]; unfold bEntryAddr; rw [Nat.add_zero]
      obtain ⟨sG, rgram, hpcsG, hmemsG, hcsG, hG_res⟩ :=
        fpGramShift_spec (ret := myBase + 42) hGram hB hbGram (mem.rRow_ok (by omega : j < 65)) hrowA_buf hrowB_buf hgwork_buf
          (Or.inl (by unfold rRowAddr OFF_R_ROW OFF_DIVTMP; omega))
          (Or.inr (by unfold bEntryAddr OFF_PB0 OFF_DIVTMP; have hmul : i * k + k ≤ 65 * 65 := (by nlinarith); omega))
          (Or.inr (by unfold bEntryAddr OFF_PB0 OFF_DIVTMP; have hmul : j * k + k ≤ 65 * 65 := (by nlinarith); omega))
          hk1 hk65 hsh2 (by rw [hgram_eq_g16, ← hG_eq j (by omega)]; exact hG_fit j (by omega))
          (ret_lt_pow64_of_small (by omega)) hpcg16 (by rw [hx1_g16, show myBase + 41 + 1 = myBase + 42 by omega])
          ((hrg16 .x10 (by decide)).trans ((hrg15 .x10 (by decide)).trans ((hrg14 .x10 (by decide)).trans
            ((hrg13 .x10 (by decide)).trans ((hrg12 .x10 (by decide)).trans (hx10_g11.trans
              ((hrg10 .x26 (by decide)).trans ((hrg9 .x26 (by decide)).trans ((hrg8 .x26 (by decide)).trans
                ((hrg7 .x26 (by decide)).trans ((hrg6 .x26 (by decide)).trans h26_g5)))))))))))
          ((hrg16 .x11 (by decide)).trans ((hrg15 .x11 (by decide)).trans ((hrg14 .x11 (by decide)).trans
            ((hrg13 .x11 (by decide)).trans (hx11_g12.trans ((hrg11 .x27 (by decide)).trans
              ((hrg10 .x27 (by decide)).trans ((hrg9 .x27 (by decide)).trans ((hrg8 .x27 (by decide)).trans
                ((hrg7 .x27 (by decide)).trans ((hrg6 .x27 (by decide)).trans ((hrg5 .x27 (by decide)).trans
                  ((hrg4 .x27 (by decide)).trans ((hrg3 .x27 (by decide)).trans ((hrg2 .x27 (by decide)).trans
                    ((hrg1 .x27 (by decide)).trans ((hrg0 .x27).trans h27j)))))))))))))))))
          h12_g16
          ((hrg16 .x13 (by decide)).trans ((hrg15 .x13 (by decide)).trans ((hrg14 .x13 (by decide)).trans
            (hx13_g13.trans ((hrg12 .x20 (by decide)).trans ((hrg11 .x20 (by decide)).trans
              ((hrg10 .x20 (by decide)).trans ((hrg9 .x20 (by decide)).trans ((hrg8 .x20 (by decide)).trans
                ((hrg7 .x20 (by decide)).trans ((hrg6 .x20 (by decide)).trans ((hrg5 .x20 (by decide)).trans
                  ((hrg4 .x20 (by decide)).trans ((hrg3 .x20 (by decide)).trans ((hrg2 .x20 (by decide)).trans
                    ((hrg1 .x20 (by decide)).trans ((hrg0 .x20).trans h20j)))))))))))))))))
          ((hrg16 .x14 (by decide)).trans ((hrg15 .x14 (by decide)).trans (hx14_g14.trans
            ((hrg13 .x23 (by decide)).trans ((hrg12 .x23 (by decide)).trans ((hrg11 .x23 (by decide)).trans
              ((hrg10 .x23 (by decide)).trans ((hrg9 .x23 (by decide)).trans ((hrg8 .x23 (by decide)).trans
                ((hrg7 .x23 (by decide)).trans ((hrg6 .x23 (by decide)).trans ((hrg5 .x23 (by decide)).trans
                  ((hrg4 .x23 (by decide)).trans ((hrg3 .x23 (by decide)).trans ((hrg2 .x23 (by decide)).trans
                    ((hrg1 .x23 (by decide)).trans ((hrg0 .x23).trans h23j)))))))))))))))))
          (by rw [hrg16 .x15 (by decide), hx15_g15, hrg14 .x18 (by decide), hrg13 .x18 (by decide),
                  hrg12 .x18 (by decide), hrg11 .x18 (by decide), hrg10 .x18 (by decide), hrg9 .x18 (by decide),
                  hrg8 .x18 (by decide), hrg7 .x18 (by decide), hrg6 .x18 (by decide), hrg5 .x18 (by decide),
                  hrg4 .x18 (by decide), hrg3 .x18 (by decide), hrg2 .x18 (by decide), hrg1 .x18 (by decide),
                  hrg0 .x18, h18j, show signExtend12 (128 : BitVec 12) = BitVec.ofNat 64 128 by decide, bv64_add])
      -- Inner loop setup: x25 = 0 (42)
      obtain ⟨sL0, rL0, hpcsL0, hmsL0, hx25_L0, hrsL0⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by rw [fpCholRowCode_length]; decide) hpcsG) hpcsG (by decide)
      -- Inner loop `l = 0 .. j`
      have hinner : ∀ l ≤ j,
          ∃ sl : State, GuardedRunsLe regions image sL0 sl (6500 * l) (6500 * l) ∧
            sl.pc = pcAt (myBase + 43) ∧
            (∀ a, a < 2 ^ 64 → (a + 8 ≤ rRowAddr sb j ∨ rRowAddr sb j + 112 ≤ a) →
              (a + 8 ≤ sb + OFF_DIVTMP + 512 ∨ sb + OFF_DIVTMP + 864 ≤ a) → rdW sl a = rdW sG a) ∧
            sl.getReg .x25 = BitVec.ofNat 64 l ∧
            (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → sl.getReg r = sG.getReg r) ∧
            getS sl (rRowAddr sb j) 14 = fpCholPart G MU D i j l := by
        intro l
        induction l with
        | zero =>
          intro _
          exact ⟨sL0, GuardedRunsLe.zero _ _ _, hpcsL0,
            fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hmsL0],
            hx25_L0.trans sext12_zero, fun r _ _ h25 => hrsL0 r h25,
            by have hgs : getS sL0 (rRowAddr sb j) 14 = getS sG (rRowAddr sb j) 14 :=
                 getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmsL0]
               rw [hgs, hG_res, hgram_eq_g16, ← hG_eq j (by omega), fpCholPart_zero]⟩
        | succ l ihl =>
          intro hl1
          obtain ⟨sl, rl, hpcsl, hmemsl, hx25l, hcssl, hpartl⟩ := ihl (by omega)
          have h18l : sl.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) :=
            (hcssl .x18 (by decide) (by decide) (by decide)).trans ((hcsG .x18 (by decide)).trans ((hcsg16 .x18 (by decide) (by decide) (by decide)).trans h18j))
          have h19l : sl.getReg .x19 = BitVec.ofNat 64 sb :=
            (hcssl .x19 (by decide) (by decide) (by decide)).trans ((hcsG .x19 (by decide)).trans ((hcsg16 .x19 (by decide) (by decide) (by decide)).trans h19j))
          have h21l : sl.getReg .x21 = BitVec.ofNat 64 i :=
            (hcssl .x21 (by decide) (by decide) (by decide)).trans ((hcsG .x21 (by decide)).trans ((hcsg16 .x21 (by decide) (by decide) (by decide)).trans h21j))
          have h24l : sl.getReg .x24 = BitVec.ofNat 64 j :=
            (hcssl .x24 (by decide) (by decide) (by decide)).trans ((hcsG .x24 (by decide)).trans ((hcsg16 .x24 (by decide) (by decide) (by decide)).trans h24j))
          have h26l : sl.getReg .x26 = BitVec.ofNat 64 (rRowAddr sb j) :=
            (hcssl .x26 (by decide) (by decide) (by decide)).trans ((hcsG .x26 (by decide)).trans h26_g16)
          obtain ⟨sl1, rl1, hpcsl1, hmsl1, hrsl1⟩ :=
            step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 43) (by rw [fpCholRowCode_length]; decide) hpcsl) hpcsl
              (by rw [hx25l, h24l, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          obtain ⟨sl2, rl2, hpcsl2, hmsl2, hcssl2, htmpA_eq⟩ :=
            chol_load_mu_spec hslice hB hmy mem hi (by omega) (by omega) hpcsl1
              ((hrsl1 .x18).trans h18l) ((hrsl1 .x19).trans h19l) ((hrsl1 .x21).trans h21l)
              ((hrsl1 .x24).trans h24l) ((hrsl1 .x25).trans hx25l)
          have hfac_eq : getS sl2 (sb + OFF_DIVTMP + 512) 14 =
              if j < i then MU j l else fpCholMUShift G MU D i l := by
            rw [htmpA_eq]
            split_ifs with hjlt
            · rw [← hMU_eq j hjlt l (by omega)]
              refine getS_congr fun t ht => ?_
              have htri : j * (j - 1) / 2 + l < 2080 := by
                have : j * (j - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
              have ha_lt : muTriAddr sb j l + 8 * t < 2 ^ 64 := by have := (mem.muTri_ok (i := j) (j := l) (by omega) (by omega)).lt_pow64; omega
              have : rdW sl1 (muTriAddr sb j l + 8 * t) = rdW sl (muTriAddr sb j l + 8 * t) := by unfold rdW MachineState.getMem; rw [hmsl1]
              rw [this, hmemsl _ ha_lt (by unfold muTriAddr rRowAddr OFF_R_ROW OFF_MU; omega)
                (by unfold muTriAddr OFF_MU OFF_DIVTMP; omega),
                hmemsG _ ha_lt (by unfold muTriAddr rRowAddr OFF_R_ROW OFF_MU; omega)
                (by unfold muTriAddr OFF_MU OFF_DIVTMP; omega)]
              have : rdW g16 (muTriAddr sb j l + 8 * t) = rdW sj (muTriAddr sb j l + 8 * t) := by unfold rdW MachineState.getMem; rw [hmg16]
              rw [this, hmemsj _ ha_lt (by unfold InRange muTriAddr OFF_R_ROW OFF_MU OFF_DIVTMP; omega),
                  hmem_q12 _ ha_lt (by unfold muTriAddr OFF_MU OFF_DIVTMP; omega)]
            · rw [← hMUj l (by omega) (by omega)]
              refine getS_congr fun t ht => ?_
              have ha_lt : muRowAddr sb l + 8 * t < 2 ^ 64 := by have := (mem.muRow_ok (by omega : l < 65)).lt_pow64; omega
              have : rdW sl1 (muRowAddr sb l + 8 * t) = rdW sl (muRowAddr sb l + 8 * t) := by unfold rdW MachineState.getMem; rw [hmsl1]
              rw [this, hmemsl _ ha_lt (by unfold muRowAddr rRowAddr OFF_R_ROW OFF_MU_ROW; omega)
                (by unfold muRowAddr OFF_MU_ROW OFF_DIVTMP; omega),
                hmemsG _ ha_lt (by unfold muRowAddr rRowAddr OFF_R_ROW OFF_MU_ROW; omega)
                (by unfold muRowAddr OFF_MU_ROW OFF_DIVTMP; omega)]
              unfold rdW MachineState.getMem; rw [hmg16]
          have hRl_sl2 : getS sl2 (rRowAddr sb l) 14 = fpCholRShift G MU D i l := by
            rw [← hRj l (by omega)]
            refine getS_congr fun t ht => ?_
            have ha_lt : rRowAddr sb l + 8 * t < 2 ^ 64 := by have := (mem.rRow_ok (by omega : l < 65)).lt_pow64; omega
            rw [hmsl2 _ ha_lt (by unfold rRowAddr OFF_R_ROW OFF_DIVTMP; omega)]
            have : rdW sl1 (rRowAddr sb l + 8 * t) = rdW sl (rRowAddr sb l + 8 * t) := by unfold rdW MachineState.getMem; rw [hmsl1]
            rw [this, hmemsl _ ha_lt (by unfold rRowAddr; omega) (by unfold rRowAddr OFF_R_ROW OFF_DIVTMP; omega),
                hmemsG _ ha_lt (by unfold rRowAddr; omega) (by unfold rRowAddr OFF_R_ROW OFF_DIVTMP; omega)]
            unfold rdW MachineState.getMem; rw [hmg16]
          have hRj_sl2 : getS sl2 (rRowAddr sb j) 14 = fpCholPart G MU D i j l := by
            rw [← hpartl]
            refine getS_congr fun t ht => ?_
            have ha_lt : rRowAddr sb j + 8 * t < 2 ^ 64 := by have := (mem.rRow_ok (by omega : j < 65)).lt_pow64; omega
            rw [hmsl2 _ ha_lt (by unfold rRowAddr OFF_R_ROW OFF_DIVTMP; omega)]
            unfold rdW MachineState.getMem; rw [hmsl1]
          obtain ⟨sl3, rl3, hpcsl3, hmsl3, hx25_3, hcssl3, hpart3⟩ :=
            chol_mul_sub_spec hslice hB hmy mem (by omega) (by omega)
              (by rw [hfac_eq, hRl_sl2]; exact hTerm_fit j (by omega) l (by omega))
              (by rw [hRj_sl2, hfac_eq, hRl_sl2, ← fpCholPart_succ]; exact hPart_fit j (by omega) (l + 1) (by omega))
              hpcsl2 ((hcssl2 .x18 (by decide) (by decide)).trans ((hrsl1 .x18).trans h18l))
              ((hcssl2 .x19 (by decide) (by decide)).trans ((hrsl1 .x19).trans h19l))
              ((hcssl2 .x25 (by decide) (by decide)).trans ((hrsl1 .x25).trans hx25l))
              ((hcssl2 .x26 (by decide) (by decide)).trans ((hrsl1 .x26).trans h26l))
          refine ⟨sl3, (((rl.thenDo (GuardedRunsLe.of_exact rl1)).thenDo rl2).thenDo rl3).mono (by omega) (by omega),
            hpcsl3,
            fun a ha hnr hnt => by
              rw [hmsl3 a ha hnr (by omega), hmsl2 a ha (by omega)]
              have : rdW sl1 a = rdW sl a := by unfold rdW MachineState.getMem; rw [hmsl1]
              rw [this]; exact hmemsl a ha hnr hnt,
            hx25_3,
            fun r hr h1 h25 => (hcssl3 r hr h1 h25).trans ((hcssl2 r hr h1).trans ((hrsl1 r).trans (hcssl r hr h1 h25))),
            by rw [hpart3, hRj_sl2, hfac_eq, hRl_sl2, ← fpCholPart_succ]⟩
      obtain ⟨sL, rLin, hpcsL, hmemsL, hx25L, hcssL, hR_sL⟩ := hinner j le_rfl
      -- Exit inner loop (43 → 83) + MU_row[j] division (83..114)
      have h24L : sL.getReg .x24 = BitVec.ofNat 64 j :=
        (hcssL .x24 (by decide) (by decide) (by decide)).trans ((hcsG .x24 (by decide)).trans ((hcsg16 .x24 (by decide) (by decide) (by decide)).trans h24j))
      obtain ⟨sE0, rE0, hpcsE0, hmsE0, hrsE0⟩ :=
        step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 43) (by rw [fpCholRowCode_length]; decide) hpcsL) hpcsL
          (by rw [hx25L, h24L]) (chol_pcAt_br myBase (by omega) (by decide) (by decide))
      have hDj_sE0 : j < i → getS sE0 (dEntryAddr sb j) 14 = D j := fun hjlt => by
        rw [← hD_eq j hjlt]
        refine getS_congr fun t ht => ?_
        have ha_lt : dEntryAddr sb j + 8 * t < 2 ^ 64 := by have := (mem.dEntry_ok (by omega : j < 65)).lt_pow64; omega
        have : rdW sE0 (dEntryAddr sb j + 8 * t) = rdW sL (dEntryAddr sb j + 8 * t) := by unfold rdW MachineState.getMem; rw [hmsE0]
        rw [this, hmemsL _ ha_lt (by unfold dEntryAddr rRowAddr OFF_D OFF_R_ROW; omega)
          (by unfold dEntryAddr OFF_D OFF_DIVTMP; omega),
          hmemsG _ ha_lt (by unfold dEntryAddr rRowAddr OFF_D OFF_R_ROW; omega)
          (by unfold dEntryAddr OFF_D OFF_DIVTMP; omega)]
        have : rdW g16 (dEntryAddr sb j + 8 * t) = rdW sj (dEntryAddr sb j + 8 * t) := by unfold rdW MachineState.getMem; rw [hmg16]
        rw [this, hmemsj _ ha_lt (by unfold InRange dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP; omega),
            hmem_q12 _ ha_lt (by unfold dEntryAddr OFF_D OFF_DIVTMP; omega)]
      have hRj_sE0 : getS sE0 (rRowAddr sb j) 14 = fpCholRShift G MU D i j := by
        rw [← fpCholPart_end, ← hR_sL]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmsE0]
      obtain ⟨sj1, rdiv, hpcsj1, hmemsj1, h24j1, hcssj1, hMU_j⟩ :=
        chol_mu_div_spec hslice hB hmy mem hi (by omega)
          (fun hjlt => by rw [hDj_sE0 hjlt]; exact hD_pos j hjlt)
          (fun hjlt => by rw [hRj_sE0, hDj_sE0 hjlt]; exact hMU_fit j hjlt)
          hpcsE0
          ((hrsE0 .x18).trans ((hcssL .x18 (by decide) (by decide) (by decide)).trans ((hcsG .x18 (by decide)).trans ((hcsg16 .x18 (by decide) (by decide) (by decide)).trans h18j))))
          ((hrsE0 .x19).trans ((hcssL .x19 (by decide) (by decide) (by decide)).trans ((hcsG .x19 (by decide)).trans ((hcsg16 .x19 (by decide) (by decide) (by decide)).trans h19j))))
          ((hrsE0 .x21).trans ((hcssL .x21 (by decide) (by decide) (by decide)).trans ((hcsG .x21 (by decide)).trans ((hcsg16 .x21 (by decide) (by decide) (by decide)).trans h21j))))
          ((hrsE0 .x24).trans h24L)
          ((hrsE0 .x26).trans ((hcssL .x26 (by decide) (by decide) (by decide)).trans ((hcsG .x26 (by decide)).trans h26_g16)))
      have rGpre := (((((((((((((((rg0.thenDo rg1).thenDo rg2).thenDo rg3).thenDo rg4).thenDo rg5).thenDo rg6).thenDo rg7).thenDo rg8).thenDo rg9).thenDo rg10).thenDo rg11).thenDo rg12).thenDo rg13).thenDo rg14).thenDo rg15).thenDo rg16
      have rstep := (((((GuardedRunsLe.of_exact rGpre).thenDo rgram).thenDo (GuardedRunsLe.of_exact rL0)).thenDo rLin).thenDo
        (GuardedRunsLe.of_exact rE0)).thenDo rdiv
      have hm_step : ∀ a, a < 2 ^ 64 → ¬(InRange a (sb + OFF_R_ROW - 8) (sb + OFF_MU) ∨
          InRange a (sb + OFF_DIVTMP + 120) (sb + OFF_DIVTMP + 1920)) → rdW sj1 a = rdW q12 a := fun a ha hnot => by
        rw [hmemsj1 a ha (by unfold InRange muRowAddr OFF_R_ROW OFF_MU_ROW OFF_MU at *; omega)
          (by unfold InRange OFF_R_ROW OFF_MU OFF_DIVTMP at *; omega)]
        have : rdW sE0 a = rdW sL a := by unfold rdW MachineState.getMem; rw [hmsE0]
        rw [this, hmemsL a ha (by unfold InRange rRowAddr OFF_R_ROW OFF_MU OFF_DIVTMP at *; omega) (by unfold InRange OFF_R_ROW OFF_MU OFF_DIVTMP at *; omega),
            hmemsG a ha (by unfold InRange rRowAddr OFF_R_ROW OFF_MU OFF_DIVTMP at *; omega) (by unfold InRange OFF_R_ROW OFF_MU OFF_DIVTMP at *; omega)]
        have : rdW g16 a = rdW sj a := by unfold rdW MachineState.getMem; rw [hmg16]
        rw [this]; exact hmemsj a ha hnot
      have hcs_keep : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → r ≠ .x25 → r ≠ .x26 → sj1.getReg r = sj.getReg r :=
        fun r hr h1 h24 h25 h26 => (hcssj1 r hr h1 h24).trans ((hrsE0 r).trans ((hcssL r hr h1 h25).trans
          ((hcsG r hr).trans (hcsg16 r hr h1 h26))))
      refine ⟨sj1, (rj.thenDo rstep).mono (by omega) (by omega), hpcsj1, hm_step,
        (hcs_keep .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h18j,
        (hcs_keep .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h19j,
        (hcs_keep .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20j,
        (hcs_keep .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h21j,
        (hcs_keep .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h22j,
        (hcs_keep .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h23j,
        h24j1,
        (hcs_keep .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h27j,
        fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 =>
          (hcs_keep r hr h1 h24 h25 h26).trans (hcsj r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27),
        fun t ht => by
          by_cases htj : t = j
          · subst htj; rw [← hRj_sE0]
            exact getS_congr fun u hu => hmemsj1 (rRowAddr sb t + 8 * u)
              (by have := (mem.rRow_ok (by omega : t < 65)).lt_pow64; omega)
              (by unfold rRowAddr muRowAddr OFF_R_ROW OFF_MU_ROW; omega)
              (by unfold rRowAddr OFF_R_ROW OFF_DIVTMP; omega)
          · rw [← hRj t (by omega)]
            refine getS_congr fun u hu => ?_
            have ha_lt : rRowAddr sb t + 8 * u < 2 ^ 64 := by have := (mem.rRow_ok (by omega : t < 65)).lt_pow64; omega
            rw [hmemsj1 _ ha_lt (by unfold rRowAddr muRowAddr OFF_R_ROW OFF_MU_ROW; omega)
              (by unfold rRowAddr OFF_R_ROW OFF_DIVTMP; omega)]
            have : rdW sE0 (rRowAddr sb t + 8 * u) = rdW sL (rRowAddr sb t + 8 * u) := by unfold rdW MachineState.getMem; rw [hmsE0]
            rw [this, hmemsL _ ha_lt (by unfold rRowAddr; omega) (by unfold rRowAddr OFF_R_ROW OFF_DIVTMP; omega),
                hmemsG _ ha_lt (by unfold rRowAddr; omega) (by unfold rRowAddr OFF_R_ROW OFF_DIVTMP; omega)]
            unfold rdW MachineState.getMem; rw [hmg16],
        fun t ht hti => by
          by_cases htj : t = j
          · subst htj; rw [hMU_j hti, hRj_sE0, hDj_sE0 hti]; rfl
          · rw [← hMUj t (by omega) hti]
            refine getS_congr fun u hu => ?_
            have ha_lt : muRowAddr sb t + 8 * u < 2 ^ 64 := by have := (mem.muRow_ok (by omega : t < 65)).lt_pow64; omega
            rw [hmemsj1 _ ha_lt (by unfold muRowAddr; omega) (by unfold muRowAddr OFF_MU_ROW OFF_DIVTMP; omega)]
            have : rdW sE0 (muRowAddr sb t + 8 * u) = rdW sL (muRowAddr sb t + 8 * u) := by unfold rdW MachineState.getMem; rw [hmsE0]
            rw [this, hmemsL _ ha_lt (by unfold muRowAddr rRowAddr OFF_R_ROW OFF_MU_ROW; omega)
              (by unfold muRowAddr OFF_MU_ROW OFF_DIVTMP; omega),
              hmemsG _ ha_lt (by unfold muRowAddr rRowAddr OFF_R_ROW OFF_MU_ROW; omega)
              (by unfold muRowAddr OFF_MU_ROW OFF_DIVTMP; omega)]
            unfold rdW MachineState.getMem; rw [hmg16]⟩
  obtain ⟨sEnd, rloop, hpcsEnd, hmemsEnd, h18E, _, _, _, h22E, _, h24E, _, hcsE, hRE, hMUE⟩ :=
    houter (i + mode) le_rfl
  -- Exit loop (25 → 115) & epilogue (115..126)
  obtain ⟨e0, re0, hpce0, hme0, hre0⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by rw [fpCholRowCode_length]; decide) hpcsEnd) hpcsEnd
      (by rw [h24E, h22E]) (chol_pcAt_br myBase (by omega) (by decide) (by decide))
  have h18_e0 : e0.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := (hre0 .x18).trans h18E
  obtain ⟨e1, re1, hpce1, hme1, hx1_e1, hre1⟩ := step_ld_buf_ex (regions := regions) (i := 0)
    (fetch_of_slice hslice (k := 115) (by rw [fpCholRowCode_length]; decide) hpce0) hpce0 hw_buf.toRead (by decide) (by rw [h18_e0]; exact hs_a 0 (by decide) (by decide)) (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx27_e2, hre2⟩ := step_ld_buf_ex (regions := regions) (i := 10)
    (fetch_of_slice hslice (k := 116) (by rw [fpCholRowCode_length]; decide) hpce1) hpce1 hw_buf.toRead (by decide) (by rw [hre1 .x18 (by decide), h18_e0]; exact hs_a 80 (by decide) (by decide)) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx26_e3, hre3⟩ := step_ld_buf_ex (regions := regions) (i := 9)
    (fetch_of_slice hslice (k := 117) (by rw [fpCholRowCode_length]; decide) hpce2) hpce2 hw_buf.toRead (by decide) (by rw [hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 72 (by decide) (by decide)) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx25_e4, hre4⟩ := step_ld_buf_ex (regions := regions) (i := 8)
    (fetch_of_slice hslice (k := 118) (by rw [fpCholRowCode_length]; decide) hpce3) hpce3 hw_buf.toRead (by decide)
    (by rw [hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 64 (by decide) (by decide)) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx24_e5, hre5⟩ := step_ld_buf_ex (regions := regions) (i := 7)
    (fetch_of_slice hslice (k := 119) (by rw [fpCholRowCode_length]; decide) hpce4) hpce4 hw_buf.toRead (by decide)
    (by rw [hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 56 (by decide) (by decide)) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx23_e6, hre6⟩ := step_ld_buf_ex (regions := regions) (i := 6)
    (fetch_of_slice hslice (k := 120) (by rw [fpCholRowCode_length]; decide) hpce5) hpce5 hw_buf.toRead (by decide)
    (by rw [hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 48 (by decide) (by decide)) (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx22_e7, hre7⟩ := step_ld_buf_ex (regions := regions) (i := 5)
    (fetch_of_slice hslice (k := 121) (by rw [fpCholRowCode_length]; decide) hpce6) hpce6 hw_buf.toRead (by decide)
    (by rw [hre6 .x18 (by decide), hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 40 (by decide) (by decide)) (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx21_e8, hre8⟩ := step_ld_buf_ex (regions := regions) (i := 4)
    (fetch_of_slice hslice (k := 122) (by rw [fpCholRowCode_length]; decide) hpce7) hpce7 hw_buf.toRead (by decide)
    (by rw [hre7 .x18 (by decide), hre6 .x18 (by decide), hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 32 (by decide) (by decide)) (by decide)
  obtain ⟨e9, re9, hpce9, hme9, hx20_e9, hre9⟩ := step_ld_buf_ex (regions := regions) (i := 3)
    (fetch_of_slice hslice (k := 123) (by rw [fpCholRowCode_length]; decide) hpce8) hpce8 hw_buf.toRead (by decide)
    (by rw [hre8 .x18 (by decide), hre7 .x18 (by decide), hre6 .x18 (by decide), hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 24 (by decide) (by decide)) (by decide)
  obtain ⟨e10, re10, hpce10, hme10, hx19_e10, hre10⟩ := step_ld_buf_ex (regions := regions) (i := 2)
    (fetch_of_slice hslice (k := 124) (by rw [fpCholRowCode_length]; decide) hpce9) hpce9 hw_buf.toRead (by decide)
    (by rw [hre9 .x18 (by decide), hre8 .x18 (by decide), hre7 .x18 (by decide), hre6 .x18 (by decide), hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 16 (by decide) (by decide)) (by decide)
  obtain ⟨e11, re11, hpce11, hme11, hx18_e11, hre11⟩ := step_ld_buf_ex (regions := regions) (i := 1)
    (fetch_of_slice hslice (k := 125) (by rw [fpCholRowCode_length]; decide) hpce10) hpce10 hw_buf.toRead (by decide)
    (by rw [hre10 .x18 (by decide), hre9 .x18 (by decide), hre8 .x18 (by decide), hre7 .x18 (by decide), hre6 .x18 (by decide), hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 8 (by decide) (by decide)) (by decide)
  have hsave_sEnd : ∀ idx < 11, rdW sEnd (sb + OFF_DIVTMP + 8 * idx) = rdW s11 (sb + OFF_DIVTMP + 8 * idx) :=
    fun idx hidx => by
      rw [hmemsEnd _ (by have := hw_buf.lt_pow64; omega) (by unfold InRange OFF_R_ROW OFF_MU OFF_DIVTMP; omega)]
      unfold rdW MachineState.getMem; rw [hmq12]
  let savedW : Nat → BitVec 64 := fun idx =>
    match idx with
    | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19 | 3 => s0.getReg .x20
    | 4 => s0.getReg .x21 | 5 => s0.getReg .x22 | 6 => s0.getReg .x23 | 7 => s0.getReg .x24
    | 8 => s0.getReg .x25 | 9 => s0.getReg .x26 | _ => s0.getReg .x27
  have hs0_rd : ∀ idx < 11, rdW s11 (sb + OFF_DIVTMP + 8 * idx) = savedW idx := fun idx hidx => by
    have hlt := hw_buf.lt_pow64
    interval_cases idx
    · rw [hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega),
          hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega),
          hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega),
          hf2 _ (by omega) (by omega), hw1, hr_p1_ne5 .x1 (by decide), hra]; rfl
    · rw [hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega),
          hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega),
          hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega),
          hw2, hr1 .x18, hr_p1_ne5 .x18 (by decide)]; rfl
    · rw [hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega),
          hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega),
          hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hw3, hr2 .x19, hr1 .x19, hr_p1_ne5 .x19 (by decide)]; rfl
    · rw [hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega),
          hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega),
          hf5 _ (by omega) (by omega), hw4, hr3 .x20, hr2 .x20, hr1 .x20, hr_p1_ne5 .x20 (by decide)]; rfl
    · rw [hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega),
          hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega),
          hw5, hr4 .x21, hr3 .x21, hr2 .x21, hr1 .x21, hr_p1_ne5 .x21 (by decide)]; rfl
    · rw [hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega),
          hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega),
          hw6, hr5 .x22, hr4 .x22, hr3 .x22, hr2 .x22, hr1 .x22, hr_p1_ne5 .x22 (by decide)]; rfl
    · rw [hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega),
          hf8 _ (by omega) (by omega), hw7, hr6 .x23, hr5 .x23, hr4 .x23, hr3 .x23, hr2 .x23, hr1 .x23, hr_p1_ne5 .x23 (by decide)]; rfl
    · rw [hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega),
          hw8, hr7 .x24, hr6 .x24, hr5 .x24, hr4 .x24, hr3 .x24, hr2 .x24, hr1 .x24, hr_p1_ne5 .x24 (by decide)]; rfl
    · rw [hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega),
          hw9, hr8 .x25, hr7 .x25, hr6 .x25, hr5 .x25, hr4 .x25, hr3 .x25, hr2 .x25, hr1 .x25, hr_p1_ne5 .x25 (by decide)]; rfl
    · rw [hf11 _ (by omega) (by omega), hw10, hr9 .x26, hr8 .x26, hr7 .x26, hr6 .x26, hr5 .x26,
          hr4 .x26, hr3 .x26, hr2 .x26, hr1 .x26, hr_p1_ne5 .x26 (by decide)]; rfl
    · rw [hw11, hr10 .x27, hr9 .x27, hr8 .x27, hr7 .x27, hr6 .x27, hr5 .x27, hr4 .x27,
          hr3 .x27, hr2 .x27, hr1 .x27, hr_p1_ne5 .x27 (by decide)]; rfl
  have hx1_e11 : e11.getReg .x1 = pcAt ret := by
    rw [hre11 .x1 (by decide), hre10 .x1 (by decide), hre9 .x1 (by decide), hre8 .x1 (by decide),
        hre7 .x1 (by decide), hre6 .x1 (by decide), hre5 .x1 (by decide), hre4 .x1 (by decide),
        hre3 .x1 (by decide), hre2 .x1 (by decide), hx1_e1]
    have : rdW e0 (sb + OFF_DIVTMP + 8 * 0) = rdW sEnd (sb + OFF_DIVTMP + 8 * 0) := by unfold rdW MachineState.getMem; rw [hme0]
    rw [this, hsave_sEnd 0 (by decide), hs0_rd 0 (by decide)]; rfl
  obtain ⟨sf, re12, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 126) (by rw [fpCholRowCode_length]; decide) hpce11) hpce11 hx1_e11 hret
  have hmf_sEnd : sf.mem = sEnd.mem :=
    hmf.trans (hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans
      (hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hme0)))))))))))
  have rpro1 := ((((((((((((rp0.thenDo rp1).thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11)
  have rpro2 := (((((((((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7).thenDo rq8).thenDo rq9).thenDo rq10).thenDo rq11).thenDo rq12)
  have repi := ((((((((((((re0.thenDo re1).thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10).thenDo re11).thenDo re12)
  refine ⟨sf, (((GuardedRunsLe.of_exact (rpro1.thenDo rpro2)).thenDo rloop).thenDo
      (GuardedRunsLe.of_exact repi)).mono (by omega) (by omega),
    hpcf,
    fun a ha hnot => by
      have : rdW sf a = rdW sEnd a := by unfold rdW MachineState.getMem; rw [hmf_sEnd]
      rw [this, hmemsEnd a ha (fun h => hnot (by unfold CholMod; unfold InRange at h; omega)),
          hmem_q12 a ha (by unfold CholMod at hnot; omega)],
    (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hrf .x1, hx1_e11, hra]
      · exact (hrf .x8).trans ((hre11 .x8 (by decide)).trans ((hre10 .x8 (by decide)).trans ((hre9 .x8 (by decide)).trans
          ((hre8 .x8 (by decide)).trans ((hre7 .x8 (by decide)).trans ((hre6 .x8 (by decide)).trans ((hre5 .x8 (by decide)).trans
            ((hre4 .x8 (by decide)).trans ((hre3 .x8 (by decide)).trans ((hre2 .x8 (by decide)).trans ((hre1 .x8 (by decide)).trans
              ((hre0 .x8).trans (hcsE .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))))))
      · exact (hrf .x9).trans ((hre11 .x9 (by decide)).trans ((hre10 .x9 (by decide)).trans ((hre9 .x9 (by decide)).trans
          ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans
            ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans
              ((hre0 .x9).trans (hcsE .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))))))
      · rw [hrf .x18, hx18_e11]; have : rdW e10 (sb + OFF_DIVTMP + 8 * 1) = rdW sEnd (sb + OFF_DIVTMP + 8 * 1) := by unfold rdW MachineState.getMem; rw [hme10, hme9, hme8, hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]
        rw [this, hsave_sEnd 1 (by decide), hs0_rd 1 (by decide)]; rfl
      · rw [hrf .x19, hre11 .x19 (by decide), hx19_e10]; have : rdW e9 (sb + OFF_DIVTMP + 8 * 2) = rdW sEnd (sb + OFF_DIVTMP + 8 * 2) := by unfold rdW MachineState.getMem; rw [hme9, hme8, hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]
        rw [this, hsave_sEnd 2 (by decide), hs0_rd 2 (by decide)]; rfl
      · rw [hrf .x20, hre11 .x20 (by decide), hre10 .x20 (by decide), hx20_e9]; have : rdW e8 (sb + OFF_DIVTMP + 8 * 3) = rdW sEnd (sb + OFF_DIVTMP + 8 * 3) := by unfold rdW MachineState.getMem; rw [hme8, hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]
        rw [this, hsave_sEnd 3 (by decide), hs0_rd 3 (by decide)]; rfl
      · rw [hrf .x21, hre11 .x21 (by decide), hre10 .x21 (by decide), hre9 .x21 (by decide), hx21_e8]; have : rdW e7 (sb + OFF_DIVTMP + 8 * 4) = rdW sEnd (sb + OFF_DIVTMP + 8 * 4) := by unfold rdW MachineState.getMem; rw [hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]
        rw [this, hsave_sEnd 4 (by decide), hs0_rd 4 (by decide)]; rfl
      · rw [hrf .x22, hre11 .x22 (by decide), hre10 .x22 (by decide), hre9 .x22 (by decide), hre8 .x22 (by decide), hx22_e7]; have : rdW e6 (sb + OFF_DIVTMP + 8 * 5) = rdW sEnd (sb + OFF_DIVTMP + 8 * 5) := by unfold rdW MachineState.getMem; rw [hme6, hme5, hme4, hme3, hme2, hme1, hme0]
        rw [this, hsave_sEnd 5 (by decide), hs0_rd 5 (by decide)]; rfl
      · rw [hrf .x23, hre11 .x23 (by decide), hre10 .x23 (by decide), hre9 .x23 (by decide), hre8 .x23 (by decide), hre7 .x23 (by decide), hx23_e6]; have : rdW e5 (sb + OFF_DIVTMP + 8 * 6) = rdW sEnd (sb + OFF_DIVTMP + 8 * 6) := by unfold rdW MachineState.getMem; rw [hme5, hme4, hme3, hme2, hme1, hme0]
        rw [this, hsave_sEnd 6 (by decide), hs0_rd 6 (by decide)]; rfl
      · rw [hrf .x24, hre11 .x24 (by decide), hre10 .x24 (by decide), hre9 .x24 (by decide), hre8 .x24 (by decide), hre7 .x24 (by decide), hre6 .x24 (by decide), hx24_e5]; have : rdW e4 (sb + OFF_DIVTMP + 8 * 7) = rdW sEnd (sb + OFF_DIVTMP + 8 * 7) := by unfold rdW MachineState.getMem; rw [hme4, hme3, hme2, hme1, hme0]
        rw [this, hsave_sEnd 7 (by decide), hs0_rd 7 (by decide)]; rfl
      · rw [hrf .x25, hre11 .x25 (by decide), hre10 .x25 (by decide), hre9 .x25 (by decide), hre8 .x25 (by decide), hre7 .x25 (by decide), hre6 .x25 (by decide), hre5 .x25 (by decide), hx25_e4]; have : rdW e3 (sb + OFF_DIVTMP + 8 * 8) = rdW sEnd (sb + OFF_DIVTMP + 8 * 8) := by unfold rdW MachineState.getMem; rw [hme3, hme2, hme1, hme0]
        rw [this, hsave_sEnd 8 (by decide), hs0_rd 8 (by decide)]; rfl
      · rw [hrf .x26, hre11 .x26 (by decide), hre10 .x26 (by decide), hre9 .x26 (by decide), hre8 .x26 (by decide), hre7 .x26 (by decide), hre6 .x26 (by decide), hre5 .x26 (by decide), hre4 .x26 (by decide), hx26_e3]; have : rdW e2 (sb + OFF_DIVTMP + 8 * 9) = rdW sEnd (sb + OFF_DIVTMP + 8 * 9) := by unfold rdW MachineState.getMem; rw [hme2, hme1, hme0]
        rw [this, hsave_sEnd 9 (by decide), hs0_rd 9 (by decide)]; rfl
      · rw [hrf .x27, hre11 .x27 (by decide), hre10 .x27 (by decide), hre9 .x27 (by decide), hre8 .x27 (by decide), hre7 .x27 (by decide), hre6 .x27 (by decide), hre5 .x27 (by decide), hre4 .x27 (by decide), hre3 .x27 (by decide), hx27_e2]; have : rdW e1 (sb + OFF_DIVTMP + 8 * 10) = rdW sEnd (sb + OFF_DIVTMP + 8 * 10) := by unfold rdW MachineState.getMem; rw [hme1, hme0]
        rw [this, hsave_sEnd 10 (by decide), hs0_rd 10 (by decide)]; rfl
    ),
    fun j hj => by
      have hgs : getS sf (rRowAddr sb j) 14 = getS sEnd (rRowAddr sb j) 14 :=
        getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_sEnd]
      rw [hgs]; exact hRE j hj,
    fun j hj => by
      have hgs : getS sf (muRowAddr sb j) 14 = getS sEnd (muRowAddr sb j) 14 :=
        getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_sEnd]
      rw [hgs]; exact hMUE j (by omega) hj⟩

end Submission.Step0
