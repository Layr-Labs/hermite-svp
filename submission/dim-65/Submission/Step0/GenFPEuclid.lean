import Submission.Step0.GenFPEuclidPrimal

/-!
# Relocatable Primal & Balanced Min-Pivot Dual Euclid (`GenFPEuclid`)

Re-exports `Submission.Step0.GenFPEuclidSub` and `Submission.Step0.GenFPEuclidPrimal`
(`fpEuclidPrimalCode`, `fpEuclidPrimalCode_len`, `fpEuclidPrimal_spec`) and proves
`fpEuclidDualCode` (`170` instrs), `fpEuclidDualCode_len`, and `fpEuclidDual_spec`:
Balanced Min-Pivot Dual Euclid (`≤ Bu` rounds, `blockMax ≤ 3 ^ Bu * Uinit * Minit < 2 ^ 255`),
preserving all 13 `IsCalleeSaved` registers, `SameRowBlock`, `SameRowLat`, and `|det|`,
and certifying `1 ≤ g`, `∀ r < q - 1, dualDot y B' (a + r) = 0`, and
`dualDot y B' (a + q - 1) = g`.
-/

set_option autoImplicit false

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common
open HermiteSVP.AnthropicLattice.FPDBKZ (SameRowBlock)
open HermiteSVP.AnthropicLattice.FPBridge (SameRowLat)
open EuclidInternal

-- =====================================================================
-- Section 4: Relocatable Balanced Min-Pivot Dual Euclid (`fpEuclidDualCode`)
-- =====================================================================

private def dualBodyCode : List Instruction :=
  [ .base (.ADDI .x5 .x0 (0 : BitVec 12)), .base (.ADDI .x6 .x18 (128 : BitVec 12))      -- 0..1
  , .base (.SLLI .x7 .x22 (3 : BitVec 6)), .base (.ADD .x7 .x14 .x7)                     -- 2..3
  , .base (.BGEU .x5 .x22 (relBranchOff 4 11)), .base (.ADDI .x7 .x7 (BitVec.ofInt 12 (-8))) -- 4..5
  , .base (.LD .x28 .x7 (0 : BitVec 12)), .base (.SD .x6 .x28 (0 : BitVec 12))           -- 6..7
  , .base (.ADDI .x6 .x6 (8 : BitVec 12)), .base (.ADDI .x5 .x5 (1 : BitVec 12))         -- 8..9
  , .base (.JAL .x0 (relJalOff 10 4))                                                     -- 10
  , .base (.ADDI .x5 .x0 (0 : BitVec 12)), .base (.ADDI .x6 .x18 (128 : BitVec 12))      -- 11..12
  , .base (.ADDI .x13 .x0 (0 : BitVec 12)), .base (.ADDI .x24 .x0 (0 : BitVec 12))       -- 13..14
  , .base (.ADDI .x15 .x0 (0 : BitVec 12)), .base (.BGEU .x5 .x22 (relBranchOff 16 30))  -- 15..16
  , .base (.LD .x7 .x6 (0 : BitVec 12)), .base (.BEQ .x7 .x0 (relBranchOff 18 27)) ]     -- 17..18
  ++ abs64Code .x28 .x7 ++                                                                -- 19..21
  [ .base (.BEQ .x13 .x0 (relBranchOff 22 24)), .base (.BGEU .x28 .x15 (relBranchOff 23 26)) -- 22..23
  , .base (.ADDI .x24 .x5 (0 : BitVec 12)), .base (.ADDI .x15 .x28 (0 : BitVec 12))      -- 24..25
  , .base (.ADDI .x13 .x13 (1 : BitVec 12)), .base (.ADDI .x6 .x6 (8 : BitVec 12))       -- 26..27
  , .base (.ADDI .x5 .x5 (1 : BitVec 12)), .base (.JAL .x0 (relJalOff 29 16))            -- 28..29
  , .base (.ADDI .x5 .x0 (1 : BitVec 12)), .base (.BEQ .x13 .x5 (relBranchOff 31 64))    -- 30..31
  , .base (.SRLI .x9 .x15 (1 : BitVec 6)), .base (.ADDI .x8 .x0 (0 : BitVec 12))         -- 32..33
  , .base (.BGEU .x8 .x22 (relBranchOff 34 11)), .base (.BEQ .x8 .x24 (relBranchOff 35 62)) ] -- 34..35
  ++ uAddrCode .x5 .x6 .x8 ++                                                             -- 36..38
  [ .base (.LD .x6 .x5 (0 : BitVec 12)), .base (.BEQ .x6 .x0 (relBranchOff 40 62)) ]     -- 39..40
  ++ uAddrCode .x7 .x28 .x24 ++                                                           -- 41..43
  [ .base (.LD .x7 .x7 (0 : BitVec 12)), .base (.ADD .x28 .x6 .x9)                       -- 44..45
  , .base (.BGE .x6 .x0 (relBranchOff 46 48)), .base (.SUB .x28 .x6 .x9)                 -- 46..47
  , .base (.DIV .x29 .x28 .x7), .base (.BEQ .x29 .x0 (relBranchOff 49 62))               -- 48..49
  , .base (.MUL .x30 .x29 .x7), .base (.SUB .x30 .x6 .x30)                               -- 50..51
  , .base (.SD .x5 .x30 (0 : BitVec 12)) ]                                                -- 52
  ++ rowPtrCode .x10 .x8 ++ rowPtrCode .x11 .x24 ++                                       -- 53..58
  [ .base (.ADDI .x12 .x20 (0 : BitVec 12)), .base (.SUB .x13 .x0 .x29)                  -- 59..60
  , .base (.JAL .x1 (relJalOff 61 112)), .base (.ADDI .x8 .x8 (1 : BitVec 12))           -- 61..62
  , .base (.JAL .x0 (relJalOff 63 34))                                                    -- 63
  , .base (.ADDI .x5 .x22 (BitVec.ofInt 12 (-1))), .base (.BEQ .x24 .x5 (relBranchOff 65 74)) ] -- 64..65
  ++ rowPtrCode .x10 .x24 ++ rowPtrCode .x11 .x5 ++                                       -- 66..71
  [ .base (.ADDI .x12 .x20 (0 : BitVec 12)), .base (.JAL .x1 (relJalOff 73 99)) ]        -- 72..73
  ++ uAddrCode .x5 .x6 .x24 ++                                                            -- 74..76
  [ .base (.LD .x6 .x5 (0 : BitVec 12)), .base (.BGE .x6 .x0 (relBranchOff 78 85))       -- 77..78
  , .base (.ADDI .x5 .x22 (BitVec.ofInt 12 (-1))) ]                                       -- 79
  ++ rowPtrCode .x10 .x5 ++                                                               -- 80..82
  [ .base (.ADDI .x11 .x20 (0 : BitVec 12)), .base (.JAL .x1 (relJalOff 84 138)) ]       -- 83..84

def fpEuclidDualCode (myBase : Nat) (B : Step0LeafBases) : List Instruction :=
  euclidPrologueCode ++ dualBodyCode ++ euclidEpilogueCode ++
  rowSwapCode ++ rowAddMulCode (myBase + 131) B ++ rowNegCode (myBase + 157) B

theorem fpEuclidDualCode_len (myBase : Nat) (B : Step0LeafBases) :
    (fpEuclidDualCode myBase B).length = 170 := by
  simp only [fpEuclidDualCode, euclidPrologueCode, dualBodyCode, euclidEpilogueCode,
    rowSwapCode, rowAddMulCode, rowNegCode, sdChain, ldChain, csSaveList, csLoadList,
    abs64Code, uAddrCode, rowPtrCode, List.length_append, List.length_map, List.length_cons, List.length_nil]

def cyEuclidDualRedStep (k : Nat) : Nat := 40 + cyRowAddMul k
def cyEuclidDualRound (k q : Nat) : Nat := 12 + 14 * q + q * cyEuclidDualRedStep k
def cyEuclidDual (k q Bu : Nat) : Nat := 80 + 22 * q + cyRowSwap k + cyRowNeg k + Bu * cyEuclidDualRound k q

private theorem dual_copy_spec {regions : MemoryRegions} {image : Image}
    {b0 bBase k a q xPtr work : Nat} {bestX : Nat → Int} {s0 : State}
    (hslice : SliceAt image b0 dualBodyCode) (hxptr : BufOk regions image xPtr q false)
    (hwork : BufOk regions image work 2048 true) (hdisj_wx : work + 16384 ≤ xPtr ∨ xPtr + 8 * q ≤ work)
    (hq28 : q ≤ 28) (hpc : s0.pc = pcAt b0) (hR : EuclidRegs bBase k a q work s0)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 xPtr) (hx_mem : ∀ t < q, rdW s0 (xPtr + 8 * t) = BitVec.ofInt 64 (bestX t)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (5 + 7 * q) (5 + 7 * q) ∧
      sf.pc = pcAt (b0 + 11) ∧ EuclidRegs bBase k a q work sf ∧ MemOnlyIn s0 sf (work + 128) (work + 128 + 8 * q) ∧
      (∀ t < q, rdW sf (work + 128 + 8 * t) = BitVec.ofInt 64 (bestX (q - 1 - t))) := by
  have hwlt := hwork.lt_pow64; have hxlt := hxptr.lt_pow64
  obtain ⟨s1, r1, p1, m1, x5_1, g1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc) hpc (by decide)
  obtain ⟨s2, r2, p2, m2, x6_2, g2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) p1) p1 (by decide) ((g1 .x18 (by decide)).trans hR.h18) (by decide)
  obtain ⟨s3, r3, p3, m3, x7_3, g3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) p2) p2 (by decide)
  obtain ⟨s4, r4, p4, m4, x7_4, g4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) p3) p3 (by decide)
  have hm4 : s4.mem = s0.mem := m4.trans (m3.trans (m2.trans m1))
  let Inv : Nat → State → Prop := fun j st =>
    st.pc = pcAt (b0 + 4) ∧ EuclidRegs bBase k a q work st ∧ st.getReg .x5 = BitVec.ofNat 64 j ∧
    st.getReg .x6 = BitVec.ofNat 64 (work + 128 + 8 * j) ∧ st.getReg .x7 = BitVec.ofNat 64 (xPtr + 8 * (q - j)) ∧
    (∀ t < q, rdW st (xPtr + 8 * t) = BitVec.ofInt 64 (bestX t)) ∧
    (∀ t < j, rdW st (work + 128 + 8 * t) = BitVec.ofInt 64 (bestX (q - 1 - t)))
  have h0 : Inv 0 s4 := ⟨p4, hR.of_keep fun r hr => (g4 r (ek_ne hr).2.2.2.1).trans ((g3 r (ek_ne hr).2.2.2.1).trans ((g2 r (ek_ne hr).2.2.1).trans (g1 r (ek_ne hr).2.1))),
    (g4 .x5 (by decide)).trans ((g3 .x5 (by decide)).trans ((g2 .x5 (by decide)).trans (x5_1.trans sext12_zero))),
    (g4 .x6 (by decide)).trans ((g3 .x6 (by decide)).trans (by rw [x6_2, Nat.mul_zero, Nat.add_zero])),
    by rw [x7_4, g3 .x14 (by decide), g2 .x14 (by decide), g1 .x14 (by decide), hx14, x7_3, g2 .x22 (by decide), g1 .x22 (by decide), hR.h22, slli3_eq_mul8 (by omega), bv64_add, Nat.sub_zero],
    fun t ht => (rdW_eq hm4 _).trans (hx_mem t ht), fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
  have hstep : ∀ j st, j < q → Inv j st → ∃ st', GuardedRunsLe regions image st st' 7 7 ∧ MemOnlyIn st st' (work + 128) (work + 128 + 8 * q) ∧ Inv (j + 1) st' := by
    intro j st hj ⟨pcj, hRj, x5j, x6j, x7j, hxj, huj⟩
    obtain ⟨t1, rt1, pt1, mt1, gt1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) pcj) pcj (by rw [x5j, hRj.h22, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj)
    obtain ⟨t2, rt2, pt2, mt2, x7_2, gt2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) pt1) pt1 (by decide)
    have hx7_2' : t2.getReg .x7 = BitVec.ofNat 64 (xPtr + 8 * (q - 1 - j)) := by
      have hse : signExtend12 (BitVec.ofInt 12 (-8)) = BitVec.ofInt 64 (-8) := by decide
      have hm : (BitVec.ofInt 64 (-8)).toNat = 2 ^ 64 - 8 := by decide
      have hsub : xPtr + 8 * (q - j) = xPtr + 8 * (q - 1 - j) + 8 := by omega
      rw [x7_2, gt1 .x7, x7j, hse]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm, hsub]
      omega
    obtain ⟨t3, rt3, pt3, mt3, x28_3, gt3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) pt2) pt2 hxptr (i := q - 1 - j) (by omega) (by rw [hx7_2', sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨t4, rt4, pt4, w4, f4, gt4⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) pt3) pt3 hwork (i := 16 + j) (by omega) (by rw [gt3 .x6 (by decide), gt2 .x6 (by decide), gt1 .x6, x6j, sext12_zero, BitVec.add_zero]; congr 1; omega)
    obtain ⟨t5, rt5, pt5, mt5, x6_5, gt5⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) pt4) pt4 (by decide) ((gt4 .x6).trans ((gt3 .x6 (by decide)).trans ((gt2 .x6 (by decide)).trans ((gt1 .x6).trans x6j)))) (by decide)
    obtain ⟨t6, rt6, pt6, mt6, x5_6, gt6⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) pt5) pt5 (by decide) ((gt5 .x5 (by decide)).trans ((gt4 .x5).trans ((gt3 .x5 (by decide)).trans ((gt2 .x5 (by decide)).trans ((gt1 .x5).trans x5j))))) (by decide)
    obtain ⟨t7, rt7, pt7, mt7, gt7⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) pt6) pt6 (pcAt_jl b0 (by omega) (by decide) (by decide))
    have hm74 : t7.mem = t4.mem := mt7.trans (mt6.trans mt5)
    have hmem_s : MemOnlyIn st t7 (work + 128) (work + 128 + 8 * q) := fun a ha hd => by rw [rdW_eq hm74, f4 a ha (by omega), rdW_eq (mt3.trans (mt2.trans mt1))]
    refine ⟨t7, GuardedRunsLe.of_exact ((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7), hmem_s,
      pt7, hRj.of_keep fun r hr => (gt7 r).trans ((gt6 r (ek_ne hr).2.1).trans ((gt5 r (ek_ne hr).2.2.1).trans ((gt4 r).trans ((gt3 r (ek_ne hr).2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans ((gt2 r (ek_ne hr).2.2.2.1).trans (gt1 r)))))),
      (gt7 .x5).trans x5_6, (gt7 .x6).trans ((gt6 .x6 (by decide)).trans x6_5),
      (gt7 .x7).trans ((gt6 .x7 (by decide)).trans ((gt5 .x7 (by decide)).trans ((gt4 .x7).trans ((gt3 .x7 (by decide)).trans (by rw [hx7_2']; congr 1; omega))))),
      fun t ht => (hmem_s _ (by omega) (by rcases hdisj_wx with h | h <;> omega)).trans (hxj t ht), fun t ht => ?_⟩
    by_cases htj : t = j
    · subst t; rw [rdW_eq hm74, show work + 128 + 8 * j = work + 8 * (16 + j) by omega, w4, x28_3, rdW_eq (mt2.trans mt1)]; exact hxj (q - 1 - j) (by omega)
    · rw [rdW_eq hm74, f4 _ (by omega) (by omega), rdW_eq (mt3.trans (mt2.trans mt1))]; exact huj t (by omega)
  obtain ⟨sl, rl, hml, pcl, hRl, x5l, _, _, _, hul⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b (work + 128) (work + 128 + 8 * q)) (fun s => MemOnlyIn.refl s _ _) (fun _ _ _ => MemOnlyIn.trans) q hstep h0
  obtain ⟨sf, rf, pcf, mf, gf⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) pcl) pcl (by rw [x5l, hRl.h22, bv64_toNat_eq (by omega)]) (pcAt_br b0 (by omega) (by decide) (by decide))
  refine ⟨sf, (((GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo r4)).thenDo rl).thenDo (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
    pcf, hRl.of_keep fun r _ => gf r, (MemOnlyIn.of_mem_eq hm4 _ _).trans (hml.trans (MemOnlyIn.of_mem_eq mf _ _)),
    fun t ht => (rdW_eq mf _).trans (hul t ht)⟩

private theorem dual_scan_spec {regions : MemoryRegions} {image : Image}
    {b0 bBase k a q work : Nat} {u : Nat → Int} {s0 : State}
    (hslice : SliceAt image b0 dualBodyCode) (hwork : BufOk regions image work 2048 true)
    (hq28 : q ≤ 28) (hu_b : ∀ t < q, (u t).natAbs < 2 ^ 62)
    (hpc : s0.pc = pcAt (b0 + 11)) (hR : EuclidRegs bBase k a q work s0)
    (hu_w : ∀ t < q, rdW s0 (work + 128 + 8 * t) = BitVec.ofInt 64 (u t)) :
    ∃ (sf : State) (nz mp ma : Nat), GuardedRunsLe regions image s0 sf (6 + 14 * q) (6 + 14 * q) ∧
      sf.pc = pcAt (b0 + 30) ∧ sf.mem = s0.mem ∧ EuclidRegs bBase k a q work sf ∧
      sf.getReg .x13 = BitVec.ofNat 64 nz ∧ sf.getReg .x24 = BitVec.ofNat 64 mp ∧ sf.getReg .x15 = BitVec.ofNat 64 ma ∧
      nz ≤ q ∧ (nz = 0 → ∀ t < q, u t = 0) ∧
      (0 < nz → mp < q ∧ u mp ≠ 0 ∧ ma = (u mp).natAbs ∧ ∀ t < q, u t ≠ 0 → ma ≤ (u t).natAbs) ∧
      (nz = 1 → ∀ t < q, u t ≠ 0 → t = mp) ∧ (1 < nz → ∃ t1 < q, ∃ t2 < q, t1 ≠ t2 ∧ u t1 ≠ 0 ∧ u t2 ≠ 0) := by
  have hsl_a : SliceAt image (b0 + 19) (abs64Code .x28 .x7) := hslice.of_subslice_eq (off := 19) (by decide) rfl
  obtain ⟨s1, r1, p1, m1, x5_1, g1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc) hpc (by decide)
  obtain ⟨s2, r2, p2, m2, x6_2, g2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) p1) p1 (by decide) ((g1 .x18 (by decide)).trans hR.h18) (by decide)
  obtain ⟨s3, r3, p3, m3, x13_3, g3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) p2) p2 (by decide)
  obtain ⟨s4, r4, p4, m4, x24_4, g4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) p3) p3 (by decide)
  obtain ⟨s5, r5, p5, m5, x15_5, g5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) p4) p4 (by decide)
  have hm5 : s5.mem = s0.mem := m5.trans (m4.trans (m3.trans (m2.trans m1)))
  let Inv : Nat → State → Prop := fun j st =>
    st.pc = pcAt (b0 + 16) ∧ st.mem = s0.mem ∧ EuclidRegs bBase k a q work st ∧
    st.getReg .x5 = BitVec.ofNat 64 j ∧ st.getReg .x6 = BitVec.ofNat 64 (work + 128 + 8 * j) ∧
    ∃ nz mp ma, st.getReg .x13 = BitVec.ofNat 64 nz ∧ st.getReg .x24 = BitVec.ofNat 64 mp ∧ st.getReg .x15 = BitVec.ofNat 64 ma ∧
      nz ≤ j ∧ (nz = 0 → ∀ t < j, u t = 0) ∧
      (0 < nz → mp < j ∧ u mp ≠ 0 ∧ ma = (u mp).natAbs ∧ ∀ t < j, u t ≠ 0 → ma ≤ (u t).natAbs) ∧
      (nz = 1 → ∀ t < j, u t ≠ 0 → t = mp) ∧ (1 < nz → ∃ t1 < j, ∃ t2 < j, t1 ≠ t2 ∧ u t1 ≠ 0 ∧ u t2 ≠ 0)
  have hR5 : EuclidRegs bBase k a q work s5 :=
    ⟨(g5 .x18 (by decide)).trans ((g4 .x18 (by decide)).trans ((g3 .x18 (by decide)).trans ((g2 .x18 (by decide)).trans ((g1 .x18 (by decide)).trans hR.h18)))),
     (g5 .x19 (by decide)).trans ((g4 .x19 (by decide)).trans ((g3 .x19 (by decide)).trans ((g2 .x19 (by decide)).trans ((g1 .x19 (by decide)).trans hR.h19)))),
     (g5 .x20 (by decide)).trans ((g4 .x20 (by decide)).trans ((g3 .x20 (by decide)).trans ((g2 .x20 (by decide)).trans ((g1 .x20 (by decide)).trans hR.h20)))),
     (g5 .x21 (by decide)).trans ((g4 .x21 (by decide)).trans ((g3 .x21 (by decide)).trans ((g2 .x21 (by decide)).trans ((g1 .x21 (by decide)).trans hR.h21)))),
     (g5 .x22 (by decide)).trans ((g4 .x22 (by decide)).trans ((g3 .x22 (by decide)).trans ((g2 .x22 (by decide)).trans ((g1 .x22 (by decide)).trans hR.h22)))),
     (g5 .x23 (by decide)).trans ((g4 .x23 (by decide)).trans ((g3 .x23 (by decide)).trans ((g2 .x23 (by decide)).trans ((g1 .x23 (by decide)).trans hR.h23))))⟩
  have h0 : Inv 0 s5 := ⟨p5, hm5, hR5,
    (g5 .x5 (by decide)).trans ((g4 .x5 (by decide)).trans ((g3 .x5 (by decide)).trans ((g2 .x5 (by decide)).trans (x5_1.trans sext12_zero)))),
    (g5 .x6 (by decide)).trans ((g4 .x6 (by decide)).trans ((g3 .x6 (by decide)).trans (by rw [x6_2, Nat.mul_zero, Nat.add_zero]))),
    0, 0, 0, (g5 .x13 (by decide)).trans ((g4 .x13 (by decide)).trans (x13_3.trans sext12_zero)),
    (g5 .x24 (by decide)).trans (x24_4.trans sext12_zero), x15_5.trans sext12_zero,
    le_rfl, fun _ _ ht => absurd ht (Nat.not_lt_zero _), fun h => absurd h (Nat.lt_irrefl 0), fun h => by omega, fun h => by omega⟩
  have hstep : ∀ j st, j < q → Inv j st → ∃ st', GuardedRunsLe regions image st st' 14 14 ∧ st'.mem = st.mem ∧ Inv (j + 1) st' := by
    intro j st hj ⟨pcj, hmj, hRj, x5j, x6j, nz, mp, ma, x13j, x24j, x15j, hnz_le, hnz0, hnzp, hnz1, hnz2⟩
    have huj_b := hu_b j hj
    obtain ⟨t1, rt1, pt1, mt1, gt1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) pcj) pcj (by rw [x5j, hRj.h22, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj)
    obtain ⟨t2, rt2, pt2, mt2, x7_2, gt2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) pt1) pt1 hwork.toRead (i := 16 + j) (by omega) (by rw [gt1 .x6, x6j, sext12_zero, BitVec.add_zero]; congr 1; omega) (by decide)
    have hx7_eq : t2.getReg .x7 = BitVec.ofInt 64 (u j) := by rw [x7_2, rdW_eq (mt1.trans hmj), show work + 8 * (16 + j) = work + 128 + 8 * j by omega]; exact hu_w j hj
    have hfin : ∀ (sn : State) (nz1 mp1 ma1 : Nat), GuardedRunsLe regions image t2 sn 9 9 → sn.pc = pcAt (b0 + 27) → sn.mem = s0.mem →
        EuclidRegs bBase k a q work sn → sn.getReg .x5 = BitVec.ofNat 64 j → sn.getReg .x6 = BitVec.ofNat 64 (work + 128 + 8 * j) →
        sn.getReg .x13 = BitVec.ofNat 64 nz1 → sn.getReg .x24 = BitVec.ofNat 64 mp1 → sn.getReg .x15 = BitVec.ofNat 64 ma1 →
        nz1 ≤ j + 1 → (nz1 = 0 → ∀ t < j + 1, u t = 0) →
        (0 < nz1 → mp1 < j + 1 ∧ u mp1 ≠ 0 ∧ ma1 = (u mp1).natAbs ∧ ∀ t < j + 1, u t ≠ 0 → ma1 ≤ (u t).natAbs) →
        (nz1 = 1 → ∀ t < j + 1, u t ≠ 0 → t = mp1) → (1 < nz1 → ∃ t1 < j + 1, ∃ t2 < j + 1, t1 ≠ t2 ∧ u t1 ≠ 0 ∧ u t2 ≠ 0) →
        ∃ st', GuardedRunsLe regions image st st' 14 14 ∧ st'.mem = st.mem ∧ Inv (j + 1) st' := by
      intro sn nz1 mp1 ma1 rmid pn mn hRn h5n h6n h13n h24n h15n hle' h0' hp' h1' h2'
      obtain ⟨e1, re1, pe1, me1, x6e, ge1⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) pn) pn (by decide) h6n (by decide)
      obtain ⟨e2, re2, pe2, me2, x5e, ge2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) pe1) pe1 (by decide) ((ge1 .x5 (by decide)).trans h5n) (by decide)
      obtain ⟨e3, re3, pe3, me3, ge3⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) pe2) pe2 (pcAt_jl b0 (by omega) (by decide) (by decide))
      exact ⟨e3, (((GuardedRunsLe.of_exact (rt1.thenDo rt2)).thenDo rmid).thenDo (GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo re3))).mono (by omega) (by omega),
        (me3.trans (me2.trans (me1.trans mn))).trans hmj.symm, pe3, me3.trans (me2.trans (me1.trans mn)),
        hRn.of_keep fun r hr => (ge3 r).trans ((ge2 r (ek_ne hr).2.1).trans (ge1 r (ek_ne hr).2.2.1)),
        (ge3 .x5).trans x5e, (ge3 .x6).trans ((ge2 .x6 (by decide)).trans x6e),
        nz1, mp1, ma1, (ge3 .x13).trans ((ge2 .x13 (by decide)).trans ((ge1 .x13 (by decide)).trans h13n)),
        (ge3 .x24).trans ((ge2 .x24 (by decide)).trans ((ge1 .x24 (by decide)).trans h24n)),
        (ge3 .x15).trans ((ge2 .x15 (by decide)).trans ((ge1 .x15 (by decide)).trans h15n)), hle', h0', hp', h1', h2'⟩
    have hm2 : t2.mem = s0.mem := mt2.trans (mt1.trans hmj)
    have hR2 : EuclidRegs bBase k a q work t2 := hRj.of_keep fun r hr => (gt2 r (ek_ne hr).2.2.2.1).trans (gt1 r)
    have h5_2 : t2.getReg .x5 = BitVec.ofNat 64 j := (gt2 .x5 (by decide)).trans ((gt1 .x5).trans x5j)
    have h6_2 : t2.getReg .x6 = BitVec.ofNat 64 (work + 128 + 8 * j) := (gt2 .x6 (by decide)).trans ((gt1 .x6).trans x6j)
    have h13_2 : t2.getReg .x13 = BitVec.ofNat 64 nz := (gt2 .x13 (by decide)).trans ((gt1 .x13).trans x13j)
    have h24_2 : t2.getReg .x24 = BitVec.ofNat 64 mp := (gt2 .x24 (by decide)).trans ((gt1 .x24).trans x24j)
    have h15_2 : t2.getReg .x15 = BitVec.ofNat 64 ma := (gt2 .x15 (by decide)).trans ((gt1 .x15).trans x15j)
    by_cases huj0 : u j = 0
    · obtain ⟨t3, rt3, pt3, mt3, gt3⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) pt2) pt2 (by rw [hx7_eq, huj0, getReg_x0]; rfl) (pcAt_br b0 (by omega) (by decide) (by decide))
      exact hfin t3 nz mp ma ((GuardedRunsLe.of_exact rt3).mono (by omega) (by omega)) pt3 (mt3.trans hm2) (hR2.of_keep fun r _ => gt3 r)
        ((gt3 .x5).trans h5_2) ((gt3 .x6).trans h6_2) ((gt3 .x13).trans h13_2) ((gt3 .x24).trans h24_2) ((gt3 .x15).trans h15_2)
        (by omega) (fun h t ht => by
          by_cases htj : t = j
          · subst t; exact huj0
          · exact hnz0 h t (by omega))
        (fun h => let ⟨h1, h2, h3, h4⟩ := hnzp h; ⟨by omega, h2, h3, fun t ht htn => h4 t (by have : t ≠ j := fun hc => htn (hc ▸ huj0); omega) htn⟩)
        (fun h t ht htn => hnz1 h t (by have : t ≠ j := fun hc => htn (hc ▸ huj0); omega) htn)
        (fun h => let ⟨t1, ht1, t2, ht2, hne, hu1, hu2⟩ := hnz2 h; ⟨t1, by omega, t2, by omega, hne, hu1, hu2⟩)
    · obtain ⟨t3, rt3, pt3, mt3, gt3⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) pt2) pt2 (by rw [hx7_eq, getReg_x0]; exact bv64_ofInt_ne_zero (by omega) (by omega) huj0)
      obtain ⟨t4, rt4, pt4, mt4, x28_4, gt4⟩ := abs64_spec (regions := regions) hsl_a (by decide) (by decide) (by omega) (by omega) pt3 ((gt3 .x7).trans hx7_eq)
      have hm4' : t4.mem = s0.mem := mt4.trans (mt3.trans hm2)
      have gk4 : ∀ r, r ≠ .x28 → t4.getReg r = t2.getReg r := fun r hr => (gt4 r hr).trans (gt3 r)
      have hset : ∀ (sm : State), GuardedRunsLe regions image t2 sm 6 6 → sm.pc = pcAt (b0 + 24) → sm.mem = s0.mem →
          EuclidRegs bBase k a q work sm → sm.getReg .x5 = BitVec.ofNat 64 j → sm.getReg .x6 = BitVec.ofNat 64 (work + 128 + 8 * j) →
          sm.getReg .x13 = BitVec.ofNat 64 nz → sm.getReg .x28 = BitVec.ofNat 64 (u j).natAbs →
          (nz = 0 ∨ (0 < nz ∧ (u j).natAbs < ma)) →
          ∃ st', GuardedRunsLe regions image st st' 14 14 ∧ st'.mem = st.mem ∧ Inv (j + 1) st' := by
        intro sm rsm pm mm hRm h5m h6m h13m h28m hcond
        obtain ⟨a1, ra1, pa1, ma1', x24a, ga1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) pm) pm (by decide)
        obtain ⟨a2, ra2, pa2, ma2', x15a, ga2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) pa1) pa1 (by decide)
        obtain ⟨a3, ra3, pa3, ma3', x13a, ga3⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) pa2) pa2 (by decide) ((ga2 .x13 (by decide)).trans ((ga1 .x13 (by decide)).trans h13m)) (by decide)
        refine hfin a3 (nz + 1) j (u j).natAbs ((rsm.thenDo (GuardedRunsLe.of_exact ((ra1.thenDo ra2).thenDo ra3))).mono (by omega) (by omega))
          pa3 (ma3'.trans (ma2'.trans (ma1'.trans mm)))
          ⟨(ga3 .x18 (by decide)).trans ((ga2 .x18 (by decide)).trans ((ga1 .x18 (by decide)).trans hRm.h18)),
           (ga3 .x19 (by decide)).trans ((ga2 .x19 (by decide)).trans ((ga1 .x19 (by decide)).trans hRm.h19)),
           (ga3 .x20 (by decide)).trans ((ga2 .x20 (by decide)).trans ((ga1 .x20 (by decide)).trans hRm.h20)),
           (ga3 .x21 (by decide)).trans ((ga2 .x21 (by decide)).trans ((ga1 .x21 (by decide)).trans hRm.h21)),
           (ga3 .x22 (by decide)).trans ((ga2 .x22 (by decide)).trans ((ga1 .x22 (by decide)).trans hRm.h22)),
           (ga3 .x23 (by decide)).trans ((ga2 .x23 (by decide)).trans ((ga1 .x23 (by decide)).trans hRm.h23))⟩
          ((ga3 .x5 (by decide)).trans ((ga2 .x5 (by decide)).trans ((ga1 .x5 (by decide)).trans h5m)))
          ((ga3 .x6 (by decide)).trans ((ga2 .x6 (by decide)).trans ((ga1 .x6 (by decide)).trans h6m)))
          x13a ((ga3 .x24 (by decide)).trans ((ga2 .x24 (by decide)).trans (x24a.trans h5m)))
          ((ga3 .x15 (by decide)).trans (x15a.trans ((ga1 .x28 (by decide)).trans h28m)))
          (by omega) (fun h => by omega) ?_ ?_ ?_
        · intro _; refine ⟨by omega, huj0, rfl, fun t ht htn => ?_⟩
          by_cases htj : t = j
          · subst t; exact le_rfl
          · rcases hcond with rfl | ⟨hp, hlt⟩
            · exact absurd (hnz0 rfl t (by omega)) htn
            · have := (hnzp hp).2.2.2 t (by omega) htn; omega
        · intro h1 t ht htn
          by_cases htj : t = j
          · exact htj
          · exact absurd (hnz0 (by omega) t (by omega)) htn
        · intro hgt
          rcases hcond with rfl | ⟨hp, _⟩
          · omega
          · have hmp := (hnzp hp).1
            exact ⟨mp, by omega, j, by omega, by omega, (hnzp hp).2.1, huj0⟩
      by_cases hnz_z : nz = 0
      · obtain ⟨t5, rt5, pt5, mt5, gt5⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) pt4) pt4 (by rw [gk4 .x13 (by decide), h13_2, hnz_z, getReg_x0]) (pcAt_br b0 (by omega) (by decide) (by decide))
        exact hset t5 ((((GuardedRunsLe.of_exact rt3).thenDo rt4).thenDo (GuardedRunsLe.of_exact rt5)).mono (by omega) (by omega))
          pt5 (mt5.trans hm4') (hR2.of_keep fun r hr => (gt5 r).trans (gk4 r (ek_ne hr).2.2.2.2.2.2.2.2.2.2.2.2.2.1))
          ((gt5 .x5).trans ((gk4 .x5 (by decide)).trans h5_2)) ((gt5 .x6).trans ((gk4 .x6 (by decide)).trans h6_2))
          ((gt5 .x13).trans ((gk4 .x13 (by decide)).trans h13_2)) ((gt5 .x28).trans x28_4) (Or.inl hnz_z)
      · have hnz_pos : 0 < nz := Nat.pos_of_ne_zero hnz_z
        obtain ⟨hmp_lt, hmp_nz, hma_eq, hma_min⟩ := hnzp hnz_pos
        have hma_b : ma < 2 ^ 62 := by rw [hma_eq]; exact hu_b mp (by omega)
        obtain ⟨t5, rt5, pt5, mt5, gt5⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) pt4) pt4 (by rw [gk4 .x13 (by decide), h13_2, getReg_x0]; exact bv64_ofNat_ne_of_ne (by omega) (by decide) hnz_z)
        by_cases hlt_m : (u j).natAbs < ma
        · obtain ⟨t6, rt6, pt6, mt6, gt6⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) pt5) pt5
            (by rw [gt5 .x28, x28_4, gt5 .x15, gk4 .x15 (by decide), h15_2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hlt_m)
          exact hset t6 (((((GuardedRunsLe.of_exact rt3).thenDo rt4).thenDo (GuardedRunsLe.of_exact rt5)).thenDo (GuardedRunsLe.of_exact rt6)).mono (by omega) (by omega))
            pt6 (mt6.trans (mt5.trans hm4')) (hR2.of_keep fun r hr => (gt6 r).trans ((gt5 r).trans (gk4 r (ek_ne hr).2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
            ((gt6 .x5).trans ((gt5 .x5).trans ((gk4 .x5 (by decide)).trans h5_2))) ((gt6 .x6).trans ((gt5 .x6).trans ((gk4 .x6 (by decide)).trans h6_2)))
            ((gt6 .x13).trans ((gt5 .x13).trans ((gk4 .x13 (by decide)).trans h13_2))) ((gt6 .x28).trans ((gt5 .x28).trans x28_4)) (Or.inr ⟨hnz_pos, hlt_m⟩)
        · obtain ⟨t6, rt6, pt6, mt6, gt6⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) pt5) pt5
            (by rw [gt5 .x28, x28_4, gt5 .x15, gk4 .x15 (by decide), h15_2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
            (pcAt_br b0 (by omega) (by decide) (by decide))
          obtain ⟨t7, rt7, pt7, mt7, x13_7, gt7⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) pt6) pt6 (by decide) ((gt6 .x13).trans ((gt5 .x13).trans ((gk4 .x13 (by decide)).trans h13_2))) (by decide)
          exact hfin t7 (nz + 1) mp ma (((((GuardedRunsLe.of_exact rt3).thenDo rt4).thenDo (GuardedRunsLe.of_exact (rt5.thenDo rt6))).thenDo (GuardedRunsLe.of_exact rt7)).mono (by omega) (by omega))
            pt7 (mt7.trans (mt6.trans (mt5.trans hm4')))
            (hR2.of_keep fun r hr => (gt7 r (ek_ne hr).2.2.2.2.2.2.2.1).trans ((gt6 r).trans ((gt5 r).trans (gk4 r (ek_ne hr).2.2.2.2.2.2.2.2.2.2.2.2.2.1))))
            ((gt7 .x5 (by decide)).trans ((gt6 .x5).trans ((gt5 .x5).trans ((gk4 .x5 (by decide)).trans h5_2))))
            ((gt7 .x6 (by decide)).trans ((gt6 .x6).trans ((gt5 .x6).trans ((gk4 .x6 (by decide)).trans h6_2))))
            x13_7 ((gt7 .x24 (by decide)).trans ((gt6 .x24).trans ((gt5 .x24).trans ((gk4 .x24 (by decide)).trans h24_2))))
            ((gt7 .x15 (by decide)).trans ((gt6 .x15).trans ((gt5 .x15).trans ((gk4 .x15 (by decide)).trans h15_2))))
            (by omega) (fun h => by omega) (fun _ => ⟨by omega, hmp_nz, hma_eq, fun t ht htn => by
              by_cases htj : t = j
              · subst t; omega
              · exact hma_min t (by omega) htn⟩)
            (fun h => by omega) (fun _ => ⟨mp, by omega, j, by omega, by omega, hmp_nz, huj0⟩)
  obtain ⟨sl, rl, hml, pcl, msl, hRl, x5l, _, nz, mp, ma, x13l, x24l, x15l, hle, h0', hp', h1', h2'⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => b.mem = a.mem) (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1) q hstep h0
  obtain ⟨sf, rf, pcf, mf, gf⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) pcl) pcl (by rw [x5l, hRl.h22, bv64_toNat_eq (by omega)]) (pcAt_br b0 (by omega) (by decide) (by decide))
  refine ⟨sf, nz, mp, ma, (((GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5)).thenDo rl).thenDo (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
    pcf, mf.trans msl, hRl.of_keep fun r _ => gf r, (gf .x13).trans x13l, (gf .x24).trans x24l, (gf .x15).trans x15l, hle, h0', hp', h1', h2'⟩

private theorem dual_red_apply {regions : MemoryRegions} {image : Image}
    {myBase bBase k a q work p i U0 M0 : Nat} {B : Step0LeafBases} {y : Fin k → ℝ}
    {u : Nat → Int} {Bmat : Nat → Nat → Int} {st : State}
    (hslice : SliceAt image myBase (fpEuclidDualCode myBase B)) (hB : B.SlicesOk image) (hmy : myBase + 170 < 2 ^ 17)
    (hmat : BufOk regions image bBase (4 * k * k) true) (hwork : BufOk regions image work 2048 true)
    (hdisj_bw : bBase + 32 * (k * k) ≤ work ∨ work + 16384 ≤ bBase)
    (hk65 : k ≤ 65) (haq : a + q ≤ k) (hq28 : q ≤ 28) (hpq : p < q) (hiq : i < q) (hne : i ≠ p)
    (hU0 : U0 < 2 ^ 61) (h3UM : ((3 * U0 * M0 : Nat) : Int) < 2 ^ 255)
    (hup : u p ≠ 0) (hu_le : ∀ t < q, (u t).natAbs ≤ U0) (hMp : rowMax k Bmat (a + p) ≤ M0) (hMi : rowMax k Bmat (a + i) ≤ M0)
    (hdot : ∀ t < q, dualDot y Bmat (a + t) = (u t : ℝ))
    (hpc : st.pc = pcAt (myBase + 19 + 50)) (hR : EuclidRegs bBase k a q work st)
    (hx8 : st.getReg .x8 = BitVec.ofNat 64 i) (hx9 : st.getReg .x9 = BitVec.ofNat 64 ((u p).natAbs / 2))
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 p) (hx5 : st.getReg .x5 = BitVec.ofNat 64 (work + 128 + 8 * i))
    (hx6 : st.getReg .x6 = BitVec.ofInt 64 (u i)) (hx7 : st.getReg .x7 = BitVec.ofInt 64 (u p))
    (hx29 : st.getReg .x29 = BitVec.ofInt 64 (balancedQ (u i) (u p)))
    (hu_w : ∀ t < q, rdW st (work + 128 + 8 * t) = BitVec.ofInt 64 (u t))
    (hB_mem : ∀ row < k, ∀ c < k, getS st (bBase + 32 * (row * k + c)) 4 = Bmat row c) :
    let qv := balancedQ (u i) (u p)
    let u1 := fun t => if t = i then u i - qv * u p else u t
    let B1 := addmulRow Bmat (a + i) (a + p) (-qv)
    ∃ sf : State, GuardedRunsLe regions image st sf (18 + cyRowAddMul k) (18 + cyRowAddMul k) ∧
      sf.pc = pcAt (myBase + 19 + 34) ∧ EuclidRegs bBase k a q work sf ∧
      sf.getReg .x8 = BitVec.ofNat 64 (i + 1) ∧ sf.getReg .x9 = BitVec.ofNat 64 ((u p).natAbs / 2) ∧ sf.getReg .x24 = BitVec.ofNat 64 p ∧
      MemExcept st sf (BodyMod bBase k a q work) ∧ SameRowBlock a q (toFinRow k Bmat) (toFinRow k B1) ∧
      (u p).natAbs * rowMax k B1 (a + i) ≤ 3 * U0 * M0 ∧ (∀ t < q, dualDot y B1 (a + t) = (u1 t : ℝ)) ∧
      (∀ t < q, rdW sf (work + 128 + 8 * t) = BitVec.ofInt 64 (u1 t)) ∧
      (∀ row < k, ∀ c < k, getS sf (bBase + 32 * (row * k + c)) 4 = B1 row c) := by
  dsimp only; set qv := balancedQ (u i) (u p); set rem := u i - qv * u p
  have hwlt := hwork.lt_pow64
  have hbq := balancedQ_spec (ui := u i) hup
  have hqm : qv.natAbs * (u p).natAbs ≤ (u i).natAbs + (u p).natAbs / 2 := hbq.2.1
  have hui_le := hu_le i hiq; have hup_le := hu_le p hpq; have hup_pos : 1 ≤ (u p).natAbs := Int.natAbs_pos.mpr hup
  have hqv_le : qv.natAbs ≤ 2 * U0 := by have : qv.natAbs ≤ qv.natAbs * (u p).natAbs := Nat.le_mul_of_pos_right _ hup_pos; omega
  have hrm_i : (u p).natAbs * rowMax k (addmulRow Bmat (a + i) (a + p) (-qv)) (a + i) ≤ 3 * U0 * M0 := by
    have h1 := rowMax_addmul_dst_le (k := k) (dst := a + i) (src := a + p) (qv := -qv) (B := Bmat)
    rw [Int.natAbs_neg] at h1
    have h2 : (u p).natAbs * (rowMax k Bmat (a + i) + qv.natAbs * rowMax k Bmat (a + p)) ≤ (u p).natAbs * M0 + (qv.natAbs * (u p).natAbs) * M0 := by
      have : (u p).natAbs * rowMax k Bmat (a + i) ≤ (u p).natAbs * M0 := Nat.mul_le_mul_left _ hMi
      have : (u p).natAbs * (qv.natAbs * rowMax k Bmat (a + p)) ≤ (qv.natAbs * (u p).natAbs) * M0 := by
        rw [show (u p).natAbs * (qv.natAbs * rowMax k Bmat (a + p)) = (qv.natAbs * (u p).natAbs) * rowMax k Bmat (a + p) by ring]
        exact Nat.mul_le_mul_left _ hMp
      nlinarith
    have h3 : (u p).natAbs * M0 + (qv.natAbs * (u p).natAbs) * M0 ≤ 3 * U0 * M0 := by
      have hsum : (u p).natAbs + qv.natAbs * (u p).natAbs ≤ 3 * U0 := by omega
      have hmul := Nat.mul_le_mul_right M0 hsum; rw [Nat.add_mul] at hmul; exact hmul
    exact (Nat.mul_le_mul_left _ h1).trans (h2.trans h3)
  have hsl_b : SliceAt image (myBase + 19) dualBodyCode := hslice.of_subslice_eq (off := 19) (by rw [fpEuclidDualCode_len]; decide) rfl
  have hsl_rp1 : SliceAt image (myBase + 19 + 53) (rowPtrCode .x10 .x8) := hsl_b.of_subslice_eq (off := 53) (by decide) rfl
  have hsl_rp2 : SliceAt image (myBase + 19 + 56) (rowPtrCode .x11 .x24) := hsl_b.of_subslice_eq (off := 56) (by decide) rfl
  have hsl_am : SliceAt image (myBase + 131) (rowAddMulCode (myBase + 131) B) :=
    hslice.of_subslice_eq (off := 131) (by rw [fpEuclidDualCode_len, rowAddMulCode_len]; decide)
      (by simp only [fpEuclidDualCode, euclidPrologueCode, dualBodyCode, euclidEpilogueCode, rowSwapCode, rowAddMulCode, rowNegCode, sdChain, ldChain, csSaveList, csLoadList, abs64Code, uAddrCode, rowPtrCode]; rfl)
  obtain ⟨s1, r1, p1, m1, x30_1, g1⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl_b (k := 50) (by decide) hpc) hpc (by decide)
  obtain ⟨s2, r2, p2, m2, x30_2, g2⟩ := step_sub_ex (regions := regions) (fetch_of_slice hsl_b (k := 51) (by decide) p1) p1 (by decide)
  have hx30_eq : s2.getReg .x30 = BitVec.ofInt 64 rem := by rw [x30_2, g1 .x6 (by decide), hx6, x30_1, hx29, hx7, bv64_ofInt_mul, bv64_ofInt_sub]
  obtain ⟨s3, r3, p3, w3, f3, g3⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl_b (k := 52) (by decide) p2) p2 hwork (i := 16 + i) (by omega)
    (by rw [g2 .x5 (by decide), g1 .x5 (by decide), hx5, sext12_zero, BitVec.add_zero]; congr 1; omega)
  have gk3 : ∀ r, EuclidKeep r → s3.getReg r = st.getReg r := fun r hr => (g3 r).trans ((g2 r (ek_ne hr).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (g1 r (ek_ne hr).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
  obtain ⟨s4, r4, p4, m4, x10_4, g4⟩ := rowPtr_spec (regions := regions) hsl_rp1 (by decide) (by decide) (by decide) p3 (hR.of_keep gk3) ((gk3 .x8 (by decide)).trans hx8)
  obtain ⟨s5, r5, p5, m5, x11_5, g5⟩ := rowPtr_spec (regions := regions) hsl_rp2 (by decide) (by decide) (by decide) p4 ((hR.of_keep gk3).of_keep fun r hr => g4 r (ek_ne hr).2.2.2.2.1) ((g4 .x24 (by decide)).trans ((gk3 .x24 (by decide)).trans hx24))
  obtain ⟨s6, r6, p6, m6, x12_6, g6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl_b (k := 59) (by decide) p5) p5 (by decide)
  obtain ⟨s7, r7, p7, m7, x13_7, g7⟩ := step_sub_ex (regions := regions) (fetch_of_slice hsl_b (k := 60) (by decide) p6) p6 (by decide)
  obtain ⟨s8, r8, p8, m8, x1_8, g8⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl_b (k := 61) (by decide) p7) p7
    (by have := pcAt_jl (myBase + 19) (a := myBase + 19 + 61) (fromIdx := 61) (toIdx := 112) rfl (by decide) (by decide); simpa only [show myBase + 19 + 112 = myBase + 131 by omega] using this) (by decide)
  have hm83 : s8.mem = s3.mem := m8.trans (m7.trans (m6.trans (m5.trans m4)))
  have gk8 : ∀ r, EuclidKeep r → s8.getReg r = st.getReg r := fun r hr =>
    (g8 r (ek_ne hr).1).trans ((g7 r (ek_ne hr).2.2.2.2.2.2.2.1).trans ((g6 r (ek_ne hr).2.2.2.2.2.2.1).trans ((g5 r (ek_ne hr).2.2.2.2.2.1).trans ((g4 r (ek_ne hr).2.2.2.2.1).trans (gk3 r hr)))))
  have h13_8 : s8.getReg .x13 = BitVec.ofInt 64 (-qv) := by
    rw [g8 .x13 (by decide), x13_7, getReg_x0, g6 .x29 (by decide), g5 .x29 (by decide), g4 .x29 (by decide), g3 .x29, g2 .x29 (by decide), g1 .x29 (by decide), hx29, bv64_zero_sub_ofInt]
  have hfit_m : ∀ c < k, |(-qv) * Bmat (a + p) c| < 2 ^ 255 := fun c hc => by
    have h1 : ((-qv) * Bmat (a + p) c).natAbs ≤ qv.natAbs * (u p).natAbs * M0 := by
      rw [Int.natAbs_mul, Int.natAbs_neg]; exact (Nat.mul_le_mul_left _ (natAbs_le_rowMax hc |>.trans hMp)).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hup_pos))
    have h2 : qv.natAbs * (u p).natAbs * M0 ≤ 3 * U0 * M0 := by
      have hq3 : qv.natAbs * (u p).natAbs ≤ 3 * U0 := by omega
      exact Nat.mul_le_mul_right M0 hq3
    rw [← Int.natCast_natAbs]; have : ((-qv) * Bmat (a + p) c).natAbs ≤ 3 * U0 * M0 := h1.trans h2; omega
  have hfit_a : ∀ c < k, |Bmat (a + i) c + (-qv) * Bmat (a + p) c| < 2 ^ 255 := fun c hc => by
    have h1 : (Bmat (a + i) c + (-qv) * Bmat (a + p) c).natAbs ≤ rowMax k (addmulRow Bmat (a + i) (a + p) (-qv)) (a + i) := by
      simpa only [addmulRow, ↓reduceIte] using natAbs_le_rowMax (B := addmulRow Bmat (a + i) (a + p) (-qv)) (r := a + i) hc
    have h2 : (Bmat (a + i) c + (-qv) * Bmat (a + p) c).natAbs ≤ 3 * U0 * M0 := (h1.trans (Nat.le_mul_of_pos_left _ hup_pos)).trans hrm_i
    rw [← Int.natCast_natAbs]; omega
  have hB8 : ∀ row < k, ∀ c < k, getS s8 (bBase + 32 * (row * k + c)) 4 = Bmat row c := fun row hrow c hc => by
    have hlt := (rowBuf_ok hmat hrow).lt_pow64
    have hbd := rowEntry_le hrow hc
    exact (getS_congr (L := 4) fun j hj => by
      rw [rdW_eq hm83, f3 (bBase + 32 * (row * k + c) + 8 * j) (by omega) (by rcases hdisj_bw with h | h <;> omega), rdW_eq (m2.trans m1)]).trans (hB_mem row hrow c hc)
  obtain ⟨s9, r9, p9, gk9, hmem9, hB9⟩ :=
    rowAddMul_spec (dst := a + i) (src := a + p) (qv := -qv) hsl_am hB (by omega) hmat hwork hdisj_bw hk65 (by omega) (by omega) (by omega) (by omega) (by omega)
      hfit_m hfit_a (ret_lt_pow64_of_small (by omega)) p8 x1_8
      ((g8 .x10 (by decide)).trans ((g7 .x10 (by decide)).trans ((g6 .x10 (by decide)).trans ((g5 .x10 (by decide)).trans x10_4))))
      ((g8 .x11 (by decide)).trans ((g7 .x11 (by decide)).trans ((g6 .x11 (by decide)).trans x11_5)))
      ((g8 .x12 (by decide)).trans ((g7 .x12 (by decide)).trans (x12_6.trans ((g5 .x20 (by decide)).trans ((g4 .x20 (by decide)).trans ((gk3 .x20 (by decide)).trans hR.h20))))))
      h13_8 ((gk8 .x18 (by decide)).trans hR.h18) hB8
  obtain ⟨s10, r10, p10, m10, x8_10, g10⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl_b (k := 62) (by decide) p9) p9 (by decide) ((gk9 .x8 (by decide)).trans ((gk8 .x8 (by decide)).trans hx8)) (by decide)
  obtain ⟨sf, rf, pf, mf, gf⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl_b (k := 63) (by decide) p10) p10 (pcAt_jl (myBase + 19) (by omega) (by decide) (by decide))
  have rpre := ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8
  have hmem_s8 : MemExcept st s8 (BodyMod bBase k a q work) := fun addr ha hn => by
    rw [rdW_eq hm83, f3 addr ha (fun hc => hn (Or.inr ⟨by omega, by omega⟩)), rdW_eq (m2.trans m1)]
  have hmem_all : MemExcept st sf (BodyMod bBase k a q work) :=
    hmem_s8.trans
      ((hmem9.mono fun addr h => by
        unfold InRange at h; unfold BodyMod InRange; rcases h with h | h
        · exact Or.inl ⟨by have := Nat.mul_le_mul_right k (by omega : a ≤ a + i); omega, by have := Nat.mul_le_mul_right k (by omega : a + i + 1 ≤ a + q); omega⟩
        · exact Or.inr ⟨by omega, by omega⟩).trans (MemExcept.of_mem_eq (mf.trans m10) _))
  refine ⟨sf, (((GuardedRunsLe.of_exact rpre).thenDo r9).thenDo (GuardedRunsLe.of_exact (r10.thenDo rf))).mono (by omega) (by omega), pf,
    ⟨(gf .x18).trans ((g10 .x18 (by decide)).trans ((gk9 .x18 (by decide)).trans ((gk8 .x18 (by decide)).trans hR.h18))),
     (gf .x19).trans ((g10 .x19 (by decide)).trans ((gk9 .x19 (by decide)).trans ((gk8 .x19 (by decide)).trans hR.h19))),
     (gf .x20).trans ((g10 .x20 (by decide)).trans ((gk9 .x20 (by decide)).trans ((gk8 .x20 (by decide)).trans hR.h20))),
     (gf .x21).trans ((g10 .x21 (by decide)).trans ((gk9 .x21 (by decide)).trans ((gk8 .x21 (by decide)).trans hR.h21))),
     (gf .x22).trans ((g10 .x22 (by decide)).trans ((gk9 .x22 (by decide)).trans ((gk8 .x22 (by decide)).trans hR.h22))),
     (gf .x23).trans ((g10 .x23 (by decide)).trans ((gk9 .x23 (by decide)).trans ((gk8 .x23 (by decide)).trans hR.h23)))⟩,
    (gf .x8).trans x8_10, (gf .x9).trans ((g10 .x9 (by decide)).trans ((gk9 .x9 (by decide)).trans ((gk8 .x9 (by decide)).trans hx9))),
    (gf .x24).trans ((g10 .x24 (by decide)).trans ((gk9 .x24 (by decide)).trans ((gk8 .x24 (by decide)).trans hx24))),
    hmem_all, sameRowBlock_addmul (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hrm_i,
    fun t ht => ?_, fun t ht => ?_, fun row hrow c hc => (getS_eq (mf.trans m10) _ _).trans (hB9 row hrow c hc)⟩
  · by_cases hti : t = i
    · subst t; simp only [↓reduceIte, dualDot_addmul_eq, hdot i hiq, hdot p hpq, rem, Int.cast_sub, Int.cast_mul, Int.cast_neg]; ring
    · simp only [hti, ↓reduceIte, dualDot_addmul_ne (by omega : a + t ≠ a + i)]; exact hdot t ht
  · have hnd : ¬ (InRange (work + 128 + 8 * t) (bBase + 32 * ((a + i) * k)) (bBase + 32 * ((a + i + 1) * k)) ∨
        InRange (work + 128 + 8 * t) (work + 352) (work + 456)) := by
      unfold InRange; rintro (h | h)
      · have := Nat.mul_le_mul_right k (by omega : a + i + 1 ≤ k); rcases hdisj_bw with h' | h' <;> omega
      · omega
    rw [rdW_eq (mf.trans m10), hmem9 _ (by omega) hnd, rdW_eq hm83]
    by_cases hti : t = i
    · subst t; simp only [↓reduceIte]; rw [show work + 128 + 8 * i = work + 8 * (16 + i) by omega, w3, hx30_eq]
    · simp only [hti, ↓reduceIte]; rw [f3 _ (by omega) (by omega), rdW_eq (m2.trans m1)]; exact hu_w t ht

private theorem dual_red_loop {regions : MemoryRegions} {image : Image}
    {myBase bBase k a q work p U0 M0 : Nat} {B : Step0LeafBases} {y : Fin k → ℝ}
    {u0 : Nat → Int} {B0 : Nat → Nat → Int} {s0 : State}
    (hslice : SliceAt image myBase (fpEuclidDualCode myBase B)) (hB : B.SlicesOk image) (hmy : myBase + 170 < 2 ^ 17)
    (hmat : BufOk regions image bBase (4 * k * k) true) (hwork : BufOk regions image work 2048 true)
    (hdisj_bw : bBase + 32 * (k * k) ≤ work ∨ work + 16384 ≤ bBase)
    (hk65 : k ≤ 65) (haq : a + q ≤ k) (hq28 : q ≤ 28) (hpq : p < q)
    (hU0 : U0 < 2 ^ 61) (h3UM : ((3 * U0 * M0 : Nat) : Int) < 2 ^ 255)
    (hup : u0 p ≠ 0) (hu_le : ∀ t < q, (u0 t).natAbs ≤ U0) (hM_le : blockMax k a q B0 ≤ M0)
    (hdot : ∀ t < q, dualDot y B0 (a + t) = (u0 t : ℝ))
    (hpc : s0.pc = pcAt (myBase + 19 + 34)) (hR : EuclidRegs bBase k a q work s0)
    (hx8 : s0.getReg .x8 = BitVec.ofNat 64 0) (hx9 : s0.getReg .x9 = BitVec.ofNat 64 ((u0 p).natAbs / 2))
    (hx24 : s0.getReg .x24 = BitVec.ofNat 64 p)
    (hu_w : ∀ t < q, rdW s0 (work + 128 + 8 * t) = BitVec.ofInt 64 (u0 t))
    (hB_mem : ∀ row < k, ∀ c < k, getS s0 (bBase + 32 * (row * k + c)) 4 = B0 row c) :
    ∃ (sf : State) (u' : Nat → Int) (B' : Nat → Nat → Int),
      GuardedRunsLe regions image s0 sf (1 + q * cyEuclidDualRedStep k) (1 + q * cyEuclidDualRedStep k) ∧
      sf.pc = pcAt (myBase + 19 + 11) ∧ EuclidRegs bBase k a q work sf ∧
      MemExcept s0 sf (BodyMod bBase k a q work) ∧ SameRowBlock a q (toFinRow k B0) (toFinRow k B') ∧
      u' p = u0 p ∧ (∀ t < q, t ≠ p → 2 * (u' t).natAbs ≤ (u0 p).natAbs) ∧
      (u0 p).natAbs * blockMax k a q B' ≤ 3 * U0 * M0 ∧ (∀ t < q, dualDot y B' (a + t) = (u' t : ℝ)) ∧
      (∀ t < q, rdW sf (work + 128 + 8 * t) = BitVec.ofInt 64 (u' t)) ∧
      (∀ row < k, ∀ c < k, getS sf (bBase + 32 * (row * k + c)) 4 = B' row c) := by
  have hsl_b : SliceAt image (myBase + 19) dualBodyCode := hslice.of_subslice_eq (off := 19) (by rw [fpEuclidDualCode_len]; decide) rfl
  have hsl_u1 : SliceAt image (myBase + 19 + 36) (uAddrCode .x5 .x6 .x8) := hsl_b.of_subslice_eq (off := 36) (by decide) rfl
  have hsl_u2 : SliceAt image (myBase + 19 + 41) (uAddrCode .x7 .x28 .x24) := hsl_b.of_subslice_eq (off := 41) (by decide) rfl
  let Inv : Nat → State → Prop := fun i st =>
    st.pc = pcAt (myBase + 19 + 34) ∧ EuclidRegs bBase k a q work st ∧ st.getReg .x8 = BitVec.ofNat 64 i ∧
    st.getReg .x9 = BitVec.ofNat 64 ((u0 p).natAbs / 2) ∧ st.getReg .x24 = BitVec.ofNat 64 p ∧
    ∃ (u : Nat → Int) (Bmat : Nat → Nat → Int), SameRowBlock a q (toFinRow k B0) (toFinRow k Bmat) ∧ u p = u0 p ∧
      (∀ t < q, (u t).natAbs ≤ U0) ∧ (∀ t < i, t ≠ p → 2 * (u t).natAbs ≤ (u0 p).natAbs) ∧
      rowMax k Bmat (a + p) ≤ M0 ∧ (∀ t, i ≤ t → t < q → rowMax k Bmat (a + t) ≤ M0) ∧
      (∀ t < i, (u0 p).natAbs * rowMax k Bmat (a + t) ≤ 3 * U0 * M0) ∧
      (∀ t < q, dualDot y Bmat (a + t) = (u t : ℝ)) ∧
      (∀ t < q, rdW st (work + 128 + 8 * t) = BitVec.ofInt 64 (u t)) ∧
      (∀ row < k, ∀ c < k, getS st (bBase + 32 * (row * k + c)) 4 = Bmat row c)
  have hstep : ∀ i st, i < q → Inv i st → ∃ st', GuardedRunsLe regions image st st' (cyEuclidDualRedStep k) (cyEuclidDualRedStep k) ∧
      MemExcept st st' (BodyMod bBase k a q work) ∧ Inv (i + 1) st' := by
    intro i st hi ⟨pci, hRi, x8i, x9i, x24i, u, Bmat, hblk, hup_eq, hule, hred, hMp, hMrem, hMdone, hdoti, huwi, hBi⟩
    have hup_nz : u p ≠ 0 := by rw [hup_eq]; exact hup
    have hup_le : (u p).natAbs ≤ U0 := hule p hpq
    have hMi : rowMax k Bmat (a + i) ≤ M0 := hMrem i le_rfl hi
    obtain ⟨t1, rt1, pt1, mt1, gt1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hsl_b (k := 34) (by decide) pci) pci (by rw [x8i, hRi.h22, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi)
    have hskip : ∀ (sk : State), GuardedRunsLe regions image st sk 21 21 → sk.pc = pcAt (myBase + 19 + 62) → sk.mem = st.mem →
        (∀ r, EuclidKeep r → sk.getReg r = st.getReg r) → (i ≠ p → 2 * (u i).natAbs ≤ (u0 p).natAbs) →
        ∃ st', GuardedRunsLe regions image st st' (cyEuclidDualRedStep k) (cyEuclidDualRedStep k) ∧ MemExcept st st' (BodyMod bBase k a q work) ∧ Inv (i + 1) st' := by
      intro sk rsk psk msk gksk hcond
      obtain ⟨e1, re1, pe1, me1, x8e, ge1⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl_b (k := 62) (by decide) psk) psk (by decide) ((gksk .x8 (by decide)).trans x8i) (by decide)
      obtain ⟨e2, re2, pe2, me2, ge2⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl_b (k := 63) (by decide) pe1) pe1 (pcAt_jl (myBase + 19) (by omega) (by decide) (by decide))
      have hme : e2.mem = st.mem := me2.trans (me1.trans msk)
      refine ⟨e2, (rsk.thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))).mono (by unfold cyEuclidDualRedStep; omega) (by unfold cyEuclidDualRedStep; omega),
        MemExcept.of_mem_eq hme _, pe2,
        ⟨(ge2 .x18).trans ((ge1 .x18 (by decide)).trans ((gksk .x18 (by decide)).trans hRi.h18)),
         (ge2 .x19).trans ((ge1 .x19 (by decide)).trans ((gksk .x19 (by decide)).trans hRi.h19)),
         (ge2 .x20).trans ((ge1 .x20 (by decide)).trans ((gksk .x20 (by decide)).trans hRi.h20)),
         (ge2 .x21).trans ((ge1 .x21 (by decide)).trans ((gksk .x21 (by decide)).trans hRi.h21)),
         (ge2 .x22).trans ((ge1 .x22 (by decide)).trans ((gksk .x22 (by decide)).trans hRi.h22)),
         (ge2 .x23).trans ((ge1 .x23 (by decide)).trans ((gksk .x23 (by decide)).trans hRi.h23))⟩,
        (ge2 .x8).trans x8e, (ge2 .x9).trans ((ge1 .x9 (by decide)).trans ((gksk .x9 (by decide)).trans x9i)),
        (ge2 .x24).trans ((ge1 .x24 (by decide)).trans ((gksk .x24 (by decide)).trans x24i)), u, Bmat, hblk, hup_eq, hule,
        fun t ht htp => by
          by_cases hti : t = i
          · subst t; exact hcond htp
          · exact hred t (by omega) htp,
        hMp, fun t ht1 ht2 => hMrem t (by omega) ht2,
        fun t ht => by
          by_cases hti : t = i
          · subst t; rw [← hup_eq]; exact (Nat.mul_le_mul hup_le hMi).trans (Nat.mul_le_mul_right M0 (by omega))
          · exact hMdone t (by omega),
        hdoti, fun t ht => (rdW_eq hme _).trans (huwi t ht), fun row hrow c hc => (getS_eq hme _ _).trans (hBi row hrow c hc)⟩
    by_cases hip : i = p
    · obtain ⟨t2, rt2, pt2, mt2, gt2⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hsl_b (k := 35) (by decide) pt1) pt1 (by rw [gt1 .x8, x8i, gt1 .x24, x24i, hip]) (pcAt_br (myBase + 19) (by omega) (by decide) (by decide))
      exact hskip t2 ((GuardedRunsLe.of_exact (rt1.thenDo rt2)).mono (by omega) (by omega)) pt2 (mt2.trans mt1) (fun r _ => (gt2 r).trans (gt1 r)) (fun h => absurd hip h)
    · obtain ⟨t2, rt2, pt2, mt2, gt2⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hsl_b (k := 35) (by decide) pt1) pt1 (by rw [gt1 .x8, x8i, gt1 .x24, x24i]; exact bv64_ofNat_ne_of_ne (by omega) (by omega) hip)
      obtain ⟨t3, rt3, pt3, mt3, x5_3, gt3⟩ := uAddr_spec (regions := regions) hsl_u1 (by decide) (by decide) (by decide) (by decide) (by omega) pt2 ((gt2 .x18).trans ((gt1 .x18).trans hRi.h18)) ((gt2 .x8).trans ((gt1 .x8).trans x8i))
      obtain ⟨t4, rt4, pt4, mt4, x6_4, gt4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_b (k := 39) (by decide) pt3) pt3 hwork.toRead (i := 16 + i) (by omega) (by rw [x5_3, sext12_zero, BitVec.add_zero]; congr 1; omega) (by decide)
      have hm4 : t4.mem = st.mem := mt4.trans (mt3.trans (mt2.trans mt1))
      have hx6_eq : t4.getReg .x6 = BitVec.ofInt 64 (u i) := by rw [x6_4, rdW_eq (mt3.trans (mt2.trans mt1)), show work + 8 * (16 + i) = work + 128 + 8 * i by omega]; exact huwi i hi
      have gk4 : ∀ r, EuclidKeep r → t4.getReg r = st.getReg r := fun r hr => (gt4 r (ek_ne hr).2.2.1).trans ((gt3 r (ek_ne hr).2.1 (ek_ne hr).2.2.1).trans ((gt2 r).trans (gt1 r)))
      have hui_le := hule i hi
      by_cases hui0 : u i = 0
      · obtain ⟨t5, rt5, pt5, mt5, gt5⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hsl_b (k := 40) (by decide) pt4) pt4 (by rw [hx6_eq, hui0, getReg_x0]; rfl) (pcAt_br (myBase + 19) (by omega) (by decide) (by decide))
        exact hskip t5 ((GuardedRunsLe.of_exact ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5)).mono (by omega) (by omega))
          pt5 (mt5.trans hm4) (fun r hr => (gt5 r).trans (gk4 r hr)) (fun _ => by rw [hui0]; simp only [Int.natAbs_zero, Nat.mul_zero]; exact Nat.zero_le _)
      · obtain ⟨t5, rt5, pt5, mt5, gt5⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hsl_b (k := 40) (by decide) pt4) pt4 (by rw [hx6_eq, getReg_x0]; exact bv64_ofInt_ne_zero (by omega) (by omega) hui0)
        obtain ⟨t6, rt6, pt6, mt6, x7_6, gt6⟩ := uAddr_spec (regions := regions) hsl_u2 (by decide) (by decide) (by decide) (by decide) (by omega) pt5 ((gt5 .x18).trans ((gk4 .x18 (by decide)).trans hRi.h18)) ((gt5 .x24).trans ((gk4 .x24 (by decide)).trans x24i))
        obtain ⟨t7, rt7, pt7, mt7, x7_7, gt7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_b (k := 44) (by decide) pt6) pt6 hwork.toRead (i := 16 + p) (by omega) (by rw [x7_6, sext12_zero, BitVec.add_zero]; congr 1; omega) (by decide)
        have hm7 : t7.mem = st.mem := mt7.trans (mt6.trans (mt5.trans hm4))
        have hx7_eq : t7.getReg .x7 = BitVec.ofInt 64 (u p) := by rw [x7_7, rdW_eq (mt6.trans (mt5.trans hm4)), show work + 8 * (16 + p) = work + 128 + 8 * p by omega]; exact huwi p hpq
        have gk7 : ∀ r, EuclidKeep r → t7.getReg r = st.getReg r := fun r hr => (gt7 r (ek_ne hr).2.2.2.1).trans ((gt6 r (ek_ne hr).2.2.2.1 (ek_ne hr).2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans ((gt5 r).trans (gk4 r hr)))
        have hx5_7 : t7.getReg .x5 = BitVec.ofNat 64 (work + 128 + 8 * i) := (gt7 .x5 (by decide)).trans ((gt6 .x5 (by decide) (by decide)).trans ((gt5 .x5).trans ((gt4 .x5 (by decide)).trans x5_3)))
        have hx6_7 : t7.getReg .x6 = BitVec.ofInt 64 (u i) := (gt7 .x6 (by decide)).trans ((gt6 .x6 (by decide) (by decide)).trans ((gt5 .x6).trans hx6_eq))
        -- 45..48: x28 = ui ± half; x29 = balancedQ (u i) (u p)
        obtain ⟨t8, rt8, pt8, mt8, x28_8, gt8⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl_b (k := 45) (by decide) pt7) pt7 (by decide)
        set half := (u p).natAbs / 2
        have hx9_eq : t7.getReg .x9 = BitVec.ofInt 64 (half : Int) := by rw [gk7 .x9 (by decide), x9i, ← hup_eq, bv64_ofInt_natCast]
        have hnum : ∃ t9 : State, GuardedRunsLe regions image t8 t9 2 2 ∧ t9.pc = pcAt (myBase + 19 + 48) ∧ t9.mem = st.mem ∧
            t9.getReg .x28 = BitVec.ofInt 64 (if u i < 0 then u i - (half : Int) else u i + (half : Int)) ∧
            (∀ r, r ≠ .x28 → t9.getReg r = t7.getReg r) := by
          by_cases hneg : u i < 0
          · obtain ⟨ta, ra, pa, ma, ga⟩ := step_bge_nt_ex (regions := regions) (fetch_of_slice hsl_b (k := 46) (by decide) pt8) pt8 (by rw [gt8 .x6 (by decide), hx6_7, getReg_x0, bv64_toInt_ofInt (by omega) (by omega), BitVec.toInt_zero]; exact hneg)
            obtain ⟨tb, rb, pb, mb, x28b, gb⟩ := step_sub_ex (regions := regions) (fetch_of_slice hsl_b (k := 47) (by decide) pa) pa (by decide)
            exact ⟨tb, GuardedRunsLe.of_exact (ra.thenDo rb), pb, mb.trans (ma.trans (mt8.trans hm7)),
              by simp only [hneg, ↓reduceIte]; rw [x28b, ga .x6, gt8 .x6 (by decide), hx6_7, ga .x9, gt8 .x9 (by decide), hx9_eq, bv64_ofInt_sub],
              fun r hr => (gb r hr).trans ((ga r).trans (gt8 r hr))⟩
          · obtain ⟨ta, ra, pa, ma, ga⟩ := step_bge_taken_ex (regions := regions) (fetch_of_slice hsl_b (k := 46) (by decide) pt8) pt8 (by rw [gt8 .x6 (by decide), hx6_7, getReg_x0, bv64_toInt_ofInt (by omega) (by omega), BitVec.toInt_zero]; omega) (pcAt_br (myBase + 19) (by omega) (by decide) (by decide))
            exact ⟨ta, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), pa, ma.trans (mt8.trans hm7),
              by simp only [hneg, ↓reduceIte]; rw [ga .x28, x28_8, hx6_7, hx9_eq, bv64_ofInt_add], fun r hr => (ga r).trans (gt8 r hr)⟩
        obtain ⟨t9, rt9, pt9, mt9, x28_9, gt9⟩ := hnum
        obtain ⟨t10, rt10, pt10, mt10, x29_10, gt10⟩ := step_div_ex (regions := regions) (fetch_of_slice hsl_b (k := 48) (by decide) pt9) pt9 (by decide)
        set qv := balancedQ (u i) (u p)
        have hqv_eq : t10.getReg .x29 = BitVec.ofInt 64 qv := by
          rw [x29_10, x28_9, gt9 .x7 (by decide), hx7_eq, rv64_div_ofInt (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega) (by omega) hup_nz, ← balancedQ_eq_tdiv]
        have hbq := balancedQ_spec (ui := u i) hup_nz
        have hqm : qv.natAbs * (u p).natAbs ≤ (u i).natAbs + (u p).natAbs / 2 := hbq.2.1
        have hrem2 : 2 * (u i - qv * u p).natAbs ≤ (u p).natAbs := hbq.2.2
        have hup_le' := hule p hpq
        have hqv_abs : qv.natAbs ≤ 2 * U0 := by have := Nat.le_mul_of_pos_right qv.natAbs (Int.natAbs_pos.mpr hup_nz); omega
        have r_to10 : GuardedRunsLe regions image st t10 19 19 :=
          (((GuardedRunsLe.of_exact (((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8)).thenDo rt9).thenDo (GuardedRunsLe.of_exact rt10)).mono (by omega) (by omega)
        have gk10 : ∀ r, EuclidKeep r → t10.getReg r = st.getReg r := fun r hr => (gt10 r (ek_ne hr).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans ((gt9 r (ek_ne hr).2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (gk7 r hr))
        by_cases hqv0 : qv = 0
        · obtain ⟨t11, rt11, pt11, mt11, gt11⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hsl_b (k := 49) (by decide) pt10) pt10 (by rw [hqv_eq, hqv0, getReg_x0]; rfl) (pcAt_br (myBase + 19) (by omega) (by decide) (by decide))
          exact hskip t11 ((r_to10.thenDo (GuardedRunsLe.of_exact rt11)).mono (by omega) (by omega)) pt11 (mt11.trans (mt10.trans mt9)) (fun r hr => (gt11 r).trans (gk10 r hr))
            (fun _ => by have h := hbq.2.2; rw [show balancedQ (u i) (u p) = 0 from hqv0, zero_mul, sub_zero, hup_eq] at h; exact h)
        · obtain ⟨t11, rt11, pt11, mt11, gt11⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hsl_b (k := 49) (by decide) pt10) pt10 (by rw [hqv_eq, getReg_x0]; exact bv64_ofInt_ne_zero (by omega) (by omega) hqv0)
          have hm11 : t11.mem = st.mem := mt11.trans (mt10.trans mt9)
          obtain ⟨sf, rapp, pf, hRf, x8f, x9f, x24f, hmf, hblkf, hrmif, hdotf, huwf, hBf⟩ :=
            dual_red_apply hslice hB hmy hmat hwork hdisj_bw hk65 haq hq28 hpq hi hip hU0 h3UM hup_nz hule hMp hMi hdoti pt11
              (hRi.of_keep fun r hr => (gt11 r).trans (gk10 r hr)) ((gt11 .x8).trans ((gk10 .x8 (by decide)).trans x8i))
              ((gt11 .x9).trans ((gk10 .x9 (by decide)).trans (by rw [x9i, hup_eq]))) ((gt11 .x24).trans ((gk10 .x24 (by decide)).trans x24i))
              ((gt11 .x5).trans ((gt10 .x5 (by decide)).trans ((gt9 .x5 (by decide)).trans hx5_7)))
              ((gt11 .x6).trans ((gt10 .x6 (by decide)).trans ((gt9 .x6 (by decide)).trans hx6_7)))
              ((gt11 .x7).trans ((gt10 .x7 (by decide)).trans ((gt9 .x7 (by decide)).trans hx7_eq)))
              ((gt11 .x29).trans hqv_eq) (fun t ht => (rdW_eq hm11 _).trans (huwi t ht)) (fun row hrow c hc => (getS_eq hm11 _ _).trans (hBi row hrow c hc))
          let u1 := fun t => if t = i then u i - qv * u p else u t
          let B1 := addmulRow Bmat (a + i) (a + p) (-qv)
          refine ⟨sf, ((r_to10.thenDo (GuardedRunsLe.of_exact rt11)).thenDo rapp).mono (by unfold cyEuclidDualRedStep; omega) (by unfold cyEuclidDualRedStep; omega),
            (MemExcept.of_mem_eq hm11 _).trans hmf, pf, hRf, x8f, by rw [x9f, hup_eq], x24f, u1, B1, sameRowBlock_trans hblk hblkf,
            by simp only [u1, Ne.symm hip, ↓reduceIte, hup_eq],
            fun t ht => by
              by_cases hti : t = i
              · subst t; simp only [u1, ↓reduceIte]; omega
              · simp only [u1, hti, ↓reduceIte]; exact hule t ht,
            fun t ht htp => by
              by_cases hti : t = i
              · subst t; simp only [u1, ↓reduceIte]; rw [← hup_eq]; exact hrem2
              · simp only [u1, hti, ↓reduceIte]; exact hred t (by omega) htp,
            by rw [rowMax_addmul_ne (by omega)]; exact hMp, fun t ht1 ht2 => by rw [rowMax_addmul_ne (by omega)]; exact hMrem t (by omega) ht2,
            fun t ht => by
              by_cases hti : t = i
              · subst t; rw [← hup_eq]; exact hrmif
              · rw [rowMax_addmul_ne (by omega)]; exact hMdone t (by omega),
            hdotf, huwf, hBf⟩
  obtain ⟨sl, rl, hml, pcl, hRl, x8l, _, _, u', B', hblk', hup', _, hred', _, _, hMdone', hdot', huw', hB'⟩ :=
    GuardedRunsLe.loop_up (R := fun s1 s2 => MemExcept s1 s2 (BodyMod bBase k a q work)) (fun s => MemExcept.refl s _) (fun _ _ _ => MemExcept.trans) q hstep
      ⟨hpc, hR, hx8, hx9, hx24, u0, B0, sameRowBlock_refl _, rfl, hu_le, fun _ ht _ => absurd ht (Nat.not_lt_zero _),
        (rowMax_le_blockMax hpq).trans hM_le, fun t _ ht => (rowMax_le_blockMax ht).trans hM_le, fun _ ht => absurd ht (Nat.not_lt_zero _), hdot, hu_w, hB_mem⟩
  obtain ⟨sf, rf, pcf, mf, gf⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hsl_b (k := 34) (by decide) pcl) pcl
    (by rw [x8l, hRl.h22, bv64_toNat_eq (by omega)]) (pcAt_br (myBase + 19) (by omega) (by decide) (by decide))
  refine ⟨sf, u', B', (rl.thenDo (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega), pcf, hRl.of_keep fun r _ => gf r,
    hml.trans (MemExcept.of_mem_eq mf _), hblk', hup', hred', ?_, hdot', fun t ht => (rdW_eq mf _).trans (huw' t ht), fun row hrow c hc => (getS_eq mf _ _).trans (hB' row hrow c hc)⟩
  have hbm : blockMax k a q B' ≤ (3 * U0 * M0) / (u0 p).natAbs := by
    unfold blockMax; refine Finset.sup_le fun t ht => (Nat.le_div_iff_mul_le (Int.natAbs_pos.mpr hup)).mpr ?_
    rw [Nat.mul_comm]; exact hMdone' t (Finset.mem_range.mp ht)
  exact (Nat.mul_le_mul_left _ hbm).trans (Nat.mul_div_le _ _)

private theorem dual_exit_one {regions : MemoryRegions} {image : Image}
    {myBase bBase k a q work p Uinit Minit Bu : Nat} {B : Step0LeafBases} {y : Fin k → ℝ}
    {u : Nat → Int} {Bmat : Nat → Nat → Int} {s0 : State}
    (hslice : SliceAt image myBase (fpEuclidDualCode myBase B)) (hB : B.SlicesOk image) (hmy : myBase + 170 < 2 ^ 17)
    (hmat : BufOk regions image bBase (4 * k * k) true) (hwork : BufOk regions image work 2048 true)
    (hdisj_bw : bBase + 32 * (k * k) ≤ work ∨ work + 16384 ≤ bBase)
    (hk65 : k ≤ 65) (haq : a + q ≤ k) (hq2 : 2 ≤ q) (hq28 : q ≤ 28) (hpq : p < q)
    (hfit : ((3 ^ Bu * Uinit * Minit : Nat) : Int) < 2 ^ 255) (hu_b : (u p).natAbs < 2 ^ 62)
    (hup : u p ≠ 0) (huniq : ∀ t < q, u t ≠ 0 → t = p) (hbm : blockMax k a q Bmat ≤ 3 ^ Bu * Uinit * Minit)
    (hdot : ∀ t < q, dualDot y Bmat (a + t) = (u t : ℝ))
    (hpc : s0.pc = pcAt (myBase + 19 + 64)) (hR : EuclidRegs bBase k a q work s0) (hx24 : s0.getReg .x24 = BitVec.ofNat 64 p)
    (hu_w : ∀ t < q, rdW s0 (work + 128 + 8 * t) = BitVec.ofInt 64 (u t))
    (hB_mem : ∀ row < k, ∀ c < k, getS s0 (bBase + 32 * (row * k + c)) 4 = Bmat row c) :
    ∃ (sf : State) (g : Int) (B' : Nat → Nat → Int),
      GuardedRunsLe regions image s0 sf (25 + cyRowSwap k + cyRowNeg k) (25 + cyRowSwap k + cyRowNeg k) ∧
      sf.pc = pcAt (myBase + 104) ∧ sf.getReg .x18 = BitVec.ofNat 64 work ∧
      MemExcept s0 sf (BodyMod bBase k a q work) ∧ SameRowBlock a q (toFinRow k Bmat) (toFinRow k B') ∧
      1 ≤ g ∧ (∀ t < q - 1, dualDot y B' (a + t) = 0) ∧ dualDot y B' (a + (q - 1)) = (g : ℝ) ∧
      blockMax k a q B' ≤ 3 ^ Bu * Uinit * Minit ∧ (∀ row < k, ∀ c < k, getS sf (bBase + 32 * (row * k + c)) 4 = B' row c) := by
  have hwlt := hwork.lt_pow64
  have hsl_b : SliceAt image (myBase + 19) dualBodyCode := hslice.of_subslice_eq (off := 19) (by rw [fpEuclidDualCode_len]; decide) rfl
  have hsl_rp1 : SliceAt image (myBase + 19 + 66) (rowPtrCode .x10 .x24) := hsl_b.of_subslice_eq (off := 66) (by decide) rfl
  have hsl_rp2 : SliceAt image (myBase + 19 + 69) (rowPtrCode .x11 .x5) := hsl_b.of_subslice_eq (off := 69) (by decide) rfl
  have hsl_ua : SliceAt image (myBase + 19 + 74) (uAddrCode .x5 .x6 .x24) := hsl_b.of_subslice_eq (off := 74) (by decide) rfl
  have hsl_rp3 : SliceAt image (myBase + 19 + 80) (rowPtrCode .x10 .x5) := hsl_b.of_subslice_eq (off := 80) (by decide) rfl
  have hsl_sw : SliceAt image (myBase + 118) rowSwapCode :=
    hslice.of_subslice_eq (off := 118) (by rw [fpEuclidDualCode_len]; decide) (by simp only [fpEuclidDualCode, euclidPrologueCode, dualBodyCode, euclidEpilogueCode, rowSwapCode, rowAddMulCode, rowNegCode, sdChain, ldChain, csSaveList, csLoadList, abs64Code, uAddrCode, rowPtrCode]; rfl)
  have hsl_neg : SliceAt image (myBase + 157) (rowNegCode (myBase + 157) B) :=
    hslice.of_subslice_eq (off := 157) (by rw [fpEuclidDualCode_len, rowNegCode_len]) (by simp only [fpEuclidDualCode, euclidPrologueCode, dualBodyCode, euclidEpilogueCode, rowSwapCode, rowAddMulCode, rowNegCode, sdChain, ldChain, csSaveList, csLoadList, abs64Code, uAddrCode, rowPtrCode]; rfl)
  -- Phase 1 (64..73 -> 74): swap a + p with a + (q - 1) if p ≠ q - 1
  obtain ⟨s1, r1, p1, m1, x5_1, g1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl_b (k := 64) (by decide) hpc) hpc (by decide)
  have hx5_1 : s1.getReg .x5 = BitVec.ofNat 64 (q - 1) := by rw [x5_1, hR.h22, bv64_sub_one (by omega) (by omega)]
  have hpart1 : ∃ (s2 : State) (B1 : Nat → Nat → Int), GuardedRunsLe regions image s0 s2 (12 + cyRowSwap k) (12 + cyRowSwap k) ∧
      s2.pc = pcAt (myBase + 19 + 74) ∧ EuclidRegs bBase k a q work s2 ∧ s2.getReg .x24 = BitVec.ofNat 64 p ∧
      MemExcept s0 s2 (BodyMod bBase k a q work) ∧ SameRowBlock a q (toFinRow k Bmat) (toFinRow k B1) ∧
      (∀ t < q - 1, dualDot y B1 (a + t) = 0) ∧ dualDot y B1 (a + (q - 1)) = (u p : ℝ) ∧
      blockMax k a q B1 ≤ 3 ^ Bu * Uinit * Minit ∧ rdW s2 (work + 128 + 8 * p) = BitVec.ofInt 64 (u p) ∧
      (∀ row < k, ∀ c < k, getS s2 (bBase + 32 * (row * k + c)) 4 = B1 row c) := by
    by_cases hpeq : p = q - 1
    · obtain ⟨s2, r2, p2, m2, g2⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hsl_b (k := 65) (by decide) p1) p1 (by rw [g1 .x24 (by decide), hx24, hx5_1, hpeq]) (pcAt_br (myBase + 19) (by omega) (by decide) (by decide))
      refine ⟨s2, Bmat, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), p2,
        hR.of_keep fun r hr => (g2 r).trans (g1 r (ek_ne hr).2.1), (g2 .x24).trans ((g1 .x24 (by decide)).trans hx24),
        MemExcept.of_mem_eq (m2.trans m1) _, sameRowBlock_refl _,
        fun t ht => by
          rw [hdot t (by omega)]
          have hut0 : u t = 0 := by by_contra hn; have := huniq t (by omega) hn; omega
          simp only [hut0, Int.cast_zero],
        by rw [← hpeq]; exact hdot p hpq, hbm, (rdW_eq (m2.trans m1) _).trans (hu_w p hpq), fun row hrow c hc => (getS_eq (m2.trans m1) _ _).trans (hB_mem row hrow c hc)⟩
    · obtain ⟨t1, rt1, pt1, mt1, gt1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hsl_b (k := 65) (by decide) p1) p1 (by rw [g1 .x24 (by decide), hx24, hx5_1]; exact bv64_ofNat_ne_of_ne (by omega) (by omega) hpeq)
      have hRt1 : EuclidRegs bBase k a q work t1 := hR.of_keep fun r hr => (gt1 r).trans (g1 r (ek_ne hr).2.1)
      obtain ⟨t2, rt2, pt2, mt2, x10_2, gt2⟩ := rowPtr_spec (regions := regions) hsl_rp1 (by decide) (by decide) (by decide) pt1 hRt1 ((gt1 .x24).trans ((g1 .x24 (by decide)).trans hx24))
      obtain ⟨t3, rt3, pt3, mt3, x11_3, gt3⟩ := rowPtr_spec (regions := regions) hsl_rp2 (by decide) (by decide) (by decide) pt2 (hRt1.of_keep fun r hr => gt2 r (ek_ne hr).2.2.2.2.1) ((gt2 .x5 (by decide)).trans ((gt1 .x5).trans hx5_1))
      obtain ⟨t4, rt4, pt4, mt4, x12_4, gt4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl_b (k := 72) (by decide) pt3) pt3 (by decide)
      obtain ⟨t5, rt5, pt5, mt5, x1_5, gt5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl_b (k := 73) (by decide) pt4) pt4
        (by have := pcAt_jl (myBase + 19) (a := myBase + 19 + 73) (fromIdx := 73) (toIdx := 99) rfl (by decide) (by decide); simpa only [show myBase + 19 + 99 = myBase + 118 by omega] using this) (by decide)
      have hmt5 : t5.mem = s0.mem := mt5.trans (mt4.trans (mt3.trans (mt2.trans (mt1.trans m1))))
      have gkt5 : ∀ r, EuclidKeep r → t5.getReg r = s0.getReg r := fun r hr =>
        (gt5 r (ek_ne hr).1).trans ((gt4 r (ek_ne hr).2.2.2.2.2.2.1).trans ((gt3 r (ek_ne hr).2.2.2.2.2.1).trans ((gt2 r (ek_ne hr).2.2.2.2.1).trans ((gt1 r).trans (g1 r (ek_ne hr).2.1)))))
      obtain ⟨s2, rsw, p2, gsw, hmsw, hBsw⟩ := rowSwap_spec (r1 := a + p) (r2 := a + (q - 1)) (ret := myBase + 19 + 74) hsl_sw hmat hk65 (by omega) (by omega) (by omega) (ret_lt_pow64_of_small (by omega))
        pt5 (x1_5.trans (congrArg pcAt (by omega))) ((gt5 .x10 (by decide)).trans ((gt4 .x10 (by decide)).trans ((gt3 .x10 (by decide)).trans x10_2)))
        ((gt5 .x11 (by decide)).trans ((gt4 .x11 (by decide)).trans x11_3))
        ((gt5 .x12 (by decide)).trans (x12_4.trans ((gt3 .x20 (by decide)).trans ((gt2 .x20 (by decide)).trans hRt1.h20))))
        (fun row hrow c hc => (getS_eq hmt5 _ _).trans (hB_mem row hrow c hc))
      refine ⟨s2, swapRow Bmat (a + p) (a + (q - 1)), ((GuardedRunsLe.of_exact (((((r1.thenDo rt1).thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5)).thenDo rsw).mono (by omega) (by omega),
        p2, hR.of_keep fun r hr => (gsw r (cs_isNT (ek_isCS hr))).trans (gkt5 r hr), (gsw .x24 (by decide)).trans ((gkt5 .x24 (by decide)).trans hx24),
        (MemExcept.of_mem_eq hmt5 _).trans (hmsw.mono fun addr h => by
          unfold InRange at h; unfold BodyMod InRange; rcases h with h | h
          · exact Or.inl ⟨by have := Nat.mul_le_mul_right k (by omega : a ≤ a + p); omega, by have := Nat.mul_le_mul_right k (by omega : a + p + 1 ≤ a + q); omega⟩
          · exact Or.inl ⟨by have := Nat.mul_le_mul_right k (by omega : a ≤ a + (q - 1)); omega, by have := Nat.mul_le_mul_right k (by omega : a + (q - 1) + 1 ≤ a + q); omega⟩),
        sameRowBlock_swap (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        fun t ht => by
          rw [dualDot_swap_eq]
          by_cases htp : t = p
          · subst t; simp only [↓reduceIte]; rw [hdot (q - 1) (by omega)]
            have huq0 : u (q - 1) = 0 := by by_contra hn; exact hpeq (huniq _ (by omega) hn).symm
            simp only [huq0, Int.cast_zero]
          · simp only [show a + t ≠ a + p by omega, show a + t ≠ a + (q - 1) by omega, ↓reduceIte]; rw [hdot t (by omega)]
            have hut0 : u t = 0 := by by_contra hn; exact htp (huniq t (by omega) hn)
            simp only [hut0, Int.cast_zero],
        by rw [dualDot_swap_eq]; simp only [show a + (q - 1) ≠ a + p by omega, ↓reduceIte]; exact hdot p hpq,
        Finset.sup_le fun t ht => by have htq := Finset.mem_range.mp ht; rw [rowMax_swap_eq]; split_ifs <;> exact (rowMax_le_blockMax (by omega)).trans hbm,
        by
          have hnd : ¬ (InRange (work + 128 + 8 * p) (bBase + 32 * ((a + p) * k)) (bBase + 32 * ((a + p + 1) * k)) ∨
              InRange (work + 128 + 8 * p) (bBase + 32 * ((a + (q - 1)) * k)) (bBase + 32 * ((a + (q - 1) + 1) * k))) := by
            unfold InRange; rintro (h | h)
            · have := Nat.mul_le_mul_right k (by omega : a + p + 1 ≤ k); rcases hdisj_bw with h' | h' <;> omega
            · have := Nat.mul_le_mul_right k (by omega : a + (q - 1) + 1 ≤ k); rcases hdisj_bw with h' | h' <;> omega
          rw [hmsw _ (by omega) hnd, rdW_eq hmt5]; exact hu_w p hpq, hBsw⟩
  obtain ⟨s2, B1, rpart1, p2, hR2, hx24_2, hm2, hblk1, hdot0_1, hdotL_1, hbm1, hup_2, hB1⟩ := hpart1
  -- Phase 2 (74..84 -> 85): if u[p] < 0, negate B1[a + q - 1]
  obtain ⟨s3, r3, p3, m3, x5_3, g3⟩ := uAddr_spec (regions := regions) hsl_ua (by decide) (by decide) (by decide) (by decide) (by omega) p2 hR2.h18 hx24_2
  obtain ⟨s4, r4, p4, m4, x6_4, g4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_b (k := 77) (by decide) p3) p3 hwork.toRead (i := 16 + p) (by omega) (by rw [x5_3, sext12_zero, BitVec.add_zero]; congr 1; omega) (by decide)
  have hm42 : s4.mem = s2.mem := m4.trans m3
  have hx6_eq : s4.getReg .x6 = BitVec.ofInt 64 (u p) := by rw [x6_4, rdW_eq m3, show work + 8 * (16 + p) = work + 128 + 8 * p by omega]; exact hup_2
  have hR4 : EuclidRegs bBase k a q work s4 := hR2.of_keep fun r hr => (g4 r (ek_ne hr).2.2.1).trans (g3 r (ek_ne hr).2.1 (ek_ne hr).2.2.1)
  by_cases hneg : u p < 0
  · obtain ⟨t1, rt1, pt1, mt1, gt1⟩ := step_bge_nt_ex (regions := regions) (fetch_of_slice hsl_b (k := 78) (by decide) p4) p4 (by rw [hx6_eq, getReg_x0, bv64_toInt_ofInt (by omega) (by omega), BitVec.toInt_zero]; exact hneg)
    obtain ⟨t2, rt2, pt2, mt2, x5_2, gt2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl_b (k := 79) (by decide) pt1) pt1 (by decide)
    have hRt2 : EuclidRegs bBase k a q work t2 := hR4.of_keep fun r hr => (gt2 r (ek_ne hr).2.1).trans (gt1 r)
    obtain ⟨t3, rt3, pt3, mt3, x10_3, gt3⟩ := rowPtr_spec (regions := regions) (idx := q - 1) hsl_rp3 (by decide) (by decide) (by decide) pt2 hRt2 (by rw [x5_2, gt1 .x22, hR4.h22, bv64_sub_one (by omega) (by omega)])
    obtain ⟨t4, rt4, pt4, mt4, x11_4, gt4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl_b (k := 83) (by decide) pt3) pt3 (by decide)
    obtain ⟨t5, rt5, pt5, mt5, x1_5, gt5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl_b (k := 84) (by decide) pt4) pt4
      (by have := pcAt_jl (myBase + 19) (a := myBase + 19 + 84) (fromIdx := 84) (toIdx := 138) rfl (by decide) (by decide); simpa only [show myBase + 19 + 138 = myBase + 157 by omega] using this) (by decide)
    have hmt5 : t5.mem = s2.mem := mt5.trans (mt4.trans (mt3.trans (mt2.trans (mt1.trans hm42))))
    obtain ⟨sf, rneg, pf, gneg, hmneg, hBneg⟩ := rowNeg_spec (target := a + (q - 1)) (ret := myBase + 104) hsl_neg hB (by omega) hmat hk65 (by omega)
      (fun c hc => by have := (natAbs_le_rowMax (B := B1) (r := a + (q - 1)) hc).trans ((rowMax_le_blockMax (t := q - 1) (by omega)).trans hbm1); omega)
      (ret_lt_pow64_of_small (by omega)) pt5 (x1_5.trans (congrArg pcAt (by omega)))
      ((gt5 .x10 (by decide)).trans ((gt4 .x10 (by decide)).trans x10_3))
      ((gt5 .x11 (by decide)).trans (x11_4.trans ((gt3 .x20 (by decide)).trans hRt2.h20)))
      (fun row hrow c hc => (getS_eq hmt5 _ _).trans (hB1 row hrow c hc))
    refine ⟨sf, -u p, negRow B1 (a + (q - 1)),
      ((rpart1.thenDo (GuardedRunsLe.of_exact ((((((r3.thenDo r4).thenDo rt1).thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5))).thenDo rneg).mono (by omega) (by omega),
      pf, (gneg .x18 (by decide)).trans ((gt5 .x18 (by decide)).trans ((gt4 .x18 (by decide)).trans ((gt3 .x18 (by decide)).trans hRt2.h18))),
      hm2.trans ((MemExcept.of_mem_eq hmt5 _).trans (MemExcept.of_memOnlyIn hmneg fun _ h1 h2 => Or.inl ⟨by have := Nat.mul_le_mul_right k (by omega : a ≤ a + (q - 1)); omega, by have := Nat.mul_le_mul_right k (by omega : a + (q - 1) + 1 ≤ a + q); omega⟩)),
      sameRowBlock_trans hblk1 (sameRowBlock_neg (by omega) (by omega) (by omega)), by omega,
      fun t ht => by rw [dualDot_neg_eq]; simp only [show a + t ≠ a + (q - 1) by omega, ↓reduceIte]; exact hdot0_1 t ht,
      by rw [dualDot_neg_eq]; simp only [↓reduceIte, hdotL_1, Int.cast_neg],
      Finset.sup_le fun t ht => by rw [rowMax_neg_eq]; exact (rowMax_le_blockMax (Finset.mem_range.mp ht)).trans hbm1, hBneg⟩
  · obtain ⟨sf, rf, pf, mf, gf⟩ := step_bge_taken_ex (regions := regions) (fetch_of_slice hsl_b (k := 78) (by decide) p4) p4
      (by rw [hx6_eq, getReg_x0, bv64_toInt_ofInt (by omega) (by omega), BitVec.toInt_zero]; omega)
      (by have := pcAt_br (myBase + 19) (a := myBase + 19 + 78) (fromIdx := 78) (toIdx := 85) rfl (by decide) (by decide); simpa only [show myBase + 19 + 85 = myBase + 104 by omega] using this)
    exact ⟨sf, u p, B1, (rpart1.thenDo (GuardedRunsLe.of_exact ((r3.thenDo r4).thenDo rf))).mono (by omega) (by omega), pf, (gf .x18).trans hR4.h18,
      hm2.trans (MemExcept.of_mem_eq (mf.trans hm42) _), hblk1, by omega, hdot0_1, hdotL_1, hbm1, fun row hrow c hc => (getS_eq (mf.trans hm42) _ _).trans (hB1 row hrow c hc)⟩

/-- Complete relocatable specification of `fpEuclidDualCode` (`170` instrs):
runs Balanced Min-Pivot Dual Euclid (`≤ Bu` rounds) on `[a, a + q)` using `bestX[q-1-r]`,
preserving `IsCalleeSaved`, `SameRowBlock`, `SameRowLat`, `|det|`, `blockMax ≤ 3^Bu * Uinit * Minit`,
and certifying `1 ≤ g`, `∀ r < q - 1, dualDot y B' (a + r) = 0`, `dualDot y B' (a + q - 1) = g`. -/
theorem fpEuclidDual_spec {regions : MemoryRegions} {image : Image}
    {myBase bBase k a q xPtr work Uinit Minit Bu ret : Nat} {B : Step0LeafBases}
    {Bmat : Nat → Nat → Int} {bestX : Nat → Int} {y : Fin k → ℝ} {s0 : State}
    (hslice : SliceAt image myBase (fpEuclidDualCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 170 < 2 ^ 17)
    (hmat : BufOk regions image bBase (4 * k * k) true)
    (hxptr : BufOk regions image xPtr q false) (hwork : BufOk regions image work 2048 true)
    (hdisj_bw : bBase + 32 * (k * k) ≤ work ∨ work + 16384 ≤ bBase)
    (hdisj_wx : work + 16384 ≤ xPtr ∨ xPtr + 8 * q ≤ work)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (haq : a + q ≤ k) (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    (hU_lt : Uinit < 2 ^ 61) (hU_Bu : Uinit < 2 ^ Bu) (hfit : ((3 ^ Bu * Uinit * Minit : Nat) : Int) < 2 ^ 255)
    (hnz : ∃ t < q, bestX t ≠ 0) (hbx_le : ∀ t < q, (bestX t).natAbs ≤ Uinit) (hM_le : blockMax k a q Bmat ≤ Minit)
    (hdot : ∀ r < q, dualDot y Bmat (a + r) = (bestX (q - 1 - r) : ℝ)) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 bBase) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 q)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 xPtr) (hx15 : s0.getReg .x15 = BitVec.ofNat 64 work)
    (hx_mem : ∀ t < q, rdW s0 (xPtr + 8 * t) = BitVec.ofInt 64 (bestX t))
    (hB_mem : ∀ row < k, ∀ c < k, getS s0 (bBase + 32 * (row * k + c)) 4 = Bmat row c) :
    ∃ (sf : State) (g : Int) (B' : Nat → Nat → Int),
      GuardedRunsLe regions image s0 sf (cyEuclidDual k q Bu) (cyEuclidDual k q Bu) ∧
      sf.pc = pcAt ret ∧ (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (EuclidMod bBase k a q work) ∧
      SameRowBlock a q (toFinRow k Bmat) (toFinRow k B') ∧
      SameRowLat (toFinRow k Bmat) (toFinRow k B') ∧
      |(Matrix.of (toFinRow k B')).det| = |(Matrix.of (toFinRow k Bmat)).det| ∧
      1 ≤ g ∧ (∀ r < q - 1, dualDot y B' (a + r) = 0) ∧ dualDot y B' (a + (q - 1)) = (g : ℝ) ∧
      blockMax k a q B' ≤ 3 ^ Bu * Uinit * Minit ∧
      (∀ row < k, ∀ c < k, getS sf (bBase + 32 * (row * k + c)) 4 = B' row c) := by
  have _ := hk1
  have hwlt := hwork.lt_pow64
  have hsl_pro : SliceAt image myBase euclidPrologueCode := hslice.of_subslice_eq (off := 0) (by rw [fpEuclidDualCode_len]; decide) (by simp only [fpEuclidDualCode, euclidPrologueCode, dualBodyCode, euclidEpilogueCode, rowSwapCode, rowAddMulCode, rowNegCode, sdChain, ldChain, csSaveList, csLoadList, abs64Code, uAddrCode, rowPtrCode]; rfl)
  have hsl_b : SliceAt image (myBase + 19) dualBodyCode := hslice.of_subslice_eq (off := 19) (by rw [fpEuclidDualCode_len]; decide) rfl
  have hsl_epi : SliceAt image (myBase + 104) euclidEpilogueCode := hslice.of_subslice_eq (off := 104) (by rw [fpEuclidDualCode_len]; decide) (by simp only [fpEuclidDualCode, euclidPrologueCode, dualBodyCode, euclidEpilogueCode, rowSwapCode, rowAddMulCode, rowNegCode, sdChain, ldChain, csSaveList, csLoadList, abs64Code, uAddrCode, rowPtrCode]; rfl)
  obtain ⟨s1, r1, p1, hm1, hsav1, hR1, hx14_1⟩ := euclidPrologue_spec hsl_pro hwork hk65 hpc hx10 hx11 hx12 hx13 hx14 hx15
  obtain ⟨s2, r2, p2, hR2, hm2, hu2⟩ := dual_copy_spec hsl_b hxptr hwork hdisj_wx hq28 p1 hR1 hx14_1
    (fun t ht => (hm1 _ (by have := hxptr.lt_pow64; omega) (by rcases hdisj_wx with h | h <;> omega)).trans (hx_mem t ht))
  have hmem12 : MemExcept s0 s2 (EuclidMod bBase k a q work) :=
    (MemExcept.of_memOnlyIn hm1 fun _ h1 h2 => Or.inr ⟨h1, by omega⟩).trans (MemExcept.of_memOnlyIn hm2 fun _ h1 h2 => Or.inr ⟨by omega, by omega⟩)
  have hsav2 : SavedCS s0 s2 work := hsav1.preserve (MemExcept.of_memOnlyIn hm2 fun _ h1 h2 => (by omega : work + 128 ≤ _)) (by omega) (fun off hoff => by omega)
  have hB2 : ∀ row < k, ∀ c < k, getS s2 (bBase + 32 * (row * k + c)) 4 = Bmat row c := fun row hrow c hc => by
    have hlt := (rowBuf_ok hmat hrow).lt_pow64; have hbd := rowEntry_le hrow hc
    exact (getS_congr (L := 4) fun j hj => by rw [hm2 _ (by omega) (by rcases hdisj_bw with h | h <;> omega), hm1 _ (by omega) (by rcases hdisj_bw with h | h <;> omega)]).trans (hB_mem row hrow c hc)
  -- Round loop via loop_while with fuel Bu
  let RInv : Nat → State → Prop := fun fuel st =>
    fuel ≤ Bu ∧ st.pc = pcAt (myBase + 19 + 11) ∧ EuclidRegs bBase k a q work st ∧
    ∃ u B1, SameRowBlock a q (toFinRow k Bmat) (toFinRow k B1) ∧ (∃ t < q, u t ≠ 0) ∧ uMax q u ≤ Uinit ∧
      uMax q u * blockMax k a q B1 ≤ 3 ^ (Bu - fuel) * Uinit * Minit ∧
      ((∀ t1 < q, ∀ t2 < q, u t1 ≠ 0 → u t2 ≠ 0 → t1 = t2) ∨ ∃ t < q, u t ≠ 0 ∧ (u t).natAbs < 2 ^ fuel) ∧
      (∀ t < q, dualDot y B1 (a + t) = (u t : ℝ)) ∧ (∀ t < q, rdW st (work + 128 + 8 * t) = BitVec.ofInt 64 (u t)) ∧
      (∀ row < k, ∀ c < k, getS st (bBase + 32 * (row * k + c)) 4 = B1 row c)
  let RPost : State → Prop := fun sf =>
    sf.pc = pcAt (myBase + 104) ∧ sf.getReg .x18 = BitVec.ofNat 64 work ∧
    ∃ (g : Int) (B' : Nat → Nat → Int), SameRowBlock a q (toFinRow k Bmat) (toFinRow k B') ∧
      1 ≤ g ∧ (∀ r < q - 1, dualDot y B' (a + r) = 0) ∧ dualDot y B' (a + (q - 1)) = (g : ℝ) ∧
      blockMax k a q B' ≤ 3 ^ Bu * Uinit * Minit ∧ (∀ row < k, ∀ c < k, getS sf (bBase + 32 * (row * k + c)) 4 = B' row c)
  have hexit : ∀ (fuel : Nat) (st : State) (u : Nat → Int) (B1 : Nat → Nat → Int) (mp ma : Nat),
      fuel ≤ Bu → st.pc = pcAt (myBase + 19 + 30) → EuclidRegs bBase k a q work st →
      st.getReg .x13 = BitVec.ofNat 64 1 → st.getReg .x24 = BitVec.ofNat 64 mp →
      SameRowBlock a q (toFinRow k Bmat) (toFinRow k B1) → uMax q u ≤ Uinit →
      uMax q u * blockMax k a q B1 ≤ 3 ^ (Bu - fuel) * Uinit * Minit →
      mp < q → u mp ≠ 0 → (∀ t < q, u t ≠ 0 → t = mp) → (∀ t < q, dualDot y B1 (a + t) = (u t : ℝ)) →
      (∀ t < q, rdW st (work + 128 + 8 * t) = BitVec.ofInt 64 (u t)) →
      (∀ row < k, ∀ c < k, getS st (bBase + 32 * (row * k + c)) 4 = B1 row c) →
      ∃ sf, GuardedRunsLe regions image st sf (27 + cyRowSwap k + cyRowNeg k) (27 + cyRowSwap k + cyRowNeg k) ∧
        MemExcept st sf (BodyMod bBase k a q work) ∧ RPost sf := by
    intro fuel st u B1 mp _ hfle hp hRs h13s h24s hblk hule hUM hmpq hup huniq hdoti huwi hBi
    obtain ⟨t1, rt1, pt1, mt1, x5_1, gt1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl_b (k := 30) (by decide) hp) hp (by decide)
    obtain ⟨t2, rt2, pt2, mt2, gt2⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hsl_b (k := 31) (by decide) pt1) pt1
      (by rw [gt1 .x13 (by decide), h13s, x5_1, sext12_one]) (pcAt_br (myBase + 19) (by omega) (by decide) (by decide))
    have hbm1 : blockMax k a q B1 ≤ 3 ^ Bu * Uinit * Minit := by
      have h1 : 1 ≤ uMax q u := (Int.natAbs_pos.mpr hup).trans_le (natAbs_le_uMax hmpq)
      have h2 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : Bu - fuel ≤ Bu)
      exact (Nat.le_mul_of_pos_left _ h1).trans (hUM.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)))
    obtain ⟨sf, g, B', rex, pf, h18f, hmef, hblkf, hg1, hdot0, hdotL, hbmf, hBf⟩ :=
      dual_exit_one hslice hB hmy hmat hwork hdisj_bw hk65 haq hq2 hq28 hmpq hfit
        (lt_of_le_of_lt ((natAbs_le_uMax hmpq).trans hule) (by omega)) hup huniq hbm1 hdoti pt2
        (hRs.of_keep fun r hr => (gt2 r).trans (gt1 r (ek_ne hr).2.1)) ((gt2 .x24).trans ((gt1 .x24 (by decide)).trans h24s))
        (fun t ht => (rdW_eq (mt2.trans mt1) _).trans (huwi t ht)) (fun row hrow c hc => (getS_eq (mt2.trans mt1) _ _).trans (hBi row hrow c hc))
    exact ⟨sf, ((GuardedRunsLe.of_exact (rt1.thenDo rt2)).thenDo rex).mono (by omega) (by omega),
      (MemExcept.of_mem_eq (mt2.trans mt1) _).trans hmef, pf, h18f, g, B', sameRowBlock_trans hblk hblkf, hg1, hdot0, hdotL, hbmf, hBf⟩
  have hzero : ∀ st, RInv 0 st → ∃ sf, GuardedRunsLe regions image st sf (33 + 14 * q + cyRowSwap k + cyRowNeg k) (33 + 14 * q + cyRowSwap k + cyRowNeg k) ∧
      MemExcept st sf (BodyMod bBase k a q work) ∧ RPost sf := by
    intro st ⟨hfle, hp, hRs, u, B1, hblk, hnz', hule, hUM, huniq_or, hdoti, huwi, hBi⟩
    have huniq : ∀ t1 < q, ∀ t2 < q, u t1 ≠ 0 → u t2 ≠ 0 → t1 = t2 := by
      rcases huniq_or with h | ⟨t, _, htn, hlt⟩
      · exact h
      · have := Int.natAbs_pos.mpr htn; simp only [pow_zero] at hlt; omega
    obtain ⟨sc, nz, mp, ma, rsc, psc, msc, hRsc, h13sc, h24sc, _, _, hnz0, hnzp, hnz1, hnz2⟩ :=
      dual_scan_spec hsl_b hwork hq28 (fun t ht => lt_of_le_of_lt ((natAbs_le_uMax ht).trans hule) (by omega)) hp hRs huwi
    have hnz_pos : 0 < nz := by by_contra h0; obtain ⟨t, ht, htn⟩ := hnz'; exact htn (hnz0 (by omega) t ht)
    have hnz_eq1 : nz = 1 := by by_contra hn; obtain ⟨t1, ht1, t2, ht2, hne, hu1, hu2⟩ := hnz2 (by omega); exact hne (huniq t1 ht1 t2 ht2 hu1 hu2)
    obtain ⟨hmpq, hup, _, _⟩ := hnzp hnz_pos
    obtain ⟨sf, rex, hmef, hpost⟩ := hexit 0 sc u B1 mp ma hfle psc hRsc (by rw [h13sc, hnz_eq1]) h24sc hblk hule hUM hmpq hup (hnz1 hnz_eq1) hdoti
      (fun t ht => (rdW_eq msc _).trans (huwi t ht)) (fun row hrow c hc => (getS_eq msc _ _).trans (hBi row hrow c hc))
    exact ⟨sf, (rsc.thenDo rex).mono (by omega) (by omega), (MemExcept.of_mem_eq msc _).trans hmef, hpost⟩
  have hstep : ∀ fuel st, RInv (fuel + 1) st →
      (∃ sf, GuardedRunsLe regions image st sf (33 + 14 * q + cyRowSwap k + cyRowNeg k) (33 + 14 * q + cyRowSwap k + cyRowNeg k) ∧ MemExcept st sf (BodyMod bBase k a q work) ∧ RPost sf) ∨
      (∃ st', GuardedRunsLe regions image st st' (cyEuclidDualRound k q) (cyEuclidDualRound k q) ∧ MemExcept st st' (BodyMod bBase k a q work) ∧ RInv fuel st') := by
    intro fuel st ⟨hfle, hp, hRs, u, B1, hblk, hnz', hule, hUM, huniq_or, hdoti, huwi, hBi⟩
    obtain ⟨sc, nz, mp, ma, rsc, psc, msc, hRsc, h13sc, h24sc, h15sc, hnz_le, hnz0, hnzp, hnz1, hnz2⟩ :=
      dual_scan_spec hsl_b hwork hq28 (fun t ht => lt_of_le_of_lt ((natAbs_le_uMax ht).trans hule) (by omega)) hp hRs huwi
    have hnz_pos : 0 < nz := by by_contra h0; obtain ⟨t, ht, htn⟩ := hnz'; exact htn (hnz0 (by omega) t ht)
    obtain ⟨hmpq, hup, hma_eq, hma_min⟩ := hnzp hnz_pos
    by_cases hnz_eq1 : nz = 1
    · left
      obtain ⟨sf, rex, hmef, hpost⟩ := hexit (fuel + 1) sc u B1 mp ma hfle psc hRsc (by rw [h13sc, hnz_eq1]) h24sc hblk hule hUM hmpq hup (hnz1 hnz_eq1) hdoti
        (fun t ht => (rdW_eq msc _).trans (huwi t ht)) (fun row hrow c hc => (getS_eq msc _ _).trans (hBi row hrow c hc))
      exact ⟨sf, (rsc.thenDo rex).mono (by omega) (by omega), (MemExcept.of_mem_eq msc _).trans hmef, hpost⟩
    · right
      have hmp_lt2f : (u mp).natAbs < 2 ^ (fuel + 1) := by
        rcases huniq_or with huq | ⟨t, ht, htn, hlt⟩
        · obtain ⟨t1, ht1, t2, ht2, hne, hu1, hu2⟩ := hnz2 (by omega); exact absurd (huq t1 ht1 t2 ht2 hu1 hu2) hne
        · have := hma_min t ht htn; rw [hma_eq] at this; omega
      obtain ⟨t1, rt1, pt1, mt1, x5_1, gt1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl_b (k := 30) (by decide) psc) psc (by decide)
      obtain ⟨t2, rt2, pt2, mt2, gt2⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hsl_b (k := 31) (by decide) pt1) pt1
        (by rw [gt1 .x13 (by decide), h13sc, x5_1, sext12_one]; exact bv64_ofNat_ne_of_ne (by omega) (by decide) hnz_eq1)
      obtain ⟨t3, rt3, pt3, mt3, x9_3, gt3⟩ := step_srli_ex (regions := regions) (fetch_of_slice hsl_b (k := 32) (by decide) pt2) pt2 (by decide)
      obtain ⟨t4, rt4, pt4, mt4, x8_4, gt4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl_b (k := 33) (by decide) pt3) pt3 (by decide)
      have hmt4 : t4.mem = st.mem := mt4.trans (mt3.trans (mt2.trans (mt1.trans msc)))
      have h3UM_le : 3 * uMax q u * blockMax k a q B1 ≤ 3 ^ (Bu - fuel) * Uinit * Minit := by
        have hps : 3 * 3 ^ (Bu - (fuel + 1)) = 3 ^ (Bu - fuel) := by rw [show Bu - fuel = (Bu - (fuel + 1)) + 1 by omega, pow_succ]; ring
        have h1 := Nat.mul_le_mul_left 3 hUM; rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hps] at h1; exact h1
      have h3UM_fit : ((3 * uMax q u * blockMax k a q B1 : Nat) : Int) < 2 ^ 255 := by
        have hle' := h3UM_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : Bu - fuel ≤ Bu))))
        exact lt_of_le_of_lt (by exact_mod_cast hle') hfit
      have hRt4 : EuclidRegs bBase k a q work t4 :=
        ⟨(gt4 .x18 (by decide)).trans ((gt3 .x18 (by decide)).trans ((gt2 .x18).trans ((gt1 .x18 (by decide)).trans hRsc.h18))),
         (gt4 .x19 (by decide)).trans ((gt3 .x19 (by decide)).trans ((gt2 .x19).trans ((gt1 .x19 (by decide)).trans hRsc.h19))),
         (gt4 .x20 (by decide)).trans ((gt3 .x20 (by decide)).trans ((gt2 .x20).trans ((gt1 .x20 (by decide)).trans hRsc.h20))),
         (gt4 .x21 (by decide)).trans ((gt3 .x21 (by decide)).trans ((gt2 .x21).trans ((gt1 .x21 (by decide)).trans hRsc.h21))),
         (gt4 .x22 (by decide)).trans ((gt3 .x22 (by decide)).trans ((gt2 .x22).trans ((gt1 .x22 (by decide)).trans hRsc.h22))),
         (gt4 .x23 (by decide)).trans ((gt3 .x23 (by decide)).trans ((gt2 .x23).trans ((gt1 .x23 (by decide)).trans hRsc.h23)))⟩
      have hx9_4 : t4.getReg .x9 = BitVec.ofNat 64 ((u mp).natAbs / 2) := by
        rw [gt4 .x9 (by decide), x9_3, gt2 .x15, gt1 .x15 (by decide), h15sc, hma_eq, srli1_eq_div2 (by have := (natAbs_le_uMax hmpq).trans hule; omega)]
      obtain ⟨snext, u1, B2, rred, pnext, hRnext, hmn, hblk2, hup1, hred1, hbm1, hdot1, huw1, hB2⟩ :=
        dual_red_loop hslice hB hmy hmat hwork hdisj_bw hk65 haq hq28 hmpq (lt_of_le_of_lt hule hU_lt) h3UM_fit
          hup (fun t ht => natAbs_le_uMax ht) le_rfl hdoti pt4 hRt4 (x8_4.trans sext12_zero) hx9_4
          ((gt4 .x24 (by decide)).trans ((gt3 .x24 (by decide)).trans ((gt2 .x24).trans ((gt1 .x24 (by decide)).trans h24sc))))
          (fun t ht => (rdW_eq hmt4 _).trans (huwi t ht)) (fun row hrow c hc => (getS_eq hmt4 _ _).trans (hBi row hrow c hc))
      have hu1_max : uMax q u1 ≤ (u mp).natAbs := Finset.sup_le fun t ht => by
        by_cases htm : t = mp
        · subst t; rw [hup1]
        · have := hred1 t (Finset.mem_range.mp ht) htm; omega
      have huniq1 : (∀ t1 < q, ∀ t2 < q, u1 t1 ≠ 0 → u1 t2 ≠ 0 → t1 = t2) ∨ ∃ t < q, u1 t ≠ 0 ∧ (u1 t).natAbs < 2 ^ fuel := by
        by_cases hex : ∃ t < q, t ≠ mp ∧ u1 t ≠ 0
        · obtain ⟨t, htq, hne, htn⟩ := hex; have := hred1 t htq hne; rw [pow_succ] at hmp_lt2f; exact Or.inr ⟨t, htq, htn, by omega⟩
        · left; intro t1 ht1 t2 ht2 hu1' hu2'
          have h1 : t1 = mp := by by_contra hne; exact hex ⟨t1, ht1, hne, hu1'⟩
          have h2 : t2 = mp := by by_contra hne; exact hex ⟨t2, ht2, hne, hu2'⟩
          exact h1.trans h2.symm
      exact ⟨snext, ((rsc.thenDo (GuardedRunsLe.of_exact (((rt1.thenDo rt2).thenDo rt3).thenDo rt4))).thenDo rred).mono (by unfold cyEuclidDualRound; omega) (by unfold cyEuclidDualRound; omega),
        (MemExcept.of_mem_eq hmt4 _).trans hmn, by omega, pnext, hRnext, u1, B2, sameRowBlock_trans hblk hblk2,
        ⟨mp, hmpq, by rw [hup1]; exact hup⟩, hu1_max.trans ((natAbs_le_uMax hmpq).trans hule),
        (Nat.mul_le_mul_right _ hu1_max).trans (hbm1.trans h3UM_le), huniq1, hdot1, huw1, hB2⟩
  let u0 : Nat → Int := fun t => bestX (q - 1 - t)
  have hu0_nz : ∃ t < q, u0 t ≠ 0 := by obtain ⟨t, ht, htn⟩ := hnz; exact ⟨q - 1 - t, by omega, by simp only [u0, show q - 1 - (q - 1 - t) = t by omega]; exact htn⟩
  have hu0_max : uMax q u0 ≤ Uinit := Finset.sup_le fun t ht => hbx_le _ (by have := Finset.mem_range.mp ht; omega)
  obtain ⟨s3, r3, hmem3, p3, h18_3, g, B', hblkf, hg1, hdot0, hdotL, hbmf, hBf⟩ :=
    GuardedRunsLe.loop_while (R := fun s1 s2 => MemExcept s1 s2 (BodyMod bBase k a q work)) (fun _ _ _ => MemExcept.trans) hzero hstep Bu s2
      ⟨le_rfl, p2, hR2, u0, Bmat, sameRowBlock_refl _, hu0_nz, hu0_max,
        by simpa only [Nat.sub_self, pow_zero, one_mul] using Nat.mul_le_mul hu0_max hM_le,
        Or.inr (by obtain ⟨t, ht, htn⟩ := hu0_nz; exact ⟨t, ht, htn, lt_of_le_of_lt ((natAbs_le_uMax ht).trans hu0_max) hU_Bu⟩),
        hdot, hu2, hB2⟩
  have hsav3 : SavedCS s0 s3 work := hsav2.preserve hmem3 (by omega) (fun off hoff => by
    unfold BodyMod InRange; rintro (h | h)
    · have := Nat.mul_le_mul_right k haq; rcases hdisj_bw with h' | h' <;> omega
    · omega)
  obtain ⟨sf, rf, pf, mf, gf⟩ := euclidEpilogue_spec hsl_epi hwork hret hra p3 h18_3 hsav3
  have rtot := (((GuardedRunsLe.of_exact r1).thenDo r2).thenDo r3).thenDo (GuardedRunsLe.of_exact rf)
  exact ⟨sf, g, B', rtot.mono (by unfold cyEuclidDual; omega) (by unfold cyEuclidDual; omega), pf, gf,
    hmem12.trans ((hmem3.mono fun _ => bodyMod_to_euclidMod).trans (MemExcept.of_mem_eq mf _)),
    hblkf, hblkf.sameLat, abs_det_eq_of_sameRowLat hblkf.sameLat, hg1, hdot0, hdotL, hbmf,
    fun row hrow c hc => (getS_eq mf _ _).trans (hBf row hrow c hc)⟩

end Submission.Step0
