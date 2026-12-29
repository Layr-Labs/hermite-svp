import Submission.Step0.GenFPEnumSub

/-!
# Fincke-Pohst Try, Leaf, Next, Up & Epilogue Sub-Blocks (`GenFPEnumTry`)

Completes the full specification `fpEnum_spec` of `fpEnumCode (myBase : Nat) (B : Step0LeafBases)`
(286 instrs, 100% relocatable, ZERO hardcoded PCs, preserves ALL `IsCalleeSaved`, supports ANY
`1 ≤ q ≤ 28`, in particular `2 ≤ q ≤ 28`, and ANY `a + q ≤ 65`):
1. Sub-blocks: `run_fpEnum_try_exit`, `run_fpEnum_try_body`, `run_fpEnum_leaf`, `run_fpEnum_next`,
   `run_fpEnum_up`, `run_fpEnum_epilogue`.
2. Level loops `run_en_leaf_loop` (`r = 0`) and `run_en_int_loop` (`r = j + 1`).
3. Strong DFS induction `run_en_dfs` bridging directly to `EllipsoidBound.fpEllipPoly`.
4. Top-level `fpEnum_spec` bridging to `EllipsoidBound.fpEllipTotal` (`cyEnBlock aBound q`) and
   certifying global optimality over all nonzero integer vectors `y` on `[a, a + q)`!
-/

set_option autoImplicit false

namespace Submission.Step0

open scoped BigOperators Classical
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common HermiteSVP.Gen

-- =====================================================================
-- Section 1: Verified `en_try` (`180..242`), `en_leaf` (`242..264`),
--            `en_next` (`264..270`), `en_up` (`270..272`), Epilogue (`272..286`)
-- =====================================================================

private theorem isCS_ne_arg {r : Reg} (h : IsCalleeSaved r) :
    r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem isEF_ne_t {r : Reg} (h : IsEnumFixed r) :
    r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x22 ∧ r ≠ .x25 ∧ r ≠ .x26 ∧ r ≠ .x27 := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem getS_congr2 {s1 s2 : State} {p1 p2 L : Nat}
    (h : ∀ j < L, rdW s1 (p1 + 8 * j) = rdW s2 (p2 + 8 * j)) :
    getS s1 p1 L = getS s2 p2 L := by
  have hu : getU s1 p1 L = getU s2 p2 L := by
    unfold getU; exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]
  unfold getS; rw [hu]

/-- `en_try` exit (`180..184`): when `hi < xr`, jumps to `LBL_EN_UP` in 5 cycles with `sf.mem = s.mem`. -/
theorem run_fpEnum_try_exit {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work r : Nat} {B : Step0LeafBases}
    {xr hi : Int} {s : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hr : r < q)
    (hxr_lo : -(2 ^ 63 : Int) ≤ xr) (hxr_hi : xr < (2 : Int) ^ 63)
    (hhi_lo : -(2 ^ 63 : Int) ≤ hi) (hhi_hi : hi < (2 : Int) ^ 63)
    (hgt : hi < xr)
    (hpc : s.pc = pcAt (myBase + LBL_EN_TRY))
    (hregs : EnumRegs muBase dBase a q bestXOut work s)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hxr_mem : rdW s (enumXAddr work r) = BitVec.ofInt 64 xr)
    (hhi_mem : rdW s (enumHiAddr work r) = BitVec.ofInt 64 hi) :
    ∃ sf : State, GuardedRunsLe regions image s sf 6 6 ∧
      sf.pc = pcAt (myBase + LBL_EN_UP) ∧
      sf.mem = s.mem ∧
      EnumRegs muBase dBase a q bestXOut work sf ∧
      sf.getReg .x22 = BitVec.ofNat 64 r := by
  have hw := hmem.hwork_ok
  have hq28 := hmem.hq28
  obtain ⟨t1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_slli_ex (regions := regions)
    (fetchC hslice (k := 0) (by decide) hpc) hpc (by decide)
  obtain ⟨t2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_add_ex (regions := regions)
    (fetchC hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  have hx6_2v : t2.getReg .x6 = BitVec.ofNat 64 (work + 8 * r) := by
    rw [hx6_2, hr1 .x8 (by decide), hregs.hx8, hx6_1, hx22, slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨t3, r3, hpc3, hm3, hx26_3, hr3⟩ := step_ld_buf_ex (regions := regions) (i := OFF_E_X / 8 + r)
    (fetchC hslice (k := 2) (by decide) hpc2) hpc2 hw.toRead (by eomega)
    (by rw [hx6_2v, show signExtend12 (128 : BitVec 12) = BitVec.ofNat 64 128 by decide, bv64_add,
            show work + 8 * r + 128 = work + 8 * (OFF_E_X / 8 + r) by omega]) (by decide)
  obtain ⟨t4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_ld_buf_ex (regions := regions) (i := OFF_E_HI / 8 + r)
    (fetchC hslice (k := 3) (by decide) hpc3) hpc3 hw.toRead (by eomega)
    (by rw [hr3 .x6 (by decide), hx6_2v, show signExtend12 (384 : BitVec 12) = BitVec.ofNat 64 384 by decide, bv64_add,
            show work + 8 * r + 384 = work + 8 * (OFF_E_HI / 8 + r) by omega]) (by decide)
  have hm4s : t4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hcond : (t4.getReg .x5).toInt < (t4.getReg .x26).toInt := by
    rw [hx5_4, show rdW t3 _ = rdW s _ by unfold rdW MachineState.getMem; rw [hm3, hm2, hm1],
        show work + 8 * (OFF_E_HI / 8 + r) = enumHiAddr work r by eomega, hhi_mem,
        hr4 .x26 (by decide), hx26_3, show rdW t2 _ = rdW s _ by unfold rdW MachineState.getMem; rw [hm2, hm1],
        show work + 8 * (OFF_E_X / 8 + r) = enumXAddr work r by eomega, hxr_mem,
        bv64_ofInt_toInt_eq hhi_lo hhi_hi, bv64_ofInt_toInt_eq hxr_lo hxr_hi]
    exact hgt
  obtain ⟨sf, r5, hpcf, hmf, hrf⟩ := step_blt_taken_ex (regions := regions)
    (fetchC hslice (k := 4) (by decide) hpc4) hpc4 hcond
    (pcAt_br_en myBase (by omega) (by decide) (by decide))
  have rtot := (((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5
  refine ⟨sf, (GuardedRunsLe.of_exact rtot).mono (by decide) (by decide), hpcf, hmf.trans hm4s,
    hregs.of_fixed (fun reg hf => (hrf reg).trans ((hr4 reg (isEF_ne_t hf).2.1).trans
      ((hr3 reg (isEF_ne_t hf).2.2.2.2.2.2.1).trans
        ((hr2 reg (isEF_ne_t hf).2.2.1).trans
          (hr1 reg (isEF_ne_t hf).2.2.1))))),
    (hrf .x22).trans ((hr4 .x22 (by decide)).trans ((hr3 .x22 (by decide)).trans ((hr2 .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans hx22))))⟩

/-- `en_try` part 1 (`180..202`): when `xr ≤ hi`, sets `x26 = xr` and `t0 = sj + xr * 2^384`. -/
private theorem run_fpEnum_try_u {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work r : Nat} {B : Step0LeafBases}
    {xr hi sj : Int} {s : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hr : r < q)
    (hxr_lo : -(2 ^ 63 : Int) ≤ xr) (hxr_hi : xr < (2 : Int) ^ 63)
    (hhi_lo : -(2 ^ 63 : Int) ≤ hi) (hhi_hi : hi < (2 : Int) ^ 63)
    (hle : xr ≤ hi)
    (hu_bnd : |sj + xr * (2 : Int) ^ 384| < (2 : Int) ^ 895)
    (hpc : s.pc = pcAt (myBase + LBL_EN_TRY))
    (hregs : EnumRegs muBase dBase a q bestXOut work s)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hxr_mem : rdW s (enumXAddr work r) = BitVec.ofInt 64 xr)
    (hhi_mem : rdW s (enumHiAddr work r) = BitVec.ofInt 64 hi)
    (hsj_mem : getS s (enumSjAddr work r) 14 = sj) :
    ∃ s1 : State, GuardedRunsLe regions image s s1 350 350 ∧
      s1.pc = pcAt (myBase + 202) ∧
      EnumRegs muBase dBase a q bestXOut work s1 ∧
      s1.getReg .x22 = BitVec.ofNat 64 r ∧
      s1.getReg .x26 = BitVec.ofInt 64 xr ∧
      MemExcept s s1 (EnumScratchMod work) ∧
      getS s1 (work + OFF_E_T0) 14 = sj + xr * (2 : Int) ^ 384 := by
  have hw := hmem.hwork_ok
  have hw_lt := hw.lt_pow64
  have hq28 := hmem.hq28
  have ht0_14   := work_buf hw (off := OFF_E_T0) (n := 14) (by decide) (by decide)
  have ht0_hi8  := work_buf hw (off := OFF_E_T0 + 48) (n := 8) (by decide) (by decide)
  have htSmall8 := work_buf hw (off := OFF_E_TSMALL) (n := 8) (by decide) (by decide)
  have htSmall1 := work_buf hw (off := OFF_E_TSMALL) (n := 1) (by decide) (by decide)
  have hsj_ok : BufOk regions image (enumSjAddr work r) 14 true := by
    have h := work_buf hw (off := OFF_E_SJ + 112 * r) (n := 14) (by eomega) (by eomega)
    rwa [← Nat.add_assoc] at h
  -- 180..184: BLT nt
  obtain ⟨t1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_slli_ex (regions := regions)
    (fetchC hslice (k := 0) (by decide) hpc) hpc (by decide)
  obtain ⟨t2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_add_ex (regions := regions)
    (fetchC hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  have hx6_2v : t2.getReg .x6 = BitVec.ofNat 64 (work + 8 * r) := by
    rw [hx6_2, hr1 .x8 (by decide), hregs.hx8, hx6_1, hx22, slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨t3, r3, hpc3, hm3, hx26_3, hr3⟩ := step_ld_buf_ex (regions := regions) (i := OFF_E_X / 8 + r)
    (fetchC hslice (k := 2) (by decide) hpc2) hpc2 hw.toRead (by eomega)
    (by rw [hx6_2v, show signExtend12 (128 : BitVec 12) = BitVec.ofNat 64 128 by decide, bv64_add,
            show work + 8 * r + 128 = work + 8 * (OFF_E_X / 8 + r) by omega]) (by decide)
  obtain ⟨t4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_ld_buf_ex (regions := regions) (i := OFF_E_HI / 8 + r)
    (fetchC hslice (k := 3) (by decide) hpc3) hpc3 hw.toRead (by eomega)
    (by rw [hr3 .x6 (by decide), hx6_2v, show signExtend12 (384 : BitVec 12) = BitVec.ofNat 64 384 by decide, bv64_add,
            show work + 8 * r + 384 = work + 8 * (OFF_E_HI / 8 + r) by omega]) (by decide)
  have h26_4 : t4.getReg .x26 = BitVec.ofInt 64 xr := by
    rw [hr4 .x26 (by decide), hx26_3, show rdW t2 _ = rdW s _ by unfold rdW MachineState.getMem; rw [hm2, hm1],
        show work + 8 * (OFF_E_X / 8 + r) = enumXAddr work r by eomega, hxr_mem]
  have hcond : (t4.getReg .x26).toInt ≤ (t4.getReg .x5).toInt := by
    rw [h26_4, hx5_4, show rdW t3 _ = rdW s _ by unfold rdW MachineState.getMem; rw [hm3, hm2, hm1],
        show work + 8 * (OFF_E_HI / 8 + r) = enumHiAddr work r by eomega, hhi_mem,
        bv64_ofInt_toInt_eq hxr_lo hxr_hi, bv64_ofInt_toInt_eq hhi_lo hhi_hi]
    exact hle
  obtain ⟨t5, r5, hpc5, hm5, hr5⟩ := step_blt_nt_ex (regions := regions)
    (fetchC hslice (k := 4) (by decide) hpc4) hpc4 hcond
  have hm5s : t5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hcs5 : ∀ reg, IsCalleeSaved reg → reg ≠ .x26 → t5.getReg reg = s.getReg reg := fun reg hcs h26 =>
    (hr5 reg).trans ((hr4 reg (isCalleeSaved_isNotTemp_en hcs).1).trans
      ((hr3 reg h26).trans ((hr2 reg (isCalleeSaved_isNotTemp_en hcs).2.1).trans
        (hr1 reg (isCalleeSaved_isNotTemp_en hcs).2.1))))
  have h26_5 : t5.getReg .x26 = BitVec.ofInt 64 xr := (hr5 .x26).trans h26_4
  -- 185..190: biCopy(t0, &sjArr[r], 14)
  obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_li12_ex (regions := regions)
    (fetchC hslice (k := 5) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx5_a2, hra2⟩ := step_mul_ex (regions := regions)
    (fetchC hslice (k := 6) (by decide) hpca1) hpca1 (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx11_a3, hra3⟩ := step_add_ex (regions := regions)
    (fetchC hslice (k := 7) (by decide) hpca2) hpca2 (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx10_a4, hra4⟩ := step_addi_nat_ex (regions := regions)
    (fetchC hslice (k := 8) (by decide) hpca3) hpca3 (by decide)
    ((hra3 .x8 (by decide)).trans ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans
      ((hcs5 .x8 (by decide) (by decide)).trans hregs.hx8)))) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx12_a5, hra5⟩ := step_li12_ex (regions := regions)
    (fetchC hslice (k := 9) (by decide) hpca4) hpca4 (by decide)
  obtain ⟨as0, rja0, hpc_a0, hm_a0, hx1_a0, hr_a0⟩ := step_jal_ex (regions := regions)
    (fetchC hslice (k := 10) (by decide) hpca5) hpca5 (pcAt_jl_small (by omega) hB.hbCopy) (by decide)
  have h11_a3 : a3.getReg .x11 = BitVec.ofNat 64 (enumSjAddr work r) := by
    rw [hx11_a3, hra2 .x24 (by decide), hra1 .x24 (by decide), (hcs5 .x24 (by decide) (by decide)).trans hregs.hx24,
        hx5_a2, hra1 .x22 (by decide), (hcs5 .x22 (by decide) (by decide)).trans hx22, hx5_a1,
        show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, ← BitVec.ofNat_mul, bv64_add,
        Nat.mul_comm r 112]
  have hma0 : as0.mem = s.mem := hm_a0.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hm5s)))))
  obtain ⟨u1, rcp1, hpcu1, hregu1, hmemu1, hwr_u1⟩ := biCopy_spec hB.hCopy ht0_14 hsj_ok.toRead
    (Or.inr (Or.inl (by eomega))) (by decide)
    (ret_lt_pow64_of_small (by omega)) hpc_a0 hx1_a0
    ((hr_a0 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans
      (hx10_a4.trans (show _ = BitVec.ofNat 64 (work + OFF_E_T0) from rfl))))
    ((hr_a0 .x11 (by decide)).trans ((hra5 .x11 (by decide)).trans ((hra4 .x11 (by decide)).trans h11_a3)))
    ((hr_a0 .x12 (by decide)).trans (hx12_a5.trans (by decide)))
  have hcs_u1 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u1.getReg reg = t5.getReg reg := fun reg hcs h1 =>
    (hregu1 reg (isCalleeSaved_isNotTemp_en hcs)).trans ((hr_a0 reg h1).trans
      ((hra5 reg (isCS_ne_arg hcs).2.2.1).trans
        ((hra4 reg (isCS_ne_arg hcs).1).trans
          ((hra3 reg (isCS_ne_arg hcs).2.1).trans
            ((hra2 reg (isCalleeSaved_isNotTemp_en hcs).1).trans (hra1 reg (isCalleeSaved_isNotTemp_en hcs).1))))))
  have ht0_u1 : getS u1 (work + OFF_E_T0) 14 = sj := by
    rw [← hsj_mem]; exact getS_congr2 fun j hj => by
      rw [hwr_u1 j hj]; unfold rdW MachineState.getMem; rw [hma0]
  -- 191..196: tSmall = sext(xr, 1 -> 8)
  obtain ⟨b1, rb1, hpcb1, hwr_b1, hfr_b1, hrb1⟩ := step_sd_buf_ex (regions := regions) (i := 0)
    (fetchC hslice (k := 11) (by decide) hpcu1) hpcu1 htSmall1 (by decide)
    (by rw [(hcs_u1 .x23 (by decide) (by decide)).trans ((hcs5 .x23 (by decide) (by decide)).trans hregs.hx23),
            show signExtend12 (896 : BitVec 12) = BitVec.ofNat 64 896 by decide, bv64_add,
            show work + OFF_E_MID + 896 = work + OFF_E_TSMALL + 8 * 0 by omega])
  obtain ⟨b2, rb2, hpcb2, hmb2, hx10_b2, hrb2⟩ := step_addi_nat_ex (regions := regions)
    (fetchC hslice (k := 12) (by decide) hpcb1) hpcb1 (by decide)
    ((hrb1 .x23).trans ((hcs_u1 .x23 (by decide) (by decide)).trans ((hcs5 .x23 (by decide) (by decide)).trans hregs.hx23))) (by decide)
  obtain ⟨b3, rb3, hpcb3, hmb3, hx11_b3, hrb3⟩ := step_addi_nat_ex (regions := regions)
    (fetchC hslice (k := 13) (by decide) hpcb2) hpcb2 (by decide)
    ((hrb2 .x23 (by decide)).trans ((hrb1 .x23).trans ((hcs_u1 .x23 (by decide) (by decide)).trans
      ((hcs5 .x23 (by decide) (by decide)).trans hregs.hx23)))) (by decide)
  obtain ⟨b4, rb4, hpcb4, hmb4, hx12_b4, hrb4⟩ := step_li12_ex (regions := regions)
    (fetchC hslice (k := 14) (by decide) hpcb3) hpcb3 (by decide)
  obtain ⟨b5, rb5, hpcb5, hmb5, hx13_b5, hrb5⟩ := step_li12_ex (regions := regions)
    (fetchC hslice (k := 15) (by decide) hpcb4) hpcb4 (by decide)
  obtain ⟨bs0, rjb0, hpc_b0, hm_b0, hx1_b0, hr_b0⟩ := step_jal_ex (regions := regions)
    (fetchC hslice (k := 16) (by decide) hpcb5) hpcb5 (pcAt_jl_small (by omega) hB.hbSext) (by decide)
  have hmb0 : bs0.mem = b1.mem := hm_b0.trans (hmb5.trans (hmb4.trans (hmb3.trans hmb2)))
  obtain ⟨u2, rsext2, hpcu2, hmemu2, hregu2, hsext_u2⟩ := biSext_spec hB.hSext htSmall8 htSmall1.toRead
    (by decide) (by decide) (by decide) (Or.inl rfl) (ret_lt_pow64_of_small (by omega)) hpc_b0 hx1_b0
    ((hr_b0 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans
      (hx10_b2.trans (by rw [show work + OFF_E_MID + 896 = work + OFF_E_TSMALL by omega]))))))
    ((hr_b0 .x11 (by decide)).trans ((hrb5 .x11 (by decide)).trans ((hrb4 .x11 (by decide)).trans
      (hx11_b3.trans (by rw [show work + OFF_E_MID + 896 = work + OFF_E_TSMALL by omega])))))
    ((hr_b0 .x12 (by decide)).trans ((hrb5 .x12 (by decide)).trans (hx12_b4.trans (by decide))))
    ((hr_b0 .x13 (by decide)).trans (hx13_b5.trans (by decide)))
  have hcs_u2 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u2.getReg reg = t5.getReg reg := fun reg hcs h1 =>
    (hregu2 reg hcs).trans ((hr_b0 reg h1).trans
      ((hrb5 reg (isCS_ne_arg hcs).2.2.2.1).trans
        ((hrb4 reg (isCS_ne_arg hcs).2.2.1).trans
          ((hrb3 reg (isCS_ne_arg hcs).2.1).trans
            ((hrb2 reg (isCS_ne_arg hcs).1).trans
              ((hrb1 reg).trans (hcs_u1 reg hcs h1)))))))
  have htsmall_u2 : getS u2 (work + OFF_E_TSMALL) 8 = xr := by
    rw [hsext_u2, getS_one_eq_toInt, show rdW bs0 _ = rdW b1 _ by unfold rdW MachineState.getMem; rw [hmb0],
        show work + OFF_E_TSMALL = work + OFF_E_TSMALL + 8 * 0 by omega, hwr_b1,
        (hcs_u1 .x26 (by decide) (by decide)).trans h26_5, bv64_ofInt_toInt_eq hxr_lo hxr_hi]
  -- 197..201: biAdd(t0 + 48, t0 + 48, tSmall, 8)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_addi_nat_ex (regions := regions)
    (fetchC hslice (k := 17) (by decide) hpcu2) hpcu2 (by decide)
    ((hcs_u2 .x8 (by decide) (by decide)).trans ((hcs5 .x8 (by decide) (by decide)).trans hregs.hx8)) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx11_c2, hrc2⟩ := step_addi_nat_ex (regions := regions)
    (fetchC hslice (k := 18) (by decide) hpcc1) hpcc1 (by decide)
    ((hrc1 .x8 (by decide)).trans ((hcs_u2 .x8 (by decide) (by decide)).trans ((hcs5 .x8 (by decide) (by decide)).trans hregs.hx8))) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx12_c3, hrc3⟩ := step_addi_nat_ex (regions := regions)
    (fetchC hslice (k := 19) (by decide) hpcc2) hpcc2 (by decide)
    ((hrc2 .x23 (by decide)).trans ((hrc1 .x23 (by decide)).trans ((hcs_u2 .x23 (by decide) (by decide)).trans
      ((hcs5 .x23 (by decide) (by decide)).trans hregs.hx23)))) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx13_c4, hrc4⟩ := step_li12_ex (regions := regions)
    (fetchC hslice (k := 20) (by decide) hpcc3) hpcc3 (by decide)
  obtain ⟨cs0, rjc0, hpc_c0, hm_c0, hx1_c0, hr_c0⟩ := step_jal_ex (regions := regions)
    (fetchC hslice (k := 21) (by decide) hpcc4) hpcc4 (pcAt_jl_small (by omega) hB.hbAdd) (by decide)
  have hmc0 : cs0.mem = u2.mem := hm_c0.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1)))
  obtain ⟨s1, radd3, hpc1', hreg1, hmem1, _, hsum_s1⟩ := biAdd_spec hB.hAdd ht0_hi8 ht0_hi8.toRead htSmall8.toRead
    (Or.inl rfl) (Or.inr (Or.inl (by omega)))
    (by decide) (ret_lt_pow64_of_small (by omega)) hpc_c0 hx1_c0
    ((hr_c0 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans
      (hx10_c1.trans (by rw [show work + 1200 = work + (OFF_E_T0 + 48) by omega]))))))
    ((hr_c0 .x11 (by decide)).trans ((hrc4 .x11 (by decide)).trans ((hrc3 .x11 (by decide)).trans
      (hx11_c2.trans (by rw [show work + 1200 = work + (OFF_E_T0 + 48) by omega])))))
    ((hr_c0 .x12 (by decide)).trans ((hrc4 .x12 (by decide)).trans
      (hx12_c3.trans (by rw [show work + OFF_E_MID + 896 = work + OFF_E_TSMALL by omega]))))
    ((hr_c0 .x13 (by decide)).trans (hx13_c4.trans (by decide)))
  have hcs_s1 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → s1.getReg reg = t5.getReg reg := fun reg hcs h1 =>
    (hreg1 reg hcs).trans ((hr_c0 reg h1).trans
      ((hrc4 reg (isCS_ne_arg hcs).2.2.2.1).trans
        ((hrc3 reg (isCS_ne_arg hcs).2.2.1).trans
          ((hrc2 reg (isCS_ne_arg hcs).2.1).trans
            ((hrc1 reg (isCS_ne_arg hcs).1).trans
              (hcs_u2 reg hcs h1))))))
  have ht0_cs0 : getS cs0 (work + OFF_E_T0) 14 = sj := by
    rw [← ht0_u1]; exact getS_congr fun j hj => by
      rw [show rdW cs0 _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [hmc0],
          hmemu2 _ (by eomega) (by eomega),
          show rdW bs0 _ = rdW b1 _ by unfold rdW MachineState.getMem; rw [hmb0],
          hfr_b1 _ (by eomega) (by eomega)]
  have hts_cs0 : getS cs0 (work + OFF_E_TSMALL) 8 = xr := by
    rw [← htsmall_u2]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc0]
  have hu_s1 : getS s1 (work + OFF_E_T0) 14 = sj + xr * (2 : Int) ^ 384 := by
    have hsum' : getU s1 (work + OFF_E_T0 + 48) 8 + (s1.getReg .x10).toNat * 2 ^ (64 * 8) =
        getU cs0 (work + OFF_E_T0 + 48) 8 + getU cs0 (work + OFF_E_TSMALL) 8 := by
      simpa only [Nat.add_assoc] using hsum_s1
    have h := getS_add_hi_word6 (s := cs0) (s' := s1) (dst := work + OFF_E_T0) (src := work + OFF_E_TSMALL)
      (fun j hj => hmem1 _ (by eomega) (by eomega))
      hsum'
      (by rw [ht0_cs0, hts_cs0]; exact (abs_lt.mp hu_bnd).1.le)
      (by rw [ht0_cs0, hts_cs0]; exact (abs_lt.mp hu_bnd).2)
    rw [h, ht0_cs0, hts_cs0]
  have rA := (((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo rja0
  have rB := ((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rjb0
  have rC := (((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rjc0
  have rtot := ((((GuardedRunsLe.of_exact rA).thenDo rcp1).thenDo
    ((GuardedRunsLe.of_exact rB).thenDo (GuardedRunsLe.of_exact rsext2))).thenDo
    ((GuardedRunsLe.of_exact rC).thenDo radd3))
  refine ⟨s1, rtot.mono (by omega) (by omega), hpc1',
    hregs.of_fixed (fun reg hf => (hcs_s1 reg (isEnumFixed_isCalleeSaved hf) (isEF_ne_t hf).1).trans
      (hcs5 reg (isEnumFixed_isCalleeSaved hf) (isEF_ne_t hf).2.2.2.2.2.2.1)),
    (hcs_s1 .x22 (by decide) (by decide)).trans ((hcs5 .x22 (by decide) (by decide)).trans hx22),
    (hcs_s1 .x26 (by decide) (by decide)).trans h26_5,
    fun addr ha hnot => by
      dsimp only [EnumScratchMod, InRange] at hnot
      rw [hmem1 addr ha (by eomega),
          show rdW cs0 addr = rdW u2 addr by unfold rdW MachineState.getMem; rw [hmc0],
          hmemu2 addr ha (by eomega),
          show rdW bs0 addr = rdW b1 addr by unfold rdW MachineState.getMem; rw [hmb0],
          hfr_b1 addr ha (by eomega),
          hmemu1 addr ha (by eomega)]
      unfold rdW MachineState.getMem; rw [hma0],
    hu_s1⟩

/-- `en_try` part 2a (`202..211`): computes `t1 = u2 = (u * u) / 2^384`. -/
private theorem run_fpEnum_try_u2 {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work r : Nat} {B : Step0LeafBases}
    {sj xr : Int} {s1 : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hu2_bnd : ((sj + xr * (2 : Int) ^ 384) * (sj + xr * (2 : Int) ^ 384)) / (2 : Int) ^ 384 < (2 : Int) ^ 895)
    (hpc : s1.pc = pcAt (myBase + 202))
    (hregs : EnumRegs muBase dBase a q bestXOut work s1)
    (hx22 : s1.getReg .x22 = BitVec.ofNat 64 r)
    (hx26 : s1.getReg .x26 = BitVec.ofInt 64 xr)
    (hu_mem : getS s1 (work + OFF_E_T0) 14 = sj + xr * (2 : Int) ^ 384) :
    ∃ u2 : State, GuardedRunsLe regions image s1 u2 5100 5100 ∧
      u2.pc = pcAt (myBase + 211) ∧
      EnumRegs muBase dBase a q bestXOut work u2 ∧
      u2.getReg .x22 = BitVec.ofNat 64 r ∧
      u2.getReg .x26 = BitVec.ofInt 64 xr ∧
      MemExcept s1 u2 (EnumScratchMod work) ∧
      getS u2 (work + OFF_E_T1) 14 =
        ((sj + xr * (2 : Int) ^ 384) * (sj + xr * (2 : Int) ^ 384)) / (2 : Int) ^ 384 := by
  have hw := hmem.hwork_ok
  have hw_lt := hw.lt_pow64
  have ht0_14   := work_buf hw (off := OFF_E_T0) (n := 14) (by decide) (by decide)
  have ht1_14   := work_buf hw (off := OFF_E_T1) (n := 14) (by decide) (by decide)
  have htProd28 := work_buf hw (off := OFF_E_TPROD) (n := 28) (by decide) (by decide)
  have htProdHi := work_buf hw (off := OFF_E_TPROD + 48) (n := 14) (by decide) (by decide)
  -- 202..210: biMulS(tProd, t0, t0, 14); biCopy(t1, tProd + 48, 14)
  obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_addi_nat_ex (regions := regions)
    (fetchC hslice (k := 22) (by decide) hpc) hpc (by decide) hregs.hx8 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx11_a2, hra2⟩ := step_addi_nat_ex (regions := regions)
    (fetchC hslice (k := 23) (by decide) hpca1) hpca1 (by decide) ((hra1 .x8 (by decide)).trans hregs.hx8) (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx12_a3, hra3⟩ := step_addi_nat_ex (regions := regions)
    (fetchC hslice (k := 24) (by decide) hpca2) hpca2 (by decide)
    ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans hregs.hx8)) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx13_a4, hra4⟩ := step_li12_ex (regions := regions)
    (fetchC hslice (k := 25) (by decide) hpca3) hpca3 (by decide)
  obtain ⟨as0, rja0, hpc_a0, hm_a0, hx1_a0, hr_a0⟩ := step_jal_ex (regions := regions)
    (fetchC hslice (k := 26) (by decide) hpca4) hpca4 (pcAt_jl_small (by omega) hB.hbMulS) (by decide)
  have hma0 : as0.mem = s1.mem := hm_a0.trans (hma4.trans (hma3.trans (hma2.trans hma1)))
  obtain ⟨u1, rmul1, hpcu1, hregu1, hmemu1, hmul1⟩ := biMulS_spec (L := 14) hB.hMulS htProd28 ht0_14.toRead ht0_14.toRead
    (Or.inr (by eomega)) (Or.inr (by eomega))
    (by decide) (by decide) (ret_lt_pow64_of_small (by omega)) hpc_a0 hx1_a0
    ((hr_a0 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans
      (hx10_a1.trans (show _ = BitVec.ofNat 64 (work + OFF_E_TPROD) from rfl))))))
    ((hr_a0 .x11 (by decide)).trans ((hra4 .x11 (by decide)).trans ((hra3 .x11 (by decide)).trans
      (hx11_a2.trans (show _ = BitVec.ofNat 64 (work + OFF_E_T0) from rfl)))))
    ((hr_a0 .x12 (by decide)).trans ((hra4 .x12 (by decide)).trans
      (hx12_a3.trans (show _ = BitVec.ofNat 64 (work + OFF_E_T0) from rfl))))
    ((hr_a0 .x13 (by decide)).trans (hx13_a4.trans (by decide)))
  have hcs_u1 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u1.getReg reg = s1.getReg reg := fun reg hcs h1 =>
    (hregu1 reg (Or.inl hcs)).trans ((hr_a0 reg h1).trans
      ((hra4 reg (isCS_ne_arg hcs).2.2.2.1).trans
        ((hra3 reg (isCS_ne_arg hcs).2.2.1).trans
          ((hra2 reg (isCS_ne_arg hcs).2.1).trans
            (hra1 reg (isCS_ne_arg hcs).1)))))
  obtain ⟨b1, rb1, hpcb1, hmb1, hx10_b1, hrb1⟩ := step_addi_nat_ex (regions := regions)
    (fetchC hslice (k := 27) (by decide) hpcu1) hpcu1 (by decide)
    ((hcs_u1 .x8 (by decide) (by decide)).trans hregs.hx8) (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hx11_b2, hrb2⟩ := step_addi_nat_ex (regions := regions)
    (fetchC hslice (k := 28) (by decide) hpcb1) hpcb1 (by decide)
    ((hrb1 .x8 (by decide)).trans ((hcs_u1 .x8 (by decide) (by decide)).trans hregs.hx8)) (by decide)
  obtain ⟨b3, rb3, hpcb3, hmb3, hx12_b3, hrb3⟩ := step_li12_ex (regions := regions)
    (fetchC hslice (k := 29) (by decide) hpcb2) hpcb2 (by decide)
  obtain ⟨bs0, rjb0, hpc_b0, hm_b0, hx1_b0, hr_b0⟩ := step_jal_ex (regions := regions)
    (fetchC hslice (k := 30) (by decide) hpcb3) hpcb3 (pcAt_jl_small (by omega) hB.hbCopy) (by decide)
  have hmb0 : bs0.mem = u1.mem := hm_b0.trans (hmb3.trans (hmb2.trans hmb1))
  obtain ⟨u2, rcp2, hpcu2, hregu2, hmemu2, hwr_u2⟩ := biCopy_spec hB.hCopy ht1_14 htProdHi.toRead
    (Or.inr (Or.inl (by omega))) (by decide)
    (ret_lt_pow64_of_small (by omega)) hpc_b0 hx1_b0
    ((hr_b0 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans
      (hx10_b1.trans (show _ = BitVec.ofNat 64 (work + OFF_E_T1) from rfl)))))
    ((hr_b0 .x11 (by decide)).trans ((hrb3 .x11 (by decide)).trans
      (hx11_b2.trans (by rw [show work + 1584 = work + (OFF_E_TPROD + 48) by omega]))))
    ((hr_b0 .x12 (by decide)).trans (hx12_b3.trans (by decide)))
  have hcs_u2 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u2.getReg reg = s1.getReg reg := fun reg hcs h1 =>
    (hregu2 reg (isCalleeSaved_isNotTemp_en hcs)).trans ((hr_b0 reg h1).trans
      ((hrb3 reg (isCS_ne_arg hcs).2.2.1).trans
        ((hrb2 reg (isCS_ne_arg hcs).2.1).trans
          ((hrb1 reg (isCS_ne_arg hcs).1).trans
            (hcs_u1 reg hcs h1)))))
  set u := sj + xr * (2 : Int) ^ 384
  set u2v := (u * u) / (2 : Int) ^ 384
  have hu2_nn : 0 ≤ u2v := Int.ediv_nonneg (mul_self_nonneg u) (pow_nonneg (by decide) 384)
  have ht1_u2 : getS u2 (work + OFF_E_T1) 14 = u2v := by
    have h22 : getS bs0 (work + (OFF_E_TPROD + 48)) 22 = u2v := by
      have hws := getS_word_shift bs0 (work + OFF_E_TPROD) 28 6 (by decide)
      have h28 : getS bs0 (work + OFF_E_TPROD) 28 = u * u := by
        rw [show getS bs0 _ 28 = getS u1 _ 28 from getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb0],
            hmul1, show getS as0 _ 14 = getS s1 _ 14 from getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma0], hu_mem]
      rw [h28, show work + OFF_E_TPROD + 8 * 6 = work + (OFF_E_TPROD + 48) by omega,
          show 64 * 6 = 384 by decide] at hws
      exact hws
    rw [← h22]
    exact getS_trunc_eq (by decide) (by decide) hwr_u2 (by rw [h22]; exact neg_pow2_le_of_nonneg hu2_nn)
      (by rw [show 64 * 14 - 1 = 895 by decide, h22]; exact hu2_bnd)
  have rA := (((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo rja0
  have rB := ((rb1.thenDo rb2).thenDo rb3).thenDo rjb0
  have rtot := ((GuardedRunsLe.of_exact rA).thenDo rmul1).thenDo ((GuardedRunsLe.of_exact rB).thenDo rcp2)
  refine ⟨u2, rtot.mono (by omega) (by omega), hpcu2,
    hregs.of_fixed (fun reg hf => hcs_u2 reg (isEnumFixed_isCalleeSaved hf) (isEF_ne_t hf).1),
    (hcs_u2 .x22 (by decide) (by decide)).trans hx22,
    (hcs_u2 .x26 (by decide) (by decide)).trans hx26,
    fun addr ha hnot => by
      dsimp only [EnumScratchMod, InRange] at hnot
      rw [hmemu2 addr ha (by eomega),
          show rdW bs0 addr = rdW u1 addr by unfold rdW MachineState.getMem; rw [hmb0],
          hmemu1 addr ha (by eomega)]
      unfold rdW MachineState.getMem; rw [hma0],
    ht1_u2⟩

/-- `en_try` part 2 (`202..228`): computes `u2`, `term = fpTerm`, and `remArr[r] = remArr[r+1] - term`. -/
private theorem run_fpEnum_try_term {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work r : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {sj xr rem : Int} {s0 s1 : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hr : r < q) (hDr_pos : 0 < D (a + r)) (hrem_pos : 0 < rem) (hrem_lt : rem < (2 : Int) ^ 895)
    (hbnd : TryArithBounds sj xr (D (a + r)) rem)
    (hpc : s1.pc = pcAt (myBase + 202))
    (hregs : EnumRegs muBase dBase a q bestXOut work s1)
    (hx22 : s1.getReg .x22 = BitVec.ofNat 64 r)
    (hx26 : s1.getReg .x26 = BitVec.ofInt 64 xr)
    (hst : EnumStatic muBase dBase a q work MU D s0 s1)
    (hu_mem : getS s1 (work + OFF_E_T0) 14 = sj + xr * (2 : Int) ^ 384)
    (hrem_mem : getS s1 (enumRemAddr work (r + 1)) 14 = rem) :
    ∃ s2 : State, GuardedRunsLe regions image s1 s2 10300 10300 ∧
      s2.pc = pcAt (myBase + 228) ∧
      EnumRegs muBase dBase a q bestXOut work s2 ∧
      s2.getReg .x22 = BitVec.ofNat 64 r ∧
      s2.getReg .x26 = BitVec.ofInt 64 xr ∧
      s2.getReg .x27 = BitVec.ofNat 64 (enumRemAddr work r) ∧
      MemExcept s1 s2 (fun addr => EnumScratchMod work addr ∨
        InRange addr (enumRemAddr work r) (enumRemAddr work r + 112)) ∧
      getS s2 (enumRemAddr work r) 14 = rem - fpTerm 384 (D (a + r)) sj xr := by
  have hw := hmem.hwork_ok
  have hw_lt := hw.lt_pow64
  have hq28 := hmem.hq28; have haq65 := hmem.haq65
  have ht1_14   := work_buf hw (off := OFF_E_T1) (n := 14) (by decide) (by decide)
  have htProd28 := work_buf hw (off := OFF_E_TPROD) (n := 28) (by decide) (by decide)
  have htProdHi := work_buf hw (off := OFF_E_TPROD + 48) (n := 14) (by decide) (by decide)
  have hremr : BufOk regions image (enumRemAddr work r) 14 true := by
    have h := work_buf hw (off := OFF_E_REM + 112 * r) (n := 14) (by eomega) (by eomega)
    rwa [← Nat.add_assoc] at h
  have hremr1 : BufOk regions image (enumRemAddr work (r + 1)) 14 true := by
    have h := work_buf hw (off := OFF_E_REM + 112 * (r + 1)) (n := 14) (by eomega) (by eomega)
    rwa [← Nat.add_assoc] at h
  obtain ⟨u2, ru2, hpcu2, hregsu2, hx22_u2, hx26_u2, hmem_s1_u2, ht1_u2⟩ :=
    run_fpEnum_try_u2 hslice hB hmy hmem hbnd.hu2_bnd hpc hregs hx22 hx26 hu_mem
  have hstu2 := enumStatic_of_dfsMod hmem hr hst (hmem_s1_u2.mono fun _ h => Or.inl h)
  -- 211..218: biMulS(tProd, t1, &D[a+r], 14)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ := step_add_ex (regions := regions)
    (fetchC hslice (k := 31) (by decide) hpcu2) hpcu2 (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx6_c2, hrc2⟩ := step_li12_ex (regions := regions)
    (fetchC hslice (k := 32) (by decide) hpcc1) hpcc1 (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx5_c3, hrc3⟩ := step_mul_ex (regions := regions)
    (fetchC hslice (k := 33) (by decide) hpcc2) hpcc2 (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx12_c4, hrc4⟩ := step_add_ex (regions := regions)
    (fetchC hslice (k := 34) (by decide) hpcc3) hpcc3 (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx10_c5, hrc5⟩ := step_addi_nat_ex (regions := regions)
    (fetchC hslice (k := 35) (by decide) hpcc4) hpcc4 (by decide)
    ((hrc4 .x8 (by decide)).trans ((hrc3 .x8 (by decide)).trans ((hrc2 .x8 (by decide)).trans
      ((hrc1 .x8 (by decide)).trans hregsu2.hx8)))) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx11_c6, hrc6⟩ := step_addi_nat_ex (regions := regions)
    (fetchC hslice (k := 36) (by decide) hpcc5) hpcc5 (by decide)
    ((hrc5 .x8 (by decide)).trans ((hrc4 .x8 (by decide)).trans ((hrc3 .x8 (by decide)).trans
      ((hrc2 .x8 (by decide)).trans ((hrc1 .x8 (by decide)).trans hregsu2.hx8))))) (by decide)
  obtain ⟨c7, rc7, hpcc7, hmc7, hx13_c7, hrc7⟩ := step_li12_ex (regions := regions)
    (fetchC hslice (k := 37) (by decide) hpcc6) hpcc6 (by decide)
  obtain ⟨cs0, rjc0, hpc_c0, hm_c0, hx1_c0, hr_c0⟩ := step_jal_ex (regions := regions)
    (fetchC hslice (k := 38) (by decide) hpcc7) hpcc7 (pcAt_jl_small (by omega) hB.hbMulS) (by decide)
  have h12_c4 : c4.getReg .x12 = BitVec.ofNat 64 (enumDAddr dBase (a + r)) := by
    rw [hx12_c4, hrc3 .x18 (by decide), hrc2 .x18 (by decide), hrc1 .x18 (by decide), hregsu2.hx18,
        hx5_c3, hrc2 .x5 (by decide), hx5_c1, hregsu2.hx19, hx22_u2, bv64_add, hx6_c2,
        show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, ← BitVec.ofNat_mul, bv64_add,
        Nat.mul_comm (a + r) 112]
  have hmc0 : cs0.mem = u2.mem := hm_c0.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))))
  obtain ⟨u3, rmul3, hpcu3, hregu3, hmemu3, hmul3⟩ := biMulS_spec (L := 14) hB.hMulS htProd28 ht1_14.toRead (hmem.hd_ok r hr)
    (Or.inr (by eomega))
    (by rcases hmem.hdisj_wd r hr with h | h <;> eomega)
    (by decide) (by decide) (ret_lt_pow64_of_small (by omega)) hpc_c0 hx1_c0
    ((hr_c0 .x10 (by decide)).trans ((hrc7 .x10 (by decide)).trans ((hrc6 .x10 (by decide)).trans
      (hx10_c5.trans (show _ = BitVec.ofNat 64 (work + OFF_E_TPROD) from rfl)))))
    ((hr_c0 .x11 (by decide)).trans ((hrc7 .x11 (by decide)).trans
      (hx11_c6.trans (show _ = BitVec.ofNat 64 (work + OFF_E_T1) from rfl))))
    ((hr_c0 .x12 (by decide)).trans ((hrc7 .x12 (by decide)).trans ((hrc6 .x12 (by decide)).trans ((hrc5 .x12 (by decide)).trans h12_c4))))
    ((hr_c0 .x13 (by decide)).trans (hx13_c7.trans (by decide)))
  have hcs_u3 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u3.getReg reg = u2.getReg reg := fun reg hcs h1 =>
    (hregu3 reg (Or.inl hcs)).trans ((hr_c0 reg h1).trans
      ((hrc7 reg (isCS_ne_arg hcs).2.2.2.1).trans
        ((hrc6 reg (isCS_ne_arg hcs).2.1).trans
          ((hrc5 reg (isCS_ne_arg hcs).1).trans
            ((hrc4 reg (isCS_ne_arg hcs).2.2.1).trans
              ((hrc3 reg (isCalleeSaved_isNotTemp_en hcs).1).trans
                ((hrc2 reg (isCalleeSaved_isNotTemp_en hcs).2.1).trans
                  (hrc1 reg (isCalleeSaved_isNotTemp_en hcs).1))))))))
  have hterm_u3 : getS u3 (work + (OFF_E_TPROD + 48)) 14 = fpTerm 384 (D (a + r)) sj xr := by
    have h22 : getS u3 (work + (OFF_E_TPROD + 48)) 22 = fpTerm 384 (D (a + r)) sj xr := by
      have hws := getS_word_shift u3 (work + OFF_E_TPROD) 28 6 (by decide)
      have hD_cs0 : getS cs0 (enumDAddr dBase (a + r)) 14 = D (a + r) := by
        rw [← hstu2.hD r hr]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc0]
      have ht1_cs0 : getS cs0 (work + OFF_E_T1) 14 = ((sj + xr * (2 : Int) ^ 384) * (sj + xr * (2 : Int) ^ 384)) / (2 : Int) ^ 384 := by
        rw [← ht1_u2]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc0]
      rw [hmul3, ht1_cs0, hD_cs0, show work + OFF_E_TPROD + 8 * 6 = work + (OFF_E_TPROD + 48) by omega,
          show 64 * 6 = 384 by decide] at hws
      exact hws
    have hterm_nn : 0 ≤ fpTerm 384 (D (a + r)) sj xr := fpTerm_nonneg hDr_pos
    rw [← h22]
    exact getS_trunc_eq (by decide) (by decide) (fun _ _ => rfl)
      (by rw [h22]; exact neg_pow2_le_of_nonneg hterm_nn)
      (by rw [show 64 * 14 - 1 = 895 by decide, h22]; exact hbnd.hterm_bnd)
  -- 219..227: x27 = &remArr[r], biSub(&remArr[r], &remArr[r+1], tProd+48, 14)
  obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_li12_ex (regions := regions)
    (fetchC hslice (k := 39) (by decide) hpcu3) hpcu3 (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx5_d2, hrd2⟩ := step_mul_ex (regions := regions)
    (fetchC hslice (k := 40) (by decide) hpcd1) hpcd1 (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx6_d3, hrd3⟩ := step_addi_nat_ex (regions := regions)
    (fetchC hslice (k := 41) (by decide) hpcd2) hpcd2 (by decide)
    ((hrd2 .x23 (by decide)).trans ((hrd1 .x23 (by decide)).trans ((hcs_u3 .x23 (by decide) (by decide)).trans hregsu2.hx23))) (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx27_d4, hrd4⟩ := step_add_ex (regions := regions)
    (fetchC hslice (k := 42) (by decide) hpcd3) hpcd3 (by decide)
  have h27_d4 : d4.getReg .x27 = BitVec.ofNat 64 (enumRemAddr work r) := by
    rw [hx27_d4, hx6_d3, hrd3 .x5 (by decide), hx5_d2, hrd1 .x22 (by decide),
        (hcs_u3 .x22 (by decide) (by decide)).trans hx22_u2, hx5_d1,
        show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, ← BitVec.ofNat_mul, bv64_add,
        show work + OFF_E_MID + 1024 + r * 112 = enumRemAddr work r by eomega]
  obtain ⟨d5, rd5, hpcd5, hmd5, hx10_d5, hrd5⟩ := step_mv_ex (regions := regions)
    (fetchC hslice (k := 43) (by decide) hpcd4) hpcd4 (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx11_d6, hrd6⟩ := step_addi_nat_ex (regions := regions)
    (fetchC hslice (k := 44) (by decide) hpcd5) hpcd5 (by decide) ((hrd5 .x27 (by decide)).trans h27_d4) (by decide)
  obtain ⟨d7, rd7, hpcd7, hmd7, hx12_d7, hrd7⟩ := step_addi_nat_ex (regions := regions)
    (fetchC hslice (k := 45) (by decide) hpcd6) hpcd6 (by decide)
    ((hrd6 .x8 (by decide)).trans ((hrd5 .x8 (by decide)).trans ((hrd4 .x8 (by decide)).trans
      ((hrd3 .x8 (by decide)).trans ((hrd2 .x8 (by decide)).trans ((hrd1 .x8 (by decide)).trans
        ((hcs_u3 .x8 (by decide) (by decide)).trans hregsu2.hx8))))))) (by decide)
  obtain ⟨d8, rd8, hpcd8, hmd8, hx13_d8, hrd8⟩ := step_li12_ex (regions := regions)
    (fetchC hslice (k := 46) (by decide) hpcd7) hpcd7 (by decide)
  obtain ⟨ds0, rjd0, hpc_d0, hm_d0, hx1_d0, hr_d0⟩ := step_jal_ex (regions := regions)
    (fetchC hslice (k := 47) (by decide) hpcd8) hpcd8 (pcAt_jl_small (by omega) hB.hbSub) (by decide)
  have hmd0 : ds0.mem = u3.mem := hm_d0.trans (hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1)))))))
  obtain ⟨s2, rsub4, hpc2, hreg2, hmem2, _, hdiff_s2⟩ := biSub_spec hB.hSub hremr hremr1.toRead htProdHi.toRead
    (Or.inr (Or.inl (by eomega))) (Or.inr (Or.inr (by eomega)))
    (by decide) (ret_lt_pow64_of_small (by omega)) hpc_d0 hx1_d0
    ((hr_d0 .x10 (by decide)).trans ((hrd8 .x10 (by decide)).trans ((hrd7 .x10 (by decide)).trans ((hrd6 .x10 (by decide)).trans
      (hx10_d5.trans h27_d4)))))
    ((hr_d0 .x11 (by decide)).trans ((hrd8 .x11 (by decide)).trans ((hrd7 .x11 (by decide)).trans
      (hx11_d6.trans (by rw [show enumRemAddr work r + 112 = enumRemAddr work (r + 1) by eomega])))))
    ((hr_d0 .x12 (by decide)).trans ((hrd8 .x12 (by decide)).trans
      (hx12_d7.trans (by rw [show work + 1584 = work + (OFF_E_TPROD + 48) by omega]))))
    ((hr_d0 .x13 (by decide)).trans (hx13_d8.trans (by decide)))
  have hcs_s2 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → reg ≠ .x27 → s2.getReg reg = u2.getReg reg := fun reg hcs h1 h27 =>
    (hreg2 reg hcs).trans ((hr_d0 reg h1).trans
      ((hrd8 reg (isCS_ne_arg hcs).2.2.2.1).trans
        ((hrd7 reg (isCS_ne_arg hcs).2.2.1).trans
          ((hrd6 reg (isCS_ne_arg hcs).2.1).trans
            ((hrd5 reg (isCS_ne_arg hcs).1).trans
              ((hrd4 reg h27).trans ((hrd3 reg (isCalleeSaved_isNotTemp_en hcs).2.1).trans
                ((hrd2 reg (isCalleeSaved_isNotTemp_en hcs).1).trans
                  ((hrd1 reg (isCalleeSaved_isNotTemp_en hcs).1).trans (hcs_u3 reg hcs h1))))))))))
  have hremr_s2 : getS s2 (enumRemAddr work r) 14 = rem - fpTerm 384 (D (a + r)) sj xr := by
    have hrem1_ds0 : getS ds0 (enumRemAddr work (r + 1)) 14 = rem := by
      rw [← hrem_mem]; exact getS_congr fun j hj => by
        rw [show rdW ds0 _ = rdW u3 _ by unfold rdW MachineState.getMem; rw [hmd0],
            hmemu3 _ (by eomega) (by eomega),
            show rdW cs0 _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [hmc0],
            hmem_s1_u2 _ (by eomega) (by dsimp only [EnumScratchMod, InRange]; eomega)]
    have hterm_ds0 : getS ds0 (work + (OFF_E_TPROD + 48)) 14 = fpTerm 384 (D (a + r)) sj xr := by
      rw [← hterm_u3]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd0]
    have hterm_nn : 0 ≤ fpTerm 384 (D (a + r)) sj xr := fpTerm_nonneg hDr_pos
    have h := getS_sub_of_biSub (hL := by decide) hdiff_s2
      (by rw [show 64 * 14 - 1 = 895 by decide, hrem1_ds0, hterm_ds0]; exact neg_pow2_le_sub (Int.le_of_lt hrem_pos) hbnd.hterm_bnd)
      (by rw [show 64 * 14 - 1 = 895 by decide, hrem1_ds0, hterm_ds0]; exact sub_lt_pow2 hrem_lt hterm_nn)
    rw [h, hrem1_ds0, hterm_ds0]
  have rC := ((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rjc0
  have rD := (((((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8).thenDo rjd0
  have rtot := (ru2.thenDo ((GuardedRunsLe.of_exact rC).thenDo rmul3)).thenDo ((GuardedRunsLe.of_exact rD).thenDo rsub4)
  refine ⟨s2, rtot.mono (by omega) (by omega), hpc2,
    hregsu2.of_fixed (fun reg hf => hcs_s2 reg (isEnumFixed_isCalleeSaved hf)
      (isEF_ne_t hf).1 (isEF_ne_t hf).2.2.2.2.2.2.2),
    (hcs_s2 .x22 (by decide) (by decide) (by decide)).trans hx22_u2,
    (hcs_s2 .x26 (by decide) (by decide) (by decide)).trans hx26_u2,
    (hreg2 .x27 (by decide)).trans ((hr_d0 .x27 (by decide)).trans ((hrd8 .x27 (by decide)).trans
      ((hrd7 .x27 (by decide)).trans ((hrd6 .x27 (by decide)).trans ((hrd5 .x27 (by decide)).trans h27_d4))))),
    fun addr ha hnot => by
      dsimp only [EnumScratchMod, InRange] at hnot
      rw [hmem2 addr ha (by eomega),
          show rdW ds0 addr = rdW u3 addr by unfold rdW MachineState.getMem; rw [hmd0],
          hmemu3 addr ha (by eomega),
          show rdW cs0 addr = rdW u2 addr by unfold rdW MachineState.getMem; rw [hmc0],
          hmem_s1_u2 addr ha (by dsimp only [EnumScratchMod, InRange]; eomega)],
    hremr_s2⟩

/-- `en_try` part 3 (`228..242`): compares `remArr[r]` against `1` and dispatches to `LBL_EN_NEXT`, `LBL_EN_LEAF`, or `LBL_EN_FRESH`. -/
private theorem run_fpEnum_try_dispatch {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work r : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {xr remNew : Int} {nzPrev : Prop} [Decidable nzPrev] {s0 s2 : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hr : r < q) (hxr_lo : -(2 ^ 63 : Int) ≤ xr) (hxr_hi : xr < (2 : Int) ^ 63)
    (hpc : s2.pc = pcAt (myBase + 228))
    (hregs : EnumRegs muBase dBase a q bestXOut work s2)
    (hx22 : s2.getReg .x22 = BitVec.ofNat 64 r)
    (hx26 : s2.getReg .x26 = BitVec.ofInt 64 xr)
    (hx27 : s2.getReg .x27 = BitVec.ofNat 64 (enumRemAddr work r))
    (hst : EnumStatic muBase dBase a q work MU D s0 s2)
    (hrem_mem : getS s2 (enumRemAddr work r) 14 = remNew)
    (hnz_mem : rdW s2 (enumNzAddr work r) = BitVec.ofNat 64 (if nzPrev then 1 else 0)) :
    ∃ sf : State, GuardedRunsLe regions image s2 sf
        (if remNew < 1 then 170 else 185) (if remNew < 1 then 170 else 185) ∧
      EnumRegs muBase dBase a q bestXOut work sf ∧
      (remNew < 1 → sf.pc = pcAt (myBase + LBL_EN_NEXT) ∧ sf.mem = s2.mem ∧ sf.getReg .x22 = BitVec.ofNat 64 r) ∧
      (1 ≤ remNew → r = 0 → sf.pc = pcAt (myBase + LBL_EN_LEAF) ∧ sf.mem = s2.mem ∧
        sf.getReg .x22 = BitVec.ofNat 64 0 ∧ sf.getReg .x26 = BitVec.ofInt 64 xr) ∧
      (1 ≤ remNew → 0 < r → sf.pc = pcAt (myBase + LBL_EN_FRESH) ∧
        sf.getReg .x22 = BitVec.ofNat 64 (r - 1) ∧
        MemExcept s2 sf (fun addr => addr = enumNzAddr work (r - 1)) ∧
        rdW sf (enumNzAddr work (r - 1)) = BitVec.ofNat 64 (if nzPrev ∨ xr ≠ 0 then 1 else 0)) := by
  have hw := hmem.hwork_ok
  have hq28 := hmem.hq28
  have hremr : BufOk regions image (enumRemAddr work r) 14 true := by
    have h := work_buf hw (off := OFF_E_REM + 112 * r) (n := 14) (by eomega) (by eomega)
    rwa [← Nat.add_assoc] at h
  have htOne := work_buf hw (off := OFF_E_TONE) (n := 14) (by decide) (by decide)
  -- 228..231: biCmpS(&remArr[r], tOne, 14)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_mv_ex (regions := regions)
    (fetchC hslice (k := 48) (by decide) hpc) hpc (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx11_c2, hrc2⟩ := step_addi_nat_ex (regions := regions)
    (fetchC hslice (k := 49) (by decide) hpcc1) hpcc1 (by decide)
    ((hrc1 .x23 (by decide)).trans hregs.hx23) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx12_c3, hrc3⟩ := step_li12_ex (regions := regions)
    (fetchC hslice (k := 50) (by decide) hpcc2) hpcc2 (by decide)
  obtain ⟨cs0, rjc0, hpc_c0, hm_c0, hx1_c0, hr_c0⟩ := step_jal_ex (regions := regions)
    (fetchC hslice (k := 51) (by decide) hpcc3) hpcc3 (pcAt_jl_small (by omega) hB.hbCmpS) (by decide)
  have hmc0 : cs0.mem = s2.mem := hm_c0.trans (hmc3.trans (hmc2.trans hmc1))
  obtain ⟨u1, rcmp, hpcu1, hmu1, hregu1, hcmp_x10⟩ := biCmpS_spec hB.hCmpS hremr.toRead htOne.toRead
    (by decide) (by decide) (ret_lt_pow64_of_small (by omega)) hpc_c0 hx1_c0
    ((hr_c0 .x10 (by decide)).trans ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans (hx10_c1.trans hx27))))
    ((hr_c0 .x11 (by decide)).trans ((hrc3 .x11 (by decide)).trans
      (hx11_c2.trans (by rw [show work + OFF_E_MID + 768 = work + OFF_E_TONE by omega]))))
    ((hr_c0 .x12 (by decide)).trans (hx12_c3.trans (by decide)))
  have hmu1s : u1.mem = s2.mem := hmu1.trans hmc0
  have hcs_u1 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u1.getReg reg = s2.getReg reg := fun reg hcs h1 =>
    (hregu1 reg hcs).trans ((hr_c0 reg h1).trans
      ((hrc3 reg (isCS_ne_arg hcs).2.2.1).trans
        ((hrc2 reg (isCS_ne_arg hcs).2.1).trans
          (hrc1 reg (isCS_ne_arg hcs).1))))
  have ht1_cs0 : getS cs0 (work + OFF_E_TONE) 14 = 1 := by
    have hu : getU cs0 (work + OFF_E_TONE) 14 = 1 := by
      rw [← hst.htone]; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc0]
    rw [getS_eq_getU_of_lt (by decide) (by rw [hu]; exact one_lt_pow2 (by decide)), hu]; rfl
  have hrem_cs0 : getS cs0 (enumRemAddr work r) 14 = remNew := by
    rw [← hrem_mem]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc0]
  rw [hrem_cs0, ht1_cs0] at hcmp_x10
  have rpre := (GuardedRunsLe.of_exact (((rc1.thenDo rc2).thenDo rc3).thenDo rjc0)).thenDo rcmp
  by_cases hlt1 : remNew < 1
  · simp only [hlt1, ↓reduceIte]
    have hx10_lt : (u1.getReg .x10).toInt < (u1.getReg .x0).toInt := by
      rw [hcmp_x10, cmpValS, getReg_x0]; simp only [hlt1, ↓reduceIte]; decide
    obtain ⟨sf, rbr, hpcf, hmf, hrf⟩ := step_blt_taken_ex (regions := regions)
      (fetchC hslice (k := 52) (by decide) hpcu1) hpcu1 hx10_lt
      (pcAt_br_en myBase (by omega) (by decide) (by decide))
    refine ⟨sf, (rpre.thenDo (GuardedRunsLe.of_exact rbr)).mono (by eomega) (by eomega),
      hregs.of_fixed (fun reg hf => (hrf reg).trans (hcs_u1 reg (isEnumFixed_isCalleeSaved hf) (isEF_ne_t hf).1)),
      fun _ => ⟨hpcf, hmf.trans hmu1s, (hrf .x22).trans ((hcs_u1 .x22 (by decide) (by decide)).trans hx22)⟩,
      fun h => (by omega), fun h => (by omega)⟩
  · simp only [hlt1, ↓reduceIte]
    have hx10_ge : (u1.getReg .x0).toInt ≤ (u1.getReg .x10).toInt := by
      rw [hcmp_x10, cmpValS, getReg_x0]; simp only [hlt1, ↓reduceIte]; split_ifs <;> decide
    obtain ⟨u2, rbr1, hpcu2, hmu2, hru2⟩ := step_blt_nt_ex (regions := regions)
      (fetchC hslice (k := 52) (by decide) hpcu1) hpcu1 hx10_ge
    by_cases hr0 : r = 0
    · subst hr0
      have h22_0 : u2.getReg .x22 = u2.getReg .x0 := by
        rw [hru2 .x22, (hcs_u1 .x22 (by decide) (by decide)).trans hx22, getReg_x0]
      obtain ⟨sf, rbr2, hpcf, hmf, hrf⟩ := step_beq_taken_ex (regions := regions)
        (fetchC hslice (k := 53) (by decide) hpcu2) hpcu2 h22_0
        (pcAt_br_en myBase (by omega) (by decide) (by decide))
      refine ⟨sf, ((rpre.thenDo (GuardedRunsLe.of_exact rbr1)).thenDo (GuardedRunsLe.of_exact rbr2)).mono (by eomega) (by eomega),
        hregs.of_fixed (fun reg hf => (hrf reg).trans ((hru2 reg).trans (hcs_u1 reg (isEnumFixed_isCalleeSaved hf) (isEF_ne_t hf).1))),
        False.elim,
        fun _ _ => ⟨hpcf, hmf.trans (hmu2.trans hmu1s),
          (hrf .x22).trans ((hru2 .x22).trans ((hcs_u1 .x22 (by decide) (by decide)).trans hx22)),
          (hrf .x26).trans ((hru2 .x26).trans ((hcs_u1 .x26 (by decide) (by decide)).trans hx26))⟩,
        fun _ h => (Nat.lt_irrefl 0 h).elim⟩
    · have h22_ne : u2.getReg .x22 ≠ u2.getReg .x0 := by
        rw [hru2 .x22, (hcs_u1 .x22 (by decide) (by decide)).trans hx22, getReg_x0]
        intro h; have := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega)] at this; exact hr0 this
      obtain ⟨u3, rbr2, hpcu3, hmu3, hru3⟩ := step_beq_nt_ex (regions := regions)
        (fetchC hslice (k := 53) (by decide) hpcu2) hpcu2 h22_ne
      obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_slli_ex (regions := regions)
        (fetchC hslice (k := 54) (by decide) hpcu3) hpcu3 (by decide)
      obtain ⟨d2, rd2, hpcd2, hmd2, hx5_d2, hrd2⟩ := step_add_ex (regions := regions)
        (fetchC hslice (k := 55) (by decide) hpcd1) hpcd1 (by decide)
      have h5_d2 : d2.getReg .x5 = BitVec.ofNat 64 (work + 8 * r) := by
        rw [hx5_d2, hrd1 .x8 (by decide), hru3 .x8, hru2 .x8, (hcs_u1 .x8 (by decide) (by decide)).trans hregs.hx8,
            hx5_d1, hru3 .x22, hru2 .x22, (hcs_u1 .x22 (by decide) (by decide)).trans hx22,
            slli3_eq_mul8 (by omega), bv64_add]
      obtain ⟨d3, rd3, hpcd3, hmd3, hx6_d3, hrd3⟩ := step_ld_buf_ex (regions := regions) (i := OFF_E_NZ / 8 + r)
        (fetchC hslice (k := 56) (by decide) hpcd2) hpcd2 hw.toRead (by eomega)
        (by rw [h5_d2, show signExtend12 (640 : BitVec 12) = BitVec.ofNat 64 640 by decide, bv64_add,
                show work + 8 * r + 640 = work + 8 * (OFF_E_NZ / 8 + r) by omega]) (by decide)
      obtain ⟨d4, rd4, hpcd4, hmd4, hx7_d4, hrd4⟩ := step_sltu_ex (regions := regions)
        (fetchC hslice (k := 57) (by decide) hpcd3) hpcd3 (by decide)
      obtain ⟨d5, rd5, hpcd5, hmd5, hx6_d5, hrd5⟩ := step_or_ex (regions := regions)
        (fetchC hslice (k := 58) (by decide) hpcd4) hpcd4 (by decide)
      have h6_d5 : d5.getReg .x6 = BitVec.ofNat 64 (if nzPrev ∨ xr ≠ 0 then 1 else 0) := by
        rw [hx6_d5, hrd4 .x6 (by decide), hx6_d3,
            show rdW d2 _ = rdW s2 _ by unfold rdW MachineState.getMem; rw [hmd2, hmd1, hmu3, hmu2, hmu1s],
            show work + 8 * (OFF_E_NZ / 8 + r) = enumNzAddr work r by eomega, hnz_mem,
            hx7_d4, getReg_x0, hrd3 .x26 (by decide), hrd2 .x26 (by decide), hrd1 .x26 (by decide),
            hru3 .x26, hru2 .x26, (hcs_u1 .x26 (by decide) (by decide)).trans hx26,
            sltu_zero_ofInt_ne hxr_lo hxr_hi, bv64_or_bool01]
      obtain ⟨d6, rd6, hpcd6, hwr_d6, hfr_d6, hrd6⟩ := step_sd_buf_ex (regions := regions) (i := OFF_E_NZ / 8 + (r - 1))
        (fetchC hslice (k := 59) (by decide) hpcd5) hpcd5 hw (by eomega)
        (by rw [hrd5 .x5 (by decide), hrd4 .x5 (by decide), hrd3 .x5 (by decide), h5_d2,
                show signExtend12 (632 : BitVec 12) = BitVec.ofNat 64 632 by decide, bv64_add,
                show work + 8 * r + 632 = work + 8 * (OFF_E_NZ / 8 + (r - 1)) by omega])
      obtain ⟨d7, rd7, hpcd7, hmd7, hx22_d7, hrd7⟩ := step_addi_ex (regions := regions)
        (fetchC hslice (k := 60) (by decide) hpcd6) hpcd6 (by decide)
      have h22_d7 : d7.getReg .x22 = BitVec.ofNat 64 (r - 1) := by
        rw [hx22_d7, hrd6 .x22, hrd5 .x22 (by decide), hrd4 .x22 (by decide), hrd3 .x22 (by decide),
            hrd2 .x22 (by decide), hrd1 .x22 (by decide), hru3 .x22, hru2 .x22,
            (hcs_u1 .x22 (by decide) (by decide)).trans hx22]
        exact bv64_sub_one (by omega) (by omega)
      obtain ⟨sf, rd8, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions)
        (fetchC hslice (k := 61) (by decide) hpcd7) hpcd7
        (pcAt_jl_en myBase (by omega) (by decide) (by decide))
      have rtail := ((((((((rbr1.thenDo rbr2).thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8
      refine ⟨sf, (rpre.thenDo (GuardedRunsLe.of_exact rtail)).mono (by eomega) (by eomega),
        hregs.of_fixed (fun reg hf => (hrf reg).trans ((hrd7 reg (isEF_ne_t hf).2.2.2.2.1).trans
          ((hrd6 reg).trans ((hrd5 reg (isEF_ne_t hf).2.2.1).trans
            ((hrd4 reg (isEF_ne_t hf).2.2.2.1).trans
              ((hrd3 reg (isEF_ne_t hf).2.2.1).trans
                ((hrd2 reg (isEF_ne_t hf).2.1).trans
                  ((hrd1 reg (isEF_ne_t hf).2.1).trans
                    ((hru3 reg).trans ((hru2 reg).trans (hcs_u1 reg (isEnumFixed_isCalleeSaved hf) (isEF_ne_t hf).1))))))))))),
        False.elim, fun _ h => (hr0 h).elim,
        fun _ _ => ⟨hpcf, (hrf .x22).trans h22_d7,
          fun addr ha hne => by
            rw [show rdW sf addr = rdW d6 addr by unfold rdW MachineState.getMem; rw [hmf, hmd7],
                hfr_d6 addr ha (by eomega)]
            unfold rdW MachineState.getMem; rw [hmd5, hmd4, hmd3, hmd2, hmd1, hmu3, hmu2, hmu1s],
          by rw [show rdW sf _ = rdW d6 _ by unfold rdW MachineState.getMem; rw [hmf, hmd7],
                 show enumNzAddr work (r - 1) = work + 8 * (OFF_E_NZ / 8 + (r - 1)) by eomega,
                 hwr_d6, h6_d5]⟩⟩

/-- Combined `en_try` body (`180..242`) when `xr ≤ hi`. -/
theorem run_fpEnum_try_body {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work r : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {xr hi sj rem : Int} {nzPrev : Prop} [Decidable nzPrev] {s0 s : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hr : r < q) (hDr_pos : 0 < D (a + r)) (hrem_pos : 0 < rem) (hrem_lt : rem < (2 : Int) ^ 895)
    (hxr_lo : -(2 ^ 63 : Int) ≤ xr) (hxr_hi : xr < (2 : Int) ^ 63)
    (hhi_lo : -(2 ^ 63 : Int) ≤ hi) (hhi_hi : hi < (2 : Int) ^ 63)
    (hle : xr ≤ hi)
    (hbnd : TryArithBounds sj xr (D (a + r)) rem)
    (hpc : s.pc = pcAt (myBase + LBL_EN_TRY))
    (hregs : EnumRegs muBase dBase a q bestXOut work s)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hst : EnumStatic muBase dBase a q work MU D s0 s)
    (hxr_mem : rdW s (enumXAddr work r) = BitVec.ofInt 64 xr)
    (hhi_mem : rdW s (enumHiAddr work r) = BitVec.ofInt 64 hi)
    (hsj_mem : getS s (enumSjAddr work r) 14 = sj)
    (hrem_mem : getS s (enumRemAddr work (r + 1)) 14 = rem)
    (hnz_mem : rdW s (enumNzAddr work r) = BitVec.ofNat 64 (if nzPrev then 1 else 0)) :
    let remNew := rem - fpTerm 384 (D (a + r)) sj xr
    ∃ sf : State, GuardedRunsLe regions image s sf
        (if remNew < 1 then cyEnTryFail else cyEnTryPass)
        (if remNew < 1 then cyEnTryFail else cyEnTryPass) ∧
      EnumRegs muBase dBase a q bestXOut work sf ∧
      MemExcept s sf (fun addr => EnumScratchMod work addr ∨
        InRange addr (enumRemAddr work r) (enumRemAddr work r + 112) ∨
        (0 < r ∧ addr = enumNzAddr work (r - 1))) ∧
      getS sf (enumRemAddr work r) 14 = remNew ∧
      (remNew < 1 → sf.pc = pcAt (myBase + LBL_EN_NEXT) ∧ sf.getReg .x22 = BitVec.ofNat 64 r) ∧
      (1 ≤ remNew → r = 0 → sf.pc = pcAt (myBase + LBL_EN_LEAF) ∧
        sf.getReg .x22 = BitVec.ofNat 64 0 ∧ sf.getReg .x26 = BitVec.ofInt 64 xr) ∧
      (1 ≤ remNew → 0 < r → sf.pc = pcAt (myBase + LBL_EN_FRESH) ∧
        sf.getReg .x22 = BitVec.ofNat 64 (r - 1) ∧
        rdW sf (enumNzAddr work (r - 1)) = BitVec.ofNat 64 (if nzPrev ∨ xr ≠ 0 then 1 else 0)) := by
  have hw_lt := hmem.hwork_ok.lt_pow64
  have hq28 := hmem.hq28
  obtain ⟨s1, r1, hpc1, hregs1, hx22_1, hx26_1, hmem1, hu1⟩ :=
    run_fpEnum_try_u hslice hB hmy hmem hr hxr_lo hxr_hi hhi_lo hhi_hi hle hbnd.hu_bnd hpc hregs hx22 hxr_mem hhi_mem hsj_mem
  have hst1 : EnumStatic muBase dBase a q work MU D s0 s1 :=
    enumStatic_of_dfsMod hmem hr hst (hmem1.mono fun _ h => Or.inl h)
  have hrem1 : getS s1 (enumRemAddr work (r + 1)) 14 = rem := by
    rw [← hrem_mem]; exact hmem1.getS_eq (by eomega) (fun j hj h => by
      dsimp only [EnumScratchMod, InRange] at h; rcases h with h | h <;> eomega)
  obtain ⟨s2, r2, hpc2, hregs2, hx22_2, hx26_2, hx27_2, hmem2, hrem2⟩ :=
    run_fpEnum_try_term hslice hB hmy hmem hr hDr_pos hrem_pos hrem_lt hbnd hpc1 hregs1 hx22_1 hx26_1 hst1 hu1 hrem1
  have hst2 : EnumStatic muBase dBase a q work MU D s0 s2 :=
    enumStatic_of_dfsMod hmem hr hst1 (hmem2.mono fun addr h => by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold InRange at h; eomega, by unfold InRange at h; eomega⟩)))))))
  have hnz2 : rdW s2 (enumNzAddr work r) = BitVec.ofNat 64 (if nzPrev then 1 else 0) := by
    rw [hmem2 _ (by eomega) (by dsimp only [EnumScratchMod, InRange]; eomega),
        hmem1 _ (by eomega) (by dsimp only [EnumScratchMod, InRange]; eomega),
        hnz_mem]
  obtain ⟨sf, r3, hregsf, hcase1, hcase2, hcase3⟩ :=
    run_fpEnum_try_dispatch hslice hB hmy hmem hr hxr_lo hxr_hi hpc2 hregs2 hx22_2 hx26_2 hx27_2 hst2 hrem2 hnz2
  set remNew := rem - fpTerm 384 (D (a + r)) sj xr
  have hmem_s2_sf : MemExcept s2 sf (fun addr => 0 < r ∧ addr = enumNzAddr work (r - 1)) := by
    by_cases hlt1 : remNew < 1
    · exact MemExcept.of_mem_eq (hcase1 hlt1).2.1 _
    · have hge1 : 1 ≤ remNew := Int.not_lt.mp hlt1
      by_cases hr0 : r = 0
      · exact MemExcept.of_mem_eq (hcase2 hge1 hr0).2.1 _
      · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
        exact (hcase3 hge1 hr_pos).2.2.1.mono fun _ h => ⟨hr_pos, h⟩
  have hmem_all : MemExcept s sf (fun addr => EnumScratchMod work addr ∨
      InRange addr (enumRemAddr work r) (enumRemAddr work r + 112) ∨
      (0 < r ∧ addr = enumNzAddr work (r - 1))) :=
    ((hmem1.mono fun _ h => Or.inl h).trans (hmem2.mono fun _ h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h))).trans
      (hmem_s2_sf.mono fun _ h => Or.inr (Or.inr h))
  have hremf : getS sf (enumRemAddr work r) 14 = remNew := by
    rw [← hrem2]; exact hmem_s2_sf.getS_eq (by eomega) (fun j hj h => by
      have := h.2; eomega)
  have hcy : 350 + 10300 + (if remNew < 1 then 170 else 185) ≤ if remNew < 1 then cyEnTryFail else cyEnTryPass := by
    by_cases h : remNew < 1
    · simp only [h, ↓reduceIte]; unfold cyEnTryFail; omega
    · simp only [h, ↓reduceIte]; unfold cyEnTryPass; omega
  exact ⟨sf, ((r1.thenDo r2).thenDo r3).mono hcy hcy, hregsf, hmem_all, hremf,
    fun h => ⟨(hcase1 h).1, (hcase1 h).2.2⟩,
    fun h1 h2 => ⟨(hcase2 h1 h2).1, (hcase2 h1 h2).2.2.1, (hcase2 h1 h2).2.2.2⟩,
    fun h1 h2 => ⟨(hcase3 h1 h2).1, (hcase3 h1 h2).2.1, (hcase3 h1 h2).2.2.2⟩⟩

/-- Verified `en_leaf` (`242..264`): updates `(bestRem, bestXOut)` if nonzero and `candRho < bestRem`. -/
theorem run_fpEnum_leaf {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {x bestX0 : Nat → Int} {bestRem0 : Int} {s0 s : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 895)
    (hx0_lo : -(2 ^ 63 : Int) ≤ x 0) (hx0_hi : x 0 < (2 : Int) ^ 63)
    (hrem0_pos : 1 ≤ fpRem0 (D a) - fpRho 384 MU D a q x)
    (hbest0 : BestInv MU D a q bestRem0 bestX0)
    (hpc : s.pc = pcAt (myBase + LBL_EN_LEAF))
    (hregs : EnumRegs muBase dBase a q bestXOut work s)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 0)
    (hx26 : s.getReg .x26 = BitVec.ofInt 64 (x 0))
    (hst : EnumStatic muBase dBase a q work MU D s0 s)
    (hnz0 : rdW s (enumNzAddr work 0) = BitVec.ofNat 64 (if ∃ t, 0 < t ∧ t < q ∧ x t ≠ 0 then 1 else 0))
    (hrem_mem : getS s (enumRemAddr work 0) 14 = fpRem0 (D a) - fpRho 384 MU D a q x)
    (hx_mem : ∀ t < q, rdW s (enumXAddr work t) = BitVec.ofInt 64 (x t))
    (hbr_mem : getS s (work + OFF_E_BREM) 14 = bestRem0)
    (hbx_mem : ∀ t < q, rdW s (bestXOut + 8 * t) = BitVec.ofInt 64 (bestX0 t)) :
    ∃ (sf : State) (bestRem1 : Int) (bestX1 : Nat → Int),
      GuardedRunsLe regions image s sf (cyEnLeaf q) (cyEnLeaf q) ∧
      sf.pc = pcAt (myBase + LBL_EN_NEXT) ∧
      EnumRegs muBase dBase a q bestXOut work sf ∧
      sf.getReg .x22 = BitVec.ofNat 64 0 ∧
      MemExcept s sf (fun addr => EnumScratchMod work addr ∨
        InRange addr (work + OFF_E_BREM) (work + OFF_E_T0) ∨
        InRange addr bestXOut (bestXOut + 8 * q)) ∧
      getS sf (work + OFF_E_BREM) 14 = bestRem1 ∧
      (∀ t < q, rdW sf (bestXOut + 8 * t) = BitVec.ofInt 64 (bestX1 t)) ∧
      BestInv MU D a q bestRem1 bestX1 ∧
      bestRem1 ≤ bestRem0 ∧
      ((∃ t < q, x t ≠ 0) → bestRem1 ≤ fpRho 384 MU D a q x) := by
  have hw := hmem.hwork_ok
  have hw_lt := hw.lt_pow64
  have hq1 := hmem.hq1; have hq28 := hmem.hq28
  have ht0_14   := work_buf hw (off := OFF_E_T0) (n := 14) (by decide) (by decide)
  have hrem0_ok := work_buf hw (off := OFF_E_REM0) (n := 14) (by decide) (by decide)
  have hremArr0 := work_buf hw (off := OFF_E_REM) (n := 14) (by decide) (by decide)
  have hbrem_ok := work_buf hw (off := OFF_E_BREM) (n := 14) (by decide) (by decide)
  have hxArr_ok := work_buf hw (off := OFF_E_X) (n := q) (by decide) (by eomega)
  -- 242..244: check nzArr[0] | (x 0 != 0)
  obtain ⟨p1, rp1, hpcp1, hmp1, hx6_1, hrp1⟩ := step_ld_buf_ex (regions := regions) (i := 80)
    (fetchD hslice (k := 0) (by decide) hpc) hpc hw.toRead (by decide)
    (by rw [hregs.hx8, show signExtend12 (640 : BitVec 12) = BitVec.ofNat 64 640 by decide, bv64_add]) (by decide)
  obtain ⟨p2, rp2, hpcp2, hmp2, hx7_2, hrp2⟩ := step_sltu_ex (regions := regions)
    (fetchD hslice (k := 1) (by decide) hpcp1) hpcp1 (by decide)
  obtain ⟨p3, rp3, hpcp3, hmp3, hx6_3, hrp3⟩ := step_or_ex (regions := regions)
    (fetchD hslice (k := 2) (by decide) hpcp2) hpcp2 (by decide)
  have hm3 : p3.mem = s.mem := hmp3.trans (hmp2.trans hmp1)
  have hnz_iff : ((∃ t, 0 < t ∧ t < q ∧ x t ≠ 0) ∨ x 0 ≠ 0) ↔ (∃ t < q, x t ≠ 0) := by
    constructor
    · rintro (⟨t, _, ht2, hnz⟩ | h0)
      · exact ⟨t, ht2, hnz⟩
      · exact ⟨0, by eomega, h0⟩
    · rintro ⟨t, ht, hnz⟩
      by_cases ht0 : t = 0
      · subst ht0; exact Or.inr hnz
      · exact Or.inl ⟨t, by eomega, ht, hnz⟩
  have h6_3 : p3.getReg .x6 = BitVec.ofNat 64 (if ∃ t < q, x t ≠ 0 then 1 else 0) := by
    rw [hx6_3, hrp2 .x6 (by decide), hx6_1, show work + 8 * 80 = enumNzAddr work 0 by unfold enumNzAddr; omega,
        hnz0, hx7_2, getReg_x0, hrp1 .x26 (by decide), hx26, sltu_zero_ofInt_ne hx0_lo hx0_hi, bv64_or_bool01]
    by_cases h : ∃ t < q, x t ≠ 0
    · simp only [h, hnz_iff.mpr h, ↓reduceIte]
    · simp only [h, show ¬((∃ t, 0 < t ∧ t < q ∧ x t ≠ 0) ∨ x 0 ≠ 0) from fun h' => h (hnz_iff.mp h'), ↓reduceIte]
  have hcs3 : ∀ reg, IsCalleeSaved reg → p3.getReg reg = s.getReg reg := fun reg hcs =>
    (hrp3 reg (isCalleeSaved_isNotTemp_en hcs).2.1).trans
      ((hrp2 reg (isCalleeSaved_isNotTemp_en hcs).2.2.1).trans (hrp1 reg (isCalleeSaved_isNotTemp_en hcs).2.1))
  by_cases hnz_ex : ∃ t < q, x t ≠ 0
  · have h6_ne : p3.getReg .x6 ≠ p3.getReg .x0 := by
      rw [h6_3, getReg_x0]; simp only [hnz_ex, ↓reduceIte]; decide
    obtain ⟨p4, rp4, hpcp4, hmp4, hrp4⟩ := step_beq_nt_ex (regions := regions)
      (fetchD hslice (k := 3) (by decide) hpcp3) hpcp3 h6_ne
    -- 246..250: biSub(t0, rem0, &remArr[0], 14) -> candRho = fpRho
    obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_addi_nat_ex (regions := regions)
      (fetchD hslice (k := 4) (by decide) hpcp4) hpcp4 (by decide)
      ((hrp4 .x8).trans ((hcs3 .x8 (by decide)).trans hregs.hx8)) (by decide)
    obtain ⟨a2, ra2, hpca2, hma2, hx11_a2, hra2⟩ := step_addi_nat_ex (regions := regions)
      (fetchD hslice (k := 5) (by decide) hpca1) hpca1 (by decide)
      ((hra1 .x8 (by decide)).trans ((hrp4 .x8).trans ((hcs3 .x8 (by decide)).trans hregs.hx8))) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx12_a3, hra3⟩ := step_addi_nat_ex (regions := regions)
      (fetchD hslice (k := 6) (by decide) hpca2) hpca2 (by decide)
      ((hra2 .x23 (by decide)).trans ((hra1 .x23 (by decide)).trans ((hrp4 .x23).trans ((hcs3 .x23 (by decide)).trans hregs.hx23)))) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx13_a4, hra4⟩ := step_li12_ex (regions := regions)
      (fetchD hslice (k := 7) (by decide) hpca3) hpca3 (by decide)
    obtain ⟨as0, rja0, hpc_a0, hm_a0, hx1_a0, hr_a0⟩ := step_jal_ex (regions := regions)
      (fetchD hslice (k := 8) (by decide) hpca4) hpca4 (pcAt_jl_small (by omega) hB.hbSub) (by decide)
    have hma0 : as0.mem = s.mem := hm_a0.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans (hmp4.trans hm3)))))
    obtain ⟨u1, rsub1, hpcu1, hregu1, hmemu1, _, hdiff_u1⟩ := biSub_spec hB.hSub ht0_14 hrem0_ok.toRead hremArr0.toRead
      (Or.inr (Or.inr (by omega))) (Or.inr (Or.inl (by omega)))
      (by decide) (ret_lt_pow64_of_small (by omega)) hpc_a0 hx1_a0
      ((hr_a0 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans
        (hx10_a1.trans (show _ = BitVec.ofNat 64 (work + OFF_E_T0) from rfl))))))
      ((hr_a0 .x11 (by decide)).trans ((hra4 .x11 (by decide)).trans ((hra3 .x11 (by decide)).trans
        (hx11_a2.trans (show _ = BitVec.ofNat 64 (work + OFF_E_REM0) from rfl)))))
      ((hr_a0 .x12 (by decide)).trans ((hra4 .x12 (by decide)).trans
        (hx12_a3.trans (by rw [show work + OFF_E_MID + 1024 = work + OFF_E_REM by omega]))))
      ((hr_a0 .x13 (by decide)).trans (hx13_a4.trans (by decide)))
    have hcs_u1 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u1.getReg reg = s.getReg reg := fun reg hcs h1 =>
      (hregu1 reg hcs).trans ((hr_a0 reg h1).trans
        ((hra4 reg (isCS_ne_arg hcs).2.2.2.1).trans
          ((hra3 reg (isCS_ne_arg hcs).2.2.1).trans
            ((hra2 reg (isCS_ne_arg hcs).2.1).trans
              ((hra1 reg (isCS_ne_arg hcs).1).trans
                ((hrp4 reg).trans (hcs3 reg hcs)))))))
    have hrho_nn : 0 ≤ fpRho 384 MU D a q x := fpTailRho_nonneg (fun j _ hj => hD_pos j hj) x
    have ht0_u1 : getS u1 (work + OFF_E_T0) 14 = fpRho 384 MU D a q x := by
      have h1 : getS as0 (work + OFF_E_REM0) 14 = fpRem0 (D a) := by
        rw [← hst.hrem0]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma0]
      have h2 : getS as0 (work + OFF_E_REM) 14 = fpRem0 (D a) - fpRho 384 MU D a q x := by
        rw [show work + OFF_E_REM = enumRemAddr work 0 by unfold enumRemAddr; omega, ← hrem_mem]
        exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma0]
      have hs := getS_sub_of_biSub (hL := by decide) hdiff_u1
        (by rw [h1, h2, show fpRem0 (D a) - (fpRem0 (D a) - fpRho 384 MU D a q x) = fpRho 384 MU D a q x by ring]; exact neg_pow2_le_of_nonneg hrho_nn)
        (by rw [show 64 * 14 - 1 = 895 by decide, h1, h2]; exact sub_lt_pow2 hrem0_lt (Int.le_trans (by decide : (0 : Int) ≤ 1) hrem0_pos))
      rw [hs, h1, h2]; ring
    -- 251..254: biCmpS(t0, bestRem, 14)
    obtain ⟨b1, rb1, hpcb1, hmb1, hx10_b1, hrb1⟩ := step_addi_nat_ex (regions := regions)
      (fetchD hslice (k := 9) (by decide) hpcu1) hpcu1 (by decide)
      ((hcs_u1 .x8 (by decide) (by decide)).trans hregs.hx8) (by decide)
    obtain ⟨b2, rb2, hpcb2, hmb2, hx11_b2, hrb2⟩ := step_addi_nat_ex (regions := regions)
      (fetchD hslice (k := 10) (by decide) hpcb1) hpcb1 (by decide)
      ((hrb1 .x8 (by decide)).trans ((hcs_u1 .x8 (by decide) (by decide)).trans hregs.hx8)) (by decide)
    obtain ⟨b3, rb3, hpcb3, hmb3, hx12_b3, hrb3⟩ := step_li12_ex (regions := regions)
      (fetchD hslice (k := 11) (by decide) hpcb2) hpcb2 (by decide)
    obtain ⟨bs0, rjb0, hpc_b0, hm_b0, hx1_b0, hr_b0⟩ := step_jal_ex (regions := regions)
      (fetchD hslice (k := 12) (by decide) hpcb3) hpcb3 (pcAt_jl_small (by omega) hB.hbCmpS) (by decide)
    have hmb0 : bs0.mem = u1.mem := hm_b0.trans (hmb3.trans (hmb2.trans hmb1))
    obtain ⟨u2, rcmp2, hpcu2, hmu2, hregu2, hcmp_x10⟩ := biCmpS_spec hB.hCmpS ht0_14.toRead hbrem_ok.toRead
      (by decide) (by decide) (ret_lt_pow64_of_small (by omega)) hpc_b0 hx1_b0
      ((hr_b0 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans
        (hx10_b1.trans (show _ = BitVec.ofNat 64 (work + OFF_E_T0) from rfl)))))
      ((hr_b0 .x11 (by decide)).trans ((hrb3 .x11 (by decide)).trans
        (hx11_b2.trans (show _ = BitVec.ofNat 64 (work + OFF_E_BREM) from rfl))))
      ((hr_b0 .x12 (by decide)).trans (hx12_b3.trans (by decide)))
    have hcs_u2 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u2.getReg reg = s.getReg reg := fun reg hcs h1 =>
      (hregu2 reg hcs).trans ((hr_b0 reg h1).trans
        ((hrb3 reg (isCS_ne_arg hcs).2.2.1).trans
          ((hrb2 reg (isCS_ne_arg hcs).2.1).trans
            ((hrb1 reg (isCS_ne_arg hcs).1).trans
              (hcs_u1 reg hcs h1)))))
    have ht0_bs0 : getS bs0 (work + OFF_E_T0) 14 = fpRho 384 MU D a q x := by
      rw [← ht0_u1]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb0]
    have hbr_bs0 : getS bs0 (work + OFF_E_BREM) 14 = bestRem0 := by
      rw [← hbr_mem]; exact getS_congr fun j hj => by
        rw [show rdW bs0 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hmb0],
            hmemu1 _ (by eomega) (by eomega)]
        unfold rdW MachineState.getMem; rw [hma0]
    rw [ht0_bs0, hbr_bs0] at hcmp_x10
    have rmid := (((GuardedRunsLe.of_exact ((((((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo rja0)).thenDo rsub1).thenDo
      (GuardedRunsLe.of_exact (((rb1.thenDo rb2).thenDo rb3).thenDo rjb0))).thenDo rcmp2
    by_cases hlt : fpRho 384 MU D a q x < bestRem0
    · -- Update bestRem & bestXOut (255..263)
      have hx10_lt : (u2.getReg .x10).toInt < (u2.getReg .x0).toInt := by
        rw [hcmp_x10, cmpValS, getReg_x0]; simp only [hlt, ↓reduceIte]; decide
      obtain ⟨u3, rbr, hpcu3, hmu3, hru3⟩ := step_bge_nt_ex (regions := regions)
        (fetchD hslice (k := 13) (by decide) hpcu2) hpcu2 hx10_lt
      obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_addi_nat_ex (regions := regions)
        (fetchD hslice (k := 14) (by decide) hpcu3) hpcu3 (by decide)
        ((hru3 .x8).trans ((hcs_u2 .x8 (by decide) (by decide)).trans hregs.hx8)) (by decide)
      obtain ⟨c2, rc2, hpcc2, hmc2, hx11_c2, hrc2⟩ := step_addi_nat_ex (regions := regions)
        (fetchD hslice (k := 15) (by decide) hpcc1) hpcc1 (by decide)
        ((hrc1 .x8 (by decide)).trans ((hru3 .x8).trans ((hcs_u2 .x8 (by decide) (by decide)).trans hregs.hx8))) (by decide)
      obtain ⟨c3, rc3, hpcc3, hmc3, hx12_c3, hrc3⟩ := step_li12_ex (regions := regions)
        (fetchD hslice (k := 16) (by decide) hpcc2) hpcc2 (by decide)
      obtain ⟨cs0, rjc0, hpc_c0, hm_c0, hx1_c0, hr_c0⟩ := step_jal_ex (regions := regions)
        (fetchD hslice (k := 17) (by decide) hpcc3) hpcc3 (pcAt_jl_small (by omega) hB.hbCopy) (by decide)
      have hmc0 : cs0.mem = u1.mem := hm_c0.trans (hmc3.trans (hmc2.trans (hmc1.trans (hmu3.trans (hmu2.trans hmb0)))))
      obtain ⟨u4, rcp4, hpcu4, hregu4, hmemu4, hwr_u4⟩ := biCopy_spec hB.hCopy hbrem_ok ht0_14.toRead
        (Or.inr (Or.inl (by omega))) (by decide)
        (ret_lt_pow64_of_small (by omega)) hpc_c0 hx1_c0
        ((hr_c0 .x10 (by decide)).trans ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans
          (hx10_c1.trans (show _ = BitVec.ofNat 64 (work + OFF_E_BREM) from rfl)))))
        ((hr_c0 .x11 (by decide)).trans ((hrc3 .x11 (by decide)).trans
          (hx11_c2.trans (show _ = BitVec.ofNat 64 (work + OFF_E_T0) from rfl))))
        ((hr_c0 .x12 (by decide)).trans (hx12_c3.trans (by decide)))
      have hcs_u4 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u4.getReg reg = s.getReg reg := fun reg hcs h1 =>
        (hregu4 reg (isCalleeSaved_isNotTemp_en hcs)).trans ((hr_c0 reg h1).trans
          ((hrc3 reg (isCS_ne_arg hcs).2.2.1).trans
            ((hrc2 reg (isCS_ne_arg hcs).2.1).trans
              ((hrc1 reg (isCS_ne_arg hcs).1).trans
                ((hru3 reg).trans (hcs_u2 reg hcs h1))))))
      obtain ⟨d1, rd1, hpcd1, hmd1, hx10_d1, hrd1⟩ := step_mv_ex (regions := regions)
        (fetchD hslice (k := 18) (by decide) hpcu4) hpcu4 (by decide)
      obtain ⟨d2, rd2, hpcd2, hmd2, hx11_d2, hrd2⟩ := step_addi_nat_ex (regions := regions)
        (fetchD hslice (k := 19) (by decide) hpcd1) hpcd1 (by decide)
        ((hrd1 .x8 (by decide)).trans ((hcs_u4 .x8 (by decide) (by decide)).trans hregs.hx8)) (by decide)
      obtain ⟨d3, rd3, hpcd3, hmd3, hx12_d3, hrd3⟩ := step_mv_ex (regions := regions)
        (fetchD hslice (k := 20) (by decide) hpcd2) hpcd2 (by decide)
      obtain ⟨ds0, rjd0, hpc_d0, hm_d0, hx1_d0, hr_d0⟩ := step_jal_ex (regions := regions)
        (fetchD hslice (k := 21) (by decide) hpcd3) hpcd3 (pcAt_jl_small (by omega) hB.hbCopy) (by decide)
      have hmd0 : ds0.mem = u4.mem := hm_d0.trans (hmd3.trans (hmd2.trans hmd1))
      obtain ⟨sf, rcp5, hpcf, hregf, hmemf, hwr_sf⟩ := biCopy_spec hB.hCopy hmem.hbest_ok hxArr_ok.toRead
        (Or.inr (by rcases hmem.hdisj_bw with h | h <;> eomega)) (by eomega)
        (ret_lt_pow64_of_small (by omega)) hpc_d0 hx1_d0
        ((hr_d0 .x10 (by decide)).trans ((hrd3 .x10 (by decide)).trans ((hrd2 .x10 (by decide)).trans
          (hx10_d1.trans ((hcs_u4 .x21 (by decide) (by decide)).trans hregs.hx21)))))
        ((hr_d0 .x11 (by decide)).trans ((hrd3 .x11 (by decide)).trans
          (hx11_d2.trans (show _ = BitVec.ofNat 64 (work + OFF_E_X) from rfl))))
        ((hr_d0 .x12 (by decide)).trans (hx12_d3.trans ((hrd2 .x20 (by decide)).trans ((hrd1 .x20 (by decide)).trans
          ((hcs_u4 .x20 (by decide) (by decide)).trans hregs.hx20)))))
      have hcs_sf : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → sf.getReg reg = s.getReg reg := fun reg hcs h1 =>
        (hregf reg (isCalleeSaved_isNotTemp_en hcs)).trans ((hr_d0 reg h1).trans
          ((hrd3 reg (isCS_ne_arg hcs).2.2.1).trans
            ((hrd2 reg (isCS_ne_arg hcs).2.1).trans
              ((hrd1 reg (isCS_ne_arg hcs).1).trans
                (hcs_u4 reg hcs h1)))))
      have rtot := ((rmid.thenDo ((GuardedRunsLe.of_exact ((((rbr.thenDo rc1).thenDo rc2).thenDo rc3).thenDo rjc0)).thenDo rcp4)).thenDo
        ((GuardedRunsLe.of_exact (((rd1.thenDo rd2).thenDo rd3).thenDo rjd0)).thenDo rcp5))
      have hbr_sf : getS sf (work + OFF_E_BREM) 14 = fpRho 384 MU D a q x := by
        rw [← ht0_u1]; exact getS_congr2 fun j hj => by
          rw [hmemf _ (by eomega) (by rcases hmem.hdisj_bw with h | h <;> eomega),
              show rdW ds0 _ = rdW u4 _ by unfold rdW MachineState.getMem; rw [hmd0], hwr_u4 j hj]
          unfold rdW MachineState.getMem; rw [hmc0]
      refine ⟨sf, fpRho 384 MU D a q x, x, rtot.mono (by unfold cyEnLeaf; omega) (by unfold cyEnLeaf; omega),
        hpcf, hregs.of_fixed (fun reg hf => hcs_sf reg (isEnumFixed_isCalleeSaved hf) (isEF_ne_t hf).1),
        (hcs_sf .x22 (by decide) (by decide)).trans hx22,
        fun addr ha hnot => by
          dsimp only [EnumScratchMod, InRange] at hnot
          rw [hmemf addr ha (by eomega), show rdW ds0 addr = rdW u4 addr by unfold rdW MachineState.getMem; rw [hmd0],
              hmemu4 addr ha (by eomega),
              show rdW cs0 addr = rdW u1 addr by unfold rdW MachineState.getMem; rw [hmc0],
              hmemu1 addr ha (by eomega)]
          unfold rdW MachineState.getMem; rw [hma0],
        hbr_sf,
        fun t ht => by
          rw [hwr_sf t ht, show rdW ds0 _ = rdW u4 _ by unfold rdW MachineState.getMem; rw [hmd0],
              hmemu4 _ (by eomega) (by eomega),
              show rdW cs0 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hmc0],
              hmemu1 _ (by eomega) (by eomega),
              show rdW as0 _ = rdW s _ by unfold rdW MachineState.getMem; rw [hma0], hx_mem t ht],
        ⟨hrho_nn, Int.le_trans hlt.le hbest0.2.1, fun _ => ⟨hnz_ex, rfl⟩⟩, hlt.le, fun _ => le_rfl⟩
    · -- Not strictly better: BGE taken to LBL_EN_NEXT
      have hx10_ge : (u2.getReg .x0).toInt ≤ (u2.getReg .x10).toInt := by
        rw [hcmp_x10, cmpValS, getReg_x0]; simp only [hlt, ↓reduceIte]; split_ifs <;> decide
      obtain ⟨sf, rbr, hpcf, hmf, hrf⟩ := step_bge_taken_ex (regions := regions)
        (fetchD hslice (k := 13) (by decide) hpcu2) hpcu2 hx10_ge
        (pcAt_br_en myBase (by omega) (by decide) (by decide))
      have hmfs : sf.mem = u1.mem := hmf.trans (hmu2.trans hmb0)
      have hbr_sf : getS sf (work + OFF_E_BREM) 14 = bestRem0 := by
        rw [← hbr_mem]; exact getS_congr fun j hj => by
          rw [show rdW sf _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hmfs],
              hmemu1 _ (by eomega) (by eomega)]
          unfold rdW MachineState.getMem; rw [hma0]
      refine ⟨sf, bestRem0, bestX0, (rmid.thenDo (GuardedRunsLe.of_exact rbr)).mono (by unfold cyEnLeaf; eomega) (by unfold cyEnLeaf; eomega),
        hpcf, hregs.of_fixed (fun reg hf => (hrf reg).trans (hcs_u2 reg (isEnumFixed_isCalleeSaved hf) (isEF_ne_t hf).1)),
        (hrf .x22).trans ((hcs_u2 .x22 (by decide) (by decide)).trans hx22),
        fun addr ha hnot => by
          dsimp only [EnumScratchMod, InRange] at hnot
          rw [show rdW sf addr = rdW u1 addr by unfold rdW MachineState.getMem; rw [hmfs],
              hmemu1 addr ha (by eomega)]
          unfold rdW MachineState.getMem; rw [hma0],
        hbr_sf,
        fun t ht => by
          rw [show rdW sf _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hmfs],
              hmemu1 _ (by have := hmem.hbest_ok.lt_pow64; eomega) (by rcases hmem.hdisj_bw with h | h <;> eomega),
              show rdW as0 _ = rdW s _ by unfold rdW MachineState.getMem; rw [hma0], hbx_mem t ht],
        hbest0, le_rfl, fun _ => not_lt.mp hlt⟩
  · -- Zero vector: BEQ taken to LBL_EN_NEXT
    have h6_0 : p3.getReg .x6 = p3.getReg .x0 := by rw [h6_3, getReg_x0]; simp only [hnz_ex, ↓reduceIte]
    obtain ⟨sf, rbr, hpcf, hmf, hrf⟩ := step_beq_taken_ex (regions := regions)
      (fetchD hslice (k := 3) (by decide) hpcp3) hpcp3 h6_0
      (pcAt_br_en myBase (by omega) (by decide) (by decide))
    have hmfs : sf.mem = s.mem := hmf.trans hm3
    have rtot := ((rp1.thenDo rp2).thenDo rp3).thenDo rbr
    refine ⟨sf, bestRem0, bestX0, (GuardedRunsLe.of_exact rtot).mono (by unfold cyEnLeaf; omega) (by unfold cyEnLeaf; omega),
      hpcf, hregs.of_fixed (fun reg hf => (hrf reg).trans (hcs3 reg (isEnumFixed_isCalleeSaved hf))),
      (hrf .x22).trans ((hcs3 .x22 (by decide)).trans hx22),
      MemExcept.of_mem_eq hmfs _,
      by rw [← hbr_mem]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmfs],
      fun t ht => by rw [show rdW sf _ = rdW s _ by unfold rdW MachineState.getMem; rw [hmfs], hbx_mem t ht],
      hbest0, le_rfl, fun h => (hnz_ex h).elim⟩

/-- Verified `en_next` (`264..270`): increments `xArr[r]` by 1 and jumps to `LBL_EN_TRY`. -/
theorem run_fpEnum_next {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work r : Nat} {B : Step0LeafBases} {xr : Int} {s : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hr : r < q) (hxr_lo : -(2 ^ 63 : Int) ≤ xr) (hxr_hi : xr + 1 < (2 : Int) ^ 63)
    (hpc : s.pc = pcAt (myBase + LBL_EN_NEXT))
    (hregs : EnumRegs muBase dBase a q bestXOut work s)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hxr_mem : rdW s (enumXAddr work r) = BitVec.ofInt 64 xr) :
    ∃ sf : State, GuardedRunsLe regions image s sf cyEnNext cyEnNext ∧
      sf.pc = pcAt (myBase + LBL_EN_TRY) ∧
      EnumRegs muBase dBase a q bestXOut work sf ∧
      sf.getReg .x22 = BitVec.ofNat 64 r ∧
      MemExcept s sf (fun addr => addr = enumXAddr work r) ∧
      rdW sf (enumXAddr work r) = BitVec.ofInt 64 (xr + 1) := by
  have hw := hmem.hwork_ok
  have hq28 := hmem.hq28
  obtain ⟨t1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_slli_ex (regions := regions)
    (fetchD hslice (k := 22) (by decide) hpc) hpc (by decide)
  obtain ⟨t2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_add_ex (regions := regions)
    (fetchD hslice (k := 23) (by decide) hpc1) hpc1 (by decide)
  have h5_2 : t2.getReg .x5 = BitVec.ofNat 64 (work + 8 * r) := by
    rw [hx5_2, hr1 .x8 (by decide), hregs.hx8, hx5_1, hx22, slli3_eq_mul8 (by omega), bv64_add]
  have haddr : t2.getReg .x5 + signExtend12 (128 : BitVec 12) = BitVec.ofNat 64 (work + 8 * (OFF_E_X / 8 + r)) := by
    rw [h5_2, show signExtend12 (128 : BitVec 12) = BitVec.ofNat 64 128 by decide, bv64_add,
        show work + 8 * r + 128 = work + 8 * (OFF_E_X / 8 + r) by omega]
  obtain ⟨t3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_buf_ex (regions := regions) (i := OFF_E_X / 8 + r)
    (fetchD hslice (k := 24) (by decide) hpc2) hpc2 hw.toRead (by eomega) haddr (by decide)
  obtain ⟨t4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_addi_ex (regions := regions)
    (fetchD hslice (k := 25) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨t5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_buf_ex (regions := regions) (i := OFF_E_X / 8 + r)
    (fetchD hslice (k := 26) (by decide) hpc4) hpc4 hw (by eomega)
    (by rw [hr4 .x5 (by decide), hr3 .x5 (by decide), haddr])
  obtain ⟨sf, r6, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions)
    (fetchD hslice (k := 27) (by decide) hpc5) hpc5
    (pcAt_jl_en myBase (by omega) (by decide) (by decide))
  have rtot := ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
  refine ⟨sf, (GuardedRunsLe.of_exact rtot).mono (by unfold cyEnNext; eomega) (by unfold cyEnNext; eomega), hpcf,
    hregs.of_fixed (fun reg hf => (hrf reg).trans ((hr5 reg).trans
      ((hr4 reg (isCalleeSaved_isNotTemp_en (isEnumFixed_isCalleeSaved hf)).2.1).trans
        ((hr3 reg (isCalleeSaved_isNotTemp_en (isEnumFixed_isCalleeSaved hf)).2.1).trans
          ((hr2 reg (isCalleeSaved_isNotTemp_en (isEnumFixed_isCalleeSaved hf)).1).trans
            (hr1 reg (isCalleeSaved_isNotTemp_en (isEnumFixed_isCalleeSaved hf)).1)))))),
    (hrf .x22).trans ((hr5 .x22).trans ((hr4 .x22 (by decide)).trans ((hr3 .x22 (by decide)).trans
      ((hr2 .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans hx22))))),
    fun addr ha hne => by
      rw [show rdW sf addr = rdW t5 addr by unfold rdW MachineState.getMem; rw [hmf],
          hfr5 addr ha (by eomega)]
      unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1],
    by rw [show rdW sf _ = rdW t5 _ by unfold rdW MachineState.getMem; rw [hmf],
           show enumXAddr work r = work + 8 * (OFF_E_X / 8 + r) by eomega,
           hwr5, hx6_4, hx6_3, show rdW t2 _ = rdW s _ by unfold rdW MachineState.getMem; rw [hm2, hm1],
           show work + 8 * (OFF_E_X / 8 + r) = enumXAddr work r by eomega,
           hxr_mem, bv64_ofInt_add_one hxr_lo hxr_hi]⟩

/-- Verified `en_up` (`270..272`): increments `r`; jumps to `LBL_EN_NEXT` if `r + 1 < q`, else `LBL_EN_EPI`. -/
theorem run_fpEnum_up {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work r : Nat} {B : Step0LeafBases} {s : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work) (hr : r < q)
    (hpc : s.pc = pcAt (myBase + LBL_EN_UP))
    (hregs : EnumRegs muBase dBase a q bestXOut work s)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 r) :
    ∃ sf : State, GuardedRunsLe regions image s sf cyEnUp cyEnUp ∧
      sf.mem = s.mem ∧
      EnumRegs muBase dBase a q bestXOut work sf ∧
      sf.getReg .x22 = BitVec.ofNat 64 (r + 1) ∧
      (r + 1 < q → sf.pc = pcAt (myBase + LBL_EN_NEXT)) ∧
      (r + 1 = q → sf.pc = pcAt (myBase + LBL_EN_EPI)) := by
  have hq28 := hmem.hq28
  obtain ⟨t1, r1, hpc1, hm1, hx22_1, hr1⟩ := step_addi_nat_ex (regions := regions)
    (fetchD hslice (k := 28) (by decide) hpc) hpc (by decide) hx22 (by decide)
  have hx22_1' : t1.getReg .x22 = BitVec.ofNat 64 (r + 1) := hx22_1
  by_cases hlt : r + 1 < q
  · have hcond : (t1.getReg .x22).toNat < (t1.getReg .x20).toNat := by
      rw [hx22_1', hr1 .x20 (by decide), hregs.hx20, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hlt
    obtain ⟨sf, r2, hpcf, hmf, hrf⟩ := step_bltu_taken_ex (regions := regions)
      (fetchD hslice (k := 29) (by decide) hpc1) hpc1 hcond
      (pcAt_br_en myBase (by omega) (by decide) (by decide))
    exact ⟨sf, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by unfold cyEnUp; eomega) (by unfold cyEnUp; eomega),
      hmf.trans hm1, hregs.of_fixed (fun reg hf => (hrf reg).trans (hr1 reg (isEF_ne_t hf).2.2.2.2.1)),
      (hrf .x22).trans hx22_1', fun _ => hpcf, fun h => absurd h (Nat.ne_of_lt hlt)⟩
  · have hge : (t1.getReg .x20).toNat ≤ (t1.getReg .x22).toNat := by
      rw [hx22_1', hr1 .x20 (by decide), hregs.hx20, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    obtain ⟨sf, r2, hpcf, hmf, hrf⟩ := step_bltu_nt_ex (regions := regions)
      (fetchD hslice (k := 29) (by decide) hpc1) hpc1 hge
    exact ⟨sf, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by unfold cyEnUp; omega) (by unfold cyEnUp; omega),
      hmf.trans hm1, hregs.of_fixed (fun reg hf => (hrf reg).trans (hr1 reg (isEF_ne_t hf).2.2.2.2.1)),
      (hrf .x22).trans hx22_1', fun h => (hlt h).elim, fun _ => hpcf⟩

/-- Verified epilogue (`272..286`): restores all 13 `IsCalleeSaved` regs from `work[0..12]` and returns to `pcAt ret`. -/
theorem run_fpEnum_epilogue {regions : MemoryRegions} {image : Image}
    {myBase work ret : Nat} {B : Step0LeafBases} {s0 s : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hwork : BufOk regions image work 8192 true) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (myBase + LBL_EN_EPI))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 work)
    (hra : s0.getReg .x1 = pcAt ret)
    (h0  : rdW s (work + 0)  = s0.getReg .x1)  (h1  : rdW s (work + 8)  = s0.getReg .x8)
    (h2  : rdW s (work + 16) = s0.getReg .x9)  (h3  : rdW s (work + 24) = s0.getReg .x18)
    (h4  : rdW s (work + 32) = s0.getReg .x19) (h5  : rdW s (work + 40) = s0.getReg .x20)
    (h6  : rdW s (work + 48) = s0.getReg .x21) (h7  : rdW s (work + 56) = s0.getReg .x22)
    (h8  : rdW s (work + 64) = s0.getReg .x23) (h9  : rdW s (work + 72) = s0.getReg .x24)
    (h10 : rdW s (work + 80) = s0.getReg .x25) (h11 : rdW s (work + 88) = s0.getReg .x26)
    (h12 : rdW s (work + 96) = s0.getReg .x27) :
    ∃ sf : State, GuardedRunsLe regions image s sf cyEnEpi cyEnEpi ∧
      sf.pc = pcAt ret ∧ sf.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) := by
  have hw := hwork.toRead
  obtain ⟨e1, re1, hpce1, hme1, hx1_1, hre1⟩ := step_ld_buf_ex (regions := regions) (i := 0)
    (fetchD hslice (k := 30) (by decide) hpc) hpc hw (by decide)
    (by rw [hx8, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx27_2, hre2⟩ := step_ld_buf_ex (regions := regions) (i := 12)
    (fetchD hslice (k := 31) (by decide) hpce1) hpce1 hw (by decide)
    (by rw [hre1 .x8 (by decide), hx8, show signExtend12 (96 : BitVec 12) = BitVec.ofNat 64 96 by decide, bv64_add]) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx26_3, hre3⟩ := step_ld_buf_ex (regions := regions) (i := 11)
    (fetchD hslice (k := 32) (by decide) hpce2) hpce2 hw (by decide)
    (by rw [hre2 .x8 (by decide), hre1 .x8 (by decide), hx8, show signExtend12 (88 : BitVec 12) = BitVec.ofNat 64 88 by decide, bv64_add]) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx25_4, hre4⟩ := step_ld_buf_ex (regions := regions) (i := 10)
    (fetchD hslice (k := 33) (by decide) hpce3) hpce3 hw (by decide)
    (by rw [hre3 .x8 (by decide), hre2 .x8 (by decide), hre1 .x8 (by decide), hx8, show signExtend12 (80 : BitVec 12) = BitVec.ofNat 64 80 by decide, bv64_add]) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx24_5, hre5⟩ := step_ld_buf_ex (regions := regions) (i := 9)
    (fetchD hslice (k := 34) (by decide) hpce4) hpce4 hw (by decide)
    (by rw [hre4 .x8 (by decide), hre3 .x8 (by decide), hre2 .x8 (by decide), hre1 .x8 (by decide), hx8, show signExtend12 (72 : BitVec 12) = BitVec.ofNat 64 72 by decide, bv64_add]) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx23_6, hre6⟩ := step_ld_buf_ex (regions := regions) (i := 8)
    (fetchD hslice (k := 35) (by decide) hpce5) hpce5 hw (by decide)
    (by rw [hre5 .x8 (by decide), hre4 .x8 (by decide), hre3 .x8 (by decide), hre2 .x8 (by decide), hre1 .x8 (by decide), hx8, show signExtend12 (64 : BitVec 12) = BitVec.ofNat 64 64 by decide, bv64_add]) (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx22_7, hre7⟩ := step_ld_buf_ex (regions := regions) (i := 7)
    (fetchD hslice (k := 36) (by decide) hpce6) hpce6 hw (by decide)
    (by rw [hre6 .x8 (by decide), hre5 .x8 (by decide), hre4 .x8 (by decide), hre3 .x8 (by decide), hre2 .x8 (by decide), hre1 .x8 (by decide), hx8, show signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 56 by decide, bv64_add]) (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx21_8, hre8⟩ := step_ld_buf_ex (regions := regions) (i := 6)
    (fetchD hslice (k := 37) (by decide) hpce7) hpce7 hw (by decide)
    (by rw [hre7 .x8 (by decide), hre6 .x8 (by decide), hre5 .x8 (by decide), hre4 .x8 (by decide), hre3 .x8 (by decide), hre2 .x8 (by decide), hre1 .x8 (by decide), hx8, show signExtend12 (48 : BitVec 12) = BitVec.ofNat 64 48 by decide, bv64_add]) (by decide)
  obtain ⟨e9, re9, hpce9, hme9, hx20_9, hre9⟩ := step_ld_buf_ex (regions := regions) (i := 5)
    (fetchD hslice (k := 38) (by decide) hpce8) hpce8 hw (by decide)
    (by rw [hre8 .x8 (by decide), hre7 .x8 (by decide), hre6 .x8 (by decide), hre5 .x8 (by decide), hre4 .x8 (by decide), hre3 .x8 (by decide), hre2 .x8 (by decide), hre1 .x8 (by decide), hx8, show signExtend12 (40 : BitVec 12) = BitVec.ofNat 64 40 by decide, bv64_add]) (by decide)
  obtain ⟨e10, re10, hpce10, hme10, hx19_10, hre10⟩ := step_ld_buf_ex (regions := regions) (i := 4)
    (fetchD hslice (k := 39) (by decide) hpce9) hpce9 hw (by decide)
    (by rw [hre9 .x8 (by decide), hre8 .x8 (by decide), hre7 .x8 (by decide), hre6 .x8 (by decide), hre5 .x8 (by decide), hre4 .x8 (by decide), hre3 .x8 (by decide), hre2 .x8 (by decide), hre1 .x8 (by decide), hx8, show signExtend12 (32 : BitVec 12) = BitVec.ofNat 64 32 by decide, bv64_add]) (by decide)
  obtain ⟨e11, re11, hpce11, hme11, hx18_11, hre11⟩ := step_ld_buf_ex (regions := regions) (i := 3)
    (fetchD hslice (k := 40) (by decide) hpce10) hpce10 hw (by decide)
    (by rw [hre10 .x8 (by decide), hre9 .x8 (by decide), hre8 .x8 (by decide), hre7 .x8 (by decide), hre6 .x8 (by decide), hre5 .x8 (by decide), hre4 .x8 (by decide), hre3 .x8 (by decide), hre2 .x8 (by decide), hre1 .x8 (by decide), hx8, show signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 24 by decide, bv64_add]) (by decide)
  obtain ⟨e12, re12, hpce12, hme12, hx9_12, hre12⟩ := step_ld_buf_ex (regions := regions) (i := 2)
    (fetchD hslice (k := 41) (by decide) hpce11) hpce11 hw (by decide)
    (by rw [hre11 .x8 (by decide), hre10 .x8 (by decide), hre9 .x8 (by decide), hre8 .x8 (by decide), hre7 .x8 (by decide), hre6 .x8 (by decide), hre5 .x8 (by decide), hre4 .x8 (by decide), hre3 .x8 (by decide), hre2 .x8 (by decide), hre1 .x8 (by decide), hx8, show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, bv64_add]) (by decide)
  obtain ⟨e13, re13, hpce13, hme13, hx8_13, hre13⟩ := step_ld_buf_ex (regions := regions) (i := 1)
    (fetchD hslice (k := 42) (by decide) hpce12) hpce12 hw (by decide)
    (by rw [hre12 .x8 (by decide), hre11 .x8 (by decide), hre10 .x8 (by decide), hre9 .x8 (by decide), hre8 .x8 (by decide), hre7 .x8 (by decide), hre6 .x8 (by decide), hre5 .x8 (by decide), hre4 .x8 (by decide), hre3 .x8 (by decide), hre2 .x8 (by decide), hre1 .x8 (by decide), hx8, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]) (by decide)
  have hx1_13 : e13.getReg .x1 = pcAt ret := by
    rw [hre13 .x1 (by decide), hre12 .x1 (by decide), hre11 .x1 (by decide), hre10 .x1 (by decide),
        hre9 .x1 (by decide), hre8 .x1 (by decide), hre7 .x1 (by decide), hre6 .x1 (by decide),
        hre5 .x1 (by decide), hre4 .x1 (by decide), hre3 .x1 (by decide), hre2 .x1 (by decide),
        hx1_1, show work + 8 * 0 = work + 0 by omega, h0, hra]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions)
    (fetchD hslice (k := 43) (by decide) hpce13) hpce13 hx1_13 hret
  have rd_eq : ∀ st : State, st.mem = s.mem → ∀ addr, rdW st addr = rdW s addr :=
    fun _ hm addr => by unfold rdW MachineState.getMem; rw [hm]
  have rtot := ((((((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo
    re7).thenDo re8).thenDo re9).thenDo re10).thenDo re11).thenDo re12).thenDo re13).thenDo rf
  refine ⟨sf, (GuardedRunsLe.of_exact rtot).mono (by unfold cyEnEpi; omega) (by unfold cyEnEpi; omega), hpcf,
    hmf.trans (hme13.trans (hme12.trans (hme11.trans (hme10.trans (hme9.trans (hme8.trans
      (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))))))),
    fun r hcs => by
      rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [hrf .x1, hx1_13, hra]
      · rw [hrf .x8, hx8_13, rd_eq e12 (hme12.trans (hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))))))))), show work + 8 * 1 = work + 8 by omega, h1]
      · rw [hrf .x9, hre13 .x9 (by decide), hx9_12, rd_eq e11 (hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))))), show work + 8 * 2 = work + 16 by omega, h2]
      · rw [hrf .x18, hre13 .x18 (by decide), hre12 .x18 (by decide), hx18_11, rd_eq e10 (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))))))), show work + 8 * 3 = work + 24 by omega, h3]
      · rw [hrf .x19, hre13 .x19 (by decide), hre12 .x19 (by decide), hre11 .x19 (by decide), hx19_10, rd_eq e9 (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))), show work + 8 * 4 = work + 32 by omega, h4]
      · rw [hrf .x20, hre13 .x20 (by decide), hre12 .x20 (by decide), hre11 .x20 (by decide), hre10 .x20 (by decide), hx20_9, rd_eq e8 (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))))), show work + 8 * 5 = work + 40 by omega, h5]
      · rw [hrf .x21, hre13 .x21 (by decide), hre12 .x21 (by decide), hre11 .x21 (by decide), hre10 .x21 (by decide), hre9 .x21 (by decide), hx21_8, rd_eq e7 (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))), show work + 8 * 6 = work + 48 by omega, h6]
      · rw [hrf .x22, hre13 .x22 (by decide), hre12 .x22 (by decide), hre11 .x22 (by decide), hre10 .x22 (by decide), hre9 .x22 (by decide), hre8 .x22 (by decide), hx22_7, rd_eq e6 (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))), show work + 8 * 7 = work + 56 by omega, h7]
      · rw [hrf .x23, hre13 .x23 (by decide), hre12 .x23 (by decide), hre11 .x23 (by decide), hre10 .x23 (by decide), hre9 .x23 (by decide), hre8 .x23 (by decide), hre7 .x23 (by decide), hx23_6, rd_eq e5 (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))), show work + 8 * 8 = work + 64 by omega, h8]
      · rw [hrf .x24, hre13 .x24 (by decide), hre12 .x24 (by decide), hre11 .x24 (by decide), hre10 .x24 (by decide), hre9 .x24 (by decide), hre8 .x24 (by decide), hre7 .x24 (by decide), hre6 .x24 (by decide), hx24_5, rd_eq e4 (hme4.trans (hme3.trans (hme2.trans hme1))), show work + 8 * 9 = work + 72 by omega, h9]
      · rw [hrf .x25, hre13 .x25 (by decide), hre12 .x25 (by decide), hre11 .x25 (by decide), hre10 .x25 (by decide), hre9 .x25 (by decide), hre8 .x25 (by decide), hre7 .x25 (by decide), hre6 .x25 (by decide), hre5 .x25 (by decide), hx25_4, rd_eq e3 (hme3.trans (hme2.trans hme1)), show work + 8 * 10 = work + 80 by omega, h10]
      · rw [hrf .x26, hre13 .x26 (by decide), hre12 .x26 (by decide), hre11 .x26 (by decide), hre10 .x26 (by decide), hre9 .x26 (by decide), hre8 .x26 (by decide), hre7 .x26 (by decide), hre6 .x26 (by decide), hre5 .x26 (by decide), hre4 .x26 (by decide), hx26_3, rd_eq e2 (hme2.trans hme1), show work + 8 * 11 = work + 88 by omega, h11]
      · rw [hrf .x27, hre13 .x27 (by decide), hre12 .x27 (by decide), hre11 .x27 (by decide), hre10 .x27 (by decide), hre9 .x27 (by decide), hre8 .x27 (by decide), hre7 .x27 (by decide), hre6 .x27 (by decide), hre5 .x27 (by decide), hre4 .x27 (by decide), hre3 .x27 (by decide), hx27_2, rd_eq e1 hme1, show work + 8 * 12 = work + 96 by omega, h12]⟩


end Submission.Step0
