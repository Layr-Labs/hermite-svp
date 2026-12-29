import Submission.Step0.GenFPEnumFresh
import Submission.Step0.GenFPEnumTry
import Submission.Step0Base.EllipsoidBound

/-!
# Verified Relocatable RV64IM Fincke-Pohst Block Enumerator (`GenFPEnum`)

Completes the full specification `fpEnum_spec` of `fpEnumCode (myBase : Nat) (B : Step0LeafBases)`
(286 instrs, 100% relocatable, ZERO hardcoded PCs, preserves ALL `IsCalleeSaved`, supports ANY
`1 ≤ q ≤ 28`, in particular `2 ≤ q ≤ 28`, and ANY `a + q ≤ 65`):
1. Prologue & Init (`run_fpEnum_prologue_init`, `0..78`).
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

noncomputable def fpDfsBound (aBound : Nat → Nat) (q r : Nat) (u : ℝ) : Nat :=
  Nat.floor (fpEllipPoly aBound (cyEnFresh q) (cyEnTryLeaf q) cyEnTryInt cyEnTryFailCost cyEnTailUp r u)

def cyEnBlock (aBound : Nat → Nat) (q : Nat) : Nat :=
  cyEnInit q + fpEllipTotal aBound (cyEnFresh q) (cyEnTryLeaf q) cyEnTryInt cyEnTryFailCost cyEnTailUp (q - 1) + cyEnEpi

/-- Overflow-freedom and ellipsoid-radius bundle for `fpEnumCode` (`FP_P = 384`, `FP_L_W = 14`). -/
structure FPEnumArithOk (MU : Nat → Nat → Int) (D : Nat → Int) (a q : Nat) (aBound : Nat → Nat) : Prop where
  hD_pos : ∀ r < q, 0 < D (a + r)
  hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 895
  hRtop_pos : 0 < fpRTop 384 D a q
  haBound_ok : ∀ r < q,
    Real.sqrt (fpRTop 384 D a q / (D (a + r) : ℝ)) ≤ (aBound r : ℝ) / 1000
  hq128_lt : ∀ r < q, ∀ rem : Int, 0 < rem → rem ≤ fpRem0 (D a) →
    fpQ128 rem (D (a + r)) < 2 ^ 256 ∧ fpRad64 rem (D (a + r)) < (2 : Int) ^ 125
  htail_ok : ∀ r < q, ∀ x : Nat → Int, ∀ rem : Int,
    0 < rem → rem = fpRem0 (D a) - fpTailRho 384 MU D a (r + 1) q x →
    (∀ t, r < t → t < q → -(2 ^ 62 : Int) ≤ x t ∧ x t < (2 : Int) ^ 62) ∧
    (∀ m, r + 1 ≤ m → m ≤ q →
      |∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| < (2 : Int) ^ 895) ∧
    |fpSj64 384 (fpSj MU a r q x)| < (2 : Int) ^ 125 ∧
    (-(2 ^ 62 : Int) ≤ fpLo 384 (D (a + r)) rem (fpSj MU a r q x) ∧
      fpHi 384 (D (a + r)) rem (fpSj MU a r q x) + 1 < (2 : Int) ^ 62) ∧
    (∀ xr : Int, fpLo 384 (D (a + r)) rem (fpSj MU a r q x) ≤ xr →
      xr ≤ fpHi 384 (D (a + r)) rem (fpSj MU a r q x) →
      TryArithBounds (fpSj MU a r q x) xr (D (a + r)) rem)

private theorem getS_congr2 {s1 s2 : State} {p1 p2 L : Nat}
    (h : ∀ j < L, rdW s1 (p1 + 8 * j) = rdW s2 (p2 + 8 * j)) :
    getS s1 p1 L = getS s2 p2 L := by
  have hu : getU s1 p1 L = getU s2 p2 L := by
    unfold getU; exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]
  unfold getS; rw [hu]

/-- Init part 2a (`47..63`): computes `rem0 = fpRem0 (D a)`. -/
private theorem run_fpEnum_init_b1 {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work : Nat} {B : Step0LeafBases} {D : Nat → Int} {s2 : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hDa_pos : 0 < D a) (hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 895)
    (hpc : s2.pc = pcAt (myBase + 47))
    (hregs : EnumRegs muBase dBase a q bestXOut work s2)
    (htOne : getU s2 (work + OFF_E_TONE) 14 = 1)
    (hprod15 : getU s2 (work + OFF_E_TPROD) 15 = (D a).toNat * 1001) :
    ∃ v4 : State, GuardedRunsLe regions image s2 v4 550200 550200 ∧
      v4.pc = pcAt (myBase + 63) ∧
      EnumRegs muBase dBase a q bestXOut work v4 ∧
      MemExcept s2 v4 (fun addr =>
        InRange addr (work + OFF_E_REM0) (work + OFF_E_BREM) ∨
        InRange addr (work + OFF_E_TPROD) (work + OFF_E_ISQRES)) ∧
      getS v4 (work + OFF_E_REM0) 14 = fpRem0 (D a) := by
  have hw := hmem.hwork_ok
  have hw_lt := hw.lt_pow64
  have htDivD15 := work_buf hw (off := OFF_E_TDIVD) (n := 15) (by decide) (by decide)
  have htDivQ15 := work_buf hw (off := OFF_E_TDIVQ) (n := 15) (by decide) (by decide)
  have htDivR16 := work_buf hw (off := OFF_E_TDIVR) (n := 16) (by decide) (by decide)
  have htProd15 := work_buf hw (off := OFF_E_TPROD) (n := 15) (by decide) (by decide)
  have htRem0   := work_buf hw (off := OFF_E_REM0)  (n := 14) (by decide) (by decide)
  have htOne14  := work_buf hw (off := OFF_E_TONE)  (n := 14) (by decide) (by decide)
  -- 47..51: biZero(tDivD, 15); tDivD[0] = 1000
  obtain ⟨e1, re1, hpce1, hme1, hx10_e1, hre1⟩ := step_addi_nat_ex (regions := regions)
    (fetchA hslice (k := 47) (by decide) hpc) hpc (by decide) hregs.hx23 (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx11_e2, hre2⟩ := step_li12_ex (regions := regions)
    (fetchA hslice (k := 48) (by decide) hpce1) hpce1 (by decide)
  obtain ⟨ez0, rje0, hpc_e0, hm_e0, hx1_e0, hr_e0⟩ := step_jal_ex (regions := regions)
    (fetchA hslice (k := 49) (by decide) hpce2) hpce2 (pcAt_jl_small (by omega) hB.hbZero) (by decide)
  obtain ⟨v1, rzv1, hpcv1, hregv1, hmemv1, hzv1⟩ := biZero_spec hB.hZero htDivD15 (by decide)
    (ret_lt_pow64_of_small (by omega)) hpc_e0 hx1_e0
    ((hr_e0 .x10 (by decide)).trans ((hre2 .x10 (by decide)).trans
      (hx10_e1.trans (by rw [show work + OFF_E_MID + 256 = work + OFF_E_TDIVD by omega]))))
    ((hr_e0 .x11 (by decide)).trans (hx11_e2.trans (by decide)))
  have hregs_v1 : EnumRegs muBase dBase a q bestXOut work v1 :=
    hregs.of_fixed fun r hf =>
      (hregv1 r (isCalleeSaved_isNotTemp_en (isEnumFixed_isCalleeSaved hf))).trans
        ((hr_e0 r (isEnumFixed_ne_arg hf).1).trans
          ((hre2 r (isEnumFixed_ne_arg hf).2.2.2.2.2.1).trans
            (hre1 r (isEnumFixed_ne_arg hf).2.2.2.2.1)))
  obtain ⟨e3, re3, hpce3, hme3, hx5_e3, hre3⟩ := step_li12_ex (regions := regions)
    (fetchA hslice (k := 50) (by decide) hpcv1) hpcv1 (by decide)
  obtain ⟨v2, re4, hpcv2, hwr_v2, hfr_v2, hrv2⟩ := step_sd_buf_ex (regions := regions) (i := 0)
    (fetchA hslice (k := 51) (by decide) hpce3) hpce3 htDivD15 (by decide)
    (by rw [hre3 .x23 (by decide), hregs_v1.hx23,
            show signExtend12 (256 : BitVec 12) = BitVec.ofNat 64 256 by decide, bv64_add,
            show work + OFF_E_MID + 256 = work + OFF_E_TDIVD + 8 * 0 by omega])
  have hregs_v2 : EnumRegs muBase dBase a q bestXOut work v2 :=
    hregs_v1.of_fixed fun r hf => (hrv2 r).trans (hre3 r (isEnumFixed_ne_arg hf).2.1)
  have htDivD_v2 : getU v2 (work + OFF_E_TDIVD) 15 = 1000 := by
    have h1 := getU_zero_set0 (s := v1) (s' := v2) (dst := work + OFF_E_TDIVD) (M := 15)
      (v := signExtend12 (1000 : BitVec 12))
      (by decide) hzv1 (by rw [hwr_v2, hx5_e3])
      (fun j hj hne => by rw [hfr_v2 _ (by omega) (by omega)]; unfold rdW MachineState.getMem; rw [hme3])
    exact h1.trans (by decide)
  -- 52..57: biDivU(tDivQ, tDivR, tProd, tDivD, 15)
  obtain ⟨f1, rf1, hpcf1, hmf1, hx10_f1, hrf1⟩ := step_addi_nat_ex (regions := regions)
    (fetchA hslice (k := 52) (by decide) hpcv2) hpcv2 (by decide) hregs_v2.hx8 (by decide)
  obtain ⟨f2, rf2, hpcf2, hmf2, hx11_f2, hrf2⟩ := step_mv_ex (regions := regions)
    (fetchA hslice (k := 53) (by decide) hpcf1) hpcf1 (by decide)
  obtain ⟨f3, rf3, hpcf3, hmf3, hx12_f3, hrf3⟩ := step_addi_nat_ex (regions := regions)
    (fetchA hslice (k := 54) (by decide) hpcf2) hpcf2 (by decide)
    ((hrf2 .x8 (by decide)).trans ((hrf1 .x8 (by decide)).trans hregs_v2.hx8)) (by decide)
  obtain ⟨f4, rf4, hpcf4, hmf4, hx13_f4, hrf4⟩ := step_addi_nat_ex (regions := regions)
    (fetchA hslice (k := 55) (by decide) hpcf3) hpcf3 (by decide)
    ((hrf3 .x23 (by decide)).trans ((hrf2 .x23 (by decide)).trans ((hrf1 .x23 (by decide)).trans hregs_v2.hx23))) (by decide)
  obtain ⟨f5, rf5, hpcf5, hmf5, hx14_f5, hrf5⟩ := step_li12_ex (regions := regions)
    (fetchA hslice (k := 56) (by decide) hpcf4) hpcf4 (by decide)
  obtain ⟨fd0, rjf0, hpc_f0, hm_f0, hx1_f0, hr_f0⟩ := step_jal_ex (regions := regions)
    (fetchA hslice (k := 57) (by decide) hpcf5) hpcf5 (pcAt_jl_small (by omega) hB.hbDivU) (by decide)
  have hmf0 : fd0.mem = v2.mem := hm_f0.trans (hmf5.trans (hmf4.trans (hmf3.trans (hmf2.trans hmf1))))
  have hden_f0 : getU fd0 (work + OFF_E_TDIVD) 15 = 1000 := by
    rw [← htDivD_v2]; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf0]
  obtain ⟨v3, rdiv3, hpcv3, hmemv3, hregv3, hq_v3, _, _⟩ := biDivU_spec hB.hDivU htDivQ15 htDivR16
    htProd15.toRead htDivD15.toRead
    (Or.inl (by omega)) (Or.inr (by eomega))
    (Or.inr (by eomega)) (Or.inl (by omega))
    (Or.inl (by omega))
    (by decide) (by decide) (by rw [hden_f0]; decide) (ret_lt_pow64_of_small (by omega)) hpc_f0 hx1_f0
    ((hr_f0 .x10 (by decide)).trans ((hrf5 .x10 (by decide)).trans ((hrf4 .x10 (by decide)).trans
      ((hrf3 .x10 (by decide)).trans ((hrf2 .x10 (by decide)).trans
        (hx10_f1.trans (show _ = BitVec.ofNat 64 (work + OFF_E_TDIVQ) from rfl)))))))
    ((hr_f0 .x11 (by decide)).trans ((hrf5 .x11 (by decide)).trans ((hrf4 .x11 (by decide)).trans
      ((hrf3 .x11 (by decide)).trans (hx11_f2.trans ((hrf1 .x23 (by decide)).trans hregs_v2.hx23))))))
    ((hr_f0 .x12 (by decide)).trans ((hrf5 .x12 (by decide)).trans ((hrf4 .x12 (by decide)).trans
      (hx12_f3.trans (show _ = BitVec.ofNat 64 (work + OFF_E_TPROD) from rfl)))))
    ((hr_f0 .x13 (by decide)).trans ((hrf5 .x13 (by decide)).trans
      (hx13_f4.trans (by rw [show work + OFF_E_MID + 256 = work + OFF_E_TDIVD by omega]))))
    ((hr_f0 .x14 (by decide)).trans (hx14_f5.trans (by decide)))
  have hregs_v3 : EnumRegs muBase dBase a q bestXOut work v3 :=
    hregs_v2.of_fixed fun r hf =>
      (hregv3 r (isCalleeSaved_isDivPreserved_en (isEnumFixed_isCalleeSaved hf))).trans
        ((hr_f0 r (isEnumFixed_ne_arg hf).1).trans
          ((hrf5 r (isEnumFixed_ne_arg hf).2.2.2.2.2.2.2.2).trans
            ((hrf4 r (isEnumFixed_ne_arg hf).2.2.2.2.2.2.2.1).trans
              ((hrf3 r (isEnumFixed_ne_arg hf).2.2.2.2.2.2.1).trans
                ((hrf2 r (isEnumFixed_ne_arg hf).2.2.2.2.2.1).trans
                  (hrf1 r (isEnumFixed_ne_arg hf).2.2.2.2.1))))))
  have hq15_v3 : getU v3 (work + OFF_E_TDIVQ) 15 = ((D a).toNat * 1001) / 1000 := by
    rw [hq_v3, hden_f0, show getU fd0 (work + OFF_E_TPROD) 15 = getU s2 (work + OFF_E_TPROD) 15 from
      getU_congr fun j hj => by
        rw [show rdW fd0 _ = rdW v2 _ by unfold rdW MachineState.getMem; rw [hmf0],
            hfr_v2 _ (by eomega) (by eomega),
            show rdW e3 _ = rdW v1 _ by unfold rdW MachineState.getMem; rw [hme3],
            hmemv1 _ (by eomega) (by eomega)]
        unfold rdW MachineState.getMem; rw [hm_e0, hme2, hme1], hprod15]
  -- 58..62: biAdd(rem0, tDivQ, tOne, 14)
  obtain ⟨g1, rg1, hpcg1, hmg1, hx10_g1, hrg1⟩ := step_addi_nat_ex (regions := regions)
    (fetchA hslice (k := 58) (by decide) hpcv3) hpcv3 (by decide) hregs_v3.hx8 (by decide)
  obtain ⟨g2, rg2, hpcg2, hmg2, hx11_g2, hrg2⟩ := step_addi_nat_ex (regions := regions)
    (fetchA hslice (k := 59) (by decide) hpcg1) hpcg1 (by decide)
    ((hrg1 .x8 (by decide)).trans hregs_v3.hx8) (by decide)
  obtain ⟨g3, rg3, hpcg3, hmg3, hx12_g3, hrg3⟩ := step_addi_nat_ex (regions := regions)
    (fetchA hslice (k := 60) (by decide) hpcg2) hpcg2 (by decide)
    ((hrg2 .x23 (by decide)).trans ((hrg1 .x23 (by decide)).trans hregs_v3.hx23)) (by decide)
  obtain ⟨g4, rg4, hpcg4, hmg4, hx13_g4, hrg4⟩ := step_li12_ex (regions := regions)
    (fetchA hslice (k := 61) (by decide) hpcg3) hpcg3 (by decide)
  obtain ⟨ga0, rjg0, hpc_g0, hm_g0, hx1_g0, hr_g0⟩ := step_jal_ex (regions := regions)
    (fetchA hslice (k := 62) (by decide) hpcg4) hpcg4 (pcAt_jl_small (by omega) hB.hbAdd) (by decide)
  have hmg0 : ga0.mem = v3.mem := hm_g0.trans (hmg4.trans (hmg3.trans (hmg2.trans hmg1)))
  obtain ⟨v4, radd4, hpcv4, hregv4, hmemv4, _, hsum_v4⟩ := biAdd_spec hB.hAdd htRem0
    (htDivQ15.sub (off := 0) (n := 14) (by decide)).toRead htOne14.toRead
    (Or.inr (Or.inl (by omega)))
    (Or.inr (Or.inl (by omega)))
    (by decide) (ret_lt_pow64_of_small (by omega)) hpc_g0 hx1_g0
    ((hr_g0 .x10 (by decide)).trans ((hrg4 .x10 (by decide)).trans ((hrg3 .x10 (by decide)).trans
      ((hrg2 .x10 (by decide)).trans (hx10_g1.trans (show _ = BitVec.ofNat 64 (work + OFF_E_REM0) from rfl))))))
    ((hr_g0 .x11 (by decide)).trans ((hrg4 .x11 (by decide)).trans ((hrg3 .x11 (by decide)).trans
      (hx11_g2.trans (show _ = BitVec.ofNat 64 (work + OFF_E_TDIVQ) from rfl)))))
    ((hr_g0 .x12 (by decide)).trans ((hrg4 .x12 (by decide)).trans
      (hx12_g3.trans (by rw [show work + OFF_E_MID + 768 = work + OFF_E_TONE by omega]))))
    ((hr_g0 .x13 (by decide)).trans (hx13_g4.trans (by decide)))
  have hregs_v4 : EnumRegs muBase dBase a q bestXOut work v4 :=
    hregs_v3.of_fixed fun r hf =>
      (hregv4 r (isEnumFixed_isCalleeSaved hf)).trans
        ((hr_g0 r (isEnumFixed_ne_arg hf).1).trans
          ((hrg4 r (isEnumFixed_ne_arg hf).2.2.2.2.2.2.2.1).trans
            ((hrg3 r (isEnumFixed_ne_arg hf).2.2.2.2.2.2.1).trans
              ((hrg2 r (isEnumFixed_ne_arg hf).2.2.2.2.2.1).trans
                (hrg1 r (isEnumFixed_ne_arg hf).2.2.2.2.1)))))
  have hrem0_nat : (fpRem0 (D a)).toNat = ((D a).toNat * 1001) / 1000 + 1 := by
    unfold fpRem0
    have hmul : (1001 * D a : Int) = (((D a).toNat * 1001 : Nat) : Int) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Int.toNat_of_nonneg (Int.le_of_lt hDa_pos), Int.mul_comm]
    rw [hmul, show (1000 : Int) = ((1000 : Nat) : Int) from rfl, ← Int.natCast_ediv,
        show (1 : Int) = ((1 : Nat) : Int) from rfl, ← Nat.cast_add]; rfl
  have hrem0_v4 : getS v4 (work + OFF_E_REM0) 14 = fpRem0 (D a) := by
    have hpos_r0 : 0 < fpRem0 (D a) := lt_trans hDa_pos (fpRem0_gt hDa_pos)
    have h1_lt895 : (fpRem0 (D a)).toNat < 2 ^ 895 :=
      toNat_lt_pow2 (Int.le_of_lt hpos_r0) hrem0_lt
    have hlt895 : ((D a).toNat * 1001) / 1000 + 1 < 2 ^ 895 := hrem0_nat ▸ h1_lt895
    have hlt896 : ((D a).toNat * 1001) / 1000 + 1 < 2 ^ (64 * 14) :=
      Nat.lt_trans hlt895 (Nat.pow_lt_pow_right (a := 2) (m := 895) (n := 64 * 14) (by decide) (by decide))
    have hq_lt : ((D a).toNat * 1001) / 1000 < 2 ^ (64 * 14) :=
      Nat.lt_trans (Nat.lt_succ_self _) hlt896
    have hq14 : getU ga0 (work + OFF_E_TDIVQ) 14 = ((D a).toNat * 1001) / 1000 := by
      have h1 : getU ga0 (work + OFF_E_TDIVQ) 14 = getU v3 (work + OFF_E_TDIVQ) 14 :=
        getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmg0]
      rw [h1, getU_trunc_eq_of_lt (L := 15) (by decide) (hq15_v3.symm ▸ hq_lt), hq15_v3]
    have h1_ga0 : getU ga0 (work + OFF_E_TONE) 14 = 1 := by
      rw [← htOne]; exact getU_congr fun j hj => by
        rw [show rdW ga0 _ = rdW v3 _ by unfold rdW MachineState.getMem; rw [hmg0],
            hmemv3 _ (by eomega) (by eomega) (by eomega),
            show rdW fd0 _ = rdW v2 _ by unfold rdW MachineState.getMem; rw [hmf0],
            hfr_v2 _ (by eomega) (by eomega),
            show rdW e3 _ = rdW v1 _ by unfold rdW MachineState.getMem; rw [hme3],
            hmemv1 _ (by eomega) (by eomega)]
        unfold rdW MachineState.getMem; rw [hm_e0, hme2, hme1]
    rw [hq14, h1_ga0] at hsum_v4
    have hc0 : (v4.getReg .x10).toNat = 0 := by
      by_contra hne
      have h1 : 2 ^ (64 * 14) ≤ (v4.getReg .x10).toNat * 2 ^ (64 * 14) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
      have h2 : 2 ^ (64 * 14) ≤ ((D a).toNat * 1001) / 1000 + 1 := by
        rw [← hsum_v4]; exact Nat.le_trans h1 (Nat.le_add_left _ _)
      exact absurd (Nat.lt_of_le_of_lt h2 hlt896) (Nat.lt_irrefl _)
    rw [hc0, Nat.zero_mul, Nat.add_zero] at hsum_v4
    rw [getS_eq_getU_of_lt (by decide) (by rw [hsum_v4, show 64 * 14 - 1 = 895 by decide]; exact hlt895), hsum_v4, ← hrem0_nat]
    exact Int.toNat_of_nonneg (Int.le_of_lt hpos_r0)
  have rtot := (((((GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo rje0)).thenDo rzv1).thenDo
    (GuardedRunsLe.of_exact (re3.thenDo re4))).thenDo
    ((GuardedRunsLe.of_exact (((((rf1.thenDo rf2).thenDo rf3).thenDo rf4).thenDo rf5).thenDo rjf0)).thenDo rdiv3)).thenDo
    ((GuardedRunsLe.of_exact ((((rg1.thenDo rg2).thenDo rg3).thenDo rg4).thenDo rjg0)).thenDo radd4))
  refine ⟨v4, rtot.mono (by omega) (by omega), hpcv4, hregs_v4,
    fun addr ha hnot => by
      dsimp only [InRange] at hnot
      rw [hmemv4 addr ha (by eomega),
          show rdW ga0 addr = rdW v3 addr by unfold rdW MachineState.getMem; rw [hmg0],
          hmemv3 addr ha (by eomega) (by eomega),
          show rdW fd0 addr = rdW v2 addr by unfold rdW MachineState.getMem; rw [hmf0],
          hfr_v2 addr ha (by eomega),
          show rdW e3 addr = rdW v1 addr by unfold rdW MachineState.getMem; rw [hme3],
          hmemv1 addr ha (by eomega)]
      unfold rdW MachineState.getMem; rw [hm_e0, hme2, hme1],
    hrem0_v4⟩

/-- Init part 2 (`47..78`): `rem0 = bestRem = remArr[q] = fpRem0 (D a)`, `r = q - 1`, `nzArr[q - 1] = 0`. -/
private theorem run_fpEnum_init_b {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work : Nat} {B : Step0LeafBases} {D : Nat → Int} {s2 : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hDa_pos : 0 < D a) (hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 895)
    (hpc : s2.pc = pcAt (myBase + 47))
    (hregs : EnumRegs muBase dBase a q bestXOut work s2)
    (htOne : getU s2 (work + OFF_E_TONE) 14 = 1)
    (hprod15 : getU s2 (work + OFF_E_TPROD) 15 = (D a).toNat * 1001) :
    ∃ s3 : State, GuardedRunsLe regions image s2 s3 550500 550500 ∧
      s3.pc = pcAt (myBase + LBL_EN_FRESH) ∧
      EnumRegs muBase dBase a q bestXOut work s3 ∧
      s3.getReg .x22 = BitVec.ofNat 64 (q - 1) ∧
      MemExcept s2 s3 (fun addr =>
        InRange addr (work + OFF_E_NZ) (work + OFF_E_T0) ∨
        InRange addr (work + OFF_E_TPROD) (work + OFF_E_ISQRES) ∨
        InRange addr (work + OFF_E_REM) (work + OFF_E_SJ)) ∧
      getS s3 (work + OFF_E_REM0) 14 = fpRem0 (D a) ∧
      getS s3 (work + OFF_E_BREM) 14 = fpRem0 (D a) ∧
      getS s3 (enumRemAddr work q) 14 = fpRem0 (D a) ∧
      rdW s3 (enumNzAddr work (q - 1)) = 0#64 := by
  have hw := hmem.hwork_ok
  have hw_lt := hw.lt_pow64
  have hq1 := hmem.hq1; have hq28 := hmem.hq28
  have htRem0   := work_buf hw (off := OFF_E_REM0)  (n := 14) (by decide) (by decide)
  have htBRem   := work_buf hw (off := OFF_E_BREM)  (n := 14) (by decide) (by decide)
  have htRemQ : BufOk regions image (enumRemAddr work q) 14 true := by
    have h := work_buf hw (off := OFF_E_REM + 112 * q) (n := 14) (by omega) (by omega)
    rwa [← Nat.add_assoc] at h
  obtain ⟨v4, rv4, hpcv4, hregs_v4, hmem_s2_v4, hrem0_v4⟩ :=
    run_fpEnum_init_b1 hslice hB hmy hmem hDa_pos hrem0_lt hpc hregs htOne hprod15
  -- 63..66: biCopy(bestRem, rem0, 14)
  obtain ⟨h1, rh1, hpch1, hmh1, hx10_h1, hrh1⟩ := step_addi_nat_ex (regions := regions)
    (fetchA hslice (k := 63) (by decide) hpcv4) hpcv4 (by decide) hregs_v4.hx8 (by decide)
  obtain ⟨h2, rh2, hpch2, hmh2, hx11_h2, hrh2⟩ := step_addi_nat_ex (regions := regions)
    (fetchA hslice (k := 64) (by decide) hpch1) hpch1 (by decide)
    ((hrh1 .x8 (by decide)).trans hregs_v4.hx8) (by decide)
  obtain ⟨h3, rh3, hpch3, hmh3, hx12_h3, hrh3⟩ := step_li12_ex (regions := regions)
    (fetchA hslice (k := 65) (by decide) hpch2) hpch2 (by decide)
  obtain ⟨hc0, rjh0, hpc_h0, hm_h0, hx1_h0, hr_h0⟩ := step_jal_ex (regions := regions)
    (fetchA hslice (k := 66) (by decide) hpch3) hpch3 (pcAt_jl_small (by omega) hB.hbCopy) (by decide)
  have hmh0 : hc0.mem = v4.mem := hm_h0.trans (hmh3.trans (hmh2.trans hmh1))
  obtain ⟨v5, rcp5, hpcv5, hregv5, hmemv5, hwr_v5⟩ := biCopy_spec hB.hCopy htBRem htRem0.toRead
    (Or.inr (Or.inr (by omega))) (by decide)
    (ret_lt_pow64_of_small (by omega)) hpc_h0 hx1_h0
    ((hr_h0 .x10 (by decide)).trans ((hrh3 .x10 (by decide)).trans ((hrh2 .x10 (by decide)).trans
      (hx10_h1.trans (show _ = BitVec.ofNat 64 (work + OFF_E_BREM) from rfl)))))
    ((hr_h0 .x11 (by decide)).trans ((hrh3 .x11 (by decide)).trans
      (hx11_h2.trans (show _ = BitVec.ofNat 64 (work + OFF_E_REM0) from rfl))))
    ((hr_h0 .x12 (by decide)).trans (hx12_h3.trans (by decide)))
  have hregs_v5 : EnumRegs muBase dBase a q bestXOut work v5 :=
    hregs_v4.of_fixed fun r hf =>
      (hregv5 r (isCalleeSaved_isNotTemp_en (isEnumFixed_isCalleeSaved hf))).trans
        ((hr_h0 r (isEnumFixed_ne_arg hf).1).trans
          ((hrh3 r (isEnumFixed_ne_arg hf).2.2.2.2.2.2.1).trans
            ((hrh2 r (isEnumFixed_ne_arg hf).2.2.2.2.2.1).trans
              (hrh1 r (isEnumFixed_ne_arg hf).2.2.2.2.1))))
  -- 67..77: biCopy(&remArr[q], rem0, 14), r = q - 1, nzArr[q - 1] = 0
  obtain ⟨k1, rk1, hpck1, hmk1, hx5_k1, hrk1⟩ := step_li12_ex (regions := regions)
    (fetchA hslice (k := 67) (by decide) hpcv5) hpcv5 (by decide)
  obtain ⟨k2, rk2, hpck2, hmk2, hx5_k2, hrk2⟩ := step_mul_ex (regions := regions)
    (fetchA hslice (k := 68) (by decide) hpck1) hpck1 (by decide)
  obtain ⟨k3, rk3, hpck3, hmk3, hx6_k3, hrk3⟩ := step_addi_nat_ex (regions := regions)
    (fetchA hslice (k := 69) (by decide) hpck2) hpck2 (by decide)
    ((hrk2 .x23 (by decide)).trans ((hrk1 .x23 (by decide)).trans hregs_v5.hx23)) (by decide)
  obtain ⟨k4, rk4, hpck4, hmk4, hx10_k4, hrk4⟩ := step_add_ex (regions := regions)
    (fetchA hslice (k := 70) (by decide) hpck3) hpck3 (by decide)
  obtain ⟨k5, rk5, hpck5, hmk5, hx11_k5, hrk5⟩ := step_addi_nat_ex (regions := regions)
    (fetchA hslice (k := 71) (by decide) hpck4) hpck4 (by decide)
    ((hrk4 .x8 (by decide)).trans ((hrk3 .x8 (by decide)).trans ((hrk2 .x8 (by decide)).trans
      ((hrk1 .x8 (by decide)).trans hregs_v5.hx8)))) (by decide)
  obtain ⟨k6, rk6, hpck6, hmk6, hx12_k6, hrk6⟩ := step_li12_ex (regions := regions)
    (fetchA hslice (k := 72) (by decide) hpck5) hpck5 (by decide)
  obtain ⟨kc0, rjk0, hpc_k0, hm_k0, hx1_k0, hr_k0⟩ := step_jal_ex (regions := regions)
    (fetchA hslice (k := 73) (by decide) hpck6) hpck6 (pcAt_jl_small (by omega) hB.hbCopy) (by decide)
  have h10_k4 : k4.getReg .x10 = BitVec.ofNat 64 (enumRemAddr work q) := by
    rw [hx10_k4, hx6_k3, hrk3 .x5 (by decide), hx5_k2, hrk1 .x20 (by decide), hregs_v5.hx20,
        hx5_k1, show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide,
        ← BitVec.ofNat_mul, bv64_add,
        show work + OFF_E_MID + 1024 + q * 112 = enumRemAddr work q by eomega]
  have hmk0 : kc0.mem = v5.mem := hm_k0.trans (hmk6.trans (hmk5.trans (hmk4.trans (hmk3.trans (hmk2.trans hmk1)))))
  obtain ⟨v6, rcp6, hpcv6, hregv6, hmemv6, hwr_v6⟩ := biCopy_spec hB.hCopy htRemQ htRem0.toRead
    (Or.inr (Or.inr (by eomega))) (by decide)
    (ret_lt_pow64_of_small (by omega)) hpc_k0 hx1_k0
    ((hr_k0 .x10 (by decide)).trans ((hrk6 .x10 (by decide)).trans ((hrk5 .x10 (by decide)).trans h10_k4)))
    ((hr_k0 .x11 (by decide)).trans ((hrk6 .x11 (by decide)).trans
      (hx11_k5.trans (show _ = BitVec.ofNat 64 (work + OFF_E_REM0) from rfl))))
    ((hr_k0 .x12 (by decide)).trans (hx12_k6.trans (by decide)))
  have hregs_v6 : EnumRegs muBase dBase a q bestXOut work v6 :=
    hregs_v5.of_fixed fun r hf =>
      (hregv6 r (isCalleeSaved_isNotTemp_en (isEnumFixed_isCalleeSaved hf))).trans
        ((hr_k0 r (isEnumFixed_ne_arg hf).1).trans
          ((hrk6 r (isEnumFixed_ne_arg hf).2.2.2.2.2.2.1).trans
            ((hrk5 r (isEnumFixed_ne_arg hf).2.2.2.2.2.1).trans
              ((hrk4 r (isEnumFixed_ne_arg hf).2.2.2.2.1).trans
                ((hrk3 r (isEnumFixed_ne_arg hf).2.2.1).trans
                  ((hrk2 r (isEnumFixed_ne_arg hf).2.1).trans
                    (hrk1 r (isEnumFixed_ne_arg hf).2.1)))))))
  obtain ⟨m1, rm1, hpcm1, hmm1, hx22_m1, hrm1⟩ := step_addi_ex (regions := regions)
    (fetchA hslice (k := 74) (by decide) hpcv6) hpcv6 (by decide)
  have h22_m1 : m1.getReg .x22 = BitVec.ofNat 64 (q - 1) := by
    rw [hx22_m1, hregs_v6.hx20]; exact bv64_sub_one (by omega) (by omega)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx5_m2, hrm2⟩ := step_slli_ex (regions := regions)
    (fetchA hslice (k := 75) (by decide) hpcm1) hpcm1 (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx5_m3, hrm3⟩ := step_add_ex (regions := regions)
    (fetchA hslice (k := 76) (by decide) hpcm2) hpcm2 (by decide)
  have hnz_addr : m3.getReg .x5 + signExtend12 (640 : BitVec 12) = BitVec.ofNat 64 (work + 8 * (OFF_E_NZ / 8 + (q - 1))) := by
    rw [hx5_m3, hrm2 .x8 (by decide), hrm1 .x8 (by decide), hregs_v6.hx8,
        hx5_m2, h22_m1, slli3_eq_mul8 (by omega), bv64_add,
        show signExtend12 (640 : BitVec 12) = BitVec.ofNat 64 640 by decide, bv64_add,
        show work + 8 * (q - 1) + 640 = work + 8 * (OFF_E_NZ / 8 + (q - 1)) by omega]
  obtain ⟨s3, rm4, hpc3, hwr3, hfr3, hrm4⟩ := step_sd_buf_ex (regions := regions) (i := OFF_E_NZ / 8 + (q - 1))
    (fetchA hslice (k := 77) (by decide) hpcm3) hpcm3 hw (by eomega) hnz_addr
  have hregs3 : EnumRegs muBase dBase a q bestXOut work s3 :=
    hregs_v6.of_fixed fun r hf =>
      (hrm4 r).trans ((hrm3 r (isEnumFixed_ne_arg hf).2.1).trans
        ((hrm2 r (isEnumFixed_ne_arg hf).2.1).trans
          (hrm1 r (by rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))))
  have hm3_v6 : m3.mem = v6.mem := hmm3.trans (hmm2.trans hmm1)
  have rtot := ((rv4.thenDo ((GuardedRunsLe.of_exact (((rh1.thenDo rh2).thenDo rh3).thenDo rjh0)).thenDo rcp5)).thenDo
    ((GuardedRunsLe.of_exact ((((((rk1.thenDo rk2).thenDo rk3).thenDo rk4).thenDo rk5).thenDo rk6).thenDo rjk0)).thenDo rcp6)).thenDo
    (GuardedRunsLe.of_exact (((rm1.thenDo rm2).thenDo rm3).thenDo rm4))
  have hrem0_s3 : getS s3 (work + OFF_E_REM0) 14 = fpRem0 (D a) := by
    rw [← hrem0_v4]; exact getS_congr fun j hj => by
      rw [hfr3 _ (by eomega) (by eomega),
          show rdW m3 _ = rdW v6 _ by unfold rdW MachineState.getMem; rw [hm3_v6],
          hmemv6 _ (by eomega) (by eomega),
          show rdW kc0 _ = rdW v5 _ by unfold rdW MachineState.getMem; rw [hmk0],
          hmemv5 _ (by eomega) (by eomega)]
      unfold rdW MachineState.getMem; rw [hmh0]
  have hbrem_s3 : getS s3 (work + OFF_E_BREM) 14 = fpRem0 (D a) := by
    rw [← hrem0_v4]; exact getS_congr2 fun j hj => by
      rw [hfr3 _ (by eomega) (by eomega),
          show rdW m3 _ = rdW v6 _ by unfold rdW MachineState.getMem; rw [hm3_v6],
          hmemv6 _ (by eomega) (by eomega),
          show rdW kc0 _ = rdW v5 _ by unfold rdW MachineState.getMem; rw [hmk0],
          hwr_v5 j hj]
      unfold rdW MachineState.getMem; rw [hmh0]
  have hremq_s3 : getS s3 (enumRemAddr work q) 14 = fpRem0 (D a) := by
    rw [← hrem0_v4]; exact getS_congr2 fun j hj => by
      rw [hfr3 _ (by eomega) (by eomega),
          show rdW m3 _ = rdW v6 _ by unfold rdW MachineState.getMem; rw [hm3_v6],
          hwr_v6 j hj,
          show rdW kc0 _ = rdW v5 _ by unfold rdW MachineState.getMem; rw [hmk0],
          hmemv5 _ (by eomega) (by eomega)]
      unfold rdW MachineState.getMem; rw [hmh0]
  refine ⟨s3, rtot.mono (by eomega) (by eomega), hpc3, hregs3,
    (hrm4 .x22).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans h22_m1)),
    fun addr ha hnot => by
      dsimp only [InRange] at hnot
      rw [hfr3 addr ha (by eomega),
          show rdW m3 addr = rdW v6 addr by unfold rdW MachineState.getMem; rw [hm3_v6],
          hmemv6 addr ha (by eomega),
          show rdW kc0 addr = rdW v5 addr by unfold rdW MachineState.getMem; rw [hmk0],
          hmemv5 addr ha (by eomega),
          show rdW hc0 addr = rdW v4 addr by unfold rdW MachineState.getMem; rw [hmh0],
          hmem_s2_v4 addr ha (by dsimp only [InRange]; eomega)],
    hrem0_s3, hbrem_s3, hremq_s3,
    by rw [show enumNzAddr work (q - 1) = work + 8 * (OFF_E_NZ / 8 + (q - 1)) by eomega, hwr3, getReg_x0]⟩

/-- Combined prologue + initialization (`0..78`): saves all callee-saved registers, initializes
`bestXOut = e_0`, `tOne = 1`, `rem0 = bestRem = remArr[q] = fpRem0 (D a)`, `r = q - 1`, `nzArr[q-1] = 0`. -/
theorem run_fpEnum_prologue_init {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work ret : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {s0 : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hDa_pos : 0 < D a) (hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 895)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 muBase)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 dBase)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 q)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 bestXOut)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 work)
    (hD_mem : ∀ j < q, getS s0 (enumDAddr dBase (a + j)) 14 = D (a + j))
    (hMU_mem : ∀ i < q, ∀ j < i, getS s0 (enumMuAddr muBase (a + i) (a + j)) 7 = MU (a + i) (a + j)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cyEnInit q) (cyEnInit q) ∧
      sf.pc = pcAt (myBase + LBL_EN_FRESH) ∧
      EnumRegs muBase dBase a q bestXOut work sf ∧
      sf.getReg .x22 = BitVec.ofNat 64 (q - 1) ∧
      MemExcept s0 sf (EnumAllMod bestXOut q work) ∧
      EnumStatic muBase dBase a q work MU D sf sf ∧
      rdW sf (work + 0)  = s0.getReg .x1  ∧ rdW sf (work + 8)  = s0.getReg .x8  ∧
      rdW sf (work + 16) = s0.getReg .x9  ∧ rdW sf (work + 24) = s0.getReg .x18 ∧
      rdW sf (work + 32) = s0.getReg .x19 ∧ rdW sf (work + 40) = s0.getReg .x20 ∧
      rdW sf (work + 48) = s0.getReg .x21 ∧ rdW sf (work + 56) = s0.getReg .x22 ∧
      rdW sf (work + 64) = s0.getReg .x23 ∧ rdW sf (work + 72) = s0.getReg .x24 ∧
      rdW sf (work + 80) = s0.getReg .x25 ∧ rdW sf (work + 88) = s0.getReg .x26 ∧
      rdW sf (work + 96) = s0.getReg .x27 ∧
      (∀ t < q, rdW sf (bestXOut + 8 * t) = BitVec.ofInt 64 (if t = 0 then 1 else 0)) ∧
      getS sf (work + OFF_E_BREM) 14 = fpRem0 (D a) ∧
      getS sf (enumRemAddr work q) 14 = fpRem0 (D a) ∧
      rdW sf (enumNzAddr work (q - 1)) = 0#64 := by
  have hw_lt := hmem.hwork_ok.lt_pow64
  have hq1 := hmem.hq1
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12⟩ :=
    run_fpEnum_prologue hslice hmem hpc hra hx10 hx11 hx12 hx13 hx14 hx15
  have hDa1 : getS s1 (enumDAddr dBase a) 14 = D a := by
    have h0 := hD_mem 0 (by eomega); rw [Nat.add_zero] at h0
    have hdisj := hmem.hdisj_wd 0 (by eomega); rw [Nat.add_zero] at hdisj
    have hok := hmem.hd_ok 0 (by eomega); rw [Nat.add_zero] at hok
    rw [hmem1.getS_eq hok.lt_pow64 (by rcases hdisj with h | h <;> eomega), h0]
  obtain ⟨s2, r2, hpc2, hregs2, hmem2, hbx2, htOne2, hprod2⟩ :=
    run_fpEnum_init_a hslice hB hmy hmem hDa_pos hpc1 hregs1 hDa1
  obtain ⟨s3, r3, hpc3, hregs3, hx22_3, hmem3, hrem0_3, hbrem3, hremq3, hnz3⟩ :=
    run_fpEnum_init_b hslice hB hmy hmem hDa_pos hrem0_lt hpc2 hregs2 htOne2 hprod2
  have hmem_all : MemExcept s0 s3 (EnumAllMod bestXOut q work) := by
    have h1 : MemExcept s0 s1 (EnumAllMod bestXOut q work) :=
      MemExcept.of_memOnlyIn hmem1 fun a h1 h2 => Or.inl ⟨by eomega, by eomega⟩
    have h2 : MemExcept s1 s2 (EnumAllMod bestXOut q work) := hmem2.mono fun addr h => by
      dsimp only [InRange] at h
      rcases h with h | h | h
      · exact Or.inr h
      · exact Or.inl ⟨by eomega, by eomega⟩
      · exact Or.inl ⟨by eomega, by eomega⟩
    have h3 : MemExcept s2 s3 (EnumAllMod bestXOut q work) := hmem3.mono fun addr h => by
      dsimp only [InRange] at h
      rcases h with h | h | h <;> exact Or.inl ⟨by eomega, by eomega⟩
    exact (h1.trans h2).trans h3
  have hsave_eq : ∀ off < 104, rdW s3 (work + off) = rdW s1 (work + off) := fun off hoff => by
    rw [hmem3 _ (by eomega) (by dsimp only [InRange]; eomega),
        hmem2 _ (by eomega) (by dsimp only [InRange]; rcases hmem.hdisj_bw with h | h <;> eomega)]
  have htOne3 : getU s3 (work + OFF_E_TONE) 14 = 1 := by
    rw [← htOne2]; exact hmem3.getU_eq (by eomega) (fun j hj h => by
      dsimp only [InRange] at h
      rcases h with h | h | h <;> eomega)
  have hbx3 : ∀ t < q, rdW s3 (bestXOut + 8 * t) = BitVec.ofInt 64 (if t = 0 then 1 else 0) := fun t ht => by
    rw [hmem3 _ (by have := hmem.hbest_ok.lt_pow64; eomega) (by
      dsimp only [InRange]
      rcases hmem.hdisj_bw with h | h <;> eomega), hbx2 t ht]
  have hD3 : ∀ j < q, getS s3 (enumDAddr dBase (a + j)) 14 = D (a + j) := fun j hj => by
    rw [hmem_all.getS_eq (hmem.hd_ok j hj).lt_pow64 (fun l hl h => by
      unfold EnumAllMod InRange at h
      rcases hmem.hdisj_wd j hj with h1 | h1 <;> rcases hmem.hdisj_bd j hj with h2 | h2 <;>
        rcases h with h | h <;> eomega), hD_mem j hj]
  have hMU3 : ∀ i < q, ∀ j < i, getS s3 (enumMuAddr muBase (a + i) (a + j)) 7 = MU (a + i) (a + j) := fun i hi j hij => by
    rw [hmem_all.getS_eq (hmem.hmu_ok i hi j hij).lt_pow64 (fun l hl h => by
      unfold EnumAllMod InRange at h
      rcases hmem.hdisj_wmu i hi j hij with h1 | h1 <;> rcases hmem.hdisj_bmu i hi j hij with h2 | h2 <;>
        rcases h with h | h <;> eomega), hMU_mem i hi j hij]
  refine ⟨s3, ((r1.thenDo r2).thenDo r3).mono (by unfold cyEnInit; eomega) (by unfold cyEnInit; eomega),
    hpc3, hregs3, hx22_3, hmem_all, ⟨fun _ _ => rfl, htOne3, hrem0_3, hD3, hMU3⟩,
    (hsave_eq 0 (by decide)).trans hs0, (hsave_eq 8 (by decide)).trans hs1,
    (hsave_eq 16 (by decide)).trans hs2, (hsave_eq 24 (by decide)).trans hs3,
    (hsave_eq 32 (by decide)).trans hs4, (hsave_eq 40 (by decide)).trans hs5,
    (hsave_eq 48 (by decide)).trans hs6, (hsave_eq 56 (by decide)).trans hs7,
    (hsave_eq 64 (by decide)).trans hs8, (hsave_eq 72 (by decide)).trans hs9,
    (hsave_eq 80 (by decide)).trans hs10, (hsave_eq 88 (by decide)).trans hs11,
    (hsave_eq 96 (by decide)).trans hs12, hbx3, hbrem3, hremq3, hnz3⟩

-- =====================================================================
-- Section 2: Combined Fresh Pair & Level Loops (`run_en_leaf_loop`, `run_en_int_loop`)
-- =====================================================================

private theorem fpTailRho_le_fpRho {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a s q : Nat}
    {x : Nat → Int} (hD : ∀ j < q, 0 < D (a + j)) :
    fpTailRho P MU D a s q x ≤ fpRho P MU D a q x := by
  unfold fpRho fpTailRho
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => Finset.mem_Ico.mpr ⟨Nat.zero_le j, (Finset.mem_Ico.mp hj).2⟩)
    (fun j hj _ => fpTerm_nonneg (hD j (Finset.mem_Ico.mp hj).2))

/-- Combined `en_fresh` (`78..180` -> `LBL_EN_TRY`) for any level `r < q`. -/
private theorem run_en_fresh_pair {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work r : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {aBound : Nat → Nat}
    {x_suf bestX0 : Nat → Int} {rem bestRem0 : Int} {s0 s : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (harith : FPEnumArithOk MU D a q aBound) (hr : r < q)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho 384 MU D a (r + 1) q x_suf)
    (hpc : s.pc = pcAt (myBase + LBL_EN_FRESH))
    (hregs : EnumRegs muBase dBase a q bestXOut work s)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hst : EnumStatic muBase dBase a q work MU D s0 s)
    (hnz : rdW s (enumNzAddr work r) = BitVec.ofNat 64 (if ∃ t, r < t ∧ t < q ∧ x_suf t ≠ 0 then 1 else 0))
    (hrem_mem : getS s (enumRemAddr work (r + 1)) 14 = rem)
    (hx_u : ∀ u, r < u → u < q → rdW s (enumXAddr work u) = BitVec.ofInt 64 (x_suf u))
    (hbr : getS s (work + OFF_E_BREM) 14 = bestRem0)
    (hbx : ∀ t < q, rdW s (bestXOut + 8 * t) = BitVec.ofInt 64 (bestX0 t)) :
    let sj := fpSj MU a r q x_suf
    ∃ s2 : State, GuardedRunsLe regions image s s2 (cyEnFresh q) (cyEnFresh q) ∧
      s2.pc = pcAt (myBase + LBL_EN_TRY) ∧
      EnumRegs muBase dBase a q bestXOut work s2 ∧
      s2.getReg .x22 = BitVec.ofNat 64 r ∧
      MemExcept s s2 (EnumDfsMod bestXOut q work r) ∧
      EnumStatic muBase dBase a q work MU D s0 s2 ∧
      rdW s2 (enumXAddr work r) = BitVec.ofInt 64 (fpLo 384 (D (a + r)) rem sj) ∧
      rdW s2 (enumHiAddr work r) = BitVec.ofInt 64 (fpHi 384 (D (a + r)) rem sj) ∧
      rdW s2 (enumNzAddr work r) = BitVec.ofNat 64 (if ∃ t, r < t ∧ t < q ∧ x_suf t ≠ 0 then 1 else 0) ∧
      getS s2 (enumSjAddr work r) 14 = sj ∧
      getS s2 (enumRemAddr work (r + 1)) 14 = rem ∧
      (∀ u, r < u → u < q → rdW s2 (enumXAddr work u) = BitVec.ofInt 64 (x_suf u)) ∧
      getS s2 (work + OFF_E_BREM) 14 = bestRem0 ∧
      (∀ t < q, rdW s2 (bestXOut + 8 * t) = BitVec.ofInt 64 (bestX0 t)) := by
  have hw_lt := hmem.hwork_ok.lt_pow64
  have hq28 := hmem.hq28
  have htail := harith.htail_ok r hr x_suf rem hrem_pos hrem_eq
  have hrem_le : rem ≤ fpRem0 (D a) := by
    have hnn := fpTailRho_nonneg (P := 384) (MU := MU) (D := D) (a := a) (r := r + 1) (q := q)
      (fun j _ hj => harith.hD_pos j hj) x_suf
    linarith only [hrem_eq, hnn]
  have hq128 := harith.hq128_lt r hr rem hrem_pos hrem_le
  obtain ⟨s1, r1, hpc1, hregs1, hx22_1, hx27_1, hmem1, hsj1⟩ :=
    run_fpEnum_fresh_sj hslice hB hmy hmem hr htail.1 htail.2.1 hpc hregs hx22 hst hx_u
  have hmem1_dfs : MemExcept s s1 (EnumDfsMod bestXOut q work r) :=
    hmem1.mono fun addr h => by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; eomega, by unfold InRange at h; eomega⟩))))))
  have hst1 := enumStatic_of_dfsMod hmem hr hst hmem1_dfs
  have hrem1 : getS s1 (enumRemAddr work (r + 1)) 14 = rem := by
    rw [(enumDfsMod_preserves_parent hmem hr hmem1_dfs).2.2.2.1 (r + 1) (by eomega) (by eomega), hrem_mem]
  obtain ⟨s2, r2, hpc2, hregs2, hx22_2, hmem2, hhi2, hlo2⟩ :=
    run_fpEnum_fresh_iv hslice hB hmy hmem hr (harith.hD_pos r hr) hrem_pos hq128.1 hq128.2
      htail.2.2.1 htail.2.2.2.1.1 htail.2.2.2.1.2 hpc1 hregs1 hx22_1 hx27_1 hst1 hrem1 hsj1
  have hmem2_dfs : MemExcept s1 s2 (EnumDfsMod bestXOut q work r) :=
    hmem2.mono fun addr h => by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by eomega, by eomega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by eomega, by eomega⟩)))
  have hmem_all : MemExcept s s2 (EnumDfsMod bestXOut q work r) := hmem1_dfs.trans hmem2_dfs
  have hpar := enumDfsMod_preserves_parent hmem hr hmem_all
  have hsj2 : getS s2 (enumSjAddr work r) 14 = fpSj MU a r q x_suf := by
    rw [← hsj1]; exact hmem2.getS_eq (by eomega) (fun l hl h => by
      dsimp only [EnumScratchMod, InRange] at h
      rcases h with (h | h) | h | h <;> eomega)
  have hbr2 : getS s2 (work + OFF_E_BREM) 14 = bestRem0 := by
    have hbr1 : getS s1 (work + OFF_E_BREM) 14 = bestRem0 := by
      rw [← hbr]; exact hmem1.getS_eq (by eomega) (fun l hl h => by
        dsimp only [EnumScratchMod, InRange] at h
        rcases h with (h | h) | h <;> eomega)
    rw [← hbr1]; exact hmem2.getS_eq (by eomega) (fun l hl h => by
      dsimp only [EnumScratchMod, InRange] at h
      rcases h with (h | h) | h | h <;> eomega)
  have hbx2 : ∀ t < q, rdW s2 (bestXOut + 8 * t) = BitVec.ofInt 64 (bestX0 t) := fun t ht => by
    have hlt := hmem.hbest_ok.lt_pow64
    rw [hmem2 _ (by eomega) (by
          dsimp only [EnumScratchMod, InRange]
          rcases hmem.hdisj_bw with h | h <;> eomega),
        hmem1 _ (by eomega) (by
          dsimp only [EnumScratchMod, InRange]
          rcases hmem.hdisj_bw with h | h <;> eomega), hbx t ht]
  exact ⟨s2, (r1.thenDo r2).mono (by unfold cyEnFresh; eomega) (by unfold cyEnFresh; eomega),
    hpc2, hregs2, hx22_2, hmem_all, enumStatic_of_dfsMod hmem hr hst hmem_all,
    hlo2, hhi2, (hpar.2.2.1 r le_rfl hr).trans hnz, hsj2,
    (hpar.2.2.2.1 (r + 1) (by eomega) (by eomega)).trans hrem_mem,
    fun u h1 h2 => (hpar.1 u h1 h2).trans (hx_u u h1 h2), hbr2, hbx2⟩

/-- Per-candidate cycle cost at internal level `j + 1`. -/
noncomputable def intIterCost (D : Nat → Int) (a q j : Nat) (aBound : Nat → Nat)
    (sj rem t : Int) : Nat :=
  cyEnTryFailCost +
    if 1 ≤ rem - fpTerm 384 (D (a + (j + 1))) sj t then
      cyEnTryInt + fpDfsBound aBound q j
        (fpPadRem 384 D a (j + 1) (rem - fpTerm 384 (D (a + (j + 1))) sj t) / fpRTop 384 D a q)
    else 0

/-- Level-0 loop (`r = 0`) from `cur` through `hi`, finishing via `en_up`. -/
private theorem run_en_leaf_loop {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {aBound : Nat → Nat}
    {x_suf : Nat → Int} {rem sj : Int} {s0 : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (harith : FPEnumArithOk MU D a q aBound)
    (hrem_pos : 0 < rem)
    (hrem_eq : rem = fpRem0 (D a) - fpTailRho 384 MU D a 1 q x_suf)
    (hsj_eq : sj = fpSj MU a 0 q x_suf) :
    ∀ (n : Nat) (cur : Int) (s : State) (bestRem0 : Int) (bestX0 : Nat → Int),
      fpLo 384 (D (a + 0)) rem sj ≤ cur →
      cur ≤ fpHi 384 (D (a + 0)) rem sj + 1 →
      (fpHi 384 (D (a + 0)) rem sj + 1 - cur).toNat = n →
      BestInv MU D a q bestRem0 bestX0 →
      s.pc = pcAt (myBase + LBL_EN_TRY) →
      EnumRegs muBase dBase a q bestXOut work s →
      s.getReg .x22 = BitVec.ofNat 64 0 →
      EnumStatic muBase dBase a q work MU D s0 s →
      rdW s (enumXAddr work 0) = BitVec.ofInt 64 cur →
      rdW s (enumHiAddr work 0) = BitVec.ofInt 64 (fpHi 384 (D (a + 0)) rem sj) →
      rdW s (enumNzAddr work 0) = BitVec.ofNat 64 (if ∃ t, 0 < t ∧ t < q ∧ x_suf t ≠ 0 then 1 else 0) →
      getS s (enumSjAddr work 0) 14 = sj →
      getS s (enumRemAddr work 1) 14 = rem →
      (∀ u, 0 < u → u < q → rdW s (enumXAddr work u) = BitVec.ofInt 64 (x_suf u)) →
      getS s (work + OFF_E_BREM) 14 = bestRem0 →
      (∀ t < q, rdW s (bestXOut + 8 * t) = BitVec.ofInt 64 (bestX0 t)) →
      ∃ (sf : State) (bestRem1 : Int) (bestX1 : Nat → Int),
        GuardedRunsLe regions image s sf (n * cyEnTryLeaf q + cyEnTailUp) (n * cyEnTryLeaf q + cyEnTailUp) ∧
        EnumRegs muBase dBase a q bestXOut work sf ∧
        sf.getReg .x22 = BitVec.ofNat 64 1 ∧
        MemExcept s sf (EnumDfsMod bestXOut q work 0) ∧
        (1 < q → sf.pc = pcAt (myBase + LBL_EN_NEXT)) ∧
        (1 = q → sf.pc = pcAt (myBase + LBL_EN_EPI)) ∧
        getS sf (work + OFF_E_BREM) 14 = bestRem1 ∧
        (∀ t < q, rdW sf (bestXOut + 8 * t) = BitVec.ofInt 64 (bestX1 t)) ∧
        BestInv MU D a q bestRem1 bestX1 ∧
        bestRem1 ≤ bestRem0 ∧
        (∀ y : Nat → Int, (∀ u, 0 < u → u < q → y u = x_suf u) →
          cur ≤ y 0 → y 0 ≤ fpHi 384 (D (a + 0)) rem sj →
          (∃ t < q, y t ≠ 0) → fpRho 384 MU D a q y < fpRem0 (D a) →
          bestRem1 ≤ fpRho 384 MU D a q y) := by
  have hq0 : 0 < q := hmem.hq1
  have hq28 := hmem.hq28
  have hw_lt := hmem.hwork_ok.lt_pow64
  have htail := harith.htail_ok 0 hq0 x_suf rem hrem_pos hrem_eq
  have hlo_hi_bnd := htail.2.2.2.1
  have hlo_le : fpLo 384 (D (a + 0)) rem sj ≤ fpHi 384 (D (a + 0)) rem sj := fpLo_le_fpHi
  have hrem_lt : rem < (2 : Int) ^ 895 := by
    have hnn := fpTailRho_nonneg (P := 384) (MU := MU) (D := D) (a := a) (r := 1) (q := q)
      (fun j _ hj => harith.hD_pos j hj) x_suf
    exact lt_of_le_of_lt (by rw [hrem_eq]; exact sub_le_self _ hnn) harith.hrem0_lt
  intro n
  induction n with
  | zero =>
    intro cur s bestRem0 bestX0 hlo_cur hcur_hi hlen hbest0 hpc hregs hx22 hst hxr hhi hnz hsj hrem hx_u hbr hbx
    have hgt : fpHi 384 (D (a + 0)) rem sj < cur := by omega
    have hlo62 : -(2 ^ 62 : Int) ≤ fpLo 384 (D (a + 0)) rem sj := by rw [hsj_eq]; exact hlo_hi_bnd.1
    have hhi62 : fpHi 384 (D (a + 0)) rem sj + 1 < (2 : Int) ^ 62 := by rw [hsj_eq]; exact hlo_hi_bnd.2
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx22_1⟩ :=
      run_fpEnum_try_exit hslice hmem hq0 (by omega) (by omega) (by omega) (by omega) hgt hpc hregs hx22 hxr hhi
    obtain ⟨sf, r2, hm2, hregsf, hx22_f, hlt_f, heq_f⟩ :=
      run_fpEnum_up hslice hmem hq0 hpc1 hregs1 hx22_1
    have hmf : sf.mem = s.mem := hm2.trans hm1
    refine ⟨sf, bestRem0, bestX0, (r1.thenDo r2).mono (by unfold cyEnTailUp; omega) (by unfold cyEnTailUp; omega),
      hregsf, hx22_f, MemExcept.of_mem_eq hmf _, hlt_f, heq_f,
      by rw [← hbr]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf],
      fun t ht => by rw [show rdW sf _ = rdW s _ by unfold rdW MachineState.getMem; rw [hmf], hbx t ht],
      hbest0, le_rfl, fun _ _ h1 h2 _ _ => (by omega)⟩
  | succ n' ih =>
    intro cur s bestRem0 bestX0 hlo_cur hcur_hi hlen hbest0 hpc hregs hx22 hst hxr hhi hnz hsj hrem hx_u hbr hbx
    have hle : cur ≤ fpHi 384 (D (a + 0)) rem sj := by omega
    have hlo62 : -(2 ^ 62 : Int) ≤ fpLo 384 (D (a + 0)) rem sj := by rw [hsj_eq]; exact hlo_hi_bnd.1
    have hhi62 : fpHi 384 (D (a + 0)) rem sj + 1 < (2 : Int) ^ 62 := by rw [hsj_eq]; exact hlo_hi_bnd.2
    have hbnd := htail.2.2.2.2 cur (by rw [← hsj_eq]; exact hlo_cur) (by rw [← hsj_eq]; exact hle)
    rw [← hsj_eq] at hbnd
    obtain ⟨s1, r1, hregs1, hmem1, hrem1, hcase_pr, hcase_lf, _⟩ :=
      run_fpEnum_try_body hslice hB hmy hmem hq0 (harith.hD_pos 0 hq0) hrem_pos hrem_lt
        (by omega) (by omega) (by omega) (by omega) hle hbnd hpc hregs hx22 hst hxr hhi hsj hrem hnz
    have hmem1_dfs : MemExcept s s1 (EnumDfsMod bestXOut q work 0) :=
      hmem1.mono fun addr h => by
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold InRange enumRemAddr at h; omega, by unfold InRange enumRemAddr at h; omega⟩))))))
        · exact (Nat.lt_irrefl 0 h.1).elim
    let x_cur : Nat → Int := fun t => if t = 0 then cur else x_suf t
    have hrho_cur : fpRho 384 MU D a q x_cur =
        fpTerm 384 (D (a + 0)) sj cur + fpTailRho 384 MU D a 1 q x_suf := by
      unfold fpRho
      rw [fpTailRho_split hq0, hsj_eq,
          fpSj_congr_suffix (x := x_cur) (y := x_suf) (fun u hu1 _ => by simp only [x_cur, Nat.ne_of_gt hu1, ↓reduceIte]),
          fpTailRho_congr_suffix (x := x_cur) (y := x_suf) (fun u hu1 _ => by simp only [x_cur, Nat.ne_of_gt hu1, ↓reduceIte])]
      simp only [x_cur, ↓reduceIte]
    have hremNew_eq : rem - fpTerm 384 (D (a + 0)) sj cur = fpRem0 (D a) - fpRho 384 MU D a q x_cur := by
      rw [hrem_eq, hrho_cur]; ring
    -- Advance to LBL_EN_NEXT keeping tight MemExcept (preserves xArr[0], hiArr[0], nzArr[0], sjArr[0], remArr[1])
    have hstep_mid : ∃ (s2 : State) (bRem1 : Int) (bX1 : Nat → Int),
        GuardedRunsLe regions image s1 s2 (cyEnLeaf q) (cyEnLeaf q) ∧
        s2.pc = pcAt (myBase + LBL_EN_NEXT) ∧
        EnumRegs muBase dBase a q bestXOut work s2 ∧
        s2.getReg .x22 = BitVec.ofNat 64 0 ∧
        MemExcept s1 s2 (fun addr => EnumScratchMod work addr ∨
          InRange addr (work + OFF_E_BREM) (work + OFF_E_T0) ∨
          InRange addr bestXOut (bestXOut + 8 * q)) ∧
        getS s2 (work + OFF_E_BREM) 14 = bRem1 ∧
        (∀ t < q, rdW s2 (bestXOut + 8 * t) = BitVec.ofInt 64 (bX1 t)) ∧
        BestInv MU D a q bRem1 bX1 ∧ bRem1 ≤ bestRem0 ∧
        ((∃ t < q, x_cur t ≠ 0) → fpRho 384 MU D a q x_cur < fpRem0 (D a) → bRem1 ≤ fpRho 384 MU D a q x_cur) := by
      have hbr1 : getS s1 (work + OFF_E_BREM) 14 = bestRem0 := by
        rw [← hbr]; exact hmem1.getS_eq (by omega) (fun j hj h => by
          dsimp only [EnumScratchMod, InRange, enumRemAddr, enumNzAddr] at h
          rcases h with (h | h) | h | h <;> omega)
      have hbx1 : ∀ t < q, rdW s1 (bestXOut + 8 * t) = BitVec.ofInt 64 (bestX0 t) := fun t ht => by
        have hblt := hmem.hbest_ok.lt_pow64
        have hbw := hmem.hdisj_bw
        rw [hmem1 _ (by omega) (by
          dsimp only [EnumScratchMod, InRange, enumRemAddr, enumNzAddr]
          rcases hbw with h | h <;> omega), hbx t ht]
      by_cases hpr : rem - fpTerm 384 (D (a + 0)) sj cur < 1
      · obtain ⟨hpc_n, hx22_n⟩ := hcase_pr hpr
        exact ⟨s1, bestRem0, bestX0, (GuardedRunsLe.zero regions image s1).mono (by omega) (by omega),
          hpc_n, hregs1, hx22_n, MemExcept.refl s1 _, hbr1, hbx1, hbest0, le_rfl,
          fun _ hlt => by
            have h1 : 1 ≤ rem - fpTerm 384 (D (a + 0)) sj cur := by
              rw [hremNew_eq]; exact Int.sub_pos.mpr hlt
            exact absurd h1 (Int.not_le.mpr hpr)⟩
      · have hge1 : 1 ≤ rem - fpTerm 384 (D (a + 0)) sj cur := Int.not_lt.mp hpr
        obtain ⟨hpc_l, hx22_l, hx26_l⟩ := hcase_lf hge1 rfl
        have hst1 := enumStatic_of_dfsMod hmem hq0 hst hmem1_dfs
        have hnz1 : rdW s1 (enumNzAddr work 0) = BitVec.ofNat 64 (if ∃ t, 0 < t ∧ t < q ∧ x_cur t ≠ 0 then 1 else 0) := by
          have hiff : (∃ t, 0 < t ∧ t < q ∧ x_cur t ≠ 0) ↔ (∃ t, 0 < t ∧ t < q ∧ x_suf t ≠ 0) :=
            ⟨fun ⟨t, h1, h2, h3⟩ => ⟨t, h1, h2, by simpa only [x_cur, Nat.ne_of_gt h1, ↓reduceIte] using h3⟩,
             fun ⟨t, h1, h2, h3⟩ => ⟨t, h1, h2, by simpa only [x_cur, Nat.ne_of_gt h1, ↓reduceIte] using h3⟩⟩
          rw [(enumDfsMod_preserves_parent hmem hq0 hmem1_dfs).2.2.1 0 le_rfl hq0, hnz]
          by_cases h : ∃ t, 0 < t ∧ t < q ∧ x_suf t ≠ 0
          · simp only [h, hiff.mpr h, ↓reduceIte]
          · simp only [h, show ¬(∃ t, 0 < t ∧ t < q ∧ x_cur t ≠ 0) from fun h' => h (hiff.mp h'), ↓reduceIte]
        have hx1 : ∀ t < q, rdW s1 (enumXAddr work t) = BitVec.ofInt 64 (x_cur t) := fun t ht => by
          rw [hmem1 _ (by unfold enumXAddr; omega) (by
            unfold EnumScratchMod InRange enumXAddr enumRemAddr enumNzAddr; omega)]
          by_cases ht0 : t = 0
          · subst ht0; simpa only [x_cur, ↓reduceIte] using hxr
          · simpa only [x_cur, ht0, ↓reduceIte] using hx_u t (Nat.pos_of_ne_zero ht0) ht
        obtain ⟨s2, bRem1, bX1, r2, hpc2, hregs2, hx22_2, hmem2, hbr2, hbx2, hbInv1, hble1, hmin1⟩ :=
          run_fpEnum_leaf hslice hB hmy hmem harith.hD_pos harith.hrem0_lt
            (by dsimp only [x_cur]; simp only [↓reduceIte]; omega)
            (by dsimp only [x_cur]; simp only [↓reduceIte]; omega)
            (hremNew_eq ▸ hge1) hbest0
            hpc_l hregs1 hx22_l (by simpa only [x_cur, ↓reduceIte] using hx26_l) hst1 hnz1
            (hrem1.trans hremNew_eq) hx1 hbr1 hbx1
        exact ⟨s2, bRem1, bX1, r2, hpc2, hregs2, hx22_2, hmem2, hbr2, hbx2, hbInv1, hble1, fun hnz' _ => hmin1 hnz'⟩
    obtain ⟨s2, bRem1, bX1, r2, hpc2, hregs2, hx22_2, hmem2, hbr2, hbx2, hbInv1, hble1, hmin1⟩ := hstep_mid
    have hmem2_dfs : MemExcept s1 s2 (EnumDfsMod bestXOut q work 0) :=
      hmem2.mono fun addr h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))
    have hxr2 : rdW s2 (enumXAddr work 0) = BitVec.ofInt 64 cur := by
      have hbw := hmem.hdisj_bw
      rw [hmem2 _ (by unfold enumXAddr; omega) (by
            unfold EnumScratchMod InRange enumXAddr
            rcases hbw with h | h <;> omega),
          hmem1 _ (by unfold enumXAddr; omega) (by
            unfold EnumScratchMod InRange enumXAddr enumRemAddr enumNzAddr; omega), hxr]
    obtain ⟨s3, r3, hpc3, hregs3, hx22_3, hmem3, hxr3⟩ :=
      run_fpEnum_next hslice hmem hq0 (by omega) (by omega) hpc2 hregs2 hx22_2 hxr2
    have hmem3_dfs : MemExcept s2 s3 (EnumDfsMod bestXOut q work 0) :=
      hmem3.mono fun addr h => Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold enumXAddr at h; omega, by unfold enumXAddr at h; omega⟩)))
    have hmem_s_s3 : MemExcept s s3 (EnumDfsMod bestXOut q work 0) := (hmem1_dfs.trans hmem2_dfs).trans hmem3_dfs
    have hst3 := enumStatic_of_dfsMod hmem hq0 hst hmem_s_s3
    have hpar3 := enumDfsMod_preserves_parent hmem hq0 hmem_s_s3
    have hhi3 : rdW s3 (enumHiAddr work 0) = BitVec.ofInt 64 (fpHi 384 (D (a + 0)) rem sj) := by
      have hbw := hmem.hdisj_bw
      rw [hmem3 _ (by unfold enumHiAddr; omega) (by unfold enumHiAddr enumXAddr; omega),
          hmem2 _ (by unfold enumHiAddr; omega) (by
            unfold EnumScratchMod InRange enumHiAddr
            rcases hbw with h | h <;> omega),
          hmem1 _ (by unfold enumHiAddr; omega) (by
            unfold EnumScratchMod InRange enumHiAddr enumRemAddr enumNzAddr; omega), hhi]
    have hsj3 : getS s3 (enumSjAddr work 0) 14 = sj := by
      have hbw := hmem.hdisj_bw
      rw [← hsj]; exact hmem3.getS_eq (by unfold enumSjAddr; omega) (fun l hl h => by unfold enumSjAddr enumXAddr at h; omega) |>.trans
        ((hmem2.getS_eq (by unfold enumSjAddr; omega) (fun l hl h => by
          dsimp only [EnumScratchMod, InRange, enumSjAddr] at h
          rcases hbw with hbw | hbw <;> rcases h with (h | h) | h | h <;> omega)).trans
        (hmem1.getS_eq (by unfold enumSjAddr; omega) (fun l hl h => by
          dsimp only [EnumScratchMod, InRange, enumSjAddr, enumRemAddr, enumNzAddr] at h
          rcases h with (h | h) | h | h <;> omega)))
    have hbr3 : getS s3 (work + OFF_E_BREM) 14 = bRem1 := by
      rw [← hbr2]; exact hmem3.getS_eq (by omega) (fun l hl h => by unfold enumXAddr at h; omega)
    have hbx3 : ∀ t < q, rdW s3 (bestXOut + 8 * t) = BitVec.ofInt 64 (bX1 t) := fun t ht => by
      have hblt := hmem.hbest_ok.lt_pow64
      have hbw := hmem.hdisj_bw
      rw [hmem3 _ (by omega) (by unfold enumXAddr; rcases hbw with h | h <;> omega), hbx2 t ht]
    have hlen' : (fpHi 384 (D (a + 0)) rem sj + 1 - (cur + 1)).toNat = n' := by
      have hsub : fpHi 384 (D (a + 0)) rem sj + 1 - cur = (fpHi 384 (D (a + 0)) rem sj + 1 - (cur + 1)) + 1 := by ring
      have hnn : 0 ≤ fpHi 384 (D (a + 0)) rem sj + 1 - (cur + 1) := Int.sub_nonneg.mpr (Int.add_le_add_right hle 1)
      rw [hsub, Int.toNat_add hnn (by decide)] at hlen
      exact Nat.succ.inj hlen
    obtain ⟨sf, bRem2, bX2, r_ih, hregsf, hx22_f, hmem_ih, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2, hmin2⟩ :=
      ih (cur + 1) s3 bRem1 bX1 (Int.le_trans hlo_cur (Int.le_add_of_nonneg_right (by decide)))
        (Int.add_le_add_right hle 1) hlen' hbInv1 hpc3 hregs3 hx22_3 hst3
        hxr3 hhi3 ((hpar3.2.2.1 0 le_rfl hq0).trans hnz) hsj3
        ((hpar3.2.2.2.1 1 (by omega) (by omega)).trans hrem)
        (fun u hu1 hu2 => (hpar3.1 u hu1 hu2).trans (hx_u u hu1 hu2)) hbr3 hbx3
    have hcy_it : (if rem - fpTerm 384 (D (a + 0)) sj cur < 1 then cyEnTryFail else cyEnTryPass) +
        cyEnLeaf q + cyEnNext ≤ cyEnTryLeaf q := by
      by_cases h : rem - fpTerm 384 (D (a + 0)) sj cur < 1
      · simp only [h, ↓reduceIte]; unfold cyEnTryLeaf cyEnTryFail cyEnTryPass; omega
      · simp only [h, ↓reduceIte]; unfold cyEnTryLeaf cyEnTryPass; omega
    have hcy_tot : ((if rem - fpTerm 384 (D (a + 0)) sj cur < 1 then cyEnTryFail else cyEnTryPass) +
        cyEnLeaf q + cyEnNext) + (n' * cyEnTryLeaf q + cyEnTailUp) ≤ (n' + 1) * cyEnTryLeaf q + cyEnTailUp :=
      Nat.le_trans (Nat.add_le_add_right hcy_it _) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    refine ⟨sf, bRem2, bX2, (((r1.thenDo r2).thenDo r3).thenDo r_ih).mono hcy_tot hcy_tot,
      hregsf, hx22_f, hmem_s_s3.trans hmem_ih, hlt_f, heq_f, hbrf, hbxf, hbInv2, le_trans hble2 hble1, ?_⟩
    intro y hy_u hy0_lo hy0_hi hy_nz hy_tree
    by_cases hy0_eq : y 0 = cur
    · have hy_eq : ∀ t < q, y t = x_cur t := fun t ht => by
        by_cases ht0 : t = 0
        · subst ht0; simpa only [x_cur, ↓reduceIte] using hy0_eq
        · simpa only [x_cur, ht0, ↓reduceIte] using hy_u t (Nat.pos_of_ne_zero ht0) ht
      have hrho_eq : fpRho 384 MU D a q y = fpRho 384 MU D a q x_cur :=
        fpTailRho_congr_suffix fun t _ ht => hy_eq t ht
      have hnz_cur : ∃ t < q, x_cur t ≠ 0 := by
        obtain ⟨t, ht, hne⟩ := hy_nz; exact ⟨t, ht, by rw [← hy_eq t ht]; exact hne⟩
      rw [hrho_eq] at hy_tree ⊢
      exact le_trans hble2 (hmin1 hnz_cur hy_tree)
    · exact hmin2 y hy_u (Int.add_one_le_iff.mpr (lt_of_le_of_ne hy0_lo (Ne.symm hy0_eq))) hy0_hi hy_nz hy_tree

/-- Internal level-(j+1) loop from `cur` through `hi`, invoking child DFS oracle `ih_dfs`. -/
private theorem run_en_int_loop {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work j : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {aBound : Nat → Nat}
    {x_suf : Nat → Int} {rem sj : Int} {s0 : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (harith : FPEnumArithOk MU D a q aBound) (hj : j + 1 < q)
    (hrem_pos : 0 < rem)
    (hrem_eq : rem = fpRem0 (D a) - fpTailRho 384 MU D a (j + 2) q x_suf)
    (hsj_eq : sj = fpSj MU a (j + 1) q x_suf)
    (ih_dfs : ∀ (x_c bestX0 : Nat → Int) (rem_c bestRem0 : Int) (s : State),
      0 < rem_c →
      rem_c = fpRem0 (D a) - fpTailRho 384 MU D a (j + 1) q x_c →
      BestInv MU D a q bestRem0 bestX0 →
      s.pc = pcAt (myBase + LBL_EN_FRESH) →
      EnumRegs muBase dBase a q bestXOut work s →
      s.getReg .x22 = BitVec.ofNat 64 j →
      EnumStatic muBase dBase a q work MU D s0 s →
      rdW s (enumNzAddr work j) = BitVec.ofNat 64 (if ∃ t, j < t ∧ t < q ∧ x_c t ≠ 0 then 1 else 0) →
      getS s (enumRemAddr work (j + 1)) 14 = rem_c →
      (∀ u, j < u → u < q → rdW s (enumXAddr work u) = BitVec.ofInt 64 (x_c u)) →
      getS s (work + OFF_E_BREM) 14 = bestRem0 →
      (∀ t < q, rdW s (bestXOut + 8 * t) = BitVec.ofInt 64 (bestX0 t)) →
      ∃ (sf : State) (bestRem1 : Int) (bestX1 : Nat → Int),
        GuardedRunsLe regions image s sf
          (fpDfsBound aBound q j (fpPadRem 384 D a (j + 1) rem_c / fpRTop 384 D a q))
          (fpDfsBound aBound q j (fpPadRem 384 D a (j + 1) rem_c / fpRTop 384 D a q)) ∧
        EnumRegs muBase dBase a q bestXOut work sf ∧
        sf.getReg .x22 = BitVec.ofNat 64 (j + 1) ∧
        MemExcept s sf (EnumDfsMod bestXOut q work j) ∧
        (j + 1 < q → sf.pc = pcAt (myBase + LBL_EN_NEXT)) ∧
        (j + 1 = q → sf.pc = pcAt (myBase + LBL_EN_EPI)) ∧
        getS sf (work + OFF_E_BREM) 14 = bestRem1 ∧
        (∀ t < q, rdW sf (bestXOut + 8 * t) = BitVec.ofInt 64 (bestX1 t)) ∧
        BestInv MU D a q bestRem1 bestX1 ∧ bestRem1 ≤ bestRem0 ∧
        (∀ y : Nat → Int, (∀ u, j < u → u < q → y u = x_c u) →
          (∃ t < q, y t ≠ 0) → fpRho 384 MU D a q y < fpRem0 (D a) →
          bestRem1 ≤ fpRho 384 MU D a q y)) :
    ∀ (n : Nat) (cur : Int) (s : State) (bestRem0 : Int) (bestX0 : Nat → Int),
      fpLo 384 (D (a + (j + 1))) rem sj ≤ cur →
      cur ≤ fpHi 384 (D (a + (j + 1))) rem sj + 1 →
      (fpHi 384 (D (a + (j + 1))) rem sj + 1 - cur).toNat = n →
      BestInv MU D a q bestRem0 bestX0 →
      s.pc = pcAt (myBase + LBL_EN_TRY) →
      EnumRegs muBase dBase a q bestXOut work s →
      s.getReg .x22 = BitVec.ofNat 64 (j + 1) →
      EnumStatic muBase dBase a q work MU D s0 s →
      rdW s (enumXAddr work (j + 1)) = BitVec.ofInt 64 cur →
      rdW s (enumHiAddr work (j + 1)) = BitVec.ofInt 64 (fpHi 384 (D (a + (j + 1))) rem sj) →
      rdW s (enumNzAddr work (j + 1)) = BitVec.ofNat 64 (if ∃ t, j + 1 < t ∧ t < q ∧ x_suf t ≠ 0 then 1 else 0) →
      getS s (enumSjAddr work (j + 1)) 14 = sj →
      getS s (enumRemAddr work (j + 2)) 14 = rem →
      (∀ u, j + 1 < u → u < q → rdW s (enumXAddr work u) = BitVec.ofInt 64 (x_suf u)) →
      getS s (work + OFF_E_BREM) 14 = bestRem0 →
      (∀ t < q, rdW s (bestXOut + 8 * t) = BitVec.ofInt 64 (bestX0 t)) →
      ∃ (sf : State) (bestRem1 : Int) (bestX1 : Nat → Int),
        GuardedRunsLe regions image s sf
          ((∑ t ∈ Finset.Icc cur (fpHi 384 (D (a + (j + 1))) rem sj),
              intIterCost D a q j aBound sj rem t) + cyEnTailUp)
          ((∑ t ∈ Finset.Icc cur (fpHi 384 (D (a + (j + 1))) rem sj),
              intIterCost D a q j aBound sj rem t) + cyEnTailUp) ∧
        EnumRegs muBase dBase a q bestXOut work sf ∧
        sf.getReg .x22 = BitVec.ofNat 64 (j + 2) ∧
        MemExcept s sf (EnumDfsMod bestXOut q work (j + 1)) ∧
        (j + 2 < q → sf.pc = pcAt (myBase + LBL_EN_NEXT)) ∧
        (j + 2 = q → sf.pc = pcAt (myBase + LBL_EN_EPI)) ∧
        getS sf (work + OFF_E_BREM) 14 = bestRem1 ∧
        (∀ t < q, rdW sf (bestXOut + 8 * t) = BitVec.ofInt 64 (bestX1 t)) ∧
        BestInv MU D a q bestRem1 bestX1 ∧
        bestRem1 ≤ bestRem0 ∧
        (∀ y : Nat → Int, (∀ u, j + 1 < u → u < q → y u = x_suf u) →
          cur ≤ y (j + 1) → y (j + 1) ≤ fpHi 384 (D (a + (j + 1))) rem sj →
          (∃ t < q, y t ≠ 0) → fpRho 384 MU D a q y < fpRem0 (D a) →
          bestRem1 ≤ fpRho 384 MU D a q y) := by
  have hq28 := hmem.hq28
  have hw_lt := hmem.hwork_ok.lt_pow64
  have htail := harith.htail_ok (j + 1) hj x_suf rem hrem_pos hrem_eq
  have hlo_hi_bnd := htail.2.2.2.1
  have hlo_le : fpLo 384 (D (a + (j + 1))) rem sj ≤ fpHi 384 (D (a + (j + 1))) rem sj := fpLo_le_fpHi
  have hrem_lt : rem < (2 : Int) ^ 895 := by
    have hnn := fpTailRho_nonneg (P := 384) (MU := MU) (D := D) (a := a) (r := j + 2) (q := q)
      (fun l _ hl => harith.hD_pos l hl) x_suf
    exact lt_of_le_of_lt (by rw [hrem_eq]; exact sub_le_self _ hnn) harith.hrem0_lt
  intro n
  induction n with
  | zero =>
    intro cur s bestRem0 bestX0 hlo_cur hcur_hi hlen hbest0 hpc hregs hx22 hst hxr hhi hnz hsj hrem hx_u hbr hbx
    have hgt : fpHi 384 (D (a + (j + 1))) rem sj < cur := by omega
    have hlo62 : -(2 ^ 62 : Int) ≤ fpLo 384 (D (a + (j + 1))) rem sj := by rw [hsj_eq]; exact hlo_hi_bnd.1
    have hhi62 : fpHi 384 (D (a + (j + 1))) rem sj + 1 < (2 : Int) ^ 62 := by rw [hsj_eq]; exact hlo_hi_bnd.2
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx22_1⟩ :=
      run_fpEnum_try_exit hslice hmem hj (by omega) (by omega) (by omega) (by omega) hgt hpc hregs hx22 hxr hhi
    obtain ⟨sf, r2, hm2, hregsf, hx22_f, hlt_f, heq_f⟩ :=
      run_fpEnum_up hslice hmem hj hpc1 hregs1 hx22_1
    have hmf : sf.mem = s.mem := hm2.trans hm1
    have hempty : Finset.Icc cur (fpHi 384 (D (a + (j + 1))) rem sj) = ∅ := Finset.Icc_eq_empty (by omega)
    refine ⟨sf, bestRem0, bestX0,
      (r1.thenDo r2).mono (by rw [hempty, Finset.sum_empty, Nat.zero_add]; unfold cyEnTailUp; omega)
        (by rw [hempty, Finset.sum_empty, Nat.zero_add]; unfold cyEnTailUp; omega),
      hregsf, hx22_f, MemExcept.of_mem_eq hmf _, hlt_f, heq_f,
      by rw [← hbr]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf],
      fun t ht => by rw [show rdW sf _ = rdW s _ by unfold rdW MachineState.getMem; rw [hmf], hbx t ht],
      hbest0, le_rfl, fun _ _ h1 h2 _ _ => (by omega)⟩
  | succ n' ih =>
    intro cur s bestRem0 bestX0 hlo_cur hcur_hi hlen hbest0 hpc hregs hx22 hst hxr hhi hnz hsj hrem hx_u hbr hbx
    have hle : cur ≤ fpHi 384 (D (a + (j + 1))) rem sj := by omega
    have hlo62 : -(2 ^ 62 : Int) ≤ fpLo 384 (D (a + (j + 1))) rem sj := by rw [hsj_eq]; exact hlo_hi_bnd.1
    have hhi62 : fpHi 384 (D (a + (j + 1))) rem sj + 1 < (2 : Int) ^ 62 := by rw [hsj_eq]; exact hlo_hi_bnd.2
    have hbnd := htail.2.2.2.2 cur (by rw [← hsj_eq]; exact hlo_cur) (by rw [← hsj_eq]; exact hle)
    rw [← hsj_eq] at hbnd
    obtain ⟨s1, r1, hregs1, hmem1, hrem1, hcase_pr, _, hcase_dn⟩ :=
      run_fpEnum_try_body hslice hB hmy hmem hj (harith.hD_pos (j + 1) hj) hrem_pos hrem_lt
        (by omega) (by omega) (by omega) (by omega) hle hbnd hpc hregs hx22 hst hxr hhi hsj hrem hnz
    have hmem1_dfs : MemExcept s s1 (EnumDfsMod bestXOut q work (j + 1)) :=
      hmem1.mono fun addr h => by
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold InRange enumRemAddr at h; omega, by unfold InRange enumRemAddr at h; omega⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold enumNzAddr at h; omega, by unfold enumNzAddr at h; omega⟩)))))
    let x_cur : Nat → Int := fun t => if t = j + 1 then cur else x_suf t
    set remNew : Int := rem - fpTerm 384 (D (a + (j + 1))) sj cur
    have hremNew_eq : remNew = fpRem0 (D a) - fpTailRho 384 MU D a (j + 1) q x_cur := by
      have hsp : fpTailRho 384 MU D a (j + 1) q x_cur =
          fpTerm 384 (D (a + (j + 1))) sj cur + fpTailRho 384 MU D a (j + 2) q x_suf := by
        rw [fpTailRho_split hj, hsj_eq,
            fpSj_congr_suffix (x := x_cur) (y := x_suf) (fun u hu1 _ => by simp only [x_cur, Nat.ne_of_gt hu1, ↓reduceIte]),
            fpTailRho_congr_suffix (x := x_cur) (y := x_suf) (fun u hu1 _ => by simp only [x_cur, Nat.ne_of_gt hu1, ↓reduceIte])]
        simp only [x_cur, ↓reduceIte]
      dsimp only [remNew]; rw [hrem_eq, hsp]; ring
    set cChild : Nat := if 1 ≤ remNew then
      fpDfsBound aBound q j (fpPadRem 384 D a (j + 1) remNew / fpRTop 384 D a q) else 0
    have hstep_mid : ∃ (s2 : State) (bRem1 : Int) (bX1 : Nat → Int),
        GuardedRunsLe regions image s1 s2 cChild cChild ∧
        s2.pc = pcAt (myBase + LBL_EN_NEXT) ∧
        EnumRegs muBase dBase a q bestXOut work s2 ∧
        s2.getReg .x22 = BitVec.ofNat 64 (j + 1) ∧
        MemExcept s1 s2 (EnumDfsMod bestXOut q work j) ∧
        getS s2 (work + OFF_E_BREM) 14 = bRem1 ∧
        (∀ t < q, rdW s2 (bestXOut + 8 * t) = BitVec.ofInt 64 (bX1 t)) ∧
        BestInv MU D a q bRem1 bX1 ∧ bRem1 ≤ bestRem0 ∧
        (∀ y : Nat → Int, (∀ u, j < u → u < q → y u = x_cur u) →
          (∃ t < q, y t ≠ 0) → fpRho 384 MU D a q y < fpRem0 (D a) →
          bRem1 ≤ fpRho 384 MU D a q y) := by
      have hbr1 : getS s1 (work + OFF_E_BREM) 14 = bestRem0 := by
        rw [← hbr]; exact hmem1.getS_eq (by omega) (fun l hl h => by
          dsimp only [EnumScratchMod, InRange, enumRemAddr, enumNzAddr] at h
          rcases h with (h | h) | h | h <;> omega)
      have hbx1 : ∀ t < q, rdW s1 (bestXOut + 8 * t) = BitVec.ofInt 64 (bestX0 t) := fun t ht => by
        have hblt := hmem.hbest_ok.lt_pow64
        have hbw := hmem.hdisj_bw
        rw [hmem1 _ (by omega) (by
          dsimp only [EnumScratchMod, InRange, enumRemAddr, enumNzAddr]
          rcases hbw with h | h <;> omega), hbx t ht]
      by_cases hpr : remNew < 1
      · obtain ⟨hpc_n, hx22_n⟩ := hcase_pr hpr
        have hc0 : cChild = 0 := by dsimp only [cChild]; simp only [Int.not_le.mpr hpr, ↓reduceIte]
        refine ⟨s1, bestRem0, bestX0, (GuardedRunsLe.zero regions image s1).mono (by omega) (by omega),
          hpc_n, hregs1, hx22_n, MemExcept.refl s1 _, hbr1, hbx1, hbest0, le_rfl, ?_⟩
        intro y hy_u _ hy_tree
        have htail_le := fpTailRho_le_fpRho (P := 384) (MU := MU) (D := D) (a := a) (s := j + 1) (q := q) (x := y) harith.hD_pos
        have htail_eq : fpTailRho 384 MU D a (j + 1) q y = fpTailRho 384 MU D a (j + 1) q x_cur :=
          fpTailRho_congr_suffix fun u hu1 hu2 => hy_u u (by omega) hu2
        have h1 : 1 ≤ remNew := by
          rw [hremNew_eq, ← htail_eq]; exact Int.sub_pos.mpr (lt_of_le_of_lt htail_le hy_tree)
        exact absurd h1 (Int.not_le.mpr hpr)
      · have hge1 : 1 ≤ remNew := Int.not_lt.mp hpr
        obtain ⟨hpc_f, hx22_f, hnz_f⟩ := hcase_dn hge1 (Nat.succ_pos j)
        have hst1 := enumStatic_of_dfsMod hmem hj hst hmem1_dfs
        have hnz_iff : ((∃ t, j + 1 < t ∧ t < q ∧ x_suf t ≠ 0) ∨ cur ≠ 0) ↔
            (∃ t, j < t ∧ t < q ∧ x_cur t ≠ 0) := by
          constructor
          · rintro (⟨t, h1, h2, h3⟩ | hcur_ne)
            · exact ⟨t, by omega, h2, by simpa only [x_cur, Nat.ne_of_gt h1, ↓reduceIte] using h3⟩
            · exact ⟨j + 1, by omega, hj, by simpa only [x_cur, ↓reduceIte] using hcur_ne⟩
          · rintro ⟨t, h1, h2, h3⟩
            by_cases ht : t = j + 1
            · subst ht; exact Or.inr (by simpa only [x_cur, ↓reduceIte] using h3)
            · exact Or.inl ⟨t, by omega, h2, by simpa only [x_cur, ht, ↓reduceIte] using h3⟩
        have hnz1 : rdW s1 (enumNzAddr work j) = BitVec.ofNat 64 (if ∃ t, j < t ∧ t < q ∧ x_cur t ≠ 0 then 1 else 0) := by
          rw [show enumNzAddr work j = enumNzAddr work (j + 1 - 1) by simp only [Nat.add_sub_cancel], hnz_f]
          by_cases h : ∃ t, j < t ∧ t < q ∧ x_cur t ≠ 0
          · simp only [h, hnz_iff.mpr h, ↓reduceIte]
          · simp only [h, show ¬((∃ t, j + 1 < t ∧ t < q ∧ x_suf t ≠ 0) ∨ cur ≠ 0) from fun h' => h (hnz_iff.mp h'), ↓reduceIte]
        have hx1 : ∀ u, j < u → u < q → rdW s1 (enumXAddr work u) = BitVec.ofInt 64 (x_cur u) := fun u hu1 hu2 => by
          rw [hmem1 _ (by unfold enumXAddr; omega) (by
            unfold EnumScratchMod InRange enumXAddr enumRemAddr enumNzAddr; omega)]
          by_cases hu : u = j + 1
          · subst hu; simpa only [x_cur, ↓reduceIte] using hxr
          · simpa only [x_cur, hu, ↓reduceIte] using hx_u u (by omega) hu2
        obtain ⟨s2, bRem1, bX1, r_ch, hregs2, hx22_2, hmem2, hlt2, _, hbr2, hbx2, hbInv1, hble1, hmin1⟩ :=
          ih_dfs x_cur bestX0 remNew bestRem0 s1 (Int.lt_of_lt_of_le (by decide) hge1) hremNew_eq hbest0
            hpc_f hregs1 (by simpa only [Nat.add_sub_cancel] using hx22_f) hst1 hnz1 hrem1 hx1 hbr1 hbx1
        have hcc : fpDfsBound aBound q j (fpPadRem 384 D a (j + 1) remNew / fpRTop 384 D a q) = cChild := by
          dsimp only [cChild]; simp only [hge1, ↓reduceIte]
        exact ⟨s2, bRem1, bX1, by rwa [hcc] at r_ch, hlt2 hj, hregs2, hx22_2, hmem2, hbr2, hbx2, hbInv1, hble1, hmin1⟩
    obtain ⟨s2, bRem1, bX1, r2, hpc2, hregs2, hx22_2, hmem2, hbr2, hbx2, hbInv1, hble1, hmin1⟩ := hstep_mid
    have hpar2 := enumDfsMod_preserves_parent hmem (by omega : j < q) hmem2
    have hxr2 : rdW s2 (enumXAddr work (j + 1)) = BitVec.ofInt 64 cur := by
      rw [hpar2.1 (j + 1) (by omega) hj,
          hmem1 _ (by unfold enumXAddr; omega) (by
            unfold EnumScratchMod InRange enumXAddr enumRemAddr enumNzAddr; omega), hxr]
    obtain ⟨s3, r3, hpc3, hregs3, hx22_3, hmem3, hxr3⟩ :=
      run_fpEnum_next hslice hmem hj (by omega) (by omega) hpc2 hregs2 hx22_2 hxr2
    have hmem2_up : MemExcept s1 s2 (EnumDfsMod bestXOut q work (j + 1)) :=
      hmem2.mono fun _ h => enumDfsMod_mono (by omega) h
    have hmem3_up : MemExcept s2 s3 (EnumDfsMod bestXOut q work (j + 1)) :=
      hmem3.mono fun addr h => Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold enumXAddr at h; omega, by unfold enumXAddr at h; omega⟩)))
    have hmem_s_s3 : MemExcept s s3 (EnumDfsMod bestXOut q work (j + 1)) := (hmem1_dfs.trans hmem2_up).trans hmem3_up
    have hst3 := enumStatic_of_dfsMod hmem hj hst hmem_s_s3
    have hpar3 := enumDfsMod_preserves_parent hmem hj hmem_s_s3
    have hhi3 : rdW s3 (enumHiAddr work (j + 1)) = BitVec.ofInt 64 (fpHi 384 (D (a + (j + 1))) rem sj) := by
      rw [hmem3 _ (by unfold enumHiAddr; omega) (by unfold enumHiAddr enumXAddr; omega),
          hpar2.2.1 (j + 1) (by omega) hj,
          hmem1 _ (by unfold enumHiAddr; omega) (by
            unfold EnumScratchMod InRange enumHiAddr enumRemAddr enumNzAddr; omega), hhi]
    have hsj3 : getS s3 (enumSjAddr work (j + 1)) 14 = sj := by
      rw [← hsj]
      exact (hmem3.getS_eq (by unfold enumSjAddr; omega) (fun l hl h => by unfold enumSjAddr enumXAddr at h; omega)).trans
        ((hpar2.2.2.2.2 (j + 1) (by omega) hj).trans
          (hmem1.getS_eq (by unfold enumSjAddr; omega) (fun l hl h => by
            dsimp only [EnumScratchMod, InRange, enumSjAddr, enumRemAddr, enumNzAddr] at h
            rcases h with (h | h) | h | h <;> omega)))
    have hbr3 : getS s3 (work + OFF_E_BREM) 14 = bRem1 := by
      rw [← hbr2]; exact hmem3.getS_eq (by omega) (fun l hl h => by unfold enumXAddr at h; omega)
    have hbx3 : ∀ t < q, rdW s3 (bestXOut + 8 * t) = BitVec.ofInt 64 (bX1 t) := fun t ht => by
      have hblt := hmem.hbest_ok.lt_pow64
      have hbw := hmem.hdisj_bw
      rw [hmem3 _ (by omega) (by unfold enumXAddr; rcases hbw with h | h <;> omega), hbx2 t ht]
    have hlen' : (fpHi 384 (D (a + (j + 1))) rem sj + 1 - (cur + 1)).toNat = n' := by
      have hsub : fpHi 384 (D (a + (j + 1))) rem sj + 1 - cur =
          (fpHi 384 (D (a + (j + 1))) rem sj + 1 - (cur + 1)) + 1 := by ring
      have hnn : 0 ≤ fpHi 384 (D (a + (j + 1))) rem sj + 1 - (cur + 1) := Int.sub_nonneg.mpr (Int.add_le_add_right hle 1)
      rw [hsub, Int.toNat_add hnn (by decide)] at hlen
      exact Nat.succ.inj hlen
    obtain ⟨sf, bRem2, bX2, r_ih, hregsf, hx22_f, hmem_ih, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2, hmin2⟩ :=
      ih (cur + 1) s3 bRem1 bX1 (Int.le_trans hlo_cur (Int.le_add_of_nonneg_right (by decide)))
        (Int.add_le_add_right hle 1) hlen' hbInv1 hpc3 hregs3 hx22_3 hst3
        hxr3 hhi3 ((hpar3.2.2.1 (j + 1) le_rfl hj).trans hnz) hsj3
        ((hpar3.2.2.2.1 (j + 2) (by omega) (by omega)).trans hrem)
        (fun u hu1 hu2 => (hpar3.1 u hu1 hu2).trans (hx_u u hu1 hu2)) hbr3 hbx3
    have hIcc : Finset.Icc cur (fpHi 384 (D (a + (j + 1))) rem sj) =
        insert cur (Finset.Icc (cur + 1) (fpHi 384 (D (a + (j + 1))) rem sj)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum_step : ∑ t ∈ Finset.Icc cur (fpHi 384 (D (a + (j + 1))) rem sj), intIterCost D a q j aBound sj rem t =
        intIterCost D a q j aBound sj rem cur +
          ∑ t ∈ Finset.Icc (cur + 1) (fpHi 384 (D (a + (j + 1))) rem sj), intIterCost D a q j aBound sj rem t := by
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hcy_it : (if remNew < 1 then cyEnTryFail else cyEnTryPass) + cChild + cyEnNext ≤
        intIterCost D a q j aBound sj rem cur := by
      unfold intIterCost cyEnTryFailCost cyEnTryInt; dsimp only [cChild, remNew]
      by_cases h : rem - fpTerm 384 (D (a + (j + 1))) sj cur < 1
      · simp only [h, ↓reduceIte, Int.not_le.mpr h]; omega
      · simp only [h, ↓reduceIte, Int.not_lt.mp h]; omega
    have hcy_tot : ((if remNew < 1 then cyEnTryFail else cyEnTryPass) + cChild + cyEnNext) +
        ((∑ t ∈ Finset.Icc (cur + 1) (fpHi 384 (D (a + (j + 1))) rem sj), intIterCost D a q j aBound sj rem t) + cyEnTailUp) ≤
        (∑ t ∈ Finset.Icc cur (fpHi 384 (D (a + (j + 1))) rem sj), intIterCost D a q j aBound sj rem t) + cyEnTailUp :=
      Nat.le_trans (Nat.add_le_add_right hcy_it _) (by rw [hsum_step]; omega)
    refine ⟨sf, bRem2, bX2, (((r1.thenDo r2).thenDo r3).thenDo r_ih).mono hcy_tot hcy_tot,
      hregsf, hx22_f, hmem_s_s3.trans hmem_ih, hlt_f, heq_f, hbrf, hbxf, hbInv2, le_trans hble2 hble1, ?_⟩
    intro y hy_u hy_lo hy_hi hy_nz hy_tree
    by_cases hy_eq : y (j + 1) = cur
    · have hy_c : ∀ u, j < u → u < q → y u = x_cur u := fun u hu1 hu2 => by
        by_cases hu : u = j + 1
        · subst hu; simpa only [x_cur, ↓reduceIte] using hy_eq
        · simpa only [x_cur, hu, ↓reduceIte] using hy_u u (by omega) hu2
      exact le_trans hble2 (hmin1 y hy_c hy_nz hy_tree)
    · exact hmin2 y hy_u (Int.add_one_le_iff.mpr (lt_of_le_of_ne hy_lo (Ne.symm hy_eq))) hy_hi hy_nz hy_tree

-- =====================================================================
-- Section 3: Main Recursive DFS (`run_en_dfs`) & Top-Level `fpEnum_spec`
-- =====================================================================

/-- Pure real-number base cycle bound (`r = 0`) matching `fpDfsBound`. -/
private theorem fpDfsBound_base_le {MU : Nat → Nat → Int} {D : Nat → Int} {aBound : Nat → Nat}
    {a q : Nat} {rem sj : Int} (harith : FPEnumArithOk MU D a q aBound) (hrq : 0 < q) (hrem_pos : 0 < rem) :
    cyEnFresh q + ((Finset.Icc (fpLo 384 (D (a + 0)) rem sj) (fpHi 384 (D (a + 0)) rem sj)).card * cyEnTryLeaf q + cyEnTailUp) ≤
      fpDfsBound aBound q 0 (fpPadRem 384 D a 1 rem / fpRTop 384 D a q) := by
  have hDr_pos : 0 < D (a + 0) := harith.hD_pos 0 hrq
  have hDr_R : (0 : ℝ) < (D (a + 0) : ℝ) := Int.cast_pos.mpr hDr_pos
  have hRtop := harith.hRtop_pos
  have hrem_le_pad : (rem : ℝ) ≤ fpPadRem 384 D a 1 rem :=
    fpPadRem_ge_rem fun l hl => harith.hD_pos l (by omega)
  generalize fpPadRem 384 D a 1 rem = R_rem at hrem_le_pad ⊢
  have hrem_R : (0 : ℝ) < (rem : ℝ) := Int.cast_pos.mpr hrem_pos
  have hu_pos : 0 < R_rem / fpRTop 384 D a q :=
    div_pos (lt_of_lt_of_le hrem_R hrem_le_pad) hRtop
  have hcard_le := fp_card_Icc_le (P := 384) (D_r := D (a + 0)) (rem := rem) (sj := sj)
    (R_top := fpRTop 384 D a q) (R_rem := R_rem) hDr_pos hrem_pos hRtop hrem_le_pad
  have hpoly_le := fpEllipPoly_base_le (aBound := aBound) (fresh := cyEnFresh q)
    (tryLeaf := cyEnTryLeaf q) (tryInt := cyEnTryInt) (tryFail := cyEnTryFailCost) (tailUp := cyEnTailUp)
    (a := Real.sqrt (fpRTop 384 D a q / (D (a + 0) : ℝ))) (u := R_rem / fpRTop 384 D a q)
    (Real.sqrt_pos.mpr (div_pos hRtop hDr_R)) (harith.haBound_ok 0 hrq) hu_pos
    (Finset.Icc (fpLo 384 (D (a + 0)) rem sj) (fpHi 384 (D (a + 0)) rem sj)).card hcard_le
  unfold fpDfsBound; apply Nat.le_floor
  have hcast : ((cyEnFresh q + ((Finset.Icc (fpLo 384 (D (a + 0)) rem sj) (fpHi 384 (D (a + 0)) rem sj)).card * cyEnTryLeaf q + cyEnTailUp) : Nat) : ℝ) =
      (cyEnFresh q : ℝ) + (cyEnTailUp : ℝ) + ((Finset.Icc (fpLo 384 (D (a + 0)) rem sj) (fpHi 384 (D (a + 0)) rem sj)).card : ℝ) * (cyEnTryLeaf q : ℝ) := by
    push_cast; ring
  rw [hcast]; exact hpoly_le

/-- Pure real-number inductive cycle bound (`r = j + 1`) matching `fpDfsBound`. -/
private theorem fpDfsBound_step_le {MU : Nat → Nat → Int} {D : Nat → Int} {aBound : Nat → Nat}
    {a q j : Nat} {rem sj : Int} (harith : FPEnumArithOk MU D a q aBound) (hrq : j + 1 < q) (hrem_pos : 0 < rem) :
    cyEnFresh q + ((∑ t ∈ Finset.Icc (fpLo 384 (D (a + (j + 1))) rem sj) (fpHi 384 (D (a + (j + 1))) rem sj),
        intIterCost D a q j aBound sj rem t) + cyEnTailUp) ≤
      fpDfsBound aBound q (j + 1) (fpPadRem 384 D a (j + 2) rem / fpRTop 384 D a q) := by
  have hDr_pos : 0 < D (a + (j + 1)) := harith.hD_pos (j + 1) hrq
  have hDr_R : (0 : ℝ) < (D (a + (j + 1)) : ℝ) := Int.cast_pos.mpr hDr_pos
  have hRtop := harith.hRtop_pos
  have hrem_le_pad : (rem : ℝ) ≤ fpPadRem 384 D a (j + 2) rem :=
    fpPadRem_ge_rem fun l hl => harith.hD_pos l (by omega)
  let lo := fpLo 384 (D (a + (j + 1))) rem sj
  let hi := fpHi 384 (D (a + (j + 1))) rem sj
  let u_hi : ℝ := fpPadRem 384 D a (j + 2) rem / fpRTop 384 D a q
  let aR : ℝ := Real.sqrt (fpRTop 384 D a q / (D (a + (j + 1)) : ℝ))
  let cR : ℝ := -((sj : ℝ) / (2 : ℝ) ^ (384 : Nat))
  have hrem_R : (0 : ℝ) < (rem : ℝ) := Int.cast_pos.mpr hrem_pos
  have hu_pos : 0 < u_hi :=
    div_pos (lt_of_lt_of_le hrem_R hrem_le_pad) hRtop
  have haR_pos : 0 < aR := Real.sqrt_pos.mpr (div_pos hRtop hDr_R)
  have hcard_le := fp_card_Icc_le (P := 384) (D_r := D (a + (j + 1))) (rem := rem) (sj := sj)
    (R_top := fpRTop 384 D a q) (R_rem := fpPadRem 384 D a (j + 2) rem) hDr_pos hrem_pos hRtop hrem_le_pad
  let S_pass : Finset ℤ := (Finset.Icc lo hi).filter (fun t => 1 ≤ rem - fpTerm 384 (D (a + (j + 1))) sj t)
  have hS_step : ∀ t ∈ S_pass,
      ((t : ℝ) - cR) ^ 2 / aR ^ 2 ≤ u_hi ∧
      fpPadRem 384 D a (j + 1) (rem - fpTerm 384 (D (a + (j + 1))) sj t) / fpRTop 384 D a q ≤
        u_hi - ((t : ℝ) - cR) ^ 2 / aR ^ 2 := fun t ht => by
    have h1 : 0 < rem - fpTerm 384 (D (a + (j + 1))) sj t :=
      lt_of_lt_of_le Int.zero_lt_one (Finset.mem_filter.mp ht).2
    have hs := fpPadRem_u_step (P := 384) (D := D) (a := a) (r := j + 1) (q := q)
      (rem := rem) (sj := sj) (xr := t) hRtop hDr_pos (fun l hl => harith.hD_pos l (by omega)) h1
    exact ⟨hs.2.1, hs.2.2⟩
  have hpoly_le := fpEllipPoly_step_le (aBound := aBound) (fresh := cyEnFresh q)
    (tryLeaf := cyEnTryLeaf q) (tryInt := cyEnTryInt) (tryFail := cyEnTryFailCost) (tailUp := cyEnTailUp)
    (j := j) (c := cR) (a := aR) (u := u_hi) haR_pos (harith.haBound_ok (j + 1) hrq) hu_pos
    (Finset.Icc lo hi).card hcard_le S_pass (fun t ht => (hS_step t ht).1)
  have hsum_split : ∑ t ∈ Finset.Icc lo hi, intIterCost D a q j aBound sj rem t =
      (Finset.Icc lo hi).card * cyEnTryFailCost +
        ∑ t ∈ S_pass, (cyEnTryInt + fpDfsBound aBound q j
          (fpPadRem 384 D a (j + 1) (rem - fpTerm 384 (D (a + (j + 1))) sj t) / fpRTop 384 D a q)) := by
    unfold intIterCost
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_filter]
  have hsum_real : ((∑ t ∈ S_pass, (cyEnTryInt + fpDfsBound aBound q j
        (fpPadRem 384 D a (j + 1) (rem - fpTerm 384 (D (a + (j + 1))) sj t) / fpRTop 384 D a q)) : Nat) : ℝ) ≤
      ∑ t ∈ S_pass, ((cyEnTryInt : ℝ) + fpEllipPoly aBound (cyEnFresh q) (cyEnTryLeaf q)
        cyEnTryInt cyEnTryFailCost cyEnTailUp j (u_hi - ((t : ℝ) - cR) ^ 2 / aR ^ 2)) := by
    push_cast
    refine Finset.sum_le_sum fun t ht => ?_
    have hfl : (fpDfsBound aBound q j
        (fpPadRem 384 D a (j + 1) (rem - fpTerm 384 (D (a + (j + 1))) sj t) / fpRTop 384 D a q) : ℝ) ≤
        fpEllipPoly aBound (cyEnFresh q) (cyEnTryLeaf q) cyEnTryInt cyEnTryFailCost cyEnTailUp j
          (fpPadRem 384 D a (j + 1) (rem - fpTerm 384 (D (a + (j + 1))) sj t) / fpRTop 384 D a q) :=
      Nat.floor_le (fpEllipPoly_nonneg aBound (cyEnFresh q) (cyEnTryLeaf q) cyEnTryInt cyEnTryFailCost cyEnTailUp j _)
    have hmon := fpEllipPoly_mono aBound (cyEnFresh q) (cyEnTryLeaf q) cyEnTryInt cyEnTryFailCost cyEnTailUp j
      (hS_step t ht).2
    linarith only [hfl, hmon]
  unfold fpDfsBound; apply Nat.le_floor
  change ((cyEnFresh q + ((∑ t ∈ Finset.Icc lo hi, intIterCost D a q j aBound sj rem t) + cyEnTailUp) : Nat) : ℝ) ≤ _
  rw [hsum_split]; push_cast at hsum_real ⊢; linarith only [hpoly_le, hsum_real]

/-- Strong induction on level `r < q` certifying DFS optimality and `fpDfsBound` cycle bound. -/
private theorem run_en_dfs {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {aBound : Nat → Nat} {s0 : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (harith : FPEnumArithOk MU D a q aBound) :
    ∀ (r : Nat), r < q →
      ∀ (x_suf bestX0 : Nat → Int) (rem bestRem0 : Int) (s : State),
        0 < rem →
        rem = fpRem0 (D a) - fpTailRho 384 MU D a (r + 1) q x_suf →
        BestInv MU D a q bestRem0 bestX0 →
        s.pc = pcAt (myBase + LBL_EN_FRESH) →
        EnumRegs muBase dBase a q bestXOut work s →
        s.getReg .x22 = BitVec.ofNat 64 r →
        EnumStatic muBase dBase a q work MU D s0 s →
        rdW s (enumNzAddr work r) = BitVec.ofNat 64 (if ∃ t, r < t ∧ t < q ∧ x_suf t ≠ 0 then 1 else 0) →
        getS s (enumRemAddr work (r + 1)) 14 = rem →
        (∀ u, r < u → u < q → rdW s (enumXAddr work u) = BitVec.ofInt 64 (x_suf u)) →
        getS s (work + OFF_E_BREM) 14 = bestRem0 →
        (∀ t < q, rdW s (bestXOut + 8 * t) = BitVec.ofInt 64 (bestX0 t)) →
        ∃ (sf : State) (bestRem1 : Int) (bestX1 : Nat → Int),
          GuardedRunsLe regions image s sf
            (fpDfsBound aBound q r (fpPadRem 384 D a (r + 1) rem / fpRTop 384 D a q))
            (fpDfsBound aBound q r (fpPadRem 384 D a (r + 1) rem / fpRTop 384 D a q)) ∧
          EnumRegs muBase dBase a q bestXOut work sf ∧
          sf.getReg .x22 = BitVec.ofNat 64 (r + 1) ∧
          MemExcept s sf (EnumDfsMod bestXOut q work r) ∧
          (r + 1 < q → sf.pc = pcAt (myBase + LBL_EN_NEXT)) ∧
          (r + 1 = q → sf.pc = pcAt (myBase + LBL_EN_EPI)) ∧
          getS sf (work + OFF_E_BREM) 14 = bestRem1 ∧
          (∀ t < q, rdW sf (bestXOut + 8 * t) = BitVec.ofInt 64 (bestX1 t)) ∧
          BestInv MU D a q bestRem1 bestX1 ∧
          bestRem1 ≤ bestRem0 ∧
          (∀ y : Nat → Int, (∀ u, r < u → u < q → y u = x_suf u) →
            (∃ t < q, y t ≠ 0) → fpRho 384 MU D a q y < fpRem0 (D a) →
            bestRem1 ≤ fpRho 384 MU D a q y) := by
  have hP_ge128 : 128 ≤ 384 := by decide
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih_dfs =>
  by_cases hr0 : r = 0
  · subst hr0
    intro hrq x_suf bestX0 rem bestRem0 s hrem_pos hrem_eq hbest0 hpc hregs hx22 hst hnz hrem_mem hx_u hbr hbx
    have hDr_pos : 0 < D (a + 0) := harith.hD_pos 0 hrq
    let sj := fpSj MU a 0 q x_suf
    let lo := fpLo 384 (D (a + 0)) rem sj
    let hi := fpHi 384 (D (a + 0)) rem sj
    obtain ⟨s2, r_fr, hpc2, hregs2, hx22_2, hmem2, hst2, hlo2, hhi2, hnz2, hsj2, hrem2, hxu2, hbr2, hbx2⟩ :=
      run_en_fresh_pair hslice hB hmy hmem harith hrq hrem_pos hrem_eq hpc hregs hx22 hst hnz hrem_mem hx_u hbr hbx
    have hlo_le_hi : lo ≤ hi := fpLo_le_fpHi
    have hcard_eq : (hi + 1 - lo).toNat = (Finset.Icc lo hi).card := by rw [Int.card_Icc]
    obtain ⟨sf, bRem1, bX1, r_lp, hregsf, hx22_f, hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, hmin_lp⟩ :=
      run_en_leaf_loop hslice hB hmy hmem harith hrem_pos hrem_eq rfl
        (Finset.Icc lo hi).card lo s2 bestRem0 bestX0 le_rfl (Int.le_add_one hlo_le_hi) hcard_eq
        hbest0 hpc2 hregs2 hx22_2 hst2 hlo2 hhi2 hnz2 hsj2 hrem2 hxu2 hbr2 hbx2
    have hcy_le := fpDfsBound_base_le (sj := sj) harith hrq hrem_pos
    refine ⟨sf, bRem1, bX1, (r_fr.thenDo r_lp).mono hcy_le hcy_le,
      hregsf, hx22_f, hmem2.trans hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, ?_⟩
    intro y hy_u hy_nz hy_tree
    have hterm_lt : fpTerm 384 (D (a + 0)) sj (y 0) < rem := by
      have hrho_y : fpRho 384 MU D a q y =
          fpTerm 384 (D (a + 0)) sj (y 0) + fpTailRho 384 MU D a 1 q x_suf := by
        unfold fpRho
        rw [fpTailRho_split hrq, fpSj_congr_suffix (fun u hu1 hu2 => hy_u u hu1 hu2),
            fpTailRho_congr_suffix (fun u hu1 hu2 => hy_u u (by omega) hu2)]
      linarith only [hrem_eq, hrho_y, hy_tree]
    have hiv := fp_interval_sound hP_ge128 hDr_pos hrem_pos hterm_lt
    exact hmin_lp y hy_u hiv.1 hiv.2 hy_nz hy_tree
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    intro hrq x_suf bestX0 rem bestRem0 s hrem_pos hrem_eq hbest0 hpc hregs hx22 hst hnz hrem_mem hx_u hbr hbx
    have hDr_pos : 0 < D (a + (j + 1)) := harith.hD_pos (j + 1) hrq
    let sj := fpSj MU a (j + 1) q x_suf
    let lo := fpLo 384 (D (a + (j + 1))) rem sj
    let hi := fpHi 384 (D (a + (j + 1))) rem sj
    obtain ⟨s2, r_fr, hpc2, hregs2, hx22_2, hmem2, hst2, hlo2, hhi2, hnz2, hsj2, hrem2, hxu2, hbr2, hbx2⟩ :=
      run_en_fresh_pair hslice hB hmy hmem harith hrq hrem_pos hrem_eq hpc hregs hx22 hst hnz hrem_mem hx_u hbr hbx
    have hlo_le_hi : lo ≤ hi := fpLo_le_fpHi
    have hcard_eq : (hi + 1 - lo).toNat = (Finset.Icc lo hi).card := by rw [Int.card_Icc]
    obtain ⟨sf, bRem1, bX1, r_lp, hregsf, hx22_f, hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, hmin_lp⟩ :=
      run_en_int_loop hslice hB hmy hmem harith hrq hrem_pos hrem_eq rfl
        (ih_dfs j (Nat.lt_succ_self j) (by omega))
        (Finset.Icc lo hi).card lo s2 bestRem0 bestX0 le_rfl (Int.le_add_one hlo_le_hi) hcard_eq
        hbest0 hpc2 hregs2 hx22_2 hst2 hlo2 hhi2 hnz2 hsj2 hrem2 hxu2 hbr2 hbx2
    have hcy_le := fpDfsBound_step_le (j := j) (sj := sj) harith hrq hrem_pos
    refine ⟨sf, bRem1, bX1, (r_fr.thenDo r_lp).mono hcy_le hcy_le,
      hregsf, hx22_f, hmem2.trans hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, ?_⟩
    intro y hy_u hy_nz hy_tree
    have hterm_lt : fpTerm 384 (D (a + (j + 1))) sj (y (j + 1)) < rem := by
      have htail_le := fpTailRho_le_fpRho (P := 384) (MU := MU) (D := D) (a := a) (s := j + 1) (q := q) (x := y) harith.hD_pos
      have htail_y : fpTailRho 384 MU D a (j + 1) q y =
          fpTerm 384 (D (a + (j + 1))) sj (y (j + 1)) + fpTailRho 384 MU D a (j + 2) q x_suf := by
        rw [fpTailRho_split hrq, fpSj_congr_suffix (fun u hu1 hu2 => hy_u u hu1 hu2),
            fpTailRho_congr_suffix (fun u hu1 hu2 => hy_u u (by omega) hu2)]
      linarith only [hrem_eq, htail_le, htail_y, hy_tree]
    have hiv := fp_interval_sound hP_ge128 hDr_pos hrem_pos hterm_lt
    exact hmin_lp y hy_u hiv.1 hiv.2 hy_nz hy_tree

/-- **Complete Verified Relocatable `fpEnum_spec` (`fpEnumCode`, 286 instrs):**
Finds the exact global nonzero minimizer `bestX` of `fpRho 384 MU D a q` on ANY block `[a, a + q)`
with `1 ≤ q ≤ 28`, `a + q ≤ 65` (works for BOTH primal and dual blocks!), preserves ALL
`IsCalleeSaved` registers, modifies ONLY `work` (`8192` words) and `bestXOut` (`q` words),
returns to `pcAt ret`, and runs in at most `cyEnBlock aBound q` cycles! -/
theorem fpEnum_spec {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work ret : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {aBound : Nat → Nat} {s0 : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (harith : FPEnumArithOk MU D a q aBound)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 muBase)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 dBase)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 q)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 bestXOut)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 work)
    (hD_mem : ∀ j < q, getS s0 (enumDAddr dBase (a + j)) 14 = D (a + j))
    (hMU_mem : ∀ i < q, ∀ j < i, getS s0 (enumMuAddr muBase (a + i) (a + j)) 7 = MU (a + i) (a + j)) :
    ∃ (sf : State) (bestX : Nat → Int),
      GuardedRunsLe regions image s0 sf (cyEnBlock aBound q) (cyEnBlock aBound q) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (EnumAllMod bestXOut q work) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      (∀ t < q, rdW sf (bestXOut + 8 * t) = BitVec.ofInt 64 (bestX t)) ∧
      (∃ t < q, bestX t ≠ 0) ∧
      fpRho 384 MU D a q bestX ≤ D a ∧
      (∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
        fpRho 384 MU D a q bestX ≤ fpRho 384 MU D a q y) := by
  have hq1 := hmem.hq1; have hq28 := hmem.hq28
  have hDa_pos : 0 < D a := by simpa only [Nat.add_zero] using harith.hD_pos 0 hq1
  have hrem0_pos : 0 < fpRem0 (D a) := lt_trans hDa_pos (fpRem0_gt hDa_pos)
  obtain ⟨s1, r1, hpc1, hregs1, hx22_1, hmem1, hst1,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12,
      hbx1, hbr1, hremq1, hnz1⟩ :=
    run_fpEnum_prologue_init hslice hB hmy hmem hDa_pos harith.hrem0_lt
      hpc hra hx10 hx11 hx12 hx13 hx14 hx15 hD_mem hMU_mem
  have hsub1 : q - 1 + 1 = q := by eomega
  obtain ⟨s2, bestRem1, bestX1, r2, hregs2, _, hmem2, _, heq2, _, hbx2, hbInv1, _, hmin1⟩ :=
    run_en_dfs hslice hB hmy hmem harith (q - 1) (by eomega)
      (fun _ => 0) (fun t => if t = 0 then 1 else 0) (fpRem0 (D a)) (fpRem0 (D a)) s1
      hrem0_pos (by rw [hsub1, fpTailRho_self, Int.sub_zero])
      ⟨hrem0_pos.le, le_rfl, fun h => (lt_irrefl _ h).elim⟩
      hpc1 hregs1 hx22_1 hst1
      (by simp only [show ¬(∃ t, q - 1 < t ∧ t < q ∧ (0 : Int) ≠ 0) by rintro ⟨t, h1, h2, _⟩; eomega, ↓reduceIte]; exact hnz1)
      (by rw [hsub1]; exact hremq1)
      (fun u hu1 hu2 => by eomega)
      hbr1 hbx1
  have hst2 := enumStatic_of_dfsMod hmem (by eomega : q - 1 < q) hst1 hmem2
  obtain ⟨sf, r3, hpcf, hmf, hcsf⟩ := run_fpEnum_epilogue hslice hmem.hwork_ok hret
    (heq2 hsub1) hregs2.hx8 hra
    ((hst2.hsave 0 (by decide)).trans hs0) ((hst2.hsave 1 (by decide)).trans hs1)
    ((hst2.hsave 2 (by decide)).trans hs2) ((hst2.hsave 3 (by decide)).trans hs3)
    ((hst2.hsave 4 (by decide)).trans hs4) ((hst2.hsave 5 (by decide)).trans hs5)
    ((hst2.hsave 6 (by decide)).trans hs6) ((hst2.hsave 7 (by decide)).trans hs7)
    ((hst2.hsave 8 (by decide)).trans hs8) ((hst2.hsave 9 (by decide)).trans hs9)
    ((hst2.hsave 10 (by decide)).trans hs10) ((hst2.hsave 11 (by decide)).trans hs11)
    ((hst2.hsave 12 (by decide)).trans hs12)
  -- Exact top-level cycle bound: fpPadRem q (fpRem0 (D a)) / fpRTop q = 1
  have hu1 : fpPadRem 384 D a (q - 1 + 1) (fpRem0 (D a)) / fpRTop 384 D a q = 1 := by
    rw [hsub1]; exact div_self harith.hRtop_pos.ne'
  have hcy2 : fpDfsBound aBound q (q - 1)
      (fpPadRem 384 D a (q - 1 + 1) (fpRem0 (D a)) / fpRTop 384 D a q) =
      fpEllipTotal aBound (cyEnFresh q) (cyEnTryLeaf q) cyEnTryInt cyEnTryFailCost cyEnTailUp (q - 1) := by
    unfold fpDfsBound; rw [hu1, fpEllipPoly_one, Nat.floor_natCast]
  have he0 := fp_e0_in_tree (P := 384) (MU := MU) (D := D) (a := a) (q := q) hq1 hDa_pos
  have hbr_le_Da : bestRem1 ≤ D a := by
    have h1 := hmin1 (fun t => if t = 0 then 1 else 0) (fun u hu1 hu2 => by eomega)
      ⟨0, hq1, by decide⟩ he0.2
    rw [he0.1] at h1; exact h1
  have hbr_lt : bestRem1 < fpRem0 (D a) := lt_of_le_of_lt hbr_le_Da (fpRem0_gt hDa_pos)
  obtain ⟨hnz_bx, hrho_bx⟩ := hbInv1.2.2 hbr_lt
  have hmem_all : MemExcept s0 sf (EnumAllMod bestXOut q work) :=
    (hmem1.trans (hmem2.mono fun _ h => enumDfsMod_to_all (by eomega) h)).trans (MemExcept.of_mem_eq hmf _)
  refine ⟨sf, bestX1,
    ((r1.thenDo r2).thenDo r3).mono (by unfold cyEnBlock; rw [hcy2]) (by unfold cyEnBlock; rw [hcy2]),
    hpcf, hmem_all, hcsf,
    fun t ht => by rw [show rdW sf _ = rdW s2 _ by unfold rdW MachineState.getMem; rw [hmf], hbx2 t ht],
    hnz_bx, by rw [hrho_bx]; exact hbr_le_Da, ?_⟩
  intro y hy_nz
  rw [hrho_bx]
  by_cases hlt : fpRho 384 MU D a q y < fpRem0 (D a)
  · exact hmin1 y (fun u hu1 hu2 => by omega) hy_nz hlt
  · exact le_trans hbr_lt.le (not_lt.mp hlt)

end Submission.Step0
