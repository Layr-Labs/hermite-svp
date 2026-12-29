import Submission.Step0.GenFPEnumSub

/-!
# Fincke-Pohst Fresh-Level Sub-Blocks (`en_fresh_sj` & `en_fresh_iv`)

Verified specs for `run_fpEnum_fresh_sj` (`78..116`) and `run_fpEnum_fresh_iv` (`116..180`).
-/

set_option autoImplicit false

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common HermiteSVP.Gen

private theorem isCS_ne_arg {r : Reg} (h : IsCalleeSaved r) :
    r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem isEF_ne_t {r : Reg} (h : IsEnumFixed r) :
    r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x22 ∧ r ≠ .x25 ∧ r ≠ .x26 ∧ r ≠ .x27 := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- =====================================================================
-- Section 5: Verified `en_fresh_sj` (`78..116`)
-- =====================================================================

/-- Nonzero branch of `en_sj` (`96..116`): multiplies `tSmall` by `MU[a+t, a+r]`, adds to `sjArr[r]`, `t++`, jumps to `LBL_EN_SJ_LP`. -/
private theorem run_fpEnum_sj_mul_add {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work r t : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {x : Nat → Int} {s0 u1 : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hr : r < q) (ht1 : r + 1 ≤ t) (ht2 : t < q)
    (hsum_bnd : |∑ u ∈ Finset.Ico (r + 1) (t + 1), x u * MU (a + u) (a + r)| < (2 : Int) ^ 895)
    (hpcu1 : u1.pc = pcAt (myBase + 96))
    (hregs : EnumRegs muBase dBase a q bestXOut work u1)
    (hx22 : u1.getReg .x22 = BitVec.ofNat 64 r)
    (hx25 : u1.getReg .x25 = BitVec.ofNat 64 t)
    (hx27 : u1.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r))
    (hst : EnumStatic muBase dBase a q work MU D s0 u1)
    (htsmall_u1 : getS u1 (work + OFF_E_TSMALL) 7 = x t)
    (hacc : getS u1 (enumSjAddr work r) 14 = ∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r)) :
    ∃ st' : State, GuardedRunsLe regions image u1 st' 1700 1700 ∧
      st'.pc = pcAt (myBase + LBL_EN_SJ_LP) ∧
      EnumRegs muBase dBase a q bestXOut work st' ∧
      st'.getReg .x22 = BitVec.ofNat 64 r ∧
      st'.getReg .x25 = BitVec.ofNat 64 (t + 1) ∧
      st'.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r) ∧
      MemExcept u1 st' (fun addr => EnumScratchMod work addr ∨
        InRange addr (enumSjAddr work r) (enumSjAddr work r + 112)) ∧
      getS st' (enumSjAddr work r) 14 = ∑ u ∈ Finset.Ico (r + 1) (t + 1), x u * MU (a + u) (a + r) := by
  have hw := hmem.hwork_ok
  have hw_lt := hw.lt_pow64
  have hq28 := hmem.hq28; have haq65 := hmem.haq65
  have htSmall7 := work_buf hw (off := OFF_E_TSMALL) (n := 7) (by decide) (by decide)
  have htProd14 := work_buf hw (off := OFF_E_TPROD)  (n := 14) (by decide) (by decide)
  have hsj_ok : BufOk regions image (enumSjAddr work r) 14 true := by
    have h := work_buf hw (off := OFF_E_SJ + 112 * r) (n := 14) (by eomega) (by eomega)
    rwa [← Nat.add_assoc] at h
  have hsum_succ : ∑ u ∈ Finset.Ico (r + 1) (t + 1), x u * MU (a + u) (a + r) =
      (∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r)) + x t * MU (a + t) (a + r) := by
    rw [Finset.sum_Ico_succ_top ht1]
  -- 96..108: compute &MU[a+t, a+r] & call biMulS(tProd, tSmall, &MU[a+t, a+r], 7)
  obtain ⟨m1, rm1, hpcm1, hmm1, hx5_m1, hrm1⟩ := step_add_ex (regions := regions)
    (fetchB1 hslice (k := 18) (by decide) hpcu1) hpcu1 (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx6_m2, hrm2⟩ := step_addi_ex (regions := regions)
    (fetchB1 hslice (k := 19) (by decide) hpcm1) hpcm1 (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx5_m3, hrm3⟩ := step_mul_ex (regions := regions)
    (fetchB1 hslice (k := 20) (by decide) hpcm2) hpcm2 (by decide)
  obtain ⟨m4, rm4, hpcm4, hmm4, hx5_m4, hrm4⟩ := step_srli_ex (regions := regions)
    (fetchB1 hslice (k := 21) (by decide) hpcm3) hpcm3 (by decide)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx6_m5, hrm5⟩ := step_add_ex (regions := regions)
    (fetchB1 hslice (k := 22) (by decide) hpcm4) hpcm4 (by decide)
  obtain ⟨m6, rm6, hpcm6, hmm6, hx5_m6, hrm6⟩ := step_add_ex (regions := regions)
    (fetchB1 hslice (k := 23) (by decide) hpcm5) hpcm5 (by decide)
  obtain ⟨m7, rm7, hpcm7, hmm7, hx6_m7, hrm7⟩ := step_li12_ex (regions := regions)
    (fetchB1 hslice (k := 24) (by decide) hpcm6) hpcm6 (by decide)
  obtain ⟨m8, rm8, hpcm8, hmm8, hx5_m8, hrm8⟩ := step_mul_ex (regions := regions)
    (fetchB1 hslice (k := 25) (by decide) hpcm7) hpcm7 (by decide)
  obtain ⟨m9, rm9, hpcm9, hmm9, hx12_m9, hrm9⟩ := step_add_ex (regions := regions)
    (fetchB1 hslice (k := 26) (by decide) hpcm8) hpcm8 (by decide)
  obtain ⟨m10, rm10, hpcm10, hmm10, hx10_m10, hrm10⟩ := step_addi_nat_ex (regions := regions)
    (fetchB1 hslice (k := 27) (by decide) hpcm9) hpcm9 (by decide)
    ((hrm9 .x8 (by decide)).trans ((hrm8 .x8 (by decide)).trans ((hrm7 .x8 (by decide)).trans
      ((hrm6 .x8 (by decide)).trans ((hrm5 .x8 (by decide)).trans ((hrm4 .x8 (by decide)).trans
        ((hrm3 .x8 (by decide)).trans ((hrm2 .x8 (by decide)).trans ((hrm1 .x8 (by decide)).trans hregs.hx8))))))))) (by decide)
  obtain ⟨m11, rm11, hpcm11, hmm11, hx11_m11, hrm11⟩ := step_addi_nat_ex (regions := regions)
    (fetchB1 hslice (k := 28) (by decide) hpcm10) hpcm10 (by decide)
    ((hrm10 .x23 (by decide)).trans ((hrm9 .x23 (by decide)).trans ((hrm8 .x23 (by decide)).trans
      ((hrm7 .x23 (by decide)).trans ((hrm6 .x23 (by decide)).trans ((hrm5 .x23 (by decide)).trans
        ((hrm4 .x23 (by decide)).trans ((hrm3 .x23 (by decide)).trans ((hrm2 .x23 (by decide)).trans
          ((hrm1 .x23 (by decide)).trans hregs.hx23)))))))))) (by decide)
  obtain ⟨m12, rm12, hpcm12, hmm12, hx13_m12, hrm12⟩ := step_li12_ex (regions := regions)
    (fetchB1 hslice (k := 29) (by decide) hpcm11) hpcm11 (by decide)
  obtain ⟨ms0, rjm0, hpc_m0, hm_m0, hx1_m0, hr_m0⟩ := step_jal_ex (regions := regions)
    (fetchB1 hslice (k := 30) (by decide) hpcm12) hpcm12 (pcAt_jl_small (by omega) hB.hbMulS) (by decide)
  have h5_m1 : m1.getReg .x5 = BitVec.ofNat 64 (a + t) := by
    rw [hx5_m1, hregs.hx19, hx25, bv64_add]
  have h6_m2 : m2.getReg .x6 = BitVec.ofNat 64 (a + t - 1) := by
    rw [hx6_m2, h5_m1]; exact bv64_sub_one (by omega) (by omega)
  have h5_m3 : m3.getReg .x5 = BitVec.ofNat 64 ((a + t) * (a + t - 1)) := by
    rw [hx5_m3, hrm2 .x5 (by decide), h5_m1, h6_m2, ← BitVec.ofNat_mul]
  have h5_m4 : m4.getReg .x5 = BitVec.ofNat 64 ((a + t) * (a + t - 1) / 2) := by
    rw [hx5_m4, h5_m3]
    apply BitVec.eq_of_toNat_eq
    have hmul_lt : (a + t) * (a + t - 1) < 2 ^ 64 := by
      have h1 : (a + t) * (a + t - 1) ≤ 65 * 65 := Nat.mul_le_mul (by omega) (by omega)
      omega
    rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hmul_lt, bv64_toNat_eq (by omega),
        show (1 : BitVec 6).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have h12_m9 : m9.getReg .x12 = BitVec.ofNat 64 (enumMuAddr muBase (a + t) (a + r)) := by
    rw [hx12_m9, hrm8 .x9 (by decide), hrm7 .x9 (by decide), hrm6 .x9 (by decide), hrm5 .x9 (by decide),
        hrm4 .x9 (by decide), hrm3 .x9 (by decide), hrm2 .x9 (by decide), hrm1 .x9 (by decide), hregs.hx9,
        hx5_m8, hrm7 .x5 (by decide), hx5_m6, hrm5 .x5 (by decide), h5_m4,
        hx6_m5, hrm4 .x19 (by decide), hrm3 .x19 (by decide), hrm2 .x19 (by decide), hrm1 .x19 (by decide), hregs.hx19,
        hrm4 .x22 (by decide), hrm3 .x22 (by decide), hrm2 .x22 (by decide), hrm1 .x22 (by decide), hx22, bv64_add, bv64_add,
        hx6_m7, show signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 56 by decide,
        ← BitVec.ofNat_mul, bv64_add, Nat.mul_comm _ 56]
  have hmm0 : ms0.mem = u1.mem := hm_m0.trans (hmm12.trans (hmm11.trans (hmm10.trans (hmm9.trans
    (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))))))))))
  obtain ⟨u2, rmul, hpcu2, hregu2, hmemu2, hmul_val⟩ := biMulS_spec (L := 7) hB.hMulS htProd14 htSmall7.toRead
    (hmem.hmu_ok t ht2 r (by eomega))
    (Or.inl (by omega))
    (by rcases hmem.hdisj_wmu t ht2 r (by eomega) with h | h <;> eomega)
    (by decide) (by decide) (ret_lt_pow64_of_small (by omega)) hpc_m0 hx1_m0
    ((hr_m0 .x10 (by decide)).trans ((hrm12 .x10 (by decide)).trans ((hrm11 .x10 (by decide)).trans
      (hx10_m10.trans (show _ = BitVec.ofNat 64 (work + OFF_E_TPROD) from rfl)))))
    ((hr_m0 .x11 (by decide)).trans ((hrm12 .x11 (by decide)).trans
      (hx11_m11.trans (by rw [show work + OFF_E_MID + 896 = work + OFF_E_TSMALL by omega]))))
    ((hr_m0 .x12 (by decide)).trans ((hrm12 .x12 (by decide)).trans ((hrm11 .x12 (by decide)).trans
      ((hrm10 .x12 (by decide)).trans h12_m9))))
    ((hr_m0 .x13 (by decide)).trans (hx13_m12.trans (by decide)))
  have hcs_u2 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u2.getReg reg = u1.getReg reg := fun reg hcs h1 =>
    (hregu2 reg (Or.inl hcs)).trans ((hr_m0 reg h1).trans
      ((hrm12 reg (isCS_ne_arg hcs).2.2.2.1).trans
        ((hrm11 reg (isCS_ne_arg hcs).2.1).trans
          ((hrm10 reg (isCS_ne_arg hcs).1).trans
            ((hrm9 reg (isCS_ne_arg hcs).2.2.1).trans
              ((hrm8 reg (isCalleeSaved_isNotTemp_en hcs).1).trans
                ((hrm7 reg (isCalleeSaved_isNotTemp_en hcs).2.1).trans
                  ((hrm6 reg (isCalleeSaved_isNotTemp_en hcs).1).trans
                    ((hrm5 reg (isCalleeSaved_isNotTemp_en hcs).2.1).trans
                      ((hrm4 reg (isCalleeSaved_isNotTemp_en hcs).1).trans
                        ((hrm3 reg (isCalleeSaved_isNotTemp_en hcs).1).trans
                          ((hrm2 reg (isCalleeSaved_isNotTemp_en hcs).2.1).trans
                            (hrm1 reg (isCalleeSaved_isNotTemp_en hcs).1)))))))))))))
  -- 109..115: biAdd(&sjArr[r], &sjArr[r], tProd, 14), t++, JAL 85
  obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_mv_ex (regions := regions)
    (fetchB1 hslice (k := 31) (by decide) hpcu2) hpcu2 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx11_a2, hra2⟩ := step_mv_ex (regions := regions)
    (fetchB1 hslice (k := 32) (by decide) hpca1) hpca1 (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx12_a3, hra3⟩ := step_addi_nat_ex (regions := regions)
    (fetchB1 hslice (k := 33) (by decide) hpca2) hpca2 (by decide)
    ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans ((hcs_u2 .x8 (by decide) (by decide)).trans hregs.hx8))) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx13_a4, hra4⟩ := step_li12_ex (regions := regions)
    (fetchB1 hslice (k := 34) (by decide) hpca3) hpca3 (by decide)
  obtain ⟨as0, rja0, hpc_a0, hm_a0, hx1_a0, hr_a0⟩ := step_jal_ex (regions := regions)
    (fetchB1 hslice (k := 35) (by decide) hpca4) hpca4 (pcAt_jl_small (by omega) hB.hbAdd) (by decide)
  have hma0 : as0.mem = u2.mem := hm_a0.trans (hma4.trans (hma3.trans (hma2.trans hma1)))
  obtain ⟨u3, radd, hpcu3, hregu3, hmemu3, _, hsum_u3⟩ := biAdd_spec hB.hAdd hsj_ok hsj_ok.toRead htProd14.toRead
    (Or.inl rfl) (Or.inr (Or.inr (by eomega))) (by decide)
    (ret_lt_pow64_of_small (by omega)) hpc_a0 hx1_a0
    ((hr_a0 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans
      ((hra2 .x10 (by decide)).trans (hx10_a1.trans ((hcs_u2 .x27 (by decide) (by decide)).trans hx27))))))
    ((hr_a0 .x11 (by decide)).trans ((hra4 .x11 (by decide)).trans ((hra3 .x11 (by decide)).trans
      (hx11_a2.trans ((hra1 .x27 (by decide)).trans ((hcs_u2 .x27 (by decide) (by decide)).trans hx27))))))
    ((hr_a0 .x12 (by decide)).trans ((hra4 .x12 (by decide)).trans
      (hx12_a3.trans (show _ = BitVec.ofNat 64 (work + OFF_E_TPROD) from rfl))))
    ((hr_a0 .x13 (by decide)).trans (hx13_a4.trans (by decide)))
  have hcs_u3 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u3.getReg reg = u1.getReg reg := fun reg hcs h1 =>
    (hregu3 reg hcs).trans ((hr_a0 reg h1).trans
      ((hra4 reg (isCS_ne_arg hcs).2.2.2.1).trans
        ((hra3 reg (isCS_ne_arg hcs).2.2.1).trans
          ((hra2 reg (isCS_ne_arg hcs).2.1).trans
            ((hra1 reg (isCS_ne_arg hcs).1).trans
              (hcs_u2 reg hcs h1))))))
  obtain ⟨u4, r114, hpcu4, hmu4, hx25_4, hru4⟩ := step_addi_nat_ex (regions := regions)
    (fetchB1 hslice (k := 36) (by decide) hpcu3) hpcu3 (by decide)
    ((hcs_u3 .x25 (by decide) (by decide)).trans hx25) (by decide)
  obtain ⟨st', r115, hpct', hmt', hrt'⟩ := step_j_ex (regions := regions)
    (fetchB1 hslice (k := 37) (by decide) hpcu4) hpcu4
    (pcAt_jl_en myBase (by omega) (by decide) (by decide))
  have hprod_as0 : getS as0 (work + OFF_E_TPROD) 14 = x t * MU (a + t) (a + r) := by
    rw [show getS as0 (work + OFF_E_TPROD) 14 = getS u2 (work + OFF_E_TPROD) 14 from
          getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma0], hmul_val,
        show getS ms0 (work + OFF_E_TSMALL) 7 = getS u1 (work + OFF_E_TSMALL) 7 from
          getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmm0], htsmall_u1,
        show getS ms0 (enumMuAddr muBase (a + t) (a + r)) 7 = getS u1 (enumMuAddr muBase (a + t) (a + r)) 7 from
          getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmm0],
        hst.hMU t ht2 r (by eomega)]
  have hacc_as0 : getS as0 (enumSjAddr work r) 14 = ∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r) := by
    rw [← hacc]; exact getS_congr fun j hj => by
      rw [show rdW as0 _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [hma0],
          hmemu2 _ (by eomega) (by eomega)]
      unfold rdW MachineState.getMem; rw [hmm0]
  have hacc_f : getS st' (enumSjAddr work r) 14 = ∑ u ∈ Finset.Ico (r + 1) (t + 1), x u * MU (a + u) (a + r) := by
    rw [show getS st' (enumSjAddr work r) 14 = getS u3 (enumSjAddr work r) 14 from
          getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmt', hmu4]]
    have hadd := getS_add_of_biAdd (hL := by decide) hsum_u3
      (by rw [show 64 * 14 - 1 = 895 by decide, hacc_as0, hprod_as0, ← hsum_succ]; exact (abs_lt.mp hsum_bnd).1.le)
      (by rw [show 64 * 14 - 1 = 895 by decide, hacc_as0, hprod_as0, ← hsum_succ]; exact (abs_lt.mp hsum_bnd).2)
    rw [hadd, hacc_as0, hprod_as0, ← hsum_succ]
  have rB := (((((((((((rm1.thenDo rm2).thenDo rm3).thenDo rm4).thenDo rm5).thenDo rm6).thenDo
    rm7).thenDo rm8).thenDo rm9).thenDo rm10).thenDo rm11).thenDo rm12).thenDo rjm0
  have rC := (((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo rja0
  have rtot := (((GuardedRunsLe.of_exact rB).thenDo rmul).thenDo
    ((GuardedRunsLe.of_exact rC).thenDo radd)).thenDo (GuardedRunsLe.of_exact (r114.thenDo r115))
  refine ⟨st', rtot.mono (by omega) (by omega), hpct',
    hregs.of_fixed (fun reg hf => (hrt' reg).trans ((hru4 reg (isEF_ne_t hf).2.2.2.2.2.1).trans
      (hcs_u3 reg (isEnumFixed_isCalleeSaved hf) (isEF_ne_t hf).1))),
    (hrt' .x22).trans ((hru4 .x22 (by decide)).trans ((hcs_u3 .x22 (by decide) (by decide)).trans hx22)),
    (hrt' .x25).trans hx25_4,
    (hrt' .x27).trans ((hru4 .x27 (by decide)).trans ((hcs_u3 .x27 (by decide) (by decide)).trans hx27)),
    fun addr ha hnot => by
      dsimp only [EnumScratchMod, InRange] at hnot
      rw [show rdW st' addr = rdW u3 addr by unfold rdW MachineState.getMem; rw [hmt', hmu4],
          hmemu3 addr ha (by eomega),
          show rdW as0 addr = rdW u2 addr by unfold rdW MachineState.getMem; rw [hma0],
          hmemu2 addr ha (by eomega)]
      unfold rdW MachineState.getMem; rw [hmm0],
    hacc_f⟩

/-- One iteration `t → t + 1` of the `en_sj` loop (`85..116`). -/
private theorem run_fpEnum_sj_step {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work r t : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {x : Nat → Int} {s0 st : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hr : r < q) (ht1 : r + 1 ≤ t) (ht2 : t < q)
    (hxt_lo : -(2 ^ 62 : Int) ≤ x t) (hxt_hi : x t < (2 : Int) ^ 62)
    (hsum_bnd : |∑ u ∈ Finset.Ico (r + 1) (t + 1), x u * MU (a + u) (a + r)| < (2 : Int) ^ 895)
    (hpc : st.pc = pcAt (myBase + LBL_EN_SJ_LP))
    (hregs : EnumRegs muBase dBase a q bestXOut work st)
    (hx22 : st.getReg .x22 = BitVec.ofNat 64 r)
    (hx25 : st.getReg .x25 = BitVec.ofNat 64 t)
    (hx27 : st.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r))
    (hst : EnumStatic muBase dBase a q work MU D s0 st)
    (hxt_mem : rdW st (enumXAddr work t) = BitVec.ofInt 64 (x t))
    (hacc : getS st (enumSjAddr work r) 14 = ∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r)) :
    ∃ st' : State, GuardedRunsLe regions image st st' 1800 1800 ∧
      st'.pc = pcAt (myBase + LBL_EN_SJ_LP) ∧
      EnumRegs muBase dBase a q bestXOut work st' ∧
      st'.getReg .x22 = BitVec.ofNat 64 r ∧
      st'.getReg .x25 = BitVec.ofNat 64 (t + 1) ∧
      st'.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r) ∧
      MemExcept st st' (fun addr => EnumScratchMod work addr ∨
        InRange addr (enumSjAddr work r) (enumSjAddr work r + 112)) ∧
      getS st' (enumSjAddr work r) 14 = ∑ u ∈ Finset.Ico (r + 1) (t + 1), x u * MU (a + u) (a + r) := by
  have hw := hmem.hwork_ok
  have hw_lt := hw.lt_pow64
  have hq28 := hmem.hq28
  have htSmall7 := work_buf hw (off := OFF_E_TSMALL) (n := 7) (by decide) (by decide)
  have htSmall1 := work_buf hw (off := OFF_E_TSMALL) (n := 1) (by decide) (by decide)
  have hlt : (st.getReg .x25).toNat < (st.getReg .x20).toNat := by
    rw [hx25, hregs.hx20, bv64_toNat_eq (by eomega), bv64_toNat_eq (by eomega)]; exact ht2
  -- 85..88: BGEU nt, load xt = xArr[t]
  obtain ⟨p1, rp1, hpcp1, hmp1, hrp1⟩ := step_bgeu_nt_ex (regions := regions)
    (fetchB1 hslice (k := 7) (by decide) hpc) hpc hlt
  obtain ⟨p2, rp2, hpcp2, hmp2, hx5_2, hrp2⟩ := step_slli_ex (regions := regions)
    (fetchB1 hslice (k := 8) (by decide) hpcp1) hpcp1 (by decide)
  obtain ⟨p3, rp3, hpcp3, hmp3, hx5_3, hrp3⟩ := step_add_ex (regions := regions)
    (fetchB1 hslice (k := 9) (by decide) hpcp2) hpcp2 (by decide)
  have haddr_xt : p3.getReg .x5 + signExtend12 (128 : BitVec 12) = BitVec.ofNat 64 (work + 8 * (OFF_E_X / 8 + t)) := by
    rw [hx5_3, hrp2 .x8 (by decide), hrp1 .x8, hregs.hx8, hx5_2, hrp1 .x25, hx25,
        slli3_eq_mul8 (by omega), bv64_add, show signExtend12 (128 : BitVec 12) = BitVec.ofNat 64 128 by decide,
        bv64_add, show work + 8 * t + 128 = work + 8 * (OFF_E_X / 8 + t) by omega]
  obtain ⟨p4, rp4, hpcp4, hmp4, hx5_4, hrp4⟩ := step_ld_buf_ex (regions := regions) (i := OFF_E_X / 8 + t)
    (fetchB1 hslice (k := 10) (by decide) hpcp3) hpcp3 hw.toRead (by eomega) haddr_xt (by decide)
  have hm4 : p4.mem = st.mem := hmp4.trans (hmp3.trans (hmp2.trans hmp1))
  have h5_4 : p4.getReg .x5 = BitVec.ofInt 64 (x t) := by
    rw [hx5_4, show rdW p3 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hmp3, hmp2, hmp1],
        show work + 8 * (OFF_E_X / 8 + t) = enumXAddr work t by eomega, hxt_mem]
  have hreg4_ne5 : ∀ reg, reg ≠ .x5 → p4.getReg reg = st.getReg reg := fun reg hne =>
    (hrp4 reg hne).trans ((hrp3 reg hne).trans ((hrp2 reg hne).trans (hrp1 reg)))
  have hsum_succ : ∑ u ∈ Finset.Ico (r + 1) (t + 1), x u * MU (a + u) (a + r) =
      (∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r)) + x t * MU (a + t) (a + r) := by
    rw [Finset.sum_Ico_succ_top ht1]
  by_cases hxt0 : x t = 0
  · have h5_0 : p4.getReg .x5 = p4.getReg .x0 := by rw [h5_4, hxt0, getReg_x0]; rfl
    obtain ⟨p5, rp5, hpcp5, hmp5, hrp5⟩ := step_beq_taken_ex (regions := regions)
      (fetchB1 hslice (k := 11) (by decide) hpcp4) hpcp4 h5_0
      (pcAt_br_en myBase (by omega) (by decide) (by decide))
    obtain ⟨p6, rp6, hpcp6, hmp6, hx25_6, hrp6⟩ := step_addi_nat_ex (regions := regions)
      (fetchB1 hslice (k := 36) (by decide) hpcp5) hpcp5 (by decide)
      ((hrp5 .x25).trans ((hreg4_ne5 .x25 (by decide)).trans hx25)) (by decide)
    obtain ⟨st', rp7, hpcp7, hmp7, hrp7⟩ := step_j_ex (regions := regions)
      (fetchB1 hslice (k := 37) (by decide) hpcp6) hpcp6
      (pcAt_jl_en myBase (by omega) (by decide) (by decide))
    have hm_all : st'.mem = st.mem := hmp7.trans (hmp6.trans (hmp5.trans hm4))
    have rtot := (((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6).thenDo rp7
    refine ⟨st', (GuardedRunsLe.of_exact rtot).mono (by omega) (by omega), hpcp7,
      hregs.of_fixed (fun reg hf => (hrp7 reg).trans ((hrp6 reg (isEF_ne_t hf).2.2.2.2.2.1).trans
        ((hrp5 reg).trans (hreg4_ne5 reg (isEF_ne_t hf).2.1)))),
      (hrp7 .x22).trans ((hrp6 .x22 (by decide)).trans ((hrp5 .x22).trans ((hreg4_ne5 .x22 (by decide)).trans hx22))),
      (hrp7 .x25).trans hx25_6,
      (hrp7 .x27).trans ((hrp6 .x27 (by decide)).trans ((hrp5 .x27).trans ((hreg4_ne5 .x27 (by decide)).trans hx27))),
      MemExcept.of_mem_eq hm_all _,
      by rw [show getS st' (enumSjAddr work r) 14 = getS st (enumSjAddr work r) 14 from
             getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_all],
             hacc, hsum_succ, hxt0, Int.zero_mul, Int.add_zero]⟩
  · have h5_ne : p4.getReg .x5 ≠ p4.getReg .x0 := by
      rw [h5_4, getReg_x0]; intro h
      have hi := congrArg BitVec.toInt h
      rw [bv64_ofInt_toInt_eq (by omega) (by omega), show (0#64).toInt = 0 from rfl] at hi
      exact hxt0 hi
    obtain ⟨q0, rq0, hpcq0, hmq0, hrq0⟩ := step_beq_nt_ex (regions := regions)
      (fetchB1 hslice (k := 11) (by decide) hpcp4) hpcp4 h5_ne
    -- 90..95: tSmall = sext(xt, 1 -> 7)
    obtain ⟨q1, rq1, hpcq1, hwrq1, hfrq1, hrq1⟩ := step_sd_buf_ex (regions := regions) (i := 0)
      (fetchB1 hslice (k := 12) (by decide) hpcq0) hpcq0 htSmall1 (by decide)
      (by rw [hrq0 .x23, hreg4_ne5 .x23 (by decide), hregs.hx23,
              show signExtend12 (896 : BitVec 12) = BitVec.ofNat 64 896 by decide, bv64_add,
              show work + OFF_E_MID + 896 = work + OFF_E_TSMALL + 8 * 0 by omega])
    obtain ⟨q2, rq2, hpcq2, hmq2, hx10_q2, hrq2⟩ := step_addi_nat_ex (regions := regions)
      (fetchB1 hslice (k := 13) (by decide) hpcq1) hpcq1 (by decide)
      ((hrq1 .x23).trans ((hrq0 .x23).trans ((hreg4_ne5 .x23 (by decide)).trans hregs.hx23))) (by decide)
    obtain ⟨q3, rq3, hpcq3, hmq3, hx11_q3, hrq3⟩ := step_addi_nat_ex (regions := regions)
      (fetchB1 hslice (k := 14) (by decide) hpcq2) hpcq2 (by decide)
      ((hrq2 .x23 (by decide)).trans ((hrq1 .x23).trans ((hrq0 .x23).trans ((hreg4_ne5 .x23 (by decide)).trans hregs.hx23)))) (by decide)
    obtain ⟨q4, rq4, hpcq4, hmq4, hx12_q4, hrq4⟩ := step_li12_ex (regions := regions)
      (fetchB1 hslice (k := 15) (by decide) hpcq3) hpcq3 (by decide)
    obtain ⟨q5, rq5, hpcq5, hmq5, hx13_q5, hrq5⟩ := step_li12_ex (regions := regions)
      (fetchB1 hslice (k := 16) (by decide) hpcq4) hpcq4 (by decide)
    obtain ⟨qs0, rjs0, hpc_s0, hm_s0, hx1_s0, hr_s0⟩ := step_jal_ex (regions := regions)
      (fetchB1 hslice (k := 17) (by decide) hpcq5) hpcq5 (pcAt_jl_small (by omega) hB.hbSext) (by decide)
    have hms0 : qs0.mem = q1.mem := hm_s0.trans (hmq5.trans (hmq4.trans (hmq3.trans hmq2)))
    obtain ⟨u1, rsext, hpcu1, hmemu1, hregu1, hsext1⟩ := biSext_spec hB.hSext htSmall7 htSmall1.toRead
      (by decide) (by decide) (by decide) (Or.inl rfl) (ret_lt_pow64_of_small (by omega)) hpc_s0 hx1_s0
      ((hr_s0 .x10 (by decide)).trans ((hrq5 .x10 (by decide)).trans ((hrq4 .x10 (by decide)).trans ((hrq3 .x10 (by decide)).trans
        (hx10_q2.trans (by rw [show work + OFF_E_MID + 896 = work + OFF_E_TSMALL by omega]))))))
      ((hr_s0 .x11 (by decide)).trans ((hrq5 .x11 (by decide)).trans ((hrq4 .x11 (by decide)).trans
        (hx11_q3.trans (by rw [show work + OFF_E_MID + 896 = work + OFF_E_TSMALL by omega])))))
      ((hr_s0 .x12 (by decide)).trans ((hrq5 .x12 (by decide)).trans (hx12_q4.trans (by decide))))
      ((hr_s0 .x13 (by decide)).trans (hx13_q5.trans (by decide)))
    have hcs_u1 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u1.getReg reg = st.getReg reg := fun reg hcs h1 =>
      (hregu1 reg hcs).trans ((hr_s0 reg h1).trans
        ((hrq5 reg (isCS_ne_arg hcs).2.2.2.1).trans
          ((hrq4 reg (isCS_ne_arg hcs).2.2.1).trans
            ((hrq3 reg (isCS_ne_arg hcs).2.1).trans
              ((hrq2 reg (isCS_ne_arg hcs).1).trans
                ((hrq1 reg).trans ((hrq0 reg).trans (hreg4_ne5 reg (isCalleeSaved_isNotTemp_en hcs).1))))))))
    have hmem_st_u1 : MemExcept st u1 (EnumScratchMod work) := fun addr ha hnot => by
      dsimp only [EnumScratchMod, InRange] at hnot
      rw [hmemu1 addr ha (by eomega),
          show rdW qs0 addr = rdW q1 addr by unfold rdW MachineState.getMem; rw [hms0],
          hfrq1 addr ha (by eomega)]
      unfold rdW MachineState.getMem; rw [hmq0, hm4]
    have htsmall_u1 : getS u1 (work + OFF_E_TSMALL) 7 = x t := by
      rw [hsext1, getS_one_eq_toInt, show rdW qs0 _ = rdW q1 _ by unfold rdW MachineState.getMem; rw [hms0],
          show work + OFF_E_TSMALL = work + OFF_E_TSMALL + 8 * 0 by omega, hwrq1, hrq0 .x5, h5_4,
          bv64_ofInt_toInt_eq (by eomega) (by eomega)]
    have hacc_u1 : getS u1 (enumSjAddr work r) 14 = ∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r) := by
      rw [← hacc]; exact hmem_st_u1.getS_eq (by eomega) (fun _ _ h => by
        dsimp only [EnumScratchMod, InRange] at h
        rcases h with h | h <;> eomega)
    have hst_u1 := enumStatic_of_dfsMod hmem hr hst (hmem_st_u1.mono fun _ h => Or.inl h)
    obtain ⟨st', rtail, hpct', hregst', hx22', hx25', hx27', hmem_u1_st', hacc_f⟩ :=
      run_fpEnum_sj_mul_add hslice hB hmy hmem hr ht1 ht2 hsum_bnd hpcu1
        (hregs.of_fixed fun reg hf => hcs_u1 reg (isEnumFixed_isCalleeSaved hf) (isEF_ne_t hf).1)
        ((hcs_u1 .x22 (by decide) (by decide)).trans hx22)
        ((hcs_u1 .x25 (by decide) (by decide)).trans hx25)
        ((hcs_u1 .x27 (by decide) (by decide)).trans hx27)
        hst_u1 htsmall_u1 hacc_u1
    have rA := (((((((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rq0).thenDo rq1).thenDo rq2).thenDo
      rq3).thenDo rq4).thenDo rq5).thenDo rjs0
    have rtot := ((GuardedRunsLe.of_exact rA).thenDo (GuardedRunsLe.of_exact rsext)).thenDo rtail
    exact ⟨st', rtot.mono (by omega) (by omega), hpct', hregst', hx22', hx25', hx27',
      (hmem_st_u1.mono fun _ h => Or.inl h).trans hmem_u1_st', hacc_f⟩

/-- Verified `en_fresh_sj` (`78..116`): computes `sjArr[r] = fpSj MU a r q x` and sets `x27 = &sjArr[r]`. -/
theorem run_fpEnum_fresh_sj {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work r : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {x : Nat → Int} {s0 s : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hr : r < q)
    (hx_bnd : ∀ t, r < t → t < q → -(2 ^ 62 : Int) ≤ x t ∧ x t < (2 : Int) ^ 62)
    (hsum_bnd : ∀ m, r + 1 ≤ m → m ≤ q →
      |∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| < (2 : Int) ^ 895)
    (hpc : s.pc = pcAt (myBase + LBL_EN_FRESH))
    (hregs : EnumRegs muBase dBase a q bestXOut work s)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hst : EnumStatic muBase dBase a q work MU D s0 s)
    (hx_mem : ∀ u, r < u → u < q → rdW s (enumXAddr work u) = BitVec.ofInt 64 (x u)) :
    ∃ sf : State, GuardedRunsLe regions image s sf (cyEnFreshSj q) (cyEnFreshSj q) ∧
      sf.pc = pcAt (myBase + LBL_EN_FRESH_IV) ∧
      EnumRegs muBase dBase a q bestXOut work sf ∧
      sf.getReg .x22 = BitVec.ofNat 64 r ∧
      sf.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r) ∧
      MemExcept s sf (fun addr => EnumScratchMod work addr ∨
        InRange addr (enumSjAddr work r) (enumSjAddr work r + 112)) ∧
      getS sf (enumSjAddr work r) 14 = fpSj MU a r q x := by
  have hw := hmem.hwork_ok
  have hw_lt := hw.lt_pow64
  have hq28 := hmem.hq28
  have hsj_ok : BufOk regions image (enumSjAddr work r) 14 true := by
    have h := work_buf hw (off := OFF_E_SJ + 112 * r) (n := 14) (by eomega) (by eomega)
    rwa [← Nat.add_assoc] at h
  -- 78..84: x27 = &sjArr[r], biZero(&sjArr[r], 14), x25 = r + 1
  obtain ⟨z1, rz1, hpcz1, hmz1, hx5_z1, hrz1⟩ := step_li12_ex (regions := regions)
    (fetchB1 hslice (k := 0) (by decide) hpc) hpc (by decide)
  obtain ⟨z2, rz2, hpcz2, hmz2, hx5_z2, hrz2⟩ := step_mul_ex (regions := regions)
    (fetchB1 hslice (k := 1) (by decide) hpcz1) hpcz1 (by decide)
  obtain ⟨z3, rz3, hpcz3, hmz3, hx27_z3, hrz3⟩ := step_add_ex (regions := regions)
    (fetchB1 hslice (k := 2) (by decide) hpcz2) hpcz2 (by decide)
  have h27_z3 : z3.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r) := by
    rw [hx27_z3, hrz2 .x24 (by decide), hrz1 .x24 (by decide), hregs.hx24,
        hx5_z2, hrz1 .x22 (by decide), hx22, hx5_z1,
        show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide,
        ← BitVec.ofNat_mul, bv64_add, Nat.mul_comm r 112]
  obtain ⟨z4, rz4, hpcz4, hmz4, hx10_z4, hrz4⟩ := step_mv_ex (regions := regions)
    (fetchB1 hslice (k := 3) (by decide) hpcz3) hpcz3 (by decide)
  obtain ⟨z5, rz5, hpcz5, hmz5, hx11_z5, hrz5⟩ := step_li12_ex (regions := regions)
    (fetchB1 hslice (k := 4) (by decide) hpcz4) hpcz4 (by decide)
  obtain ⟨zz0, rjz0, hpc_z0, hm_z0, hx1_z0, hr_z0⟩ := step_jal_ex (regions := regions)
    (fetchB1 hslice (k := 5) (by decide) hpcz5) hpcz5 (pcAt_jl_small (by omega) hB.hbZero) (by decide)
  obtain ⟨u1, rzu1, hpcu1, hregu1, hmemu1, hzu1⟩ := biZero_spec hB.hZero hsj_ok (by decide)
    (ret_lt_pow64_of_small (by omega)) hpc_z0 hx1_z0
    ((hr_z0 .x10 (by decide)).trans ((hrz5 .x10 (by decide)).trans (hx10_z4.trans h27_z3)))
    ((hr_z0 .x11 (by decide)).trans (hx11_z5.trans (by decide)))
  have hcs_u1 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → reg ≠ .x27 → u1.getReg reg = s.getReg reg := fun reg hcs h1 h27 =>
    (hregu1 reg (isCalleeSaved_isNotTemp_en hcs)).trans ((hr_z0 reg h1).trans
      ((hrz5 reg (isCS_ne_arg hcs).2.1).trans
        ((hrz4 reg (isCS_ne_arg hcs).1).trans
          ((hrz3 reg h27).trans ((hrz2 reg (isCalleeSaved_isNotTemp_en hcs).1).trans
            (hrz1 reg (isCalleeSaved_isNotTemp_en hcs).1))))))
  have h27_u1 : u1.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r) :=
    (hregu1 .x27 (by decide)).trans ((hr_z0 .x27 (by decide)).trans ((hrz5 .x27 (by decide)).trans ((hrz4 .x27 (by decide)).trans h27_z3)))
  obtain ⟨u2, rz84, hpcu2, hmu2, hx25_u2, hru2⟩ := step_addi_nat_ex (regions := regions)
    (fetchB1 hslice (k := 6) (by decide) hpcu1) hpcu1 (by decide)
    ((hcs_u1 .x22 (by decide) (by decide) (by decide)).trans hx22) (by decide)
  have hmz0 : zz0.mem = s.mem := hm_z0.trans (hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans hmz1))))
  have hmem_s_u2 : MemExcept s u2 (fun addr => EnumScratchMod work addr ∨
      InRange addr (enumSjAddr work r) (enumSjAddr work r + 112)) := fun addr ha hnot => by
    rw [show rdW u2 addr = rdW u1 addr by unfold rdW MachineState.getMem; rw [hmu2],
        hmemu1 addr ha (by unfold InRange at hnot; eomega)]
    unfold rdW MachineState.getMem; rw [hmz0]
  have hregs_u2 : EnumRegs muBase dBase a q bestXOut work u2 :=
    hregs.of_fixed fun reg hf =>
      (hru2 reg (isEF_ne_t hf).2.2.2.2.2.1).trans
        (hcs_u1 reg (isEnumFixed_isCalleeSaved hf) (isEF_ne_t hf).1 (isEF_ne_t hf).2.2.2.2.2.2.2)
  -- Loop `k = 0 .. q - (r + 1)` via `GuardedRunsLe.loop_up`
  let PMod : Nat → Prop := fun addr => EnumScratchMod work addr ∨
    InRange addr (enumSjAddr work r) (enumSjAddr work r + 112)
  have hstep : ∀ (k : Nat) (st : State), k < q - (r + 1) →
      (st.pc = pcAt (myBase + LBL_EN_SJ_LP) ∧
       EnumRegs muBase dBase a q bestXOut work st ∧
       st.getReg .x22 = BitVec.ofNat 64 r ∧
       st.getReg .x25 = BitVec.ofNat 64 (r + 1 + k) ∧
       st.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r) ∧
       MemExcept s st PMod ∧
       getS st (enumSjAddr work r) 14 = ∑ u ∈ Finset.Ico (r + 1) (r + 1 + k), x u * MU (a + u) (a + r)) →
      ∃ st', GuardedRunsLe regions image st st' 1800 1800 ∧ MemExcept st st' PMod ∧
        (st'.pc = pcAt (myBase + LBL_EN_SJ_LP) ∧
         EnumRegs muBase dBase a q bestXOut work st' ∧
         st'.getReg .x22 = BitVec.ofNat 64 r ∧
         st'.getReg .x25 = BitVec.ofNat 64 (r + 1 + (k + 1)) ∧
         st'.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r) ∧
         MemExcept s st' PMod ∧
         getS st' (enumSjAddr work r) 14 = ∑ u ∈ Finset.Ico (r + 1) (r + 1 + (k + 1)), x u * MU (a + u) (a + r)) := by
    intro k st hk ⟨hpck, hregsk, hx22k, hx25k, hx27k, hmemk, hacck⟩
    have hstk : EnumStatic muBase dBase a q work MU D s0 st :=
      enumStatic_of_dfsMod hmem hr hst (hmemk.mono fun addr h => by
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; eomega, by unfold InRange at h; eomega⟩)))))))
    have hxtk : rdW st (enumXAddr work (r + 1 + k)) = BitVec.ofInt 64 (x (r + 1 + k)) := by
      rw [hmemk _ (by eomega) (by
        dsimp only [PMod, EnumScratchMod, InRange]; eomega),
        hx_mem (r + 1 + k) (by eomega) (by eomega)]
    obtain ⟨st', rstep, hpc', hregs', hx22', hx25', hx27', hmem', hacc'⟩ :=
      run_fpEnum_sj_step hslice hB hmy hmem hr (by eomega) (by eomega)
        (hx_bnd (r + 1 + k) (by eomega) (by eomega)).1 (hx_bnd (r + 1 + k) (by eomega) (by eomega)).2
        (hsum_bnd (r + 1 + k + 1) (by eomega) (by eomega)) hpck hregsk hx22k hx25k hx27k hstk hxtk hacck
    exact ⟨st', rstep, hmem', hpc', hregs', hx22', by simpa only [Nat.add_assoc] using hx25', hx27',
      hmemk.trans hmem', by simpa only [Nat.add_assoc] using hacc'⟩
  have h0 : u2.pc = pcAt (myBase + LBL_EN_SJ_LP) ∧
      EnumRegs muBase dBase a q bestXOut work u2 ∧
      u2.getReg .x22 = BitVec.ofNat 64 r ∧
      u2.getReg .x25 = BitVec.ofNat 64 (r + 1 + 0) ∧
      u2.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r) ∧
      MemExcept s u2 PMod ∧
      getS u2 (enumSjAddr work r) 14 = ∑ u ∈ Finset.Ico (r + 1) (r + 1 + 0), x u * MU (a + u) (a + r) :=
    ⟨hpcu2, hregs_u2, (hru2 .x22 (by decide)).trans ((hcs_u1 .x22 (by decide) (by decide) (by decide)).trans hx22),
     by rw [Nat.add_zero]; exact hx25_u2, (hru2 .x27 (by decide)).trans h27_u1, hmem_s_u2,
     by rw [Nat.add_zero, Finset.Ico_self, Finset.sum_empty,
            show getS u2 (enumSjAddr work r) 14 = getS u1 (enumSjAddr work r) 14 from
              getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmu2]]
        exact getS_eq_zero_of_getU_zero (by decide) hzu1⟩
  obtain ⟨sl, rloop, _, hpcl, hregsl, hx22l, hx25l, hx27l, hmeml, haccl⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemExcept a b PMod) (fun a => MemExcept.refl a PMod)
      (fun _ _ _ => MemExcept.trans) (q - (r + 1)) hstep h0
  have hge : (sl.getReg .x20).toNat ≤ (sl.getReg .x25).toNat := by
    rw [hregsl.hx20, hx25l, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
  obtain ⟨sf, rex, hpcf, hmf, hrf⟩ := step_bgeu_taken_ex (regions := regions)
    (fetchB1 hslice (k := 7) (by decide) hpcl) hpcl hge
    (pcAt_br_en myBase (by omega) (by decide) (by decide))
  have rpre := (((((rz1.thenDo rz2).thenDo rz3).thenDo rz4).thenDo rz5).thenDo rjz0)
  have rtot := ((((GuardedRunsLe.of_exact rpre).thenDo rzu1).thenDo (GuardedRunsLe.of_exact rz84)).thenDo
    rloop).thenDo (GuardedRunsLe.of_exact rex)
  have hcyc : 10 + (3 + 6 * 14) + (q - (r + 1)) * 1800 ≤ cyEnFreshSj q := by
    have : (q - (r + 1)) * 1800 ≤ q * 1800 := Nat.mul_le_mul_right 1800 (by omega)
    unfold cyEnFreshSj; omega
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf, hregsl.of_fixed (fun reg _ => hrf reg),
    (hrf .x22).trans hx22l, (hrf .x27).trans hx27l, hmeml.trans (MemExcept.of_mem_eq hmf _),
    by rw [show getS sf (enumSjAddr work r) 14 = getS sl (enumSjAddr work r) 14 from
           getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf], haccl,
           show r + 1 + (q - (r + 1)) = q by eomega]; rfl⟩

-- =====================================================================
-- Section 6: Verified `en_fresh_iv` (`116..180`)
-- =====================================================================

/-- `en_fresh_iv` part 1a-i (`116..133`): shifts `remArr[r+1]` left by 2 words into `tProd` and sign-extends `D[a+r]` into `tDivD`. -/
private theorem run_fpEnum_iv_shl_sext {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work r : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {rem : Int} {s0 s : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hr : r < q) (hDr_pos : 0 < D (a + r)) (hrem_pos : 0 < rem)
    (hpc : s.pc = pcAt (myBase + LBL_EN_FRESH_IV))
    (hregs : EnumRegs muBase dBase a q bestXOut work s)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r))
    (hst : EnumStatic muBase dBase a q work MU D s0 s)
    (hrem_mem : getS s (enumRemAddr work (r + 1)) 14 = rem) :
    ∃ u2 : State, GuardedRunsLe regions image s u2 600 600 ∧
      u2.pc = pcAt (myBase + 133) ∧
      EnumRegs muBase dBase a q bestXOut work u2 ∧
      u2.getReg .x22 = BitVec.ofNat 64 r ∧
      u2.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r) ∧
      MemExcept s u2 (EnumScratchMod work) ∧
      getU u2 (work + OFF_E_TPROD) 16 = rem.toNat * 2 ^ 128 ∧
      getU u2 (work + OFF_E_TDIVD) 16 = (D (a + r)).toNat := by
  have hw := hmem.hwork_ok
  have hw_lt := hw.lt_pow64
  have hq28 := hmem.hq28; have haq65 := hmem.haq65
  have hrem_ok : BufOk regions image (enumRemAddr work (r + 1)) 14 true := by
    have h := work_buf hw (off := OFF_E_REM + 112 * (r + 1)) (n := 14) (by eomega) (by eomega)
    rwa [← Nat.add_assoc] at h
  have htProd16 := work_buf hw (off := OFF_E_TPROD) (n := 16) (by decide) (by decide)
  have htDivD16 := work_buf hw (off := OFF_E_TDIVD) (n := 16) (by decide) (by decide)
  -- 116..124: biShlWords(tProd, &remArr[r+1], 14, 2)
  obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 0) (by decide) hpc) hpc (by decide) hx22 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx6_a2, hra2⟩ := step_li12_ex (regions := regions)
    (fetchB2 hslice (k := 1) (by decide) hpca1) hpca1 (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx5_a3, hra3⟩ := step_mul_ex (regions := regions)
    (fetchB2 hslice (k := 2) (by decide) hpca2) hpca2 (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx6_a4, hra4⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 3) (by decide) hpca3) hpca3 (by decide)
    ((hra3 .x23 (by decide)).trans ((hra2 .x23 (by decide)).trans ((hra1 .x23 (by decide)).trans hregs.hx23))) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx11_a5, hra5⟩ := step_add_ex (regions := regions)
    (fetchB2 hslice (k := 4) (by decide) hpca4) hpca4 (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx10_a6, hra6⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 5) (by decide) hpca5) hpca5 (by decide)
    ((hra5 .x8 (by decide)).trans ((hra4 .x8 (by decide)).trans ((hra3 .x8 (by decide)).trans
      ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans hregs.hx8))))) (by decide)
  obtain ⟨a7, ra7, hpca7, hma7, hx12_a7, hra7⟩ := step_li12_ex (regions := regions)
    (fetchB2 hslice (k := 6) (by decide) hpca6) hpca6 (by decide)
  obtain ⟨a8, ra8, hpca8, hma8, hx13_a8, hra8⟩ := step_li12_ex (regions := regions)
    (fetchB2 hslice (k := 7) (by decide) hpca7) hpca7 (by decide)
  obtain ⟨as0, rja0, hpc_a0, hm_a0, hx1_a0, hr_a0⟩ := step_jal_ex (regions := regions)
    (fetchB2 hslice (k := 8) (by decide) hpca8) hpca8 (pcAt_jl_small (by omega) hB.hbShlW) (by decide)
  have h11_a5 : a5.getReg .x11 = BitVec.ofNat 64 (enumRemAddr work (r + 1)) := by
    rw [hx11_a5, hx6_a4, hra4 .x5 (by decide), hx5_a3, hra2 .x5 (by decide), hx5_a1, hx6_a2,
        show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, ← BitVec.ofNat_mul, bv64_add,
        show work + OFF_E_MID + 1024 + (r + 1) * 112 = enumRemAddr work (r + 1) by eomega]
  have hma0 : as0.mem = s.mem := hm_a0.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))
  obtain ⟨u1, rshl1, hpcu1, hmemu1, hregu1, hshl_u1, _⟩ := biShlWords_spec (L := 14) (W := 2) hB.hShlW htProd16 hrem_ok.toRead
    (by decide) (by decide) (Or.inl (by eomega))
    (ret_lt_pow64_of_small (by omega)) hpc_a0 hx1_a0
    ((hr_a0 .x10 (by decide)).trans ((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans
      (hx10_a6.trans (show _ = BitVec.ofNat 64 (work + OFF_E_TPROD) from rfl)))))
    ((hr_a0 .x11 (by decide)).trans ((hra8 .x11 (by decide)).trans ((hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans h11_a5))))
    ((hr_a0 .x12 (by decide)).trans ((hra8 .x12 (by decide)).trans (hx12_a7.trans (by decide))))
    ((hr_a0 .x13 (by decide)).trans (hx13_a8.trans (by decide)))
  have hcs_u1 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u1.getReg reg = s.getReg reg := fun reg hcs h1 =>
    (hregu1 reg hcs).trans ((hr_a0 reg h1).trans
      ((hra8 reg (isCS_ne_arg hcs).2.2.2.1).trans
        ((hra7 reg (isCS_ne_arg hcs).2.2.1).trans
          ((hra6 reg (isCS_ne_arg hcs).1).trans
            ((hra5 reg (isCS_ne_arg hcs).2.1).trans
              ((hra4 reg (isCalleeSaved_isNotTemp_en hcs).2.1).trans
                ((hra3 reg (isCalleeSaved_isNotTemp_en hcs).1).trans
                  ((hra2 reg (isCalleeSaved_isNotTemp_en hcs).2.1).trans
                    (hra1 reg (isCalleeSaved_isNotTemp_en hcs).1)))))))))
  have hprod_u1 : getU u1 (work + OFF_E_TPROD) 16 = rem.toNat * 2 ^ 128 := by
    have hrem_u : getU as0 (enumRemAddr work (r + 1)) 14 = rem.toNat := by
      have hgs : getS as0 (enumRemAddr work (r + 1)) 14 = rem := by
        rw [show getS as0 (enumRemAddr work (r + 1)) 14 = getS s (enumRemAddr work (r + 1)) 14 from
          getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma0], hrem_mem]
      have hu := getU_eq_of_getS_nonneg (s := as0) (ptr := enumRemAddr work (r + 1)) (L := 14) (by decide)
        (by rw [hgs]; exact Int.le_of_lt hrem_pos)
      exact Int.ofNat.inj (hu.trans (hgs.trans (Int.toNat_of_nonneg (Int.le_of_lt hrem_pos)).symm))
    rw [hshl_u1, hrem_u]
  -- 125..132: biSext(tDivD, &D[a+r], 14, 16)
  obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_add_ex (regions := regions)
    (fetchB2 hslice (k := 9) (by decide) hpcu1) hpcu1 (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hx6_b2, hrb2⟩ := step_li12_ex (regions := regions)
    (fetchB2 hslice (k := 10) (by decide) hpcb1) hpcb1 (by decide)
  obtain ⟨b3, rb3, hpcb3, hmb3, hx5_b3, hrb3⟩ := step_mul_ex (regions := regions)
    (fetchB2 hslice (k := 11) (by decide) hpcb2) hpcb2 (by decide)
  obtain ⟨b4, rb4, hpcb4, hmb4, hx11_b4, hrb4⟩ := step_add_ex (regions := regions)
    (fetchB2 hslice (k := 12) (by decide) hpcb3) hpcb3 (by decide)
  obtain ⟨b5, rb5, hpcb5, hmb5, hx10_b5, hrb5⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 13) (by decide) hpcb4) hpcb4 (by decide)
    ((hrb4 .x23 (by decide)).trans ((hrb3 .x23 (by decide)).trans ((hrb2 .x23 (by decide)).trans
      ((hrb1 .x23 (by decide)).trans ((hcs_u1 .x23 (by decide) (by decide)).trans hregs.hx23))))) (by decide)
  obtain ⟨b6, rb6, hpcb6, hmb6, hx12_b6, hrb6⟩ := step_li12_ex (regions := regions)
    (fetchB2 hslice (k := 14) (by decide) hpcb5) hpcb5 (by decide)
  obtain ⟨b7, rb7, hpcb7, hmb7, hx13_b7, hrb7⟩ := step_li12_ex (regions := regions)
    (fetchB2 hslice (k := 15) (by decide) hpcb6) hpcb6 (by decide)
  obtain ⟨bs0, rjb0, hpc_b0, hm_b0, hx1_b0, hr_b0⟩ := step_jal_ex (regions := regions)
    (fetchB2 hslice (k := 16) (by decide) hpcb7) hpcb7 (pcAt_jl_small (by omega) hB.hbSext) (by decide)
  have h11_b4 : b4.getReg .x11 = BitVec.ofNat 64 (enumDAddr dBase (a + r)) := by
    rw [hx11_b4, hrb3 .x18 (by decide), hrb2 .x18 (by decide), hrb1 .x18 (by decide),
        (hcs_u1 .x18 (by decide) (by decide)).trans hregs.hx18,
        hx5_b3, hrb2 .x5 (by decide), hx5_b1, (hcs_u1 .x19 (by decide) (by decide)).trans hregs.hx19,
        (hcs_u1 .x22 (by decide) (by decide)).trans hx22, bv64_add, hx6_b2,
        show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, ← BitVec.ofNat_mul, bv64_add,
        Nat.mul_comm (a + r) 112]
  have hmb0 : bs0.mem = u1.mem := hm_b0.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))))))
  have hdisj_d : work + OFF_E_TDIVD + 8 * 16 ≤ enumDAddr dBase (a + r) ∨
      enumDAddr dBase (a + r) + 8 * 14 ≤ work + OFF_E_TDIVD := by
    rcases hmem.hdisj_wd r hr with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  obtain ⟨u2, rsext2, hpcu2, hmemu2, hregu2, hsext_u2⟩ := biSext_spec hB.hSext htDivD16 (hmem.hd_ok r hr)
    (by decide) (by decide) (by decide) (Or.inr hdisj_d)
    (ret_lt_pow64_of_small (by omega)) hpc_b0 hx1_b0
    ((hr_b0 .x10 (by decide)).trans ((hrb7 .x10 (by decide)).trans ((hrb6 .x10 (by decide)).trans
      (hx10_b5.trans (by rw [show work + OFF_E_MID + 256 = work + OFF_E_TDIVD by omega])))))
    ((hr_b0 .x11 (by decide)).trans ((hrb7 .x11 (by decide)).trans ((hrb6 .x11 (by decide)).trans ((hrb5 .x11 (by decide)).trans h11_b4))))
    ((hr_b0 .x12 (by decide)).trans ((hrb7 .x12 (by decide)).trans (hx12_b6.trans (by decide))))
    ((hr_b0 .x13 (by decide)).trans (hx13_b7.trans (by decide)))
  have hcs_u2 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u2.getReg reg = s.getReg reg := fun reg hcs h1 =>
    (hregu2 reg hcs).trans ((hr_b0 reg h1).trans
      ((hrb7 reg (isCS_ne_arg hcs).2.2.2.1).trans
        ((hrb6 reg (isCS_ne_arg hcs).2.2.1).trans
          ((hrb5 reg (isCS_ne_arg hcs).1).trans
            ((hrb4 reg (isCS_ne_arg hcs).2.1).trans
              ((hrb3 reg (isCalleeSaved_isNotTemp_en hcs).1).trans
                ((hrb2 reg (isCalleeSaved_isNotTemp_en hcs).2.1).trans
                  ((hrb1 reg (isCalleeSaved_isNotTemp_en hcs).1).trans (hcs_u1 reg hcs h1)))))))))
  have hden_u2 : getU u2 (work + OFF_E_TDIVD) 16 = (D (a + r)).toNat := by
    have hgs : getS u2 (work + OFF_E_TDIVD) 16 = D (a + r) := by
      have hd_lt := (hmem.hd_ok r hr).lt_pow64
      have hdw := hmem.hdisj_wd r hr
      rw [hsext_u2, show getS bs0 (enumDAddr dBase (a + r)) 14 = getS s (enumDAddr dBase (a + r)) 14 from
        getS_congr fun j hj => by
          rw [show rdW bs0 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hmb0],
              hmemu1 _ (by omega) (by
                rcases hdw with h | h
                · exact Or.inr (by omega)
                · exact Or.inl (by omega))]
          unfold rdW MachineState.getMem; rw [hma0], hst.hD r hr]
    have hu := getU_eq_of_getS_nonneg (s := u2) (ptr := work + OFF_E_TDIVD) (L := 16) (by decide)
      (by rw [hgs]; exact Int.le_of_lt hDr_pos)
    exact Int.ofNat.inj (hu.trans (hgs.trans (Int.toNat_of_nonneg (Int.le_of_lt hDr_pos)).symm))
  have hprod_u2 : getU u2 (work + OFF_E_TPROD) 16 = rem.toNat * 2 ^ 128 := by
    rw [← hprod_u1]; exact getU_congr fun j hj => by
      rw [hmemu2 _ (by omega) (Or.inl (by omega))]
      unfold rdW MachineState.getMem; rw [hmb0]
  have rA := (((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo rja0
  have rB := ((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rjb0
  have rtot := ((GuardedRunsLe.of_exact rA).thenDo (GuardedRunsLe.of_exact rshl1)).thenDo
    ((GuardedRunsLe.of_exact rB).thenDo (GuardedRunsLe.of_exact rsext2))
  refine ⟨u2, rtot.mono (by omega) (by omega), hpcu2,
    hregs.of_fixed (fun reg hf => hcs_u2 reg (isEnumFixed_isCalleeSaved hf) (isEF_ne_t hf).1),
    (hcs_u2 .x22 (by decide) (by decide)).trans hx22,
    (hcs_u2 .x27 (by decide) (by decide)).trans hx27,
    fun addr ha hnot => by
      dsimp only [EnumScratchMod, InRange] at hnot
      rw [hmemu2 addr ha (by omega),
          show rdW bs0 addr = rdW u1 addr by unfold rdW MachineState.getMem; rw [hmb0],
          hmemu1 addr ha (by omega)]
      unfold rdW MachineState.getMem; rw [hma0],
    hprod_u2, hden_u2⟩

/-- `en_fresh_iv` part 1a (`116..139`): computes `tDivQ (16 limbs) = (rem * 2^128) / D (a + r)`. -/
private theorem run_fpEnum_iv_div {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work r : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {rem : Int} {s0 s : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hr : r < q) (hDr_pos : 0 < D (a + r)) (hrem_pos : 0 < rem)
    (hpc : s.pc = pcAt (myBase + LBL_EN_FRESH_IV))
    (hregs : EnumRegs muBase dBase a q bestXOut work s)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r))
    (hst : EnumStatic muBase dBase a q work MU D s0 s)
    (hrem_mem : getS s (enumRemAddr work (r + 1)) 14 = rem) :
    ∃ u3 : State, GuardedRunsLe regions image s u3 623000 623000 ∧
      u3.pc = pcAt (myBase + 139) ∧
      EnumRegs muBase dBase a q bestXOut work u3 ∧
      u3.getReg .x22 = BitVec.ofNat 64 r ∧
      u3.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r) ∧
      MemExcept s u3 (EnumScratchMod work) ∧
      getU u3 (work + OFF_E_TDIVQ) 16 = ((rem * (2 : Int) ^ 128) / D (a + r)).toNat := by
  have hw := hmem.hwork_ok
  have hw_lt := hw.lt_pow64
  have htProd16 := work_buf hw (off := OFF_E_TPROD) (n := 16) (by decide) (by decide)
  have htDivD16 := work_buf hw (off := OFF_E_TDIVD) (n := 16) (by decide) (by decide)
  have htDivQ16 := work_buf hw (off := OFF_E_TDIVQ) (n := 16) (by decide) (by decide)
  have htDivR17 := work_buf hw (off := OFF_E_TDIVR) (n := 17) (by decide) (by decide)
  obtain ⟨u2, rpre, hpcu2, hregsu2, hx22_u2, hx27_u2, hmem_s_u2, hprod_u2, hden_u2⟩ :=
    run_fpEnum_iv_shl_sext hslice hB hmy hmem hr hDr_pos hrem_pos hpc hregs hx22 hx27 hst hrem_mem
  -- 133..138: biDivU(tDivQ, tDivR, tProd, tDivD, 16)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 17) (by decide) hpcu2) hpcu2 (by decide) hregsu2.hx8 (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx11_c2, hrc2⟩ := step_mv_ex (regions := regions)
    (fetchB2 hslice (k := 18) (by decide) hpcc1) hpcc1 (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx12_c3, hrc3⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 19) (by decide) hpcc2) hpcc2 (by decide)
    ((hrc2 .x8 (by decide)).trans ((hrc1 .x8 (by decide)).trans hregsu2.hx8)) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx13_c4, hrc4⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 20) (by decide) hpcc3) hpcc3 (by decide)
    ((hrc3 .x23 (by decide)).trans ((hrc2 .x23 (by decide)).trans ((hrc1 .x23 (by decide)).trans hregsu2.hx23))) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx14_c5, hrc5⟩ := step_li12_ex (regions := regions)
    (fetchB2 hslice (k := 21) (by decide) hpcc4) hpcc4 (by decide)
  obtain ⟨cs0, rjc0, hpc_c0, hm_c0, hx1_c0, hr_c0⟩ := step_jal_ex (regions := regions)
    (fetchB2 hslice (k := 22) (by decide) hpcc5) hpcc5 (pcAt_jl_small (by omega) hB.hbDivU) (by decide)
  have hmc0 : cs0.mem = u2.mem := hm_c0.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))
  have hden_c0 : getU cs0 (work + OFF_E_TDIVD) 16 = (D (a + r)).toNat := by
    rw [← hden_u2]; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc0]
  obtain ⟨u3, rdiv3, hpcu3, hmemu3, hregu3, hq_u3, _, _⟩ := biDivU_spec hB.hDivU htDivQ16 htDivR17
    htProd16.toRead htDivD16.toRead
    (Or.inl (by omega)) (Or.inr (by omega))
    (Or.inr (by omega)) (Or.inl (by omega))
    (Or.inl (by omega))
    (by decide) (by decide) (by rw [hden_c0]; omega) (ret_lt_pow64_of_small (by omega)) hpc_c0 hx1_c0
    ((hr_c0 .x10 (by decide)).trans ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans
      ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans
        (hx10_c1.trans (show _ = BitVec.ofNat 64 (work + OFF_E_TDIVQ) from rfl)))))))
    ((hr_c0 .x11 (by decide)).trans ((hrc5 .x11 (by decide)).trans ((hrc4 .x11 (by decide)).trans
      ((hrc3 .x11 (by decide)).trans (hx11_c2.trans ((hrc1 .x23 (by decide)).trans hregsu2.hx23))))))
    ((hr_c0 .x12 (by decide)).trans ((hrc5 .x12 (by decide)).trans ((hrc4 .x12 (by decide)).trans
      (hx12_c3.trans (show _ = BitVec.ofNat 64 (work + OFF_E_TPROD) from rfl)))))
    ((hr_c0 .x13 (by decide)).trans ((hrc5 .x13 (by decide)).trans
      (hx13_c4.trans (by rw [show work + OFF_E_MID + 256 = work + OFF_E_TDIVD by omega]))))
    ((hr_c0 .x14 (by decide)).trans (hx14_c5.trans (by decide)))
  have hcs_u3 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u3.getReg reg = u2.getReg reg := fun reg hcs h1 =>
    (hregu3 reg (isCalleeSaved_isDivPreserved_en hcs)).trans ((hr_c0 reg h1).trans
      ((hrc5 reg (isCS_ne_arg hcs).2.2.2.2).trans
        ((hrc4 reg (isCS_ne_arg hcs).2.2.2.1).trans
          ((hrc3 reg (isCS_ne_arg hcs).2.2.1).trans
            ((hrc2 reg (isCS_ne_arg hcs).2.1).trans
              (hrc1 reg (isCS_ne_arg hcs).1))))))
  have hdiv_eq : (rem.toNat * 2 ^ 128) / (D (a + r)).toNat = ((rem * (2 : Int) ^ 128) / D (a + r)).toNat := by
    have h1 : (rem * (2 : Int) ^ 128 : Int) = ((rem.toNat * 2 ^ 128 : Nat) : Int) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.toNat_of_nonneg (Int.le_of_lt hrem_pos)]
    have h2 : D (a + r) = ((D (a + r)).toNat : Int) := (Int.toNat_of_nonneg (Int.le_of_lt hDr_pos)).symm
    rw [h1, h2, ← Int.natCast_ediv]; rfl
  have hq16_u3 : getU u3 (work + OFF_E_TDIVQ) 16 = ((rem * (2 : Int) ^ 128) / D (a + r)).toNat := by
    rw [hq_u3, hden_c0, show getU cs0 (work + OFF_E_TPROD) 16 = getU u2 (work + OFF_E_TPROD) 16 from
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc0], hprod_u2, hdiv_eq]
  have rC := ((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rjc0
  have rtot := rpre.thenDo ((GuardedRunsLe.of_exact rC).thenDo rdiv3)
  refine ⟨u3, rtot.mono (by omega) (by omega), hpcu3,
    hregsu2.of_fixed (fun reg hf => hcs_u3 reg (isEnumFixed_isCalleeSaved hf) (isEF_ne_t hf).1),
    (hcs_u3 .x22 (by decide) (by decide)).trans hx22_u2,
    (hcs_u3 .x27 (by decide) (by decide)).trans hx27_u2,
    hmem_s_u2.trans (fun addr ha hnot => by
      dsimp only [EnumScratchMod, InRange] at hnot
      rw [hmemu3 addr ha (by omega) (by omega)]
      unfold rdW MachineState.getMem; rw [hmc0]),
    hq16_u3⟩

/-- `en_fresh_iv` part 1 (`116..153`): computes `t1 (3 limbs) = fpRad64 rem (D (a + r))`. -/
private theorem run_fpEnum_iv_rad {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work r : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {rem : Int} {s0 s : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hr : r < q) (hDr_pos : 0 < D (a + r)) (hrem_pos : 0 < rem)
    (hq128_lt : fpQ128 rem (D (a + r)) < 2 ^ 256)
    (hrad_lt : fpRad64 rem (D (a + r)) < (2 : Int) ^ 125)
    (hpc : s.pc = pcAt (myBase + LBL_EN_FRESH_IV))
    (hregs : EnumRegs muBase dBase a q bestXOut work s)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r))
    (hst : EnumStatic muBase dBase a q work MU D s0 s)
    (hrem_mem : getS s (enumRemAddr work (r + 1)) 14 = rem) :
    ∃ s1 : State, GuardedRunsLe regions image s s1 645500 645500 ∧
      s1.pc = pcAt (myBase + 153) ∧
      EnumRegs muBase dBase a q bestXOut work s1 ∧
      s1.getReg .x22 = BitVec.ofNat 64 r ∧
      s1.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r) ∧
      MemExcept s s1 (EnumScratchMod work) ∧
      getS s1 (work + OFF_E_T1) 3 = fpRad64 rem (D (a + r)) := by
  have hw := hmem.hwork_ok
  have hw_lt := hw.lt_pow64
  have htDivQ16  := work_buf hw (off := OFF_E_TDIVQ) (n := 16) (by decide) (by decide)
  have htIsqRem4 := work_buf hw (off := OFF_E_ISQREM) (n := 4) (by decide) (by decide)
  have htIsqRes4 := work_buf hw (off := OFF_E_ISQRES) (n := 4) (by decide) (by decide)
  have htOne4    := work_buf hw (off := OFF_E_TONE) (n := 4) (by decide) (by decide)
  have ht1_3     := work_buf hw (off := OFF_E_T1) (n := 3) (by decide) (by decide)
  obtain ⟨u3, rdiv_all, hpcu3, hregsu3, hx22_u3, hx27_u3, hmem_s_u3, hq16_u3⟩ :=
    run_fpEnum_iv_div hslice hB hmy hmem hr hDr_pos hrem_pos hpc hregs hx22 hx27 hst hrem_mem
  have hstu3 := enumStatic_of_dfsMod hmem hr hst (hmem_s_u3.mono fun _ h => Or.inl h)
  -- 139..143: biAdd(tIsqRem, tDivQ, tOne, 4) -> fpQ128
  obtain ⟨d1, rd1, hpcd1, hmd1, hx10_d1, hrd1⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 23) (by decide) hpcu3) hpcu3 (by decide) hregsu3.hx23 (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx11_d2, hrd2⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 24) (by decide) hpcd1) hpcd1 (by decide)
    ((hrd1 .x8 (by decide)).trans hregsu3.hx8) (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx12_d3, hrd3⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 25) (by decide) hpcd2) hpcd2 (by decide)
    ((hrd2 .x23 (by decide)).trans ((hrd1 .x23 (by decide)).trans hregsu3.hx23)) (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx13_d4, hrd4⟩ := step_li12_ex (regions := regions)
    (fetchB2 hslice (k := 26) (by decide) hpcd3) hpcd3 (by decide)
  obtain ⟨ds0, rjd0, hpc_d0, hm_d0, hx1_d0, hr_d0⟩ := step_jal_ex (regions := regions)
    (fetchB2 hslice (k := 27) (by decide) hpcd4) hpcd4 (pcAt_jl_small (by omega) hB.hbAdd) (by decide)
  have hmd0 : ds0.mem = u3.mem := hm_d0.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1)))
  obtain ⟨u4, radd4, hpcu4, hregu4, hmemu4, _, hsum_u4⟩ := biAdd_spec hB.hAdd htIsqRem4
    (htDivQ16.sub (off := 0) (n := 4) (by decide)).toRead htOne4.toRead
    (Or.inr (Or.inr (by omega)))
    (Or.inr (Or.inl (by omega)))
    (by decide) (ret_lt_pow64_of_small (by omega)) hpc_d0 hx1_d0
    ((hr_d0 .x10 (by decide)).trans ((hrd4 .x10 (by decide)).trans ((hrd3 .x10 (by decide)).trans ((hrd2 .x10 (by decide)).trans
      (hx10_d1.trans (by rw [show work + OFF_E_MID + 640 = work + OFF_E_ISQREM by omega]))))))
    ((hr_d0 .x11 (by decide)).trans ((hrd4 .x11 (by decide)).trans ((hrd3 .x11 (by decide)).trans
      (hx11_d2.trans (show _ = BitVec.ofNat 64 (work + OFF_E_TDIVQ) from rfl)))))
    ((hr_d0 .x12 (by decide)).trans ((hrd4 .x12 (by decide)).trans
      (hx12_d3.trans (by rw [show work + OFF_E_MID + 768 = work + OFF_E_TONE by omega]))))
    ((hr_d0 .x13 (by decide)).trans (hx13_d4.trans (by decide)))
  have hcs_u4 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u4.getReg reg = u3.getReg reg := fun reg hcs h1 =>
    (hregu4 reg hcs).trans ((hr_d0 reg h1).trans
      ((hrd4 reg (isCS_ne_arg hcs).2.2.2.1).trans
        ((hrd3 reg (isCS_ne_arg hcs).2.2.1).trans
          ((hrd2 reg (isCS_ne_arg hcs).2.1).trans
            (hrd1 reg (isCS_ne_arg hcs).1)))))
  have hmem_s_u4 : MemExcept s u4 (EnumScratchMod work) :=
    hmem_s_u3.trans ((MemExcept.of_mem_eq hmd0 _).trans (MemExcept.of_memOnlyIn hmemu4 fun addr h1 h2 =>
      Or.inl ⟨by eomega, by eomega⟩))
  have hq128_u4 : getU u4 (work + OFF_E_ISQREM) 4 = fpQ128 rem (D (a + r)) := by
    have hq4 : getU ds0 (work + OFF_E_TDIVQ) 4 = ((rem * (2 : Int) ^ 128) / D (a + r)).toNat := by
      have h1 : getU ds0 (work + OFF_E_TDIVQ) 4 = getU u3 (work + OFF_E_TDIVQ) 4 :=
        getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd0]
      have hq_lt256 : ((rem * (2 : Int) ^ 128) / D (a + r)).toNat < 2 ^ (64 * 4) := by
        rw [show 64 * 4 = 256 by decide]; exact Nat.lt_trans (Nat.lt_succ_self _) hq128_lt
      rw [h1, getU_trunc_eq_of_lt (L := 16) (by decide) (by rw [hq16_u3]; exact hq_lt256), hq16_u3]
    have h1_ds0 : getU ds0 (work + OFF_E_TONE) 4 = 1 := by
      have h14 : getU ds0 (work + OFF_E_TONE) 14 = 1 := by
        rw [← hstu3.htone]; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd0]
      exact (getU_trunc_eq_of_lt (L := 14) (by decide) (by rw [h14]; exact one_lt_pow2 (by decide))).trans h14
    rw [hq4, h1_ds0] at hsum_u4
    have hc0 : (u4.getReg .x10).toNat = 0 := by
      by_contra hne
      have h1 : 2 ^ (64 * 4) ≤ (u4.getReg .x10).toNat * 2 ^ (64 * 4) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
      have h2 : 2 ^ (64 * 4) ≤ fpQ128 rem (D (a + r)) := by
        unfold fpQ128; rw [← hsum_u4]; exact Nat.le_trans h1 (Nat.le_add_left _ _)
      rw [show 64 * 4 = 256 by decide] at h2
      exact absurd (Nat.lt_of_le_of_lt h2 hq128_lt) (Nat.lt_irrefl _)
    rw [hc0, Nat.zero_mul, Nat.add_zero] at hsum_u4; exact hsum_u4
  -- 144..147: biIsqrt(tIsqRes, tIsqRem, 2)
  obtain ⟨e1, re1, hpce1, hme1, hx10_e1, hre1⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 28) (by decide) hpcu4) hpcu4 (by decide)
    ((hcs_u4 .x23 (by decide) (by decide)).trans hregsu3.hx23) (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx11_e2, hre2⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 29) (by decide) hpce1) hpce1 (by decide)
    ((hre1 .x23 (by decide)).trans ((hcs_u4 .x23 (by decide) (by decide)).trans hregsu3.hx23)) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx12_e3, hre3⟩ := step_li12_ex (regions := regions)
    (fetchB2 hslice (k := 30) (by decide) hpce2) hpce2 (by decide)
  obtain ⟨es0, rje0, hpc_e0, hm_e0, hx1_e0, hr_e0⟩ := step_jal_ex (regions := regions)
    (fetchB2 hslice (k := 31) (by decide) hpce3) hpce3 (pcAt_jl_small (by omega) hB.hbIsq) (by decide)
  have hme0 : es0.mem = u4.mem := hm_e0.trans (hme3.trans (hme2.trans hme1))
  obtain ⟨u5, risq5, hpcu5, hregu5, hmemu5, hisq4, _, _⟩ := biIsqrt_spec (L := 2) hB.hIsqrt htIsqRes4 htIsqRem4
    (Or.inl (by omega)) (by decide) (by decide)
    (ret_lt_pow64_of_small (by omega)) hpc_e0 hx1_e0
    ((hr_e0 .x10 (by decide)).trans ((hre3 .x10 (by decide)).trans ((hre2 .x10 (by decide)).trans
      (hx10_e1.trans (by rw [show work + OFF_E_MID + 512 = work + OFF_E_ISQRES by omega])))))
    ((hr_e0 .x11 (by decide)).trans ((hre3 .x11 (by decide)).trans
      (hx11_e2.trans (by rw [show work + OFF_E_MID + 640 = work + OFF_E_ISQREM by omega]))))
    ((hr_e0 .x12 (by decide)).trans (hx12_e3.trans (by decide)))
  have hcs_u5 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u5.getReg reg = u3.getReg reg := fun reg hcs h1 =>
    (hregu5 reg hcs).trans ((hr_e0 reg h1).trans
      ((hre3 reg (isCS_ne_arg hcs).2.2.1).trans
        ((hre2 reg (isCS_ne_arg hcs).2.1).trans
          ((hre1 reg (isCS_ne_arg hcs).1).trans
            (hcs_u4 reg hcs h1)))))
  -- 148..152: biAdd(t1, tIsqRes, tOne, 3) -> fpRad64
  obtain ⟨f1, rf1, hpcf1, hmf1, hx10_f1, hrf1⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 32) (by decide) hpcu5) hpcu5 (by decide)
    ((hcs_u5 .x8 (by decide) (by decide)).trans hregsu3.hx8) (by decide)
  obtain ⟨f2, rf2, hpcf2, hmf2, hx11_f2, hrf2⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 33) (by decide) hpcf1) hpcf1 (by decide)
    ((hrf1 .x23 (by decide)).trans ((hcs_u5 .x23 (by decide) (by decide)).trans hregsu3.hx23)) (by decide)
  obtain ⟨f3, rf3, hpcf3, hmf3, hx12_f3, hrf3⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 34) (by decide) hpcf2) hpcf2 (by decide)
    ((hrf2 .x23 (by decide)).trans ((hrf1 .x23 (by decide)).trans ((hcs_u5 .x23 (by decide) (by decide)).trans hregsu3.hx23))) (by decide)
  obtain ⟨f4, rf4, hpcf4, hmf4, hx13_f4, hrf4⟩ := step_li12_ex (regions := regions)
    (fetchB2 hslice (k := 35) (by decide) hpcf3) hpcf3 (by decide)
  obtain ⟨fs0, rjf0, hpc_f0, hm_f0, hx1_f0, hr_f0⟩ := step_jal_ex (regions := regions)
    (fetchB2 hslice (k := 36) (by decide) hpcf4) hpcf4 (pcAt_jl_small (by omega) hB.hbAdd) (by decide)
  have hmf0 : fs0.mem = u5.mem := hm_f0.trans (hmf4.trans (hmf3.trans (hmf2.trans hmf1)))
  obtain ⟨s1, radd6, hpc1, hreg1, hmem1, _, hsum_s1⟩ := biAdd_spec hB.hAdd ht1_3
    (htIsqRes4.sub (off := 0) (n := 3) (by decide)).toRead (htOne4.sub (off := 0) (n := 3) (by decide)).toRead
    (Or.inr (Or.inl (by omega)))
    (Or.inr (Or.inl (by omega)))
    (by decide) (ret_lt_pow64_of_small (by omega)) hpc_f0 hx1_f0
    ((hr_f0 .x10 (by decide)).trans ((hrf4 .x10 (by decide)).trans ((hrf3 .x10 (by decide)).trans ((hrf2 .x10 (by decide)).trans
      (hx10_f1.trans (show _ = BitVec.ofNat 64 (work + OFF_E_T1) from rfl))))))
    ((hr_f0 .x11 (by decide)).trans ((hrf4 .x11 (by decide)).trans ((hrf3 .x11 (by decide)).trans
      (hx11_f2.trans (by rw [show work + OFF_E_MID + 512 = work + OFF_E_ISQRES by omega])))))
    ((hr_f0 .x12 (by decide)).trans ((hrf4 .x12 (by decide)).trans
      (hx12_f3.trans (by rw [show work + OFF_E_MID + 768 = work + OFF_E_TONE by omega]))))
    ((hr_f0 .x13 (by decide)).trans (hx13_f4.trans (by decide)))
  have hcs_s1 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → s1.getReg reg = u3.getReg reg := fun reg hcs h1 =>
    (hreg1 reg hcs).trans ((hr_f0 reg h1).trans
      ((hrf4 reg (isCS_ne_arg hcs).2.2.2.1).trans
        ((hrf3 reg (isCS_ne_arg hcs).2.2.1).trans
          ((hrf2 reg (isCS_ne_arg hcs).2.1).trans
            ((hrf1 reg (isCS_ne_arg hcs).1).trans
              (hcs_u5 reg hcs h1))))))
  have hmem_s_s1 : MemExcept s s1 (EnumScratchMod work) :=
    hmem_s_u4.trans ((MemExcept.of_mem_eq hme0 _).trans
      ((hmemu5.mono fun addr h => by
        dsimp only [EnumScratchMod, InRange] at h ⊢
        rcases h with h | h <;> exact Or.inl ⟨by eomega, by eomega⟩).trans
        ((MemExcept.of_mem_eq hmf0 _).trans (MemExcept.of_memOnlyIn hmem1 fun addr h1 h2 =>
          Or.inl ⟨by eomega, by eomega⟩))))
  have hrad_s1 : getS s1 (work + OFF_E_T1) 3 = fpRad64 rem (D (a + r)) := by
    have hsq_u5 : getU u5 (work + OFF_E_ISQRES) 4 = Nat.sqrt (fpQ128 rem (D (a + r))) := by
      rw [hisq4, show getU es0 (work + OFF_E_ISQREM) 4 = getU u4 (work + OFF_E_ISQREM) 4 from
        getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme0], hq128_u4]
    have hlt125 : Nat.sqrt (fpQ128 rem (D (a + r))) + 1 < 2 ^ 125 := by
      unfold fpRad64 at hrad_lt
      have h := toNat_lt_pow2 (by omega : (0 : Int) ≤ (Nat.sqrt (fpQ128 rem (D (a + r))) : Int) + 1) hrad_lt
      rwa [show ((Nat.sqrt (fpQ128 rem (D (a + r))) : Int) + 1).toNat = Nat.sqrt (fpQ128 rem (D (a + r))) + 1 by omega] at h
    have hlt191 : Nat.sqrt (fpQ128 rem (D (a + r))) + 1 < 2 ^ (64 * 3 - 1) :=
      Nat.lt_trans hlt125 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
    have hlt192 : Nat.sqrt (fpQ128 rem (D (a + r))) + 1 < 2 ^ (64 * 3) :=
      Nat.lt_trans hlt191 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
    have hsq3 : getU fs0 (work + OFF_E_ISQRES) 3 = Nat.sqrt (fpQ128 rem (D (a + r))) := by
      have h1 : getU fs0 (work + OFF_E_ISQRES) 3 = getU u5 (work + OFF_E_ISQRES) 3 :=
        getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf0]
      rw [h1, getU_trunc_eq_of_lt (L := 4) (by decide) (by rw [hsq_u5]; exact Nat.lt_trans (Nat.lt_succ_self _) hlt192), hsq_u5]
    have h1_fs0 : getU fs0 (work + OFF_E_TONE) 3 = 1 := by
      have h14 : getU fs0 (work + OFF_E_TONE) 14 = 1 := by
        rw [← hst.htone]; exact getU_congr fun j hj => by
          rw [show rdW fs0 _ = rdW u5 _ by unfold rdW MachineState.getMem; rw [hmf0],
              hmemu5 _ (by eomega) (by dsimp only [InRange]; eomega),
              show rdW es0 _ = rdW u4 _ by unfold rdW MachineState.getMem; rw [hme0],
              hmem_s_u4 _ (by eomega) (by dsimp only [EnumScratchMod, InRange]; eomega)]
      exact (getU_trunc_eq_of_lt (L := 14) (by decide) (by rw [h14]; exact one_lt_pow2 (by decide))).trans h14
    rw [hsq3, h1_fs0] at hsum_s1
    have hc0 : (s1.getReg .x10).toNat = 0 := by
      by_contra hne
      have h1 : 2 ^ (64 * 3) ≤ (s1.getReg .x10).toNat * 2 ^ (64 * 3) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
      have h2 : 2 ^ (64 * 3) ≤ Nat.sqrt (fpQ128 rem (D (a + r))) + 1 := by
        rw [← hsum_s1]; exact Nat.le_trans h1 (Nat.le_add_left _ _)
      exact absurd (Nat.lt_of_le_of_lt h2 hlt192) (Nat.lt_irrefl _)
    rw [hc0, Nat.zero_mul, Nat.add_zero] at hsum_s1
    rw [getS_eq_getU_of_lt (by decide) (by rw [hsum_s1]; exact hlt191), hsum_s1]
    unfold fpRad64; push_cast; rfl
  have rD := (((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rjd0
  have rE := ((re1.thenDo re2).thenDo re3).thenDo rje0
  have rF := (((rf1.thenDo rf2).thenDo rf3).thenDo rf4).thenDo rjf0
  have rtot := ((rdiv_all.thenDo ((GuardedRunsLe.of_exact rD).thenDo radd4)).thenDo
    ((GuardedRunsLe.of_exact rE).thenDo risq5)).thenDo ((GuardedRunsLe.of_exact rF).thenDo radd6)
  refine ⟨s1, rtot.mono (by omega) (by omega), hpc1,
    hregsu3.of_fixed (fun reg hf => hcs_s1 reg (isEnumFixed_isCalleeSaved hf) (isEF_ne_t hf).1),
    (hcs_s1 .x22 (by decide) (by decide)).trans hx22_u3,
    (hcs_s1 .x27 (by decide) (by decide)).trans hx27_u3,
    hmem_s_s1, hrad_s1⟩

/-- `en_fresh_iv` part 2a (`153..166`): computes `t0 = -fpSj64` and writes `hiArr[r] = fpHi`. -/
private theorem run_fpEnum_iv_hi {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work r : Nat} {B : Step0LeafBases}
    {D : Nat → Int} {rem sj : Int} {s1 : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hr : r < q)
    (hsj64_bnd : |fpSj64 384 sj| < (2 : Int) ^ 125)
    (hrad_bnd : fpRad64 rem (D (a + r)) < (2 : Int) ^ 125)
    (hlo_bnd : -(2 ^ 62 : Int) ≤ fpLo 384 (D (a + r)) rem sj)
    (hhi_bnd : fpHi 384 (D (a + r)) rem sj + 1 < (2 : Int) ^ 62)
    (hpc : s1.pc = pcAt (myBase + 153))
    (hregs : EnumRegs muBase dBase a q bestXOut work s1)
    (hx22 : s1.getReg .x22 = BitVec.ofNat 64 r)
    (hx27 : s1.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r))
    (hsj_mem : getS s1 (enumSjAddr work r) 14 = sj)
    (hrad_mem : getS s1 (work + OFF_E_T1) 3 = fpRad64 rem (D (a + r))) :
    ∃ u3 : State, GuardedRunsLe regions image s1 u3 150 150 ∧
      u3.pc = pcAt (myBase + 166) ∧
      EnumRegs muBase dBase a q bestXOut work u3 ∧
      u3.getReg .x22 = BitVec.ofNat 64 r ∧
      MemExcept s1 u3 (fun addr => EnumScratchMod work addr ∨ addr = enumHiAddr work r) ∧
      getS u3 (work + OFF_E_T0) 3 = -fpSj64 384 sj ∧
      getS u3 (work + OFF_E_T1) 3 = fpRad64 rem (D (a + r)) ∧
      rdW u3 (enumHiAddr work r) = BitVec.ofInt 64 (fpHi 384 (D (a + r)) rem sj) := by
  have hw := hmem.hwork_ok
  have hw_lt := hw.lt_pow64
  have hq28 := hmem.hq28
  have ht0_3 := work_buf hw (off := OFF_E_T0) (n := 3) (by decide) (by decide)
  have ht1_3 := work_buf hw (off := OFF_E_T1) (n := 3) (by decide) (by decide)
  have ht2_3 := work_buf hw (off := OFF_E_T2) (n := 3) (by decide) (by decide)
  have hsj40_3 := work_buf hw (off := OFF_E_SJ + 112 * r + 40) (n := 3) (by eomega) (by eomega)
  have hrad_pos : 0 < fpRad64 rem (D (a + r)) := by unfold fpRad64; omega
  have hlo_le_hi : fpLo 384 (D (a + r)) rem sj ≤ fpHi 384 (D (a + r)) rem sj := fpLo_le_fpHi
  -- 153..156: biNeg(t0, &sjArr[r] + 40, 3) -> -fpSj64 384 sj
  obtain ⟨g1, rg1, hpcg1, hmg1, hx10_g1, hrg1⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 37) (by decide) hpc) hpc (by decide) hregs.hx8 (by decide)
  obtain ⟨g2, rg2, hpcg2, hmg2, hx11_g2, hrg2⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 38) (by decide) hpcg1) hpcg1 (by decide)
    ((hrg1 .x27 (by decide)).trans hx27) (by decide)
  obtain ⟨g3, rg3, hpcg3, hmg3, hx12_g3, hrg3⟩ := step_li12_ex (regions := regions)
    (fetchB2 hslice (k := 39) (by decide) hpcg2) hpcg2 (by decide)
  obtain ⟨gs0, rjg0, hpc_g0, hm_g0, hx1_g0, hr_g0⟩ := step_jal_ex (regions := regions)
    (fetchB2 hslice (k := 40) (by decide) hpcg3) hpcg3 (pcAt_jl_small (by omega) hB.hbNeg) (by decide)
  have hmg0 : gs0.mem = s1.mem := hm_g0.trans (hmg3.trans (hmg2.trans hmg1))
  obtain ⟨u1, rneg1, hpcu1, hregu1, hmemu1, hneg_mod⟩ := biNeg_spec hB.hNeg ht0_3 hsj40_3.toRead
    (Or.inr (Or.inl (by omega))) (by decide)
    (ret_lt_pow64_of_small (by omega)) hpc_g0 hx1_g0
    ((hr_g0 .x10 (by decide)).trans ((hrg3 .x10 (by decide)).trans ((hrg2 .x10 (by decide)).trans
      (hx10_g1.trans (show _ = BitVec.ofNat 64 (work + OFF_E_T0) from rfl)))))
    ((hr_g0 .x11 (by decide)).trans ((hrg3 .x11 (by decide)).trans
      (hx11_g2.trans (by rw [show enumSjAddr work r + 40 = work + (OFF_E_SJ + 112 * r + 40) by eomega]))))
    ((hr_g0 .x12 (by decide)).trans (hx12_g3.trans (by decide)))
  have hcs_u1 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u1.getReg reg = s1.getReg reg := fun reg hcs h1 =>
    (hregu1 reg (isCalleeSaved_isNotTemp_en hcs)).trans ((hr_g0 reg h1).trans
      ((hrg3 reg (isCS_ne_arg hcs).2.2.1).trans
        ((hrg2 reg (isCS_ne_arg hcs).2.1).trans
          (hrg1 reg (isCS_ne_arg hcs).1))))
  have ht0_u1 : getS u1 (work + OFF_E_T0) 3 = -fpSj64 384 sj := by
    have hsj9 : getS gs0 (work + (OFF_E_SJ + 112 * r + 40)) 9 = fpSj64 384 sj := by
      have hws := getS_word_shift gs0 (enumSjAddr work r) 14 5 (by decide)
      have h14 : getS gs0 (enumSjAddr work r) 14 = sj := by
        rw [show getS gs0 _ 14 = getS s1 _ 14 from getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmg0], hsj_mem]
      rw [h14, show enumSjAddr work r + 8 * 5 = work + (OFF_E_SJ + 112 * r + 40) by eomega,
          show 64 * 5 = 384 - 64 by decide] at hws
      exact hws
    have hb191 := int_bounds_of_125 hsj64_bnd hrad_pos hrad_bnd pow2_125_add_lt_191
    have hsj3 : getS gs0 (work + (OFF_E_SJ + 112 * r + 40)) 3 = fpSj64 384 sj := by
      rw [← hsj9]
      exact getS_trunc_eq (by decide) (by decide) (fun _ _ => rfl)
        (by rw [show 64 * 3 - 1 = 191 by decide, hsj9]; exact hb191.1.1)
        (by rw [show 64 * 3 - 1 = 191 by decide, hsj9]; exact hb191.1.2)
    have hn := getS_neg_of_biNeg (hL := by decide)
      (by rw [show 64 * 3 - 1 = 191 by decide, hsj3]; exact hb191.2.1.1)
      (by rw [show 64 * 3 - 1 = 191 by decide, hsj3]; exact hb191.2.1.2) hneg_mod
    rw [hn, hsj3]
  -- 157..165: biAdd(t2, t0, t1, 3); hiArr[r] = t2[1]
  obtain ⟨h1, rh1, hpch1, hmh1, hx10_h1, hrh1⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 41) (by decide) hpcu1) hpcu1 (by decide)
    ((hcs_u1 .x8 (by decide) (by decide)).trans hregs.hx8) (by decide)
  obtain ⟨h2, rh2, hpch2, hmh2, hx11_h2, hrh2⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 42) (by decide) hpch1) hpch1 (by decide)
    ((hrh1 .x8 (by decide)).trans ((hcs_u1 .x8 (by decide) (by decide)).trans hregs.hx8)) (by decide)
  obtain ⟨h3, rh3, hpch3, hmh3, hx12_h3, hrh3⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 43) (by decide) hpch2) hpch2 (by decide)
    ((hrh2 .x8 (by decide)).trans ((hrh1 .x8 (by decide)).trans ((hcs_u1 .x8 (by decide) (by decide)).trans hregs.hx8))) (by decide)
  obtain ⟨h4, rh4, hpch4, hmh4, hx13_h4, hrh4⟩ := step_li12_ex (regions := regions)
    (fetchB2 hslice (k := 44) (by decide) hpch3) hpch3 (by decide)
  obtain ⟨hs0, rjh0, hpc_h0, hm_h0, hx1_h0, hr_h0⟩ := step_jal_ex (regions := regions)
    (fetchB2 hslice (k := 45) (by decide) hpch4) hpch4 (pcAt_jl_small (by omega) hB.hbAdd) (by decide)
  have hmh0 : hs0.mem = u1.mem := hm_h0.trans (hmh4.trans (hmh3.trans (hmh2.trans hmh1)))
  obtain ⟨u2, radd2, hpcu2, hregu2, hmemu2, _, hsum_u2⟩ := biAdd_spec hB.hAdd ht2_3 ht0_3.toRead ht1_3.toRead
    (Or.inr (Or.inr (by omega))) (Or.inr (Or.inr (by omega)))
    (by decide) (ret_lt_pow64_of_small (by omega)) hpc_h0 hx1_h0
    ((hr_h0 .x10 (by decide)).trans ((hrh4 .x10 (by decide)).trans ((hrh3 .x10 (by decide)).trans ((hrh2 .x10 (by decide)).trans
      (hx10_h1.trans (show _ = BitVec.ofNat 64 (work + OFF_E_T2) from rfl))))))
    ((hr_h0 .x11 (by decide)).trans ((hrh4 .x11 (by decide)).trans ((hrh3 .x11 (by decide)).trans
      (hx11_h2.trans (show _ = BitVec.ofNat 64 (work + OFF_E_T0) from rfl)))))
    ((hr_h0 .x12 (by decide)).trans ((hrh4 .x12 (by decide)).trans
      (hx12_h3.trans (show _ = BitVec.ofNat 64 (work + OFF_E_T1) from rfl))))
    ((hr_h0 .x13 (by decide)).trans (hx13_h4.trans (by decide)))
  have hcs_u2 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u2.getReg reg = s1.getReg reg := fun reg hcs h1 =>
    (hregu2 reg hcs).trans ((hr_h0 reg h1).trans
      ((hrh4 reg (isCS_ne_arg hcs).2.2.2.1).trans
        ((hrh3 reg (isCS_ne_arg hcs).2.2.1).trans
          ((hrh2 reg (isCS_ne_arg hcs).2.1).trans
            ((hrh1 reg (isCS_ne_arg hcs).1).trans
              (hcs_u1 reg hcs h1))))))
  have hb191 := int_bounds_of_125 hsj64_bnd hrad_pos hrad_bnd pow2_125_add_lt_191
  have ht0_hs0 : getS hs0 (work + OFF_E_T0) 3 = -fpSj64 384 sj := by
    rw [← ht0_u1]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmh0]
  have ht1_hs0 : getS hs0 (work + OFF_E_T1) 3 = fpRad64 rem (D (a + r)) := by
    rw [← hrad_mem]; exact getS_congr fun j hj => by
      rw [show rdW hs0 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hmh0],
          hmemu1 _ (by eomega) (by eomega)]
      unfold rdW MachineState.getMem; rw [hmg0]
  have ht2_u2 : getS u2 (work + OFF_E_T2) 3 = -fpSj64 384 sj + fpRad64 rem (D (a + r)) := by
    have h := getS_add_of_biAdd (hL := by decide) hsum_u2
      (by rw [show 64 * 3 - 1 = 191 by decide, ht0_hs0, ht1_hs0]; exact hb191.2.2.1.1)
      (by rw [show 64 * 3 - 1 = 191 by decide, ht0_hs0, ht1_hs0]; exact hb191.2.2.1.2)
    rw [h, ht0_hs0, ht1_hs0]
  have hhi_w : rdW u2 (work + OFF_E_T2 + 8) = BitVec.ofInt 64 (fpHi 384 (D (a + r)) rem sj) := by
    have hws := getS_word_shift u2 (work + OFF_E_T2) 3 1 (by decide)
    rw [ht2_u2, Nat.mul_one, show 64 * 1 = 64 by decide] at hws
    exact rdW_of_getS_two hws (by omega) (by omega)
  obtain ⟨h5, rh5, hpch5, hmh5, hx5_h5, hrh5⟩ := step_ld_buf_ex (regions := regions) (i := 177)
    (fetchB2 hslice (k := 46) (by decide) hpcu2) hpcu2 hw.toRead (by decide)
    (by rw [(hcs_u2 .x8 (by decide) (by decide)).trans hregs.hx8,
            show signExtend12 (1416 : BitVec 12) = BitVec.ofNat 64 1416 by decide, bv64_add]) (by decide)
  obtain ⟨h6, rh6, hpch6, hmh6, hx6_h6, hrh6⟩ := step_slli_ex (regions := regions)
    (fetchB2 hslice (k := 47) (by decide) hpch5) hpch5 (by decide)
  obtain ⟨h7, rh7, hpch7, hmh7, hx6_h7, hrh7⟩ := step_add_ex (regions := regions)
    (fetchB2 hslice (k := 48) (by decide) hpch6) hpch6 (by decide)
  have hhi_addr : h7.getReg .x6 + signExtend12 (384 : BitVec 12) = BitVec.ofNat 64 (work + 8 * (OFF_E_HI / 8 + r)) := by
    rw [hx6_h7, hrh6 .x8 (by decide), hrh5 .x8 (by decide), (hcs_u2 .x8 (by decide) (by decide)).trans hregs.hx8,
        hx6_h6, hrh5 .x22 (by decide), (hcs_u2 .x22 (by decide) (by decide)).trans hx22, slli3_eq_mul8 (by omega),
        bv64_add, show signExtend12 (384 : BitVec 12) = BitVec.ofNat 64 384 by decide, bv64_add,
        show work + 8 * r + 384 = work + 8 * (OFF_E_HI / 8 + r) by omega]
  obtain ⟨u3, rh8, hpcu3, hwr_u3, hfr_u3, hru3⟩ := step_sd_buf_ex (regions := regions) (i := OFF_E_HI / 8 + r)
    (fetchB2 hslice (k := 49) (by decide) hpch7) hpch7 hw (by eomega) hhi_addr
  have hcs_u3 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u3.getReg reg = s1.getReg reg := fun reg hcs h1 =>
    (hru3 reg).trans ((hrh7 reg (isCalleeSaved_isNotTemp_en hcs).2.1).trans
      ((hrh6 reg (isCalleeSaved_isNotTemp_en hcs).2.1).trans
        ((hrh5 reg (isCalleeSaved_isNotTemp_en hcs).1).trans (hcs_u2 reg hcs h1))))
  have hhi_u3 : rdW u3 (enumHiAddr work r) = BitVec.ofInt 64 (fpHi 384 (D (a + r)) rem sj) := by
    rw [show enumHiAddr work r = work + 8 * (OFF_E_HI / 8 + r) by eomega, hwr_u3,
        hrh7 .x5 (by decide), hrh6 .x5 (by decide), hx5_h5,
        show work + 8 * 177 = work + OFF_E_T2 + 8 by omega, hhi_w]
  have rA := (((rg1.thenDo rg2).thenDo rg3).thenDo rjg0)
  have rB := (((rh1.thenDo rh2).thenDo rh3).thenDo rh4).thenDo rjh0
  have rC := ((rh5.thenDo rh6).thenDo rh7).thenDo rh8
  have rtot := (((GuardedRunsLe.of_exact rA).thenDo rneg1).thenDo
    ((GuardedRunsLe.of_exact rB).thenDo radd2)).thenDo (GuardedRunsLe.of_exact rC)
  have ht0_u3 : getS u3 (work + OFF_E_T0) 3 = -fpSj64 384 sj := by
    rw [← ht0_hs0]; exact getS_congr fun j hj => by
      rw [hfr_u3 _ (by eomega) (by eomega),
          show rdW h7 _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [hmh7, hmh6, hmh5],
          hmemu2 _ (by eomega) (by eomega)]
  have ht1_u3 : getS u3 (work + OFF_E_T1) 3 = fpRad64 rem (D (a + r)) := by
    rw [← ht1_hs0]; exact getS_congr fun j hj => by
      rw [hfr_u3 _ (by eomega) (by eomega),
          show rdW h7 _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [hmh7, hmh6, hmh5],
          hmemu2 _ (by eomega) (by eomega)]
  refine ⟨u3, rtot.mono (by omega) (by omega), hpcu3,
    hregs.of_fixed (fun reg hf => hcs_u3 reg (isEnumFixed_isCalleeSaved hf) (isEF_ne_t hf).1),
    (hcs_u3 .x22 (by decide) (by decide)).trans hx22,
    fun addr ha hnot => by
      dsimp only [EnumScratchMod, InRange] at hnot
      rw [hfr_u3 addr ha (by eomega),
          show rdW h7 addr = rdW u2 addr by unfold rdW MachineState.getMem; rw [hmh7, hmh6, hmh5],
          hmemu2 addr ha (by eomega),
          show rdW hs0 addr = rdW u1 addr by unfold rdW MachineState.getMem; rw [hmh0],
          hmemu1 addr ha (by eomega)]
      unfold rdW MachineState.getMem; rw [hmg0],
    ht0_u3, ht1_u3, hhi_u3⟩

/-- `en_fresh_iv` part 2 (`153..180`): computes `-sj64`, writes `hiArr[r] = fpHi` and `xArr[r] = fpLo`. -/
private theorem run_fpEnum_iv_lo_hi {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work r : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {rem sj : Int} {s0 s1 : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hr : r < q)
    (hsj64_bnd : |fpSj64 384 sj| < (2 : Int) ^ 125)
    (hrad_bnd : fpRad64 rem (D (a + r)) < (2 : Int) ^ 125)
    (hlo_bnd : -(2 ^ 62 : Int) ≤ fpLo 384 (D (a + r)) rem sj)
    (hhi_bnd : fpHi 384 (D (a + r)) rem sj + 1 < (2 : Int) ^ 62)
    (hpc : s1.pc = pcAt (myBase + 153))
    (hregs : EnumRegs muBase dBase a q bestXOut work s1)
    (hx22 : s1.getReg .x22 = BitVec.ofNat 64 r)
    (hx27 : s1.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r))
    (hst : EnumStatic muBase dBase a q work MU D s0 s1)
    (hsj_mem : getS s1 (enumSjAddr work r) 14 = sj)
    (hrad_mem : getS s1 (work + OFF_E_T1) 3 = fpRad64 rem (D (a + r))) :
    ∃ sf : State, GuardedRunsLe regions image s1 sf 300 300 ∧
      sf.pc = pcAt (myBase + LBL_EN_TRY) ∧
      EnumRegs muBase dBase a q bestXOut work sf ∧
      sf.getReg .x22 = BitVec.ofNat 64 r ∧
      MemExcept s1 sf (fun addr => EnumScratchMod work addr ∨
        addr = enumHiAddr work r ∨ addr = enumXAddr work r) ∧
      rdW sf (enumHiAddr work r) = BitVec.ofInt 64 (fpHi 384 (D (a + r)) rem sj) ∧
      rdW sf (enumXAddr work r) = BitVec.ofInt 64 (fpLo 384 (D (a + r)) rem sj) := by
  have hw := hmem.hwork_ok
  have hw_lt := hw.lt_pow64
  have hq28 := hmem.hq28
  have ht0_3 := work_buf hw (off := OFF_E_T0) (n := 3) (by decide) (by decide)
  have ht1_3 := work_buf hw (off := OFF_E_T1) (n := 3) (by decide) (by decide)
  have ht2_3 := work_buf hw (off := OFF_E_T2) (n := 3) (by decide) (by decide)
  have htOne3 := work_buf hw (off := OFF_E_TONE) (n := 3) (by decide) (by decide)
  have hrad_pos : 0 < fpRad64 rem (D (a + r)) := by unfold fpRad64; omega
  have hlo_le_hi : fpLo 384 (D (a + r)) rem sj ≤ fpHi 384 (D (a + r)) rem sj := fpLo_le_fpHi
  have hb191 := int_bounds_of_125 hsj64_bnd hrad_pos hrad_bnd pow2_125_add_lt_191
  obtain ⟨u3, rhi, hpcu3, hregsu3, hx22_u3, hmem_s1_u3, ht0_u3, ht1_u3, hhi_u3⟩ :=
    run_fpEnum_iv_hi hslice hB hmy hmem hr hsj64_bnd hrad_bnd hlo_bnd hhi_bnd hpc hregs hx22 hx27 hsj_mem hrad_mem
  have hstu3 := enumStatic_of_dfsMod hmem hr hst (hmem_s1_u3.mono fun addr h => by
    rcases h with h | h; exact Or.inl h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by eomega, by eomega⟩)))))
  -- 166..179: biSub(t2, t0, t1, 3); biSub(t2, t2, tOne, 3); xArr[r] = t2[1]
  obtain ⟨k1, rk1, hpck1, hmk1, hx10_k1, hrk1⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 50) (by decide) hpcu3) hpcu3 (by decide) hregsu3.hx8 (by decide)
  obtain ⟨k2, rk2, hpck2, hmk2, hx11_k2, hrk2⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 51) (by decide) hpck1) hpck1 (by decide)
    ((hrk1 .x8 (by decide)).trans hregsu3.hx8) (by decide)
  obtain ⟨k3, rk3, hpck3, hmk3, hx12_k3, hrk3⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 52) (by decide) hpck2) hpck2 (by decide)
    ((hrk2 .x8 (by decide)).trans ((hrk1 .x8 (by decide)).trans hregsu3.hx8)) (by decide)
  obtain ⟨k4, rk4, hpck4, hmk4, hx13_k4, hrk4⟩ := step_li12_ex (regions := regions)
    (fetchB2 hslice (k := 53) (by decide) hpck3) hpck3 (by decide)
  obtain ⟨ks0, rjk0, hpc_k0, hm_k0, hx1_k0, hr_k0⟩ := step_jal_ex (regions := regions)
    (fetchB2 hslice (k := 54) (by decide) hpck4) hpck4 (pcAt_jl_small (by omega) hB.hbSub) (by decide)
  have hmk0 : ks0.mem = u3.mem := hm_k0.trans (hmk4.trans (hmk3.trans (hmk2.trans hmk1)))
  obtain ⟨u4, rsub4, hpcu4, hregu4, hmemu4, _, hdiff_u4⟩ := biSub_spec hB.hSub ht2_3 ht0_3.toRead ht1_3.toRead
    (Or.inr (Or.inr (by omega))) (Or.inr (Or.inr (by omega)))
    (by decide) (ret_lt_pow64_of_small (by omega)) hpc_k0 hx1_k0
    ((hr_k0 .x10 (by decide)).trans ((hrk4 .x10 (by decide)).trans ((hrk3 .x10 (by decide)).trans ((hrk2 .x10 (by decide)).trans
      (hx10_k1.trans (show _ = BitVec.ofNat 64 (work + OFF_E_T2) from rfl))))))
    ((hr_k0 .x11 (by decide)).trans ((hrk4 .x11 (by decide)).trans ((hrk3 .x11 (by decide)).trans
      (hx11_k2.trans (show _ = BitVec.ofNat 64 (work + OFF_E_T0) from rfl)))))
    ((hr_k0 .x12 (by decide)).trans ((hrk4 .x12 (by decide)).trans
      (hx12_k3.trans (show _ = BitVec.ofNat 64 (work + OFF_E_T1) from rfl))))
    ((hr_k0 .x13 (by decide)).trans (hx13_k4.trans (by decide)))
  have hcs_u4 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u4.getReg reg = u3.getReg reg := fun reg hcs h1 =>
    (hregu4 reg hcs).trans ((hr_k0 reg h1).trans
      ((hrk4 reg (isCS_ne_arg hcs).2.2.2.1).trans
        ((hrk3 reg (isCS_ne_arg hcs).2.2.1).trans
          ((hrk2 reg (isCS_ne_arg hcs).2.1).trans
            (hrk1 reg (isCS_ne_arg hcs).1)))))
  have ht2_u4 : getS u4 (work + OFF_E_T2) 3 = -fpSj64 384 sj - fpRad64 rem (D (a + r)) := by
    have ht0_ks0 : getS ks0 (work + OFF_E_T0) 3 = -fpSj64 384 sj := by
      rw [← ht0_u3]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmk0]
    have ht1_ks0 : getS ks0 (work + OFF_E_T1) 3 = fpRad64 rem (D (a + r)) := by
      rw [← ht1_u3]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmk0]
    have h := getS_sub_of_biSub (hL := by decide) hdiff_u4
      (by rw [show 64 * 3 - 1 = 191 by decide, ht0_ks0, ht1_ks0]; exact hb191.2.2.2.1.1)
      (by rw [show 64 * 3 - 1 = 191 by decide, ht0_ks0, ht1_ks0]; exact hb191.2.2.2.1.2)
    rw [h, ht0_ks0, ht1_ks0]
  obtain ⟨m1, rm1, hpcm1, hmm1, hx10_m1, hrm1⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 55) (by decide) hpcu4) hpcu4 (by decide)
    ((hcs_u4 .x8 (by decide) (by decide)).trans hregsu3.hx8) (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx11_m2, hrm2⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 56) (by decide) hpcm1) hpcm1 (by decide)
    ((hrm1 .x8 (by decide)).trans ((hcs_u4 .x8 (by decide) (by decide)).trans hregsu3.hx8)) (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx12_m3, hrm3⟩ := step_addi_nat_ex (regions := regions)
    (fetchB2 hslice (k := 57) (by decide) hpcm2) hpcm2 (by decide)
    ((hrm2 .x23 (by decide)).trans ((hrm1 .x23 (by decide)).trans ((hcs_u4 .x23 (by decide) (by decide)).trans hregsu3.hx23))) (by decide)
  obtain ⟨m4, rm4, hpcm4, hmm4, hx13_m4, hrm4⟩ := step_li12_ex (regions := regions)
    (fetchB2 hslice (k := 58) (by decide) hpcm3) hpcm3 (by decide)
  obtain ⟨ms0, rjm0, hpc_m0, hm_m0, hx1_m0, hr_m0⟩ := step_jal_ex (regions := regions)
    (fetchB2 hslice (k := 59) (by decide) hpcm4) hpcm4 (pcAt_jl_small (by omega) hB.hbSub) (by decide)
  have hmm0 : ms0.mem = u4.mem := hm_m0.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))
  obtain ⟨u5, rsub5, hpcu5, hregu5, hmemu5, _, hdiff_u5⟩ := biSub_spec hB.hSub ht2_3 ht2_3.toRead htOne3.toRead
    (Or.inl rfl) (Or.inr (Or.inl (by omega)))
    (by decide) (ret_lt_pow64_of_small (by omega)) hpc_m0 hx1_m0
    ((hr_m0 .x10 (by decide)).trans ((hrm4 .x10 (by decide)).trans ((hrm3 .x10 (by decide)).trans ((hrm2 .x10 (by decide)).trans
      (hx10_m1.trans (show _ = BitVec.ofNat 64 (work + OFF_E_T2) from rfl))))))
    ((hr_m0 .x11 (by decide)).trans ((hrm4 .x11 (by decide)).trans ((hrm3 .x11 (by decide)).trans
      (hx11_m2.trans (show _ = BitVec.ofNat 64 (work + OFF_E_T2) from rfl)))))
    ((hr_m0 .x12 (by decide)).trans ((hrm4 .x12 (by decide)).trans
      (hx12_m3.trans (by rw [show work + OFF_E_MID + 768 = work + OFF_E_TONE by omega]))))
    ((hr_m0 .x13 (by decide)).trans (hx13_m4.trans (by decide)))
  have hcs_u5 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u5.getReg reg = u3.getReg reg := fun reg hcs h1 =>
    (hregu5 reg hcs).trans ((hr_m0 reg h1).trans
      ((hrm4 reg (isCS_ne_arg hcs).2.2.2.1).trans
        ((hrm3 reg (isCS_ne_arg hcs).2.2.1).trans
          ((hrm2 reg (isCS_ne_arg hcs).2.1).trans
            ((hrm1 reg (isCS_ne_arg hcs).1).trans
              (hcs_u4 reg hcs h1))))))
  have ht2_u5 : getS u5 (work + OFF_E_T2) 3 = -fpSj64 384 sj - fpRad64 rem (D (a + r)) - 1 := by
    have ht2_ms0 : getS ms0 (work + OFF_E_T2) 3 = -fpSj64 384 sj - fpRad64 rem (D (a + r)) := by
      rw [← ht2_u4]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmm0]
    have h1_ms0 : getS ms0 (work + OFF_E_TONE) 3 = 1 := by
      have h14 : getU ms0 (work + OFF_E_TONE) 14 = 1 := by
        rw [← hstu3.htone]; exact getU_congr fun j hj => by
          rw [show rdW ms0 _ = rdW u4 _ by unfold rdW MachineState.getMem; rw [hmm0],
              hmemu4 _ (by eomega) (by eomega)]
          unfold rdW MachineState.getMem; rw [hmk0]
      have h3 : getU ms0 (work + OFF_E_TONE) 3 = 1 :=
        (getU_trunc_eq_of_lt (L := 14) (by decide) (by rw [h14]; exact one_lt_pow2 (by decide))).trans h14
      rw [getS_eq_getU_of_lt (by decide) (by rw [h3]; exact one_lt_pow2 (by decide)), h3]; rfl
    have h := getS_sub_of_biSub (hL := by decide) hdiff_u5
      (by rw [show 64 * 3 - 1 = 191 by decide, ht2_ms0, h1_ms0]; exact hb191.2.2.2.2.1)
      (by rw [show 64 * 3 - 1 = 191 by decide, ht2_ms0, h1_ms0]; exact hb191.2.2.2.2.2)
    rw [h, ht2_ms0, h1_ms0]
  have hlo_w : rdW u5 (work + OFF_E_T2 + 8) = BitVec.ofInt 64 (fpLo 384 (D (a + r)) rem sj) := by
    have hws := getS_word_shift u5 (work + OFF_E_T2) 3 1 (by decide)
    rw [ht2_u5, Nat.mul_one, show 64 * 1 = 64 by decide] at hws
    exact rdW_of_getS_two hws (by omega) (by omega)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx5_m5, hrm5⟩ := step_ld_buf_ex (regions := regions) (i := 177)
    (fetchB2 hslice (k := 60) (by decide) hpcu5) hpcu5 hw.toRead (by decide)
    (by rw [(hcs_u5 .x8 (by decide) (by decide)).trans hregsu3.hx8,
            show signExtend12 (1416 : BitVec 12) = BitVec.ofNat 64 1416 by decide, bv64_add]) (by decide)
  obtain ⟨m6, rm6, hpcm6, hmm6, hx6_m6, hrm6⟩ := step_slli_ex (regions := regions)
    (fetchB2 hslice (k := 61) (by decide) hpcm5) hpcm5 (by decide)
  obtain ⟨m7, rm7, hpcm7, hmm7, hx6_m7, hrm7⟩ := step_add_ex (regions := regions)
    (fetchB2 hslice (k := 62) (by decide) hpcm6) hpcm6 (by decide)
  have hx_addr : m7.getReg .x6 + signExtend12 (128 : BitVec 12) = BitVec.ofNat 64 (work + 8 * (OFF_E_X / 8 + r)) := by
    rw [hx6_m7, hrm6 .x8 (by decide), hrm5 .x8 (by decide), (hcs_u5 .x8 (by decide) (by decide)).trans hregsu3.hx8,
        hx6_m6, hrm5 .x22 (by decide), (hcs_u5 .x22 (by decide) (by decide)).trans hx22_u3, slli3_eq_mul8 (by omega),
        bv64_add, show signExtend12 (128 : BitVec 12) = BitVec.ofNat 64 128 by decide, bv64_add,
        show work + 8 * r + 128 = work + 8 * (OFF_E_X / 8 + r) by omega]
  obtain ⟨sf, rm8, hpcf, hwrf, hfrf, hrf⟩ := step_sd_buf_ex (regions := regions) (i := OFF_E_X / 8 + r)
    (fetchB2 hslice (k := 63) (by decide) hpcm7) hpcm7 hw (by eomega) hx_addr
  have hcs_sf : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → sf.getReg reg = u3.getReg reg := fun reg hcs h1 =>
    (hrf reg).trans ((hrm7 reg (isCalleeSaved_isNotTemp_en hcs).2.1).trans
      ((hrm6 reg (isCalleeSaved_isNotTemp_en hcs).2.1).trans
        ((hrm5 reg (isCalleeSaved_isNotTemp_en hcs).1).trans (hcs_u5 reg hcs h1))))
  have rD := (((rk1.thenDo rk2).thenDo rk3).thenDo rk4).thenDo rjk0
  have rE := (((rm1.thenDo rm2).thenDo rm3).thenDo rm4).thenDo rjm0
  have rF := ((rm5.thenDo rm6).thenDo rm7).thenDo rm8
  have rtot := ((rhi.thenDo ((GuardedRunsLe.of_exact rD).thenDo rsub4)).thenDo
    ((GuardedRunsLe.of_exact rE).thenDo rsub5)).thenDo (GuardedRunsLe.of_exact rF)
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf,
    hregsu3.of_fixed (fun reg hf => hcs_sf reg (isEnumFixed_isCalleeSaved hf) (isEF_ne_t hf).1),
    (hcs_sf .x22 (by decide) (by decide)).trans hx22_u3,
    fun addr ha hnot => by
      dsimp only [EnumScratchMod, InRange] at hnot
      rw [hfrf addr ha (by eomega),
          show rdW m7 addr = rdW u5 addr by unfold rdW MachineState.getMem; rw [hmm7, hmm6, hmm5],
          hmemu5 addr ha (by eomega),
          show rdW ms0 addr = rdW u4 addr by unfold rdW MachineState.getMem; rw [hmm0],
          hmemu4 addr ha (by eomega),
          show rdW ks0 addr = rdW u3 addr by unfold rdW MachineState.getMem; rw [hmk0],
          hmem_s1_u3 addr ha (fun h => hnot (by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h)))],
    by rw [hfrf _ (by eomega) (by eomega),
           show rdW m7 _ = rdW u5 _ by unfold rdW MachineState.getMem; rw [hmm7, hmm6, hmm5],
           hmemu5 _ (by eomega) (by eomega),
           show rdW ms0 _ = rdW u4 _ by unfold rdW MachineState.getMem; rw [hmm0],
           hmemu4 _ (by eomega) (by eomega),
           show rdW ks0 _ = rdW u3 _ by unfold rdW MachineState.getMem; rw [hmk0], hhi_u3],
    by rw [show enumXAddr work r = work + 8 * (OFF_E_X / 8 + r) by eomega, hwrf,
           hrm7 .x5 (by decide), hrm6 .x5 (by decide), hx5_m5,
           show work + 8 * 177 = work + OFF_E_T2 + 8 by omega, hlo_w]⟩

/-- Verified `en_fresh_iv` (`116..180`): writes `hiArr[r] = fpHi` and `xArr[r] = fpLo`. -/
theorem run_fpEnum_fresh_iv {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work r : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {rem sj : Int} {s0 s : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hr : r < q) (hDr_pos : 0 < D (a + r)) (hrem_pos : 0 < rem)
    (hq128_lt : fpQ128 rem (D (a + r)) < 2 ^ 256)
    (hrad_lt : fpRad64 rem (D (a + r)) < (2 : Int) ^ 125)
    (hsj64_bnd : |fpSj64 384 sj| < (2 : Int) ^ 125)
    (hlo_bnd : -(2 ^ 62 : Int) ≤ fpLo 384 (D (a + r)) rem sj)
    (hhi_bnd : fpHi 384 (D (a + r)) rem sj + 1 < (2 : Int) ^ 62)
    (hpc : s.pc = pcAt (myBase + LBL_EN_FRESH_IV))
    (hregs : EnumRegs muBase dBase a q bestXOut work s)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (enumSjAddr work r))
    (hst : EnumStatic muBase dBase a q work MU D s0 s)
    (hrem_mem : getS s (enumRemAddr work (r + 1)) 14 = rem)
    (hsj_mem : getS s (enumSjAddr work r) 14 = sj) :
    ∃ sf : State, GuardedRunsLe regions image s sf cyEnFreshIv cyEnFreshIv ∧
      sf.pc = pcAt (myBase + LBL_EN_TRY) ∧
      EnumRegs muBase dBase a q bestXOut work sf ∧
      sf.getReg .x22 = BitVec.ofNat 64 r ∧
      MemExcept s sf (fun addr => EnumScratchMod work addr ∨
        addr = enumHiAddr work r ∨ addr = enumXAddr work r) ∧
      rdW sf (enumHiAddr work r) = BitVec.ofInt 64 (fpHi 384 (D (a + r)) rem sj) ∧
      rdW sf (enumXAddr work r) = BitVec.ofInt 64 (fpLo 384 (D (a + r)) rem sj) := by
  have hw_lt := hmem.hwork_ok.lt_pow64
  have hq28 := hmem.hq28
  obtain ⟨s1, r1, hpc1, hregs1, hx22_1, hx27_1, hmem1, hrad1⟩ :=
    run_fpEnum_iv_rad hslice hB hmy hmem hr hDr_pos hrem_pos hq128_lt hrad_lt hpc hregs hx22 hx27 hst hrem_mem
  have hst1 : EnumStatic muBase dBase a q work MU D s0 s1 :=
    enumStatic_of_dfsMod hmem hr hst (hmem1.mono fun _ h => Or.inl h)
  have hsj1 : getS s1 (enumSjAddr work r) 14 = sj := by
    rw [← hsj_mem]; exact hmem1.getS_eq (by eomega) (fun j hj h => by
      dsimp only [EnumScratchMod, InRange] at h
      rcases h with h | h <;> eomega)
  obtain ⟨sf, r2, hpcf, hregsf, hx22_f, hmem2, hhi_f, hlo_f⟩ :=
    run_fpEnum_iv_lo_hi hslice hB hmy hmem hr hsj64_bnd hrad_lt hlo_bnd hhi_bnd hpc1 hregs1 hx22_1 hx27_1 hst1 hsj1 hrad1
  exact ⟨sf, (r1.thenDo r2).mono (by unfold cyEnFreshIv; eomega) (by unfold cyEnFreshIv; eomega),
    hpcf, hregsf, hx22_f, (hmem1.mono fun _ h => Or.inl h).trans hmem2, hhi_f, hlo_f⟩

end Submission.Step0
