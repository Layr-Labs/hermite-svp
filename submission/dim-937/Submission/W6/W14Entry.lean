import Submission.W6.W14EntryBase
import Submission.W6.W14HermiteTarget

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

namespace HermiteSVP.W14.Entry

open scoped BigOperators
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 CellStaging64 CellPlan64 LLLBounds
open ControlLoop64 hiding pcAt
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell
open HermiteSVP.W6.ExecLocal HermiteSVP.W6.ExecPrep
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W8.Poly180 HermiteSVP.W6.BlockMath
open HermiteSVP.W6.CoroutineA HermiteSVP.W6.CoroutineB HermiteSVP.W6.Coroutine HermiteSVP.W6.Entry
open HermiteSVP.W6.ExecEnum HermiteSVP.W14.SdbkzChord
open Compressor.Common
open HermiteSVP.W14.OuterSched
open HermiteSVP.W14.EntryBase
open HermiteSVP.W14.HermiteTarget hiding W14_EPS_PRE W14_EPS_172
open HermiteSVP.W14.DualLayout HermiteSVP.W14.DualProgram
open HermiteSVP.W14.DualExecLeaves HermiteSVP.W14.DualExecNested HermiteSVP.W14.DualExecMath
open HermiteSVP.W14.DualExecHkz HermiteSVP.W14.DualExecDPA
open HermiteSVP.W14.DualExecDP

/-! ## Section 2: Master `w14_prefix_certificate` (`dim-937`, `10`-Stage Wave-16 5L D+P Schedule) -/

def w14SchedOpt : List W14SchedEntry :=
  [ { useDP := false, beta := 130, tours := 250, maxPos := 1023 }
  , { useDP := true, beta := 169, tours := 3, maxPos := 1023 }
  , { useDP := true, beta := 170, tours := 17, maxPos := 1023 }
  , { useDP := true, beta := 171, tours := 6, maxPos := 1023 }
  , { useDP := true, beta := 172, tours := 1, maxPos := 1023 }
  , { useDP := true, beta := 172, tours := 1, maxPos := 685 }
  , { useDP := true, beta := 172, tours := 1, maxPos := 514 }
  , { useDP := true, beta := 172, tours := 1, maxPos := 343 }
  , { useDP := true, beta := 172, tours := 1, maxPos := 172 }
  , { useDP := true, beta := 172, tours := 1, maxPos := 1 }
  ]

private theorem w14_total_cy_le {st1 stS stOut coreB W k : Nat}
    (h1 : st1 ≤ 12 * coreB + 9) (hS : stS ≤ w14StagesCycles k w14SchedOpt)
    (hOut : stOut ≤ 1024 * (46 + 16 * 9) + 9)
    (hcore : 12 * coreB + 500000 ≤ 10000000000000000000000000000000)
    (hmono : w14TotalCycles w14SchedOpt k ≤ W) :
    st1 + 7 + 12 * 172 + 1 + 2 + stS + 2 + stOut ≤ W := by
  unfold w14TotalCycles at hmono; omega

theorem w14E_sumK {f : W14SchedEntry → Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat}
    {e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : W14SchedEntry}
    (h0 : a0 ≤ f e0) (h1 : a1 ≤ f e1) (h2 : a2 ≤ f e2) (h3 : a3 ≤ f e3) (h4 : a4 ≤ f e4) (h5 : a5 ≤ f e5) (h6 : a6 ≤ f e6) (h7 : a7 ≤ f e7) (h8 : a8 ≤ f e8) (h9 : a9 ≤ f e9) :
    a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 ≤ ([e0, e1, e2, e3, e4, e5, e6, e7, e8, e9].map f).sum := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem w14E_hpot_fin {k : Nat} (hk2 : 2 ≤ k) (hk1024 : k ≤ 1024) {stOut : Core.State k k}
    (h1 : blockPot stOut 0 k (by omega) 1 ≤
      (((gsConeIter k 1 172 W14_EPS_172 1 (gsConeIter k 172 172 W14_EPS_172 1 (gsConeIter k 343 172 W14_EPS_172 1 (gsConeIter k 514 172 W14_EPS_172 1 (gsConeIter k 685 172 W14_EPS_172 1 (gsConeIter k 1023 172 W14_EPS_172 1 (gsConeIter k 1023 171 W14_EPS_172 6 (gsConeIter k 1023 170 W14_EPS_172 17 (gsConeIter k 1023 169 W14_EPS_172 3 (gsConeIter k 1023 130 W14_EPS_PRE 250 (gsInitList180 k))))))))))).getD 1 0 : Nat) : ℝ) / (D24 : ℝ)) :
    blockPot stOut 0 k (by omega) 1 ≤
      ((gsClosingVal k W14_D_FIN W14_EPS_172 (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : Nat) : ℝ) / (D24 : ℝ) := by
  let S0 : List Nat := gsInitList180 k
  have heq_list :
      (gsConeIter k 1 172 W14_EPS_172 1 (gsConeIter k 172 172 W14_EPS_172 1 (gsConeIter k 343 172 W14_EPS_172 1 (gsConeIter k 514 172 W14_EPS_172 1 (gsConeIter k 685 172 W14_EPS_172 1 (gsConeIter k 1023 172 W14_EPS_172 1 (gsConeIter k 1023 171 W14_EPS_172 6 (gsConeIter k 1023 170 W14_EPS_172 17 (gsConeIter k 1023 169 W14_EPS_172 3 (gsConeIter k 1023 130 W14_EPS_PRE 250 S0)))))))))) =
      gsConeStep k 1 W14_D_FIN W14_EPS_172 (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) := by
    have g0 : S0.drop k = [0] := w14E_init_good
    have g1 := w14E_stage_good hk2 hk1024 130 W14_EPS_PRE 250 g0
    have g2 := w14E_stage_good hk2 hk1024 169 W14_EPS_172 3 g1
    have g3 := w14E_stage_good hk2 hk1024 170 W14_EPS_172 17 g2
    have g4 := w14E_stage_good hk2 hk1024 171 W14_EPS_172 6 g3
    rw [gsConeIter_full_eq_applyStage hk2 hk1024 g0, gsConeIter_full_eq_applyStage hk2 hk1024 g1, gsConeIter_full_eq_applyStage hk2 hk1024 g2, gsConeIter_full_eq_applyStage hk2 hk1024 g3, gsConeIter_full_eq_applyStage hk2 hk1024 g4]
    simp only [gsConeIter, runCone, w14OuterCone, gsSchedUQ24_180, w14OuterStages, List.foldl_cons,
      List.foldl_nil, S0, W14_D_FIN, W14_EPS_PRE, W14_EPS_172,
      HermiteTarget.W14_EPS_PRE, HermiteTarget.W14_EPS_172]
  have hSk : (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)).getD k 0 = 0 :=
    runCone_getD_k hk2 w14OuterCone _ (gsSchedUQ24_180_getD_k hk2 w14OuterStages)
  have hget1 := gsConeStep_closing_getD_1 hk2 (show 2 ≤ W14_D_FIN from by decide) _ hSk
  rw [heq_list, hget1] at h1; exact h1

def w14BaseTarget : W6Config :=
  { maxDim := 937, b0 := 45, b1 := 90, b2 := 114, beta := 172, tInner := 25 }

def w14CfgTarget : W6Config := w14DualConfig w14BaseTarget w14SchedOpt

def w14DualTailLen (sched : List W14SchedEntry) : Nat := 3789 + 32 * sched.length

theorem w14Image_code_length (cfg : W6Config) (sched : List W14SchedEntry) :
    (w6Image (w14DualConfig cfg sched)).code.length = w14EntryBase cfg + w14DualTailLen sched := by
  rw [w6Image_code_length]
  unfold w14DualConfig w14DualTailLen w14EntryBase LBL_w6_entry
  simp only [Option.map_some, Option.getD_some, Compressor.Common.encodeProgram, List.length_map,
    w14DualTail_length]

theorem w14_prefix_certificate {W S : Nat}
    (hW_pos : 0 < W) (hW_max : W ≤ MAX_CYCLES)
    (hW_ge : w14TotalCycles w14SchedOpt 937 ≤ W)
    (hw : W14SpaceOk 937 w14CfgTarget S W14_GAMMA_NUM W14_GAMMA_DEN) :
    RiscvPrefixCertificate 937 (w6Image w14CfgTarget) W S W14_GAMMA_NUM W14_GAMMA_DEN := by
  let cfg1 := w14CfgTarget
  have hs := hw.hs1
  have hcode_pos : 0 < (w6Image cfg1).code.length := by
    have h1 := w14Image_code_length w14BaseTarget w14SchedOpt
    change (w6Image cfg1).code.length = _ at h1
    rw [h1]; unfold w14EntryBase LBL_w6_entry w14DualTailLen; omega
  refine ⟨by unfold SupportedDimension; decide, hcode_pos, ⟨hW_pos, hW_max⟩, ⟨by decide, by decide⟩, ?_⟩
  intro p k hk_pos hkp hp
  refine ⟨hs.dimensionLayoutValid hkp hp, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis hinput
  let heap1 := w6Heap cfg1 p k W14_GAMMA_NUM W14_GAMMA_DEN
  have hkN : k ≤ 937 := hkp.trans hp
  have hk1024 : k ≤ 1024 := hkN.trans (by decide : 937 ≤ 1024)
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  have hslAll := w14DualConfig_tail_slices w14BaseTarget w14SchedOpt (by decide) (by decide)
  have htramp := hslAll.slTramp
  have hnest := hslAll.slNested
  have hunpkR := hslAll.slUnpackRows
  have hpackR := hslAll.slPackRows
  have hsvp := hslAll.slDualSvp
  have hhkz := hslAll.slDualHkz
  have htop := hslAll.slTopDP
  have hlib := hslAll.lib
  have hstages := hslAll.slStages
  have hexit := hslAll.slExit
  obtain ⟨s1, st1, cy1, vals1, stInit, c1, hs1_pc, hs1_28, hs1_29, hs1_30, hs1_s1, hs1_s2, hs1_real, hs1_view,
    hs1_bdry, hs1_lll, hs1_lat, hs1_det, hs1_const, hs1_zero, hst1, hcy1⟩ :=
    w6_startup_to_entry_at hs hw.hoff0 basis hk_pos hkp hp hinput
  obtain ⟨s2, c2, hs2_pc, hs2_28, hs2_29, hs2_30, hs2_3, hs2_real, hfw2, hs2_N, hs2_SP⟩ :=
    w14_host_entry_pre_at hs hkp hp vals1 s1 hs1_pc hs1_28 hs1_29 hs1_s2 hs1_real
  obtain ⟨s3, c3, hs3_pc, hs3_28, hs3_29, hs3_30, hfw3, hs3_ce⟩ :=
    w6_ceStoreAll_at hs hkp hp s2 hs2_pc hs2_3
  have hs3_pc' : s3.pc = pcAt (w14EntryBase cfg1) := by
    change s3.pc = pcAt (LBL_w6_entry + 7 + 12 * cfg1.beta); exact hs3_pc
  obtain ⟨sTr, cTr, hsTr_pc, hsTr_mem, hsTr_reg⟩ := w14_tramp_at (regions := w6ExtRegs cfg1 p k S W14_GAMMA_NUM W14_GAMMA_DEN) htramp hs3_pc'
  have hsTr_nest0 : sTr.getMem (w6CtrlAddr heap1 CTRL_NESTED) = 0#64 := by
    rw [show sTr.getMem _ = s3.getMem _ by unfold MachineState.getMem; rw [hsTr_mem]]
    rw [hfw3.read_ctrl (idx := CTRL_NESTED) (by decide) (by have : W6_CE_OFF = 9480 := rfl; unfold CTRL_NESTED; omega) hsp_lt]
    rw [hfw2.read_ctrl (idx := CTRL_NESTED) (by decide) (by decide) hsp_lt]
    rw [w6CtrlAddr_eq]; exact hs1_zero (CTRL_NESTED * 8) (by decide) (by decide)
  obtain ⟨sH, cH, hsH_pc, hsH_mem, hsH_reg⟩ :=
    w14_nested_handler_host_at hw hkp hp hnest hsTr_pc ((hsTr_reg .x28).trans (hs3_28.trans hs2_28)) hsTr_nest0
  have hsH_s3_mem : sH.mem = s3.mem := hsH_mem.trans hsTr_mem
  have hsH_28 : sH.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) := (hsH_reg .x28 (by decide)).trans ((hsTr_reg .x28).trans (hs3_28.trans hs2_28))
  have hsH_29 : sH.getReg .x29 = BitVec.ofNat 64 heap1 := (hsH_reg .x29 (by decide)).trans ((hsTr_reg .x29).trans (hs3_29.trans hs2_29))
  have hsH_30 : sH.getReg .x30 = BitVec.ofNat 64 k := (hsH_reg .x30 (by decide)).trans ((hsTr_reg .x30).trans (hs3_30.trans (hs2_30.trans hs1_30)))
  have hsH_s1 : sH.getMem (slotAddress heap1 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) := by
    rw [show sH.getMem _ = s3.getMem _ by unfold MachineState.getMem; rw [hsH_s3_mem]]
    exact (hfw3.read_slot (by decide) hsp_lt).trans ((hfw2.read_slot (by decide) hsp_lt).trans hs1_s1)
  have hsH_s2 : sH.getMem (slotAddress heap1 2) = BitVec.ofNat 64 k := by
    rw [show sH.getMem _ = s3.getMem _ by unfold MachineState.getMem; rw [hsH_s3_mem]]
    exact (hfw3.read_slot (by decide) hsp_lt).trans ((hfw2.read_slot (by decide) hsp_lt).trans hs1_s2)
  have hsH_N : sH.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 k := by
    rw [show sH.getMem _ = s3.getMem _ by unfold MachineState.getMem; rw [hsH_s3_mem]]
    exact (hfw3.read_ctrl (idx := CTRL_N) (by decide) (by have : W6_CE_OFF = 9480 := rfl; unfold CTRL_N; omega) hsp_lt).trans hs2_N
  have hsH_SP : sH.getMem (w6CtrlAddr heap1 CTRL_SP) = 0#64 := by
    rw [show sH.getMem _ = s3.getMem _ by unfold MachineState.getMem; rw [hsH_s3_mem]]
    exact (hfw3.read_ctrl (idx := CTRL_SP) (by decide) (by have : W6_CE_OFF = 9480 := rfl; unfold CTRL_SP; omega) hsp_lt).trans hs2_SP
  have hsH_real : Realizes sH heap1 vals1 := realizes_of_memory (hfw3.realizes hs2_real hsp_lt) hsH_s3_mem
  have hsH_ce : W6CEValid sH heap1 cfg1.beta := fun r hr1 hr2 => by
    rw [show sH.getMem _ = s3.getMem _ by unfold MachineState.getMem; rw [hsH_s3_mem]]; exact hs3_ce r hr1 hr2
  let S0 : List Nat := gsInitList180 k
  have hpot0 : 2 ≤ k → ∀ r ≤ min k k, blockPot stInit 0 k (by omega) r ≤ (S0.getD r 0 : ℝ) / (D24 : ℝ) := fun hk2 r hr => by
    unfold blockPot; rw [dite_eq_left (by omega)]
    exact lll_to_gsInitUQ24 hs1_bdry hk2 (by omega) (fun i hi => by
      have hlov := isLLLReduced_lovasz hs1_bdry hs1_lll i (by omega)
      have h50 := lovasz_to_50_37_and_log hs1_bdry (r := i + 1) (by omega) (by omega)
        (isLLLReduced_prefixSizeReduced hs1_lll (i + 2)) hlov
      simpa only [Nat.zero_add, Nat.add_sub_cancel] using h50.2) r (by omega)
  have ⟨hsl0, hst_r1⟩ := w14_stages_split hstages
  have ⟨hsl1, hst_r2⟩ := w14_stages_split hst_r1
  have ⟨hsl2, hst_r3⟩ := w14_stages_split hst_r2
  have ⟨hsl3, hst_r4⟩ := w14_stages_split hst_r3
  have ⟨hsl4, hst_r5⟩ := w14_stages_split hst_r4
  have ⟨hsl5, hst_r6⟩ := w14_stages_split hst_r5
  have ⟨hsl6, hst_r7⟩ := w14_stages_split hst_r6
  have ⟨hsl7, hst_r8⟩ := w14_stages_split hst_r7
  have ⟨hsl8, hst_r9⟩ := w14_stages_split hst_r8
  have ⟨hsl9, _⟩ := w14_stages_split hst_r9
  have hbase_lt : ∀ off, off ≤ 5000 → w14EntryBase cfg1 + off + 64 < 2 ^ 18 := fun off hoff => by
    have := hs.entry_lt_2p20; have h2 : w14EntryBase cfg1 = w14EntryBase w14CfgTarget := rfl; omega
  obtain ⟨u0, st_0, cy_0, v0, B0, c_0, hp0, h28_0, h29_0, h30_0, hr0, hv0, hb0', hl0, hco0, hd0, hlt0, hpo0, hsp0, hN0, hce0, hslt0, hst_0, hcy_0⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl0 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid stInit vals1 sH (by simpa only [Nat.add_assoc] using hsH_pc) hsH_28 hsH_29 hsH_30
      hsH_s2 hsH_N hsH_SP hsH_real hs1_view hs1_bdry hs1_lll hs1_const hs1_det hs1_lat hsH_ce k (Or.inl le_rfl) (Or.inr (by dsimp only; omega)) S0 hpot0
  obtain ⟨u1, st_1, cy_1, v1, B1, c_1, hp1, h28_1, h29_1, h30_1, hr1, hv1, hb1', hl1, hco1, hd1, hlt1, hpo1, hsp1, hN1, hce1, hslt1, hst_1, hcy_1⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl1 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid B0 v0 u0 (by simpa only [Nat.add_assoc] using hp0) h28_0 h29_0 h30_0
      ((hslt0 2 (by simp)).trans hsH_s2) hN0 hsp0 hr0 hv0 hb0' hl0 hco0 hd0 hlt0 hce0 _ (Or.inl (by dsimp only; unfold coneValidTop; split_ifs <;> omega)) (Or.inr (by dsimp only; omega)) _ hpo0
  obtain ⟨u2, st_2, cy_2, v2, B2, c_2, hp2, h28_2, h29_2, h30_2, hr2, hv2, hb2', hl2, hco2, hd2, hlt2, hpo2, hsp2, hN2, hce2, hslt2, hst_2, hcy_2⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl2 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid B1 v1 u1 (by simpa only [Nat.add_assoc] using hp1) h28_1 h29_1 h30_1
      ((hslt1 2 (by simp)).trans ((hslt0 2 (by simp)).trans hsH_s2)) hN1 hsp1 hr1 hv1 hb1' hl1 hco1 hd1 hlt1 hce1 _ (Or.inl (by dsimp only; unfold coneValidTop; split_ifs <;> omega)) (Or.inr (by dsimp only; omega)) _ hpo1
  obtain ⟨u3, st_3, cy_3, v3, B3, c_3, hp3, h28_3, h29_3, h30_3, hr3, hv3, hb3', hl3, hco3, hd3, hlt3, hpo3, hsp3, hN3, hce3, hslt3, hst_3, hcy_3⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl3 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid B2 v2 u2 (by simpa only [Nat.add_assoc] using hp2) h28_2 h29_2 h30_2
      ((hslt2 2 (by simp)).trans ((hslt1 2 (by simp)).trans ((hslt0 2 (by simp)).trans hsH_s2))) hN2 hsp2 hr2 hv2 hb2' hl2 hco2 hd2 hlt2 hce2 _ (Or.inl (by dsimp only; unfold coneValidTop; split_ifs <;> omega)) (Or.inr (by dsimp only; omega)) _ hpo2
  obtain ⟨u4, st_4, cy_4, v4, B4, c_4, hp4, h28_4, h29_4, h30_4, hr4, hv4, hb4', hl4, hco4, hd4, hlt4, hpo4, hsp4, hN4, hce4, hslt4, hst_4, hcy_4⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl4 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid B3 v3 u3 (by simpa only [Nat.add_assoc] using hp3) h28_3 h29_3 h30_3
      ((hslt3 2 (by simp)).trans ((hslt2 2 (by simp)).trans ((hslt1 2 (by simp)).trans ((hslt0 2 (by simp)).trans hsH_s2)))) hN3 hsp3 hr3 hv3 hb3' hl3 hco3 hd3 hlt3 hce3 _ (Or.inl (by dsimp only; unfold coneValidTop; split_ifs <;> omega)) (Or.inr (by dsimp only; omega)) _ hpo3
  obtain ⟨u5, st_5, cy_5, v5, B5, c_5, hp5, h28_5, h29_5, h30_5, hr5, hv5, hb5', hl5, hco5, hd5, hlt5, hpo5, hsp5, hN5, hce5, hslt5, hst_5, hcy_5⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl5 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid B4 v4 u4 (by simpa only [Nat.add_assoc] using hp4) h28_4 h29_4 h30_4
      ((hslt4 2 (by simp)).trans ((hslt3 2 (by simp)).trans ((hslt2 2 (by simp)).trans ((hslt1 2 (by simp)).trans ((hslt0 2 (by simp)).trans hsH_s2))))) hN4 hsp4 hr4 hv4 hb4' hl4 hco4 hd4 hlt4 hce4 _ (Or.inl (by dsimp only; unfold coneValidTop; split_ifs <;> omega)) (Or.inl le_rfl) _ hpo4
  obtain ⟨u6, st_6, cy_6, v6, B6, c_6, hp6, h28_6, h29_6, h30_6, hr6, hv6, hb6', hl6, hco6, hd6, hlt6, hpo6, hsp6, hN6, hce6, hslt6, hst_6, hcy_6⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl6 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid B5 v5 u5 (by simpa only [Nat.add_assoc] using hp5) h28_5 h29_5 h30_5
      ((hslt5 2 (by simp)).trans ((hslt4 2 (by simp)).trans ((hslt3 2 (by simp)).trans ((hslt2 2 (by simp)).trans ((hslt1 2 (by simp)).trans ((hslt0 2 (by simp)).trans hsH_s2)))))) hN5 hsp5 hr5 hv5 hb5' hl5 hco5 hd5 hlt5 hce5 _ (by dsimp only; unfold coneValidTop; split_ifs <;> omega) (Or.inl le_rfl) _ hpo5
  obtain ⟨u7, st_7, cy_7, v7, B7, c_7, hp7, h28_7, h29_7, h30_7, hr7, hv7, hb7', hl7, hco7, hd7, hlt7, hpo7, hsp7, hN7, hce7, hslt7, hst_7, hcy_7⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl7 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid B6 v6 u6 (by simpa only [Nat.add_assoc] using hp6) h28_6 h29_6 h30_6
      ((hslt6 2 (by simp)).trans ((hslt5 2 (by simp)).trans ((hslt4 2 (by simp)).trans ((hslt3 2 (by simp)).trans ((hslt2 2 (by simp)).trans ((hslt1 2 (by simp)).trans ((hslt0 2 (by simp)).trans hsH_s2))))))) hN6 hsp6 hr6 hv6 hb6' hl6 hco6 hd6 hlt6 hce6 _ (by dsimp only; unfold coneValidTop; split_ifs <;> omega) (Or.inl le_rfl) _ hpo6
  obtain ⟨u8, st_8, cy_8, v8, B8, c_8, hp8, h28_8, h29_8, h30_8, hr8, hv8, hb8', hl8, hco8, hd8, hlt8, hpo8, hsp8, hN8, hce8, hslt8, hst_8, hcy_8⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl8 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid B7 v7 u7 (by simpa only [Nat.add_assoc] using hp7) h28_7 h29_7 h30_7
      ((hslt7 2 (by simp)).trans ((hslt6 2 (by simp)).trans ((hslt5 2 (by simp)).trans ((hslt4 2 (by simp)).trans ((hslt3 2 (by simp)).trans ((hslt2 2 (by simp)).trans ((hslt1 2 (by simp)).trans ((hslt0 2 (by simp)).trans hsH_s2)))))))) hN7 hsp7 hr7 hv7 hb7' hl7 hco7 hd7 hlt7 hce7 _ (by dsimp only; unfold coneValidTop; split_ifs <;> omega) (Or.inl le_rfl) _ hpo7
  obtain ⟨u9, st_9, cy_9, valsOut, stOut, c_9, hp9, h28_9, h29_9, h30_9, hr9, hv9, hb9', hl9, hco9, hd9, hlt9, hpo9, hsp9, hN9, hce9, hslt9, hst_9, hcy_9⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl9 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid B8 v8 u8 (by simpa only [Nat.add_assoc] using hp8) h28_8 h29_8 h30_8
      ((hslt8 2 (by simp)).trans ((hslt7 2 (by simp)).trans ((hslt6 2 (by simp)).trans ((hslt5 2 (by simp)).trans ((hslt4 2 (by simp)).trans ((hslt3 2 (by simp)).trans ((hslt2 2 (by simp)).trans ((hslt1 2 (by simp)).trans ((hslt0 2 (by simp)).trans hsH_s2))))))))) hN8 hsp8 hr8 hv8 hb8' hl8 hco8 hd8 hlt8 hce8 _ (by dsimp only; unfold coneValidTop; split_ifs <;> omega) (Or.inl le_rfl) _ hpo8
  have hpLast' : u9.pc = pcAt (w14EntryBase cfg1 + (w14OffEntryLoop + 146 + 32 * w14SchedOpt.length)) := by
    rw [hp9]; congr 1
  have hexit_lt : w14EntryBase cfg1 + (w14OffEntryLoop + 146 + 32 * w14SchedOpt.length) + 1 < 2 ^ 18 := by
    have h1 := hs.entry_lt_2p20
    have h2 : w14EntryBase cfg1 = w14EntryBase w14CfgTarget := rfl
    have h3 : w14SchedOpt.length = 10 := rfl
    have h4 : w14OffEntryLoop = 3641 := rfl
    omega
  obtain ⟨sEx, cEx, hsEx_pc, hsEx_21, hsEx_mem, hsEx_reg⟩ :=
    w14_exit_at (maxDim := 937) (S := S) (a := W14_GAMMA_NUM) (b := W14_GAMMA_DEN) (p := p) (k := k) hexit_lt hexit hpLast'
  have hsLast_s1 : u9.getMem (slotAddress heap1 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
    ((hslt9 1 (by simp)).trans ((hslt8 1 (by simp)).trans ((hslt7 1 (by simp)).trans ((hslt6 1 (by simp)).trans ((hslt5 1 (by simp)).trans ((hslt4 1 (by simp)).trans ((hslt3 1 (by simp)).trans ((hslt2 1 (by simp)).trans ((hslt1 1 (by simp)).trans ((hslt0 1 (by simp)).trans hsH_s1))))))))))
  have hsLast_s2 : u9.getMem (slotAddress heap1 2) = BitVec.ofNat 64 k :=
    ((hslt9 2 (by simp)).trans ((hslt8 2 (by simp)).trans ((hslt7 2 (by simp)).trans ((hslt6 2 (by simp)).trans ((hslt5 2 (by simp)).trans ((hslt4 2 (by simp)).trans ((hslt3 2 (by simp)).trans ((hslt2 2 (by simp)).trans ((hslt1 2 (by simp)).trans ((hslt0 2 (by simp)).trans hsH_s2))))))))))
  obtain ⟨last, stOut_e, cyOut_e, hstOut, hcyOut, hrunOut, hwritten⟩ :=
    w6_exit_output_at hs hw.hoff0 hkp hp sEx valsOut hsEx_pc hsEx_21
      ((hsEx_reg .x29 (by decide)).trans h29_9) ((hsEx_reg .x30 (by decide)).trans h30_9)
      (by unfold MachineState.getMem; rw [hsEx_mem]; exact hsLast_s1)
      (by unfold MachineState.getMem; rw [hsEx_mem]; exact hsLast_s2)
      (realizes_of_memory hr9 hsEx_mem)
  have hshort_row0 : HermiteShortVector W14_GAMMA_NUM W14_GAMMA_DEN basis (fun i => (stOut.b.row ⟨0, hk_pos⟩)[i]) := by
    by_cases hk2 : 2 ≤ k
    · have hpot_fin := w14E_hpot_fin hk2 hk1024 (hpo9 hk2 1 (by dsimp only; unfold coneValidTop; split_ifs <;> omega))
      exact w6_row0_hermite_ge2 hk2 (by unfold W14_GAMMA_DEN; decide) basis hinput.1 stOut hb9' hd9 hlt9
        hpot_fin (w14_hermite_target_all_k k hk2 hkN)
    · exact w6_row0_hermite_one (by omega) (by unfold W14_GAMMA_DEN; decide) (by unfold W14_GAMMA_NUM W14_GAMMA_DEN; decide)
        basis hinput.1 stOut hb9' hd9 hlt9
  have hrow0_eq : (fun i : Fin k => valsOut (CellStaging64.basis 0 i.val)) =
      (fun i : Fin k => (stOut.b.row ⟨0, hk_pos⟩)[i]) := by
    funext i; exact hv9.basis ⟨0, hk_pos⟩ i
  have hshort_vals : HermiteShortVector W14_GAMMA_NUM W14_GAMMA_DEN basis (fun i => valsOut (CellStaging64.basis 0 i.val)) :=
    hrow0_eq.symm ▸ hshort_row0
  have hout_limbs : outputLimbs p W14_GAMMA_NUM W14_GAMMA_DEN ≤ 9 := (w14_outputLimbs_mono_p hp).trans hs.outLimbs_le
  have hstOut_le : stOut_e ≤ 1024 * (46 + 16 * 9) + 9 := by
    have h1 := Nat.mul_le_mul hk1024 (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hout_limbs) 41); omega
  have hcyOut_le : cyOut_e ≤ 1024 * (46 + 16 * 9) + 9 := by
    have h1 := Nat.mul_le_mul hk1024 (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hout_limbs) 46); omega
  have hstages_sum : st_0 + st_1 + st_2 + st_3 + st_4 + st_5 + st_6 + st_7 + st_8 + st_9 ≤ w14StagesCycles k w14SchedOpt :=
    w14E_sumK (f := w14StageCycles k) hst_0 hst_1 hst_2 hst_3 hst_4 hst_5 hst_6 hst_7 hst_8 hst_9
  have hstages_cy : cy_0 + cy_1 + cy_2 + cy_3 + cy_4 + cy_5 + cy_6 + cy_7 + cy_8 + cy_9 ≤ w14StagesCycles k w14SchedOpt :=
    w14E_sumK (f := w14StageCycles k) hcy_0 hcy_1 hcy_2 hcy_3 hcy_4 hcy_5 hcy_6 hcy_7 hcy_8 hcy_9
  have hmono_cyc : w14TotalCycles w14SchedOpt k ≤ W := (w14TotalCycles_mono_k hkN).trans hW_ge
  have hbeta_eq : cfg1.beta = 172 := rfl
  have htot_st : st1 + 7 + 12 * cfg1.beta + 1 + 2 + (st_0 + st_1 + st_2 + st_3 + st_4 + st_5 + st_6 + st_7 + st_8 + st_9) + 2 + stOut_e ≤ W := by
    rw [hbeta_eq]; exact w14_total_cy_le hst1 hstages_sum hstOut_le w14_coreExact_le hmono_cyc
  have htot_cy : cy1 + 7 + 12 * cfg1.beta + 1 + 2 + (cy_0 + cy_1 + cy_2 + cy_3 + cy_4 + cy_5 + cy_6 + cy_7 + cy_8 + cy_9) + 2 + cyOut_e ≤ W := by
    rw [hbeta_eq]; exact w14_total_cy_le hcy1 hstages_cy hcyOut_le w14_coreExact_le hmono_cyc
  have cStages := (((((((((c_0.trans c_1).trans c_2).trans c_3).trans c_4).trans c_5).trans c_6).trans c_7).trans c_8).trans c_9)
  have cAll := ((((((c1.trans c2).trans c3).trans cTr).trans cH).trans cStages).trans cEx)
  let stAll := st1 + 7 + 12 * cfg1.beta + 1 + 2 + (st_0 + st_1 + st_2 + st_3 + st_4 + st_5 + st_6 + st_7 + st_8 + st_9) + 2
  let cyAll := cy1 + 7 + 12 * cfg1.beta + 1 + 2 + (cy_0 + cy_1 + cy_2 + cy_3 + cy_4 + cy_5 + cy_6 + cy_7 + cy_8 + cy_9) + 2
  let extra := W - (stAll + stOut_e)
  have hfuel : W = stAll + (stOut_e + extra) := by
    dsimp only [extra]; rw [← Nat.add_assoc]; exact (Nat.add_sub_of_le htot_st).symm
  have hexec : execute (w6Image cfg1) W (riscvDimensionInitial p (w6Image cfg1) basis S W14_GAMMA_NUM W14_GAMMA_DEN)
      (some (w6ExtRegs cfg1 p k S W14_GAMMA_NUM W14_GAMMA_DEN)) =
      { exit := .success, state := last, cycles := cyAll + cyOut_e } := by
    rw [hfuel, cAll (stOut_e + extra), hrunOut extra]
    simp only [Execution.charge, cyAll, Nat.add_assoc]
    rfl
  have hdec : riscvDimensionOutput p k W14_GAMMA_NUM W14_GAMMA_DEN last =
      (fun i => valsOut (CellStaging64.basis 0 i.val)) := by
    funext i
    have hrt := hermite_output_roundTrip hk_pos hkp (hp.trans (by decide : 937 ≤ 1024)) (by unfold W14_GAMMA_DEN; decide) hinput hshort_vals.2.2 i
    refine Eq.trans ?_ hrt
    apply CellIo64.decode_congr
    intro j hj
    exact hwritten i ⟨j, hj⟩
  dsimp only
  rw [w6ExtRegs_zero cfg1 hw.hoff0] at hexec
  rw [hexec, hdec]
  exact ⟨rfl, hshort_vals, htot_cy⟩

#print axioms w14_prefix_certificate

end HermiteSVP.W14.Entry
