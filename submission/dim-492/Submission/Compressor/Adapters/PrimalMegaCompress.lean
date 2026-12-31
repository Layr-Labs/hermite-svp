import Submission.Compressor.Adapters.PrimalMegaCompressCore

/-!
# Single-Call `JALR` Primal Compressor Mega-Wrapper: Stages 4–7 & Master Spec
(`Compressor.Adapters.PrimalMegaCompress`)

Completes the verified single-call `JALR x0, ra, 0` Primal compressor
`primalCompressJalrCode` (`1,245` instructions inside `primalCompressBundleCode`)
defined and proved through Stage 3 in `Compressor.Adapters.PrimalMegaCompressCore`:

- Reusable `compRoundRowAux_congr` / `compRoundFit_congr` congruence lemmas
  (shared across Primal, Dual Mode A, and Dual Mode B mega-wrappers).
- Stage 4: `diagScaleCode` (`pm_stage4_scale_spec`).
- Stage 5: optional `dualPrepULoStridedCode` vs zero-copy aliasing (`pm_stage5_ulo_spec`).
- Stage 6: `compRoundTriStridedCode` (`pm_stage6_compround_spec`).
- Stage 7: `formatYukonInputCode` + epilogue (`pm_stage7_yukon_epi_spec`).
- Master single-call theorems `primalCompressJalr_spec` and `primalCompressJalr_yukon_bridge`.
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal Compressor.Dual

-- =====================================================================
-- Section 1: Reusable `CompRoundRowAux` & `CompRoundFit` Congruence Lemmas
-- =====================================================================

/-- Pointwise congruence for `compRoundRowAux`: if `d`, `uHi`, and strictly-upper `uLo`
agree on `< k`, then `compRoundRowAux` is identical for all `s ≤ k`. -/
theorem compRoundRowAux_congr {k L_res w_hi w_lo : Nat}
    {d₁ d₂ : Nat → Int} {uHi₁ uHi₂ uLo₁ uLo₂ : Nat → Nat → Int}
    (hd : ∀ r < k, d₁ r = d₂ r)
    (hhi : ∀ r < k, ∀ col < k, uHi₁ r col = uHi₂ r col)
    (hlo : ∀ r < k, ∀ col < k, r < col → uLo₁ r col = uLo₂ r col)
    {i s : Nat} (hi : i < k) (hs : s ≤ k) :
    compRoundRowAux L_res w_hi w_lo (d₁ i) (uHi₁ i) uLo₁ i s =
    compRoundRowAux L_res w_hi w_lo (d₂ i) (uHi₂ i) uLo₂ i s := by
  induction s with
  | zero => rfl
  | succ s' ih =>
    dsimp only [compRoundRowAux]
    rw [ih (by omega)]
    split_ifs
    · rfl
    · rw [hd i hi]
    · rw [hd i hi, hhi i hi s' (by omega)]
      have hsum :
          (∑ l ∈ Finset.Ico i s', (compRoundRowAux L_res w_hi w_lo (d₂ i) (uHi₂ i) uLo₂ i s').2 l * uLo₁ l s') =
          ∑ l ∈ Finset.Ico i s', (compRoundRowAux L_res w_hi w_lo (d₂ i) (uHi₂ i) uLo₂ i s').2 l * uLo₂ l s' :=
        Finset.sum_congr rfl fun l hl => by
          have hl2 := (Finset.mem_Ico.mp hl).2
          rw [hlo l (by omega) s' (by omega) hl2]
      rw [hsum]

/-- Pointwise congruence for `CompRoundFit`: transfers `CompRoundFit` across pointwise-equal
`d`, `uHi`, and strictly-upper `uLo` tables on `< c.k`. -/
theorem compRoundFit_congr {c : CompRoundCfg}
    {d₁ d₂ : Nat → Int} {uHi₁ uHi₂ uLo₁ uLo₂ : Nat → Nat → Int}
    (hd : ∀ r < c.k, d₁ r = d₂ r)
    (hhi : ∀ r < c.k, ∀ col < c.k, uHi₁ r col = uHi₂ r col)
    (hlo : ∀ r < c.k, ∀ col < c.k, r < col → uLo₁ r col = uLo₂ r col)
    (hfit : CompRoundFit c d₂ uHi₂ uLo₂) :
    CompRoundFit c d₁ uHi₁ uLo₁ := by
  refine ⟨fun i hi => by rw [hd i hi]; exact hfit.hdiag_z i hi,
    fun i hi j hj hij => by rw [hd i hi, hhi i hi j hj]; exact hfit.hu0 i hi j hj hij,
    fun i hi j hj hij m hm1 hm2 => by
      rw [compRoundRowAux_congr hd hhi hlo hi (by omega)]
      have hsum :
          (∑ l ∈ Finset.Ico i m, (compRoundRowAux c.L_res c.w_hi c.w_lo (d₂ i) (uHi₂ i) uLo₂ i j).2 l * uLo₁ l j) =
          ∑ l ∈ Finset.Ico i m, (compRoundRowAux c.L_res c.w_hi c.w_lo (d₂ i) (uHi₂ i) uLo₂ i j).2 l * uLo₂ l j :=
        Finset.sum_congr rfl fun l hl => by
          have hl2 := (Finset.mem_Ico.mp hl).2
          rw [hlo l (by omega) j hj (by omega)]
      rw [hsum]; exact hfit.hacc i hi j hj hij m hm1 hm2,
    fun i hi j hj hij => by
      rw [compRoundRowAux_congr hd hhi hlo hi (by omega)]
      have hsum :
          (∑ l ∈ Finset.Ico i j, (compRoundRowAux c.L_res c.w_hi c.w_lo (d₂ i) (uHi₂ i) uLo₂ i j).2 l * uLo₁ l j) =
          ∑ l ∈ Finset.Ico i j, (compRoundRowAux c.L_res c.w_hi c.w_lo (d₂ i) (uHi₂ i) uLo₂ i j).2 l * uLo₂ l j :=
        Finset.sum_congr rfl fun l hl => by
          have hl2 := (Finset.mem_Ico.mp hl).2
          rw [hlo l (by omega) j hj hl2]
      rw [hsum]; exact hfit.hcorr i hi j hj hij,
    fun i hi j hj hij => by
      rw [compRoundRowAux_congr hd hhi hlo hi (by omega), hd i hi, hhi i hi j hj]
      have hsum :
          (∑ l ∈ Finset.Ico i j, (compRoundRowAux c.L_res c.w_hi c.w_lo (d₂ i) (uHi₂ i) uLo₂ i j).2 l * uLo₁ l j) =
          ∑ l ∈ Finset.Ico i j, (compRoundRowAux c.L_res c.w_hi c.w_lo (d₂ i) (uHi₂ i) uLo₂ i j).2 l * uLo₂ l j :=
        Finset.sum_congr rfl fun l hl => by
          have hl2 := (Finset.mem_Ico.mp hl).2
          rw [hlo l (by omega) j hj hl2]
      rw [hsum]; exact hfit.hucur i hi j hj hij⟩

-- =====================================================================
-- Section 2: Stage 4 (`diagScaleCode`, PC `73..90 -> 91`)
-- =====================================================================

private theorem pm_stage4_scale_spec {regions image base c m s0 s4 k_out r_use m_use}
    (ctx : PMCtx regions image base c m s0) (inv : PMInv c m s0 s4)
    (hk1 : 1 ≤ k_out) (hkt : k_out ≤ c.k)
    (hpc : s4.pc = pcAt (base + 73))
    (hs2 : s4.getReg .x18 = BitVec.ofNat 64 k_out)
    (hs3 : s4.getReg .x19 = BitVec.ofNat 64 r_use)
    (hs5 : s4.getReg .x21 = BitVec.ofNat 64 m_use)
    (hr_ok : BufOk regions image r_use (k_out * c.L_r) false)
    (hm_ok : BufOk regions image m_use c.L_r false)
    (hdisj_dr : CompRoundMem.Disj m.d_buf (8 * (k_out * c.L_u0)) r_use (8 * (k_out * c.L_r)))
    (hdisj_dm : CompRoundMem.Disj m.d_buf (8 * (k_out * c.L_u0)) m_use (8 * c.L_r))
    (hdisj_wr : CompRoundMem.Disj m.work_ptr (8 * c.workWords) r_use (8 * (k_out * c.L_r)))
    (hdisj_wm : CompRoundMem.Disj m.work_ptr (8 * c.workWords) m_use (8 * c.L_r))
    (hM_pos : 0 < getU s4 m_use c.L_r)
    (hfit : ∀ i < k_out, diagScaleRef (getU s0 m.h_ptr c.L_r) (getU s4 m_use c.L_r) c.L_res (getU s4 (r_use + 8 * (i * c.L_r)) c.L_r) < 2 ^ (64 * c.L_u0 - 1)) :
    ∃ s5 : State, GuardedRunsLe regions image s4 s5 (18 + diagScaleTotalCyc (c.scaleCfg k_out)) (18 + diagScaleTotalCyc (c.scaleCfg k_out)) ∧
      s5.pc = pcAt (base + 91) ∧ PMInv c m s0 s5 ∧
      s5.getReg .x18 = BitVec.ofNat 64 k_out ∧
      ∀ i < k_out, getS s5 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0 =
        (diagScaleRef (getU s0 m.h_ptr c.L_r) (getU s4 m_use c.L_r) c.L_res (getU s4 (r_use + 8 * (i * c.L_r)) c.L_r) : Int) := by
  have hsl := ctx.sl_b4; have hpc0 : s4.pc = pcAt (base + 73 + 0) := hpc
  have hw_lt : 17 ≤ c.workWords := by unfold PrimalCompressCfg.workWords; omega
  have hsc_le : (c.scaleCfg k_out).scratchWords ≤ c.subScratchWords :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hkd_le : k_out * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hkt
  obtain ⟨t1, rt1, hp1, hw1, hf1, hr1⟩ := step_sd_word (i := 7) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hwork (by omega) (by decide) inv.hs1
  have hinv1 := inv.preserve ctx (fun a ha hne => hf1 a ha hne) (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩) (fun _ ⟨_, h2⟩ heq => by omega) (fun r _ _ _ _ _ => hr1 r)
  obtain ⟨t2, rt2, hp2, hw2, _, hf2, hr2, hinv2⟩ := pm_copy_desc_to_sub ctx hinv1 hsl (off := 1) (srcIdx := 8) (dstIdx := 8) (fetch_of_slice hsl (k := 1) (by decide) hp1) (fun u hu => fetch_of_slice hsl (k := 2) (by decide) hu) hp1 (by decide) (by decide) (by decide)
  obtain ⟨t3, rt3, hp3, hw3, hx5_3, hf3, hr3, hinv3⟩ := pm_copy_desc_to_sub ctx hinv2 hsl (off := 3) (srcIdx := 10) (dstIdx := 9) (fetch_of_slice hsl (k := 3) (by decide) hp2) (fun u hu => fetch_of_slice hsl (k := 4) (by decide) hu) hp2 (by decide) (by decide) (by decide)
  obtain ⟨t4a, rt4a, hp4a, hm4a, hx6_4a, hr4a⟩ := step_ld_word (i := 9) (fetch_of_slice hsl (k := 5) (by decide) hp3) hp3 ctx.hm.hdesc (by decide) (by decide) hinv3.hs0 (by decide)
  obtain ⟨t4b, rt4b, hp4b, hm4b, hx5_4b, hr4b⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hp4a) hp4a (by decide)
  obtain ⟨t4, rt4c, hp4, hw4, hf4, hr4c⟩ := step_sd_word (i := 10) (fetch_of_slice hsl (k := 7) (by decide) hp4b) hp4b ctx.hm.hwork (by omega) (by decide) ((hr4b .x9 (by decide)).trans ((hr4a .x9 (by decide)).trans hinv3.hs1))
  have hinv4 := hinv3.preserve ctx (fun a ha hne => by rw [hf4 a ha hne]; unfold rdW MachineState.getMem; rw [hm4b, hm4a])
    (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩)
    (fun _ ⟨_, h2⟩ heq => by omega)
    (fun r hr _ _ _ _ => (hr4c r).trans ((hr4b r (fullCalleeSaved_ne_temp hr).1).trans (hr4a r (fullCalleeSaved_ne_temp hr).2.1)))
  obtain ⟨t5, rt5, hp5, hw5, hf5, hr5⟩ := step_sd_word (i := 11) (fetch_of_slice hsl (k := 8) (by decide) hp4) hp4 ctx.hm.hwork (by omega) (by decide) hinv4.hs1
  have hinv5 := hinv4.preserve ctx (fun a ha hne => hf5 a ha hne) (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩) (fun _ ⟨_, h2⟩ heq => by omega) (fun r _ _ _ _ _ => hr5 r)
  obtain ⟨t6, rt6, hp6, hw6, _, hf6, hr6, hinv6⟩ := pm_copy_desc_to_sub ctx hinv5 hsl (off := 9) (srcIdx := 20) (dstIdx := 12) (fetch_of_slice hsl (k := 9) (by decide) hp5) (fun u hu => fetch_of_slice hsl (k := 10) (by decide) hu) hp5 (by decide) (by decide) (by decide)
  obtain ⟨t7, rt7, hp7, hw7, hf7, hr7⟩ := step_sd_word (i := 13) (fetch_of_slice hsl (k := 11) (by decide) hp6) hp6 ctx.hm.hwork (by omega) (by decide) hinv6.hs1
  have hinv7 := hinv6.preserve ctx (fun a ha hne => hf7 a ha hne) (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩) (fun _ ⟨_, h2⟩ heq => by omega) (fun r _ _ _ _ _ => hr7 r)
  obtain ⟨t8, rt8, hp8, hw8, _, hf8, hr8, hinv8⟩ := pm_copy_desc_to_sub ctx hinv7 hsl (off := 12) (srcIdx := 24) (dstIdx := 14) (fetch_of_slice hsl (k := 12) (by decide) hp7) (fun u hu => fetch_of_slice hsl (k := 13) (by decide) hu) hp7 (by decide) (by decide) (by decide)
  obtain ⟨t9, rt9, hp9, hm9, hx5_9, hr9⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 14) (by decide) hp8) hp8 (by decide)
  obtain ⟨t10, rt10, hp10, hw10, hf10, hr10⟩ := step_sd_word (i := 15) (fetch_of_slice hsl (k := 15) (by decide) hp9) hp9 ctx.hm.hwork (by omega) (by decide) ((hr9 .x9 (by decide)).trans hinv8.hs1)
  obtain ⟨t11, rt11, hp11, hm11, hx10_11, hr11⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 16) (by decide) hp10) hp10 (by decide)
  obtain ⟨t12, rt12, hp12, hm12, hx1_12, hr12⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 17) (by decide) hp11) hp11 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hinv12 := hinv8.preserve ctx (fun a ha hne => by
      rw [show rdW t12 a = rdW t10 a by unfold rdW MachineState.getMem; rw [hm12, hm11], hf10 a ha hne]
      unfold rdW MachineState.getMem; rw [hm9])
    (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩)
    (fun _ ⟨_, h2⟩ heq => by omega)
    (fun r hr h1 _ _ _ => (hr12 r h1).trans ((hr11 r (fullCalleeSaved_ne_temp hr).2.2.2.1).trans ((hr10 r).trans (hr9 r (fullCalleeSaved_ne_temp hr).1))))
  let cs := c.scaleCfg k_out
  let ms : DiagScaleMem := { desc_ptr := m.subDescPtr, rfl_ptr := r_use, h_ptr := m.h_ptr, m_ptr := m_use, d_ptr := m.d_buf, scratch_ptr := m.subScrPtr }
  have hms_ok : ms.Ok regions (maskImage image (base + pcOffDiagScale) diagScaleCode.length) cs := by
    have ⟨hsd, _, hscr⟩ := ctx.work_sub_ok
    have hLr_pos := ctx.hc.hLr_pos
    have hLu0_pos : 0 < c.L_u0 := by unfold PrimalCompressCfg.L_u0; have := ctx.hc.hLZ_pos; omega
    have hkd_pos : 0 < k_out * c.L_u0 := Nat.mul_pos (by omega) hLu0_pos
    have hsc_pos : 0 < (c.scaleCfg k_out).scratchWords := by unfold DiagScaleCfg.scratchWords; omega
    have hkd_le' : k_out * (c.L_Z + c.L_res) ≤ c.k * (c.L_Z + c.L_res) := hkd_le
    refine ⟨hsd.toRead.sub (off := 0) (n := 9) (by decide), hr_ok, ctx.hm.hh, hm_ok,
      ctx.hm.hd.sub (off := 0) (by dsimp only [cs, PrimalCompressCfg.scaleCfg, PrimalCompressCfg.L_u0]; omega),
      hscr.sub (off := 0) (by dsimp only [cs]; omega), ?_, hdisj_dr, ?_, hdisj_dm, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [cs, ms, PrimalCompressCfg.scaleCfg]
      rcases ctx.hm.hdisj_d_w with h | h <;> [left; right] <;> unfold PrimalCompressMem.subDescPtr PrimalCompressCfg.workWords PrimalCompressCfg.L_u0 at * <;> omega
    · dsimp only [cs, ms, PrimalCompressCfg.scaleCfg]; by_contra h; push Not at h
      exact ctx.hm.hro_h (max m.d_buf m.h_ptr) ⟨by omega, by omega⟩ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    · dsimp only [ms]; rcases ctx.hm.hdisj_d_w with h | h <;> [left; right] <;> unfold PrimalCompressMem.subScrPtr PrimalCompressCfg.workWords at * <;> (dsimp only [cs, PrimalCompressCfg.scaleCfg] at hsc_le ⊢; omega)
    · right; dsimp only [cs, ms]; unfold PrimalCompressMem.subDescPtr PrimalCompressMem.subScrPtr; omega
    · dsimp only [ms]; rcases hdisj_wr with h | h <;> [left; right] <;> unfold PrimalCompressMem.subScrPtr PrimalCompressCfg.workWords at * <;> (dsimp only [cs, PrimalCompressCfg.scaleCfg] at hsc_le ⊢; omega)
    · dsimp only [ms]; by_contra h; push Not at h
      have hsc_le' : cs.scratchWords ≤ c.subScratchWords := hsc_le
      have hLr_eq : cs.L_r = c.L_r := rfl
      rw [hLr_eq] at h
      exact ctx.hm.hro_h (max m.subScrPtr m.h_ptr) ⟨by omega, by omega⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold PrimalCompressMem.subScrPtr at h ⊢; omega, by unfold PrimalCompressMem.subScrPtr at h ⊢; unfold PrimalCompressCfg.workWords; omega⟩)))))))
    · dsimp only [ms]; rcases hdisj_wm with h | h <;> [left; right] <;> unfold PrimalCompressMem.subScrPtr PrimalCompressCfg.workWords at * <;> (dsimp only [cs, PrimalCompressCfg.scaleCfg] at hsc_le ⊢; omega)
  have hlt64 := ctx.hm.hwork.lt_pow64
  have hms_desc : ms.DescMatches cs t12 := by
    have hmeq : ∀ a, rdW t12 a = rdW t10 a := fun a => by unfold rdW MachineState.getMem; rw [hm12, hm11]
    have hmeq9 : ∀ a, rdW t9 a = rdW t8 a := fun a => by unfold rdW MachineState.getMem; rw [hm9]
    have hmeq4 : ∀ a, rdW t4b a = rdW t3 a := fun a => by unfold rdW MachineState.getMem; rw [hm4b, hm4a]
    unfold DiagScaleMem.DescMatches; dsimp only [cs, ms, PrimalCompressCfg.scaleCfg, PrimalCompressMem.subDescPtr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq9, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hmeq4, hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), show m.work_ptr + 56 + 0 = m.work_ptr + 8 * 7 by omega, hw1, hs2]
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq9, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hmeq4, hf3 _ (by omega) (by omega), show m.work_ptr + 56 + 8 = m.work_ptr + 8 * 8 by omega, hw2]; exact ctx.hdesc.hLr
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq9, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hmeq4, show m.work_ptr + 56 + 16 = m.work_ptr + 8 * 9 by omega, hw3]; exact ctx.hdesc.hLres
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq9, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), show m.work_ptr + 56 + 24 = m.work_ptr + 8 * 10 by omega, hw4, hx5_4b, hx6_4a, hinv3.desc_rdW ctx (by decide), ctx.hdesc.hLZ, hr4a .x5 (by decide), hx5_3, ctx.hdesc.hLres, bv64_add]
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq9, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), show m.work_ptr + 56 + 32 = m.work_ptr + 8 * 11 by omega, hw5, hr4c .x19, hr4b .x19 (by decide), hr4a .x19 (by decide), hr3 .x19 (by decide), hr2 .x19 (by decide), hr1 .x19, hs3]
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq9, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), show m.work_ptr + 56 + 40 = m.work_ptr + 8 * 12 by omega, hw6]; exact ctx.hdesc.hh_ptr
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq9, hf8 _ (by omega) (by omega), show m.work_ptr + 56 + 48 = m.work_ptr + 8 * 13 by omega, hw7, hr6 .x21 (by decide), hr5 .x21, hr4c .x21, hr4b .x21 (by decide), hr4a .x21 (by decide), hr3 .x21 (by decide), hr2 .x21 (by decide), hr1 .x21, hs5]
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq9, show m.work_ptr + 56 + 56 = m.work_ptr + 8 * 14 by omega, hw8]; exact ctx.hdesc.hd_buf
    · rw [hmeq, show m.work_ptr + 56 + 64 = m.work_ptr + 8 * 15 by omega, hw10, hx5_9, hinv8.hs1, pm_sext12_240, bv64_add]
  have hmem_t12_s4 : MemOnlyIn s4 t12 m.subDescPtr (m.subDescPtr + 72) := fun a ha hdisj => by
    have hnw : ∀ j, 7 ≤ j → j < 16 → a ≠ m.work_ptr + 8 * j := fun j hj1 hj2 heq => by
      unfold PrimalCompressMem.subDescPtr at hdisj; omega
    rw [show rdW t12 a = rdW t10 a by unfold rdW MachineState.getMem; rw [hm12, hm11],
        hf10 a ha (hnw 15 (by decide) (by decide)), show rdW t9 a = rdW t8 a by unfold rdW MachineState.getMem; rw [hm9],
        hf8 a ha (hnw 14 (by decide) (by decide)), hf7 a ha (hnw 13 (by decide) (by decide)),
        hf6 a ha (hnw 12 (by decide) (by decide)), hf5 a ha (hnw 11 (by decide) (by decide)),
        hf4 a ha (hnw 10 (by decide) (by decide)), show rdW t4b a = rdW t3 a by unfold rdW MachineState.getMem; rw [hm4b, hm4a],
        hf3 a ha (hnw 9 (by decide) (by decide)), hf2 a ha (hnw 8 (by decide) (by decide)),
        hf1 a ha (hnw 7 (by decide) (by decide))]
  have hH_t12 : getU t12 m.h_ptr c.L_r = getU s0 m.h_ptr c.L_r := getU_congr fun w hw => hinv12.h_rdW ctx hw
  have hM_t12 : getU t12 m_use c.L_r = getU s4 m_use c.L_r :=
    getU_congr fun w hw => hmem_t12_s4.rdW_eq (by have := hm_ok.lt_pow64; omega) (by
      rcases hdisj_wm with h | h <;> [right; left] <;> unfold PrimalCompressMem.subDescPtr PrimalCompressCfg.workWords at * <;> omega)
  have hR_t12 : ∀ i < k_out, getU t12 (r_use + 8 * (i * c.L_r)) c.L_r = getU s4 (r_use + 8 * (i * c.L_r)) c.L_r := fun i hi =>
    getU_congr fun w hw => hmem_t12_s4.rdW_eq (by
      have := hr_ok.lt_pow64; have h1 : (i + 1) * c.L_r ≤ k_out * c.L_r := Nat.mul_le_mul_right c.L_r hi
      rw [Nat.succ_mul] at h1; omega) (by
      have h1 : (i + 1) * c.L_r ≤ k_out * c.L_r := Nat.mul_le_mul_right c.L_r hi; rw [Nat.succ_mul] at h1
      rcases hdisj_wr with h | h <;> [right; left] <;> unfold PrimalCompressMem.subDescPtr PrimalCompressCfg.workWords at * <;> omega)
  have hsl_ds := ctx.sl_sub.2.2.2.2.1
  obtain ⟨s5, rs5_m, hps5, hcs5, hmod5, hd_out⟩ :=
    diagScale_spec (ret := base + 91) (sliceAt_maskImage hsl_ds) (ctx.hc.scale_valid hk1 hkt) hms_ok hms_desc
      (by rw [diagScaleCode_length]; exact pm_base_add_lt ctx.hbase (by unfold pcOffDiagScale; decide))
      (pm_base_lt ctx.hbase (by decide)) hp12 (by rw [hx1_12])
      (by rw [hr12 .x10 (by decide), hx10_11, hr10 .x9, hr9 .x9 (by decide), hinv8.hs1, pm_sext12_56, bv64_add])
      (by dsimp only [ms, cs, PrimalCompressCfg.scaleCfg]; rw [hM_t12]; exact hM_pos)
      (fun i hi => by
        dsimp only [DiagScaleMem.rflEntry, cs, ms, PrimalCompressCfg.scaleCfg, PrimalCompressCfg.L_u0] at *
        rw [hH_t12, hM_t12, hR_t12 i hi]; exact hfit i hi)
  obtain ⟨rs5, hfull5⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_ds diagScaleCode_preservesSp rs5_m hcs5
  have hinv_s5 := hinv12.preserve ctx hmod5
    (fun a ha => by
      unfold DiagScaleMem.ModRange at ha; dsimp only [ms] at ha
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp only [cs, PrimalCompressCfg.scaleCfg] at h2
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))
      · right; right; right; right; right; right; right
        unfold PrimalCompressMem.subScrPtr PrimalCompressCfg.workWords at *; exact ⟨by omega, by omega⟩)
    (fun a ⟨h1, h2⟩ ha => by
      unfold DiagScaleMem.ModRange at ha; dsimp only [cs, ms, PrimalCompressCfg.scaleCfg] at ha
      rcases ha with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rcases ctx.hm.hdisj_d_w with hd | hd <;> unfold PrimalCompressCfg.workWords at * <;> omega
      · unfold PrimalCompressMem.subScrPtr at h3; omega)
    (fun r hr _ _ _ _ => hfull5 r hr)
  have hpre := (((((((((rt1.thenDo rt2).thenDo rt3).thenDo ((rt4a.thenDo rt4b).thenDo rt4c)).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo (rt11.thenDo rt12)
  refine ⟨s5, ((GuardedRunsLe.of_exact hpre).thenDo rs5).mono (by omega) (by omega), hps5, hinv_s5,
    (hfull5 .x18 (Or.inr (by decide))).trans ((hr12 .x18 (by decide)).trans ((hr11 .x18 (by decide)).trans ((hr10 .x18).trans ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18).trans ((hr4c .x18).trans ((hr4b .x18 (by decide)).trans ((hr4a .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18).trans hs2)))))))))))))),
    fun i hi => by
      have h := hd_out i hi
      dsimp only [DiagScaleMem.dEntry, DiagScaleMem.rflEntry, cs, ms, PrimalCompressCfg.scaleCfg] at h
      rw [hH_t12, hM_t12, hR_t12 i hi] at h
      exact h⟩

-- =====================================================================
-- Section 3: Stage 5 (Optional `dualPrepULoStridedCode`, PC `91..115 -> 116`)
-- =====================================================================

private theorem pm_stage5_noulo {regions image base c m s0 s5 k_out}
    (ctx : PMCtx regions image base c m s0) (inv : PMInv c m s0 s5)
    (hkt : k_out ≤ c.k) (hu0 : c.enable_ulo = 0)
    (hpc : s5.pc = pcAt (base + 91)) (hs2 : s5.getReg .x18 = BitVec.ofNat 64 k_out) :
    ∃ s6 : State, GuardedRunsLe regions image s5 s6 (23 + prepULoStridedCyc k_out c.L_mu_lo) (23 + prepULoStridedCyc k_out c.L_mu_lo) ∧
      s6.pc = pcAt (base + 116) ∧ PMInv c m s0 s6 ∧
      s6.getReg .x18 = BitVec.ofNat 64 k_out ∧
      s6.getReg .x19 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_mu_hi c.n c.a) ∧
      s6.getReg .x21 = BitVec.ofNat 64 c.n ∧
      (∀ i < k_out, getS s6 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0 = getS s5 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0) ∧
      (∀ i < k_out, ∀ j < k_out, i < j →
        getS s6 (muSubPtr m.MU_base c.L_mu_hi c.n c.a + 8 * ((i * c.n + j) * c.L_mu_lo)) c.L_mu_lo =
          getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n c.a + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi) := by
  have hsl := ctx.sl_b5; have hpc0 : s5.pc = pcAt (base + 91 + 0) := hpc
  obtain ⟨t1, rt1, hp1, hm1, hx5_1, hr1⟩ := step_ld_word (i := 5) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hdesc (by decide) (by decide) inv.hs0 (by decide)
  have hx5_v : t1.getReg .x5 = BitVec.ofNat 64 0 := by rw [hx5_1, inv.desc_rdW ctx (by decide), ctx.hdesc.hulo, hu0]
  obtain ⟨t2, rt2, hp2, hm2, hr2⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by rw [hx5_v, getReg_x0]) (pm_pcAt_br base (by omega) (by decide) (by decide))
  have hpc2' : t2.pc = pcAt (base + 91 + 23) := hp2
  obtain ⟨t3, rt3, hp3, hm3, hx19_3, hr3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 23) (by decide) hpc2') hpc2' (by decide)
  obtain ⟨s6, rs6, hps6, hms6, hx21_6, hrs6⟩ := step_ld_word (i := 0) (fetch_of_slice hsl (k := 24) (by decide) hp3) hp3 ctx.hm.hdesc (by decide) (by decide) ((hr3 .x8 (by decide)).trans ((hr2 .x8).trans ((hr1 .x8 (by decide)).trans inv.hs0))) (by decide)
  have hms6_5 : s6.mem = s5.mem := hms6.trans (hm3.trans (hm2.trans hm1))
  have hinv_s6 := inv.preserve ctx (MemExcept.of_mem_eq hms6_5 (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
    (fun r hr _ _ h19 h21 => (hrs6 r h21).trans ((hr3 r h19).trans ((hr2 r).trans (hr1 r (fullCalleeSaved_ne_temp hr).1))))
  have ⟨hLeq, _⟩ := ctx.hc.hulo0_eq hu0
  refine ⟨s6, (GuardedRunsLe.of_exact (((rt1.thenDo rt2).thenDo rt3).thenDo rs6)).mono (by omega) (by omega),
    by simpa only [Nat.add_assoc] using hps6, hinv_s6,
    (hrs6 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hs2))),
    (hrs6 .x19 (by decide)).trans (hx19_3.trans ((hr2 .x20).trans ((hr1 .x20 (by decide)).trans inv.hs4))),
    hx21_6.trans ((by unfold rdW MachineState.getMem; rw [hm3, hm2, hm1] : rdW t3 _ = rdW s5 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hn)),
    fun i _ => getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hms6_5],
    fun i hi j hj _ => by
      rw [hLeq]
      refine getS_congr_ptr fun w hw => ?_
      rw [muSub_entry_eq, show m.MU_base + 8 * (((c.a + i) * c.n + (c.a + j)) * c.L_mu_hi) + 8 * w = m.MU_base + 8 * (((c.a + i) * c.n + (c.a + j)) * c.L_mu_hi + w) by omega]
      have hlt : ((c.a + i) * c.n + (c.a + j)) * c.L_mu_hi + w < c.n * c.n * c.L_mu_hi := by
        have h1 : (c.a + i + 1) * c.n ≤ c.n * c.n := Nat.mul_le_mul_right c.n (by have := ctx.hc.hak_le_n; omega)
        rw [Nat.succ_mul] at h1
        have h2 : ((c.a + i) * c.n + (c.a + j) + 1) * c.L_mu_hi ≤ c.n * c.n * c.L_mu_hi :=
          Nat.mul_le_mul_right c.L_mu_hi (by have := ctx.hc.hak_le_n; omega)
        rw [Nat.succ_mul] at h2; omega
      exact hinv_s6.mu_rdW ctx hlt⟩

private theorem pm_stage5_withulo {regions image base c m s0 s5 k_out}
    (ctx : PMCtx regions image base c m s0) (inv : PMInv c m s0 s5)
    (hk1 : 1 ≤ k_out) (hkt : k_out ≤ c.k) (hu1 : c.enable_ulo = 1)
    (hpc : s5.pc = pcAt (base + 91)) (hs2 : s5.getReg .x18 = BitVec.ofNat 64 k_out)
    (hulo_fit : ∀ i < k_out, ∀ j < k_out, i < j →
      let val := roundShiftWords (getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n c.a + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi) (c.w_hi - c.w_lo);
      -(2 ^ (64 * c.L_mu_lo - 1) : Int) ≤ val ∧ val < (2 ^ (64 * c.L_mu_lo - 1) : Int)) :
    ∃ s6 : State, GuardedRunsLe regions image s5 s6 (23 + prepULoStridedCyc k_out c.L_mu_lo) (23 + prepULoStridedCyc k_out c.L_mu_lo) ∧
      s6.pc = pcAt (base + 116) ∧ PMInv c m s0 s6 ∧
      s6.getReg .x18 = BitVec.ofNat 64 k_out ∧
      s6.getReg .x19 = BitVec.ofNat 64 m.u_lo_buf ∧
      s6.getReg .x21 = BitVec.ofNat 64 k_out ∧
      (∀ i < k_out, getS s6 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0 = getS s5 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0) ∧
      (∀ i < k_out, ∀ j < k_out, i < j →
        getS s6 (m.u_lo_buf + 8 * ((i * k_out + j) * c.L_mu_lo)) c.L_mu_lo =
          roundShiftWords (getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n c.a + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi) (c.w_hi - c.w_lo)) := by
  have hsl := ctx.sl_b5; have hpc0 : s5.pc = pcAt (base + 91 + 0) := hpc
  have hw_lt : 23 ≤ c.workWords := by unfold PrimalCompressCfg.workWords; omega
  obtain ⟨t1, rt1, hp1, hm1, hx5_1, hr1⟩ := step_ld_word (i := 5) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hdesc (by decide) (by decide) inv.hs0 (by decide)
  have hx5_v : t1.getReg .x5 = BitVec.ofNat 64 1 := by rw [hx5_1, inv.desc_rdW ctx (by decide), ctx.hdesc.hulo, hu1]
  obtain ⟨t2, rt2, hp2, hm2, hr2⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by rw [hx5_v, getReg_x0]; decide)
  have hinv2 := inv.preserve ctx (MemExcept.of_mem_eq (hm2.trans hm1) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
    (fun r hr _ _ _ _ => (hr2 r).trans (hr1 r (fullCalleeSaved_ne_temp hr).1))
  obtain ⟨t3, rt3, hp3, hw3, hf3, hr3⟩ := step_sd_word (i := 7) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 ctx.hm.hwork (by omega) (by decide) hinv2.hs1
  have hinv3 := hinv2.preserve ctx (fun a ha hne => hf3 a ha hne) (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩) (fun _ ⟨_, h2⟩ heq => by omega) (fun r _ _ _ _ _ => hr3 r)
  obtain ⟨t4, rt4, hp4, hw4, _, hf4, hr4, hinv4⟩ := pm_copy_desc_to_sub ctx hinv3 hsl (off := 3) (srcIdx := 11) (dstIdx := 8) (fetch_of_slice hsl (k := 3) (by decide) hp3) (fun u hu => fetch_of_slice hsl (k := 4) (by decide) hu) hp3 (by decide) (by decide) (by decide)
  obtain ⟨t5, rt5, hp5, hw5, _, hf5, hr5, hinv5⟩ := pm_copy_desc_to_sub ctx hinv4 hsl (off := 5) (srcIdx := 13) (dstIdx := 9) (fetch_of_slice hsl (k := 5) (by decide) hp4) (fun u hu => fetch_of_slice hsl (k := 6) (by decide) hu) hp4 (by decide) (by decide) (by decide)
  obtain ⟨t6a, rt6a, hp6a, hm6a, hx5_6a, hr6a⟩ := step_ld_word (i := 12) (fetch_of_slice hsl (k := 7) (by decide) hp5) hp5 ctx.hm.hdesc (by decide) (by decide) hinv5.hs0 (by decide)
  obtain ⟨t6b, rt6b, hp6b, hm6b, hx6_6b, hr6b⟩ := step_ld_word (i := 14) (fetch_of_slice hsl (k := 8) (by decide) hp6a) hp6a ctx.hm.hdesc (by decide) (by decide) ((hr6a .x8 (by decide)).trans hinv5.hs0) (by decide)
  obtain ⟨t6c, rt6c, hp6c, hm6c, hx5_6c, hr6c⟩ := step_sub_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hp6b) hp6b (by decide)
  obtain ⟨t6, rt6d, hp6, hw6, hf6, hr6d⟩ := step_sd_word (i := 10) (fetch_of_slice hsl (k := 10) (by decide) hp6c) hp6c ctx.hm.hwork (by omega) (by decide) ((hr6c .x9 (by decide)).trans ((hr6b .x9 (by decide)).trans ((hr6a .x9 (by decide)).trans hinv5.hs1)))
  have hinv6 := hinv5.preserve ctx (fun a ha hne => by rw [hf6 a ha hne]; unfold rdW MachineState.getMem; rw [hm6c, hm6b, hm6a])
    (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩)
    (fun _ ⟨_, h2⟩ heq => by omega)
    (fun r hr _ _ _ _ => (hr6d r).trans ((hr6c r (fullCalleeSaved_ne_temp hr).1).trans ((hr6b r (fullCalleeSaved_ne_temp hr).2.1).trans (hr6a r (fullCalleeSaved_ne_temp hr).1))))
  obtain ⟨t7, rt7, hp7, hw7, hf7, hr7⟩ := step_sd_word (i := 11) (fetch_of_slice hsl (k := 11) (by decide) hp6) hp6 ctx.hm.hwork (by omega) (by decide) hinv6.hs1
  have hinv7 := hinv6.preserve ctx (fun a ha hne => hf7 a ha hne) (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩) (fun _ ⟨_, h2⟩ heq => by omega) (fun r _ _ _ _ _ => hr7 r)
  obtain ⟨t8, rt8, hp8, hw8, _, hf8, hr8, hinv8⟩ := pm_copy_desc_to_sub ctx hinv7 hsl (off := 12) (srcIdx := 25) (dstIdx := 12) (fetch_of_slice hsl (k := 12) (by decide) hp7) (fun u hu => fetch_of_slice hsl (k := 13) (by decide) hu) hp7 (by decide) (by decide) (by decide)
  obtain ⟨t9a, rt9a, hp9a, hm9a, hx5_9a, hr9a⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 14) (by decide) hp8) hp8 (by decide)
  obtain ⟨t9, rt9b, hp9, hw9, hf9, hr9b⟩ := step_sd_word (i := 13) (fetch_of_slice hsl (k := 15) (by decide) hp9a) hp9a ctx.hm.hwork (by omega) (by decide) ((hr9a .x9 (by decide)).trans hinv8.hs1)
  have hinv9 := hinv8.preserve ctx (fun a ha hne => by rw [hf9 a ha hne]; unfold rdW MachineState.getMem; rw [hm9a])
    (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩)
    (fun _ ⟨_, h2⟩ heq => by omega)
    (fun r hr _ _ _ _ => (hr9b r).trans (hr9a r (fullCalleeSaved_ne_temp hr).1))
  obtain ⟨t10, rt10, hp10, hw10, _, hf10, hr10, hinv10⟩ := pm_copy_desc_to_sub ctx hinv9 hsl (off := 16) (srcIdx := 0) (dstIdx := 14) (fetch_of_slice hsl (k := 16) (by decide) hp9) (fun u hu => fetch_of_slice hsl (k := 17) (by decide) hu) hp9 (by decide) (by decide) (by decide)
  obtain ⟨t11, rt11, hp11, hm11, hx10_11, hr11⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hp10) hp10 (by decide)
  obtain ⟨t12, rt12, hp12, hm12, hx1_12, hr12⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 19) (by decide) hp11) hp11 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hinv12 := hinv10.preserve ctx (MemExcept.of_mem_eq (hm12.trans hm11) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
    (fun r hr h1 _ _ _ => (hr12 r h1).trans (hr11 r (fullCalleeSaved_ne_temp hr).2.2.2.1))
  let pd : PrepULoStridedDesc := { desc_ptr := m.subDescPtr, k := k_out, L_hi := c.L_mu_hi, L_lo := c.L_mu_lo, sh := c.w_hi - c.w_lo, u_hi_ptr := muSubPtr m.MU_base c.L_mu_hi c.n c.a, u_lo_ptr := m.u_lo_buf, save_ptr := m.prepSavePtr, row_stride_hi := c.n }
  have hpd_ok : pd.Ok regions image := by
    have ⟨hsd, hpsv, _⟩ := ctx.work_sub_ok
    have ⟨_, hsh_fit⟩ := ctx.hc.hulo1_fit hu1
    have hkk_lo : k_out * k_out * c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo := Nat.mul_le_mul_right c.L_mu_lo (Nat.mul_le_mul hkt hkt)
    have hspan_le : (c.a * c.n + c.a) * c.L_mu_hi + stridedSpan k_out c.n * c.L_mu_hi ≤ c.n * c.n * c.L_mu_hi := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right c.L_mu_hi (stridedSpan_window_le hk1 (by have := ctx.hc.hak_le_n; omega))
    refine ⟨by dsimp only [pd]; have := ctx.hc.hak_le_n; omega, by dsimp only [pd]; have := ctx.hc.hn_bound; omega,
      ctx.hc.hLlo_pos, hsh_fit, by dsimp only [pd]; have := ctx.hc.hL_sum; omega,
      hsd.toRead.sub (off := 0) (n := 8) (by decide), muSub_prefix_buf ctx.hm.hMU hk1 hkt ctx.hc.hak_le_n,
      (ctx.hm.hulo hu1).sub (off := 0) (by dsimp only [pd]; omega), hpsv, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [pd]; rcases ctx.hm.hdisj_ulo_w hu1 with h | h <;> [left; right] <;> unfold PrimalCompressMem.subDescPtr PrimalCompressCfg.workWords at * <;> omega
    · right; dsimp only [pd]; unfold PrimalCompressMem.subDescPtr PrimalCompressMem.prepSavePtr; omega
    · dsimp only [pd]; by_contra h; push Not at h; unfold muSubPtr at h
      have hpos_ulo : 0 < k_out * k_out * c.L_mu_lo := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) ctx.hc.hLlo_pos
      have hpos_hi : 0 < stridedSpan k_out c.n * c.L_mu_hi := Nat.mul_pos (by have := stridedSpan_entry_le (row_stride := c.n) (show 0 < k_out by omega) (show 0 < k_out by omega); omega) ctx.hc.hLhi_pos
      have h1 : InRange (max m.u_lo_buf (muSubPtr m.MU_base c.L_mu_hi c.n c.a)) m.MU_base (m.MU_base + 8 * (c.n * c.n * c.L_mu_hi)) := by unfold muSubPtr InRange; omega
      exact ctx.hm.hro_MU _ h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu1, by unfold muSubPtr; omega, by unfold muSubPtr; omega⟩)))))
    · dsimp only [pd]; by_contra h; push Not at h; unfold muSubPtr at h
      have hpos_hi : 0 < stridedSpan k_out c.n * c.L_mu_hi := Nat.mul_pos (by have := stridedSpan_entry_le (row_stride := c.n) (show 0 < k_out by omega) (show 0 < k_out by omega); omega) ctx.hc.hLhi_pos
      have h1 : InRange (max m.prepSavePtr (muSubPtr m.MU_base c.L_mu_hi c.n c.a)) m.MU_base (m.MU_base + 8 * (c.n * c.n * c.L_mu_hi)) := by unfold muSubPtr InRange; omega
      exact ctx.hm.hro_MU _ h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold PrimalCompressMem.prepSavePtr at h ⊢; unfold muSubPtr; omega, by unfold PrimalCompressMem.prepSavePtr at h ⊢; unfold muSubPtr PrimalCompressCfg.workWords; omega⟩)))))))
    · dsimp only [pd]; rcases ctx.hm.hdisj_ulo_w hu1 with h | h <;> [left; right] <;> unfold PrimalCompressMem.prepSavePtr PrimalCompressCfg.workWords at * <;> omega
  have hlt64 := ctx.hm.hwork.lt_pow64
  have hpd_desc : pd.Matches t12 := by
    have hmeq : ∀ a, rdW t12 a = rdW t10 a := fun a => by unfold rdW MachineState.getMem; rw [hm12, hm11]
    have hmeq9a : ∀ a, rdW t9a a = rdW t8 a := fun a => by unfold rdW MachineState.getMem; rw [hm9a]
    have hmeq6c : ∀ a, rdW t6c a = rdW t5 a := fun a => by unfold rdW MachineState.getMem; rw [hm6c, hm6b, hm6a]
    have ⟨hwle, _⟩ := ctx.hc.hulo1_fit hu1
    have hwhi_lt : c.w_hi < 2 ^ 64 := by have := ctx.hc.hwhi_le; have := ctx.hc.hL_sum; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [pd, PrimalCompressMem.subDescPtr]
    · rw [hmeq, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hmeq9a, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hmeq6c, hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), show m.work_ptr + 56 + 0 = m.work_ptr + 8 * 7 by omega, hw3, hr2 .x18, hr1 .x18 (by decide), hs2]
    · rw [hmeq, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hmeq9a, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hmeq6c, hf5 _ (by omega) (by omega), show m.work_ptr + 56 + 8 = m.work_ptr + 8 * 8 by omega, hw4]; exact ctx.hdesc.hLhi
    · rw [hmeq, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hmeq9a, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hmeq6c, show m.work_ptr + 56 + 16 = m.work_ptr + 8 * 9 by omega, hw5]; exact ctx.hdesc.hLlo
    · rw [hmeq, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hmeq9a, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), show m.work_ptr + 56 + 24 = m.work_ptr + 8 * 10 by omega, hw6, hx5_6c, hr6b .x5 (by decide), hx5_6a, hinv5.desc_rdW ctx (by decide), ctx.hdesc.hwhi, hx6_6b, show rdW t6a _ = rdW t5 _ by unfold rdW MachineState.getMem; rw [hm6a], hinv5.desc_rdW ctx (by decide), ctx.hdesc.hwlo, pm_sub_bv hwle hwhi_lt]
    · rw [hmeq, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hmeq9a, hf8 _ (by omega) (by omega), show m.work_ptr + 56 + 32 = m.work_ptr + 8 * 11 by omega, hw7, hinv6.hs4]
    · rw [hmeq, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hmeq9a, show m.work_ptr + 56 + 40 = m.work_ptr + 8 * 12 by omega, hw8]; exact ctx.hdesc.hulo_buf
    · rw [hmeq, hf10 _ (by omega) (by omega), show m.work_ptr + 56 + 48 = m.work_ptr + 8 * 13 by omega, hw9, hx5_9a, hinv8.hs1, pm_sext12_184, bv64_add]
    · rw [hmeq, show m.work_ptr + 56 + 56 = m.work_ptr + 8 * 14 by omega, hw10]; exact ctx.hdesc.hn
  have hmu_t12 : ∀ i < k_out, ∀ j < k_out, getS t12 (muSubPtr m.MU_base c.L_mu_hi c.n c.a + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi =
      getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n c.a + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi := fun i hi j hj =>
    getS_congr_ptr fun w hw => by
      rw [muSub_entry_eq, show m.MU_base + 8 * (((c.a + i) * c.n + (c.a + j)) * c.L_mu_hi) + 8 * w = m.MU_base + 8 * (((c.a + i) * c.n + (c.a + j)) * c.L_mu_hi + w) by omega]
      have hlt : ((c.a + i) * c.n + (c.a + j)) * c.L_mu_hi + w < c.n * c.n * c.L_mu_hi := by
        have h1 : (c.a + i + 1) * c.n ≤ c.n * c.n := Nat.mul_le_mul_right c.n (by have := ctx.hc.hak_le_n; omega)
        rw [Nat.succ_mul] at h1
        have h2 : ((c.a + i) * c.n + (c.a + j) + 1) * c.L_mu_hi ≤ c.n * c.n * c.L_mu_hi :=
          Nat.mul_le_mul_right c.L_mu_hi (by have := ctx.hc.hak_le_n; omega)
        rw [Nat.succ_mul] at h2; omega
      exact hinv12.mu_rdW ctx hlt
  have hsl_plo := ctx.sl_sub.2.2.2.2.2.1
  obtain ⟨u1, ru1, hpu1, hfull_u1, hmod_u1, hulo_u1⟩ :=
    dualPrepULoStrided_spec (retPC := pcAt (base + 111)) hsl_plo hpd_ok hpd_desc
      (by rw [dualPrepULoStridedCode_length]; exact pm_base_add_lt ctx.hbase (by unfold pcOffPrepULo; decide))
      (pcAt_aligned4 _) hp12 (by rw [hx1_12])
      (by rw [hr12 .x10 (by decide), hx10_11, hinv10.hs1, pm_sext12_56, bv64_add])
      (fun i hi j hj hij => by rw [hmu_t12 i hi j hj]; exact hulo_fit i hi j hj hij)
  have hinv_u1 := hinv12.preserve ctx hmod_u1
    (fun a ha => by
      unfold PrepULoStridedDesc.ModRange at ha; dsimp only [pd] at ha
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : k_out * k_out * c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo := Nat.mul_le_mul_right c.L_mu_lo (Nat.mul_le_mul hkt hkt)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu1, h1, by omega⟩))))
      · right; right; right; right; right; right; right
        unfold PrimalCompressMem.prepSavePtr PrimalCompressCfg.workWords at *; exact ⟨by omega, by omega⟩)
    (fun a ⟨h1, h2⟩ ha => by
      unfold PrepULoStridedDesc.ModRange at ha; dsimp only [pd] at ha
      rcases ha with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have : k_out * k_out * c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo := Nat.mul_le_mul_right c.L_mu_lo (Nat.mul_le_mul hkt hkt)
        rcases ctx.hm.hdisj_ulo_w hu1 with hd | hd <;> (try unfold PrimalCompressCfg.workWords at hd) <;> omega
      · unfold PrimalCompressMem.prepSavePtr at h3; omega)
    (fun r hr _ _ _ _ => hfull_u1 r hr)
  have hpu1' : u1.pc = pcAt (base + 91 + 20) := hpu1
  obtain ⟨q1, rq1, hpq1, hmq1, hx19_q1, hrq1⟩ := step_ld_word (i := 25) (fetch_of_slice hsl (k := 20) (by decide) hpu1') hpu1' ctx.hm.hdesc (by decide) (by decide) hinv_u1.hs0 (by decide)
  obtain ⟨q2, rq2, hpq2, hmq2, hx21_q2, hrq2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 21) (by decide) hpq1) hpq1 (by decide)
  obtain ⟨s6, rs6, hps6, hms6, hrs6⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl (k := 22) (by decide) hpq2) hpq2 (pm_pcAt_jl base (by omega) (by decide) (by decide))
  have hms6_u1 : s6.mem = u1.mem := hms6.trans (hmq2.trans hmq1)
  have hinv_s6 := hinv_u1.preserve ctx (MemExcept.of_mem_eq hms6_u1 (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
    (fun r _ _ _ h19 h21 => (hrs6 r).trans ((hrq2 r h21).trans (hrq1 r h19)))
  have hpre := (((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo (((rt6a.thenDo rt6b).thenDo rt6c).thenDo rt6d)).thenDo rt7).thenDo rt8).thenDo (rt9a.thenDo rt9b)).thenDo rt10).thenDo (rt11.thenDo rt12)
  have hrun := ((GuardedRunsLe.of_exact hpre).thenDo ru1).thenDo (GuardedRunsLe.of_exact ((rq1.thenDo rq2).thenDo rs6))
  have hx18_u1 : u1.getReg .x18 = BitVec.ofNat 64 k_out :=
    (hfull_u1 .x18 (Or.inr (by decide))).trans ((hr12 .x18 (by decide)).trans ((hr11 .x18 (by decide)).trans ((hr10 .x18 (by decide)).trans ((hr9b .x18).trans ((hr9a .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18).trans ((hr6d .x18).trans ((hr6c .x18 (by decide)).trans ((hr6b .x18 (by decide)).trans ((hr6a .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18).trans ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hs2))))))))))))))))
  refine ⟨s6, hrun.mono (by dsimp only [pd]; omega) (by dsimp only [pd]; omega), hps6, hinv_s6,
    (hrs6 .x18).trans ((hrq2 .x18 (by decide)).trans ((hrq1 .x18 (by decide)).trans hx18_u1)),
    (hrs6 .x19).trans ((hrq2 .x19 (by decide)).trans (hx19_q1.trans ((hinv_u1.desc_rdW ctx (by decide)).trans ctx.hdesc.hulo_buf))),
    (hrs6 .x21).trans (hx21_q2.trans ((hrq1 .x18 (by decide)).trans hx18_u1)),
    fun i hi => getS_congr_ptr fun w hw => by
      have hlt_d : m.d_buf + 8 * (i * c.L_u0) + 8 * w < 2 ^ 64 := by
        have := ctx.hm.hd.lt_pow64; have h1 : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 (by omega); rw [Nat.succ_mul] at h1; omega
      have hnw : ∀ j < 15, m.d_buf + 8 * (i * c.L_u0) + 8 * w ≠ m.work_ptr + 8 * j := fun j hj heq => by
        have h1 : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 (by omega); rw [Nat.succ_mul] at h1
        rcases ctx.hm.hdisj_d_w with hd | hd <;> unfold PrimalCompressCfg.workWords at * <;> omega
      rw [show rdW s6 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hms6_u1],
          hmod_u1.rdW_eq hlt_d (by
            unfold PrepULoStridedDesc.ModRange; dsimp only [pd]
            have h1 : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 (by omega); rw [Nat.succ_mul] at h1
            have h2 : k_out * k_out * c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo := Nat.mul_le_mul_right c.L_mu_lo (Nat.mul_le_mul hkt hkt)
            rintro (⟨ha1, ha2⟩ | ⟨ha1, ha2⟩)
            · rcases ctx.hm.hdisj_ulo_d hu1 with hd | hd <;> omega
            · rcases ctx.hm.hdisj_d_w with hd | hd <;> unfold PrimalCompressMem.prepSavePtr at * <;> (try unfold PrimalCompressCfg.workWords at hd) <;> omega),
          show rdW t12 _ = rdW t10 _ by unfold rdW MachineState.getMem; rw [hm12, hm11],
          hf10 _ hlt_d (hnw 14 (by decide)), hf9 _ hlt_d (hnw 13 (by decide)),
          show rdW t9a _ = rdW t8 _ by unfold rdW MachineState.getMem; rw [hm9a],
          hf8 _ hlt_d (hnw 12 (by decide)), hf7 _ hlt_d (hnw 11 (by decide)), hf6 _ hlt_d (hnw 10 (by decide)),
          show rdW t6c _ = rdW t5 _ by unfold rdW MachineState.getMem; rw [hm6c, hm6b, hm6a],
          hf5 _ hlt_d (hnw 9 (by decide)), hf4 _ hlt_d (hnw 8 (by decide)), hf3 _ hlt_d (hnw 7 (by decide))]
      unfold rdW MachineState.getMem; rw [hm2, hm1],
    fun i hi j hj hij => by
      rw [show getS s6 _ c.L_mu_lo = getS u1 _ c.L_mu_lo from getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hms6_u1],
          hulo_u1 i hi j hj hij, hmu_t12 i hi j hj]⟩

private theorem pm_stage5_ulo_spec {regions image base c m s0 s5 k_out}
    (ctx : PMCtx regions image base c m s0) (inv : PMInv c m s0 s5)
    (hk1 : 1 ≤ k_out) (hkt : k_out ≤ c.k)
    (hpc : s5.pc = pcAt (base + 91)) (hs2 : s5.getReg .x18 = BitVec.ofNat 64 k_out)
    (hulo_fit : c.enable_ulo = 1 → ∀ i < k_out, ∀ j < k_out, i < j →
      let val := roundShiftWords (getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n c.a + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi) (c.w_hi - c.w_lo);
      -(2 ^ (64 * c.L_mu_lo - 1) : Int) ≤ val ∧ val < (2 ^ (64 * c.L_mu_lo - 1) : Int)) :
    let ulo_use := if c.enable_ulo = 0 then muSubPtr m.MU_base c.L_mu_hi c.n c.a else m.u_lo_buf
    let stride_lo := if c.enable_ulo = 0 then c.n else k_out
    ∃ s6 : State, GuardedRunsLe regions image s5 s6 (23 + prepULoStridedCyc k_out c.L_mu_lo) (23 + prepULoStridedCyc k_out c.L_mu_lo) ∧
      s6.pc = pcAt (base + 116) ∧ PMInv c m s0 s6 ∧
      s6.getReg .x18 = BitVec.ofNat 64 k_out ∧
      s6.getReg .x19 = BitVec.ofNat 64 ulo_use ∧
      s6.getReg .x21 = BitVec.ofNat 64 stride_lo ∧
      (∀ i < k_out, getS s6 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0 = getS s5 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0) ∧
      (∀ i < k_out, ∀ j < k_out, i < j →
        getS s6 (ulo_use + 8 * ((i * stride_lo + j) * c.L_mu_lo)) c.L_mu_lo =
          if c.enable_ulo = 0 then getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n c.a + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi
          else roundShiftWords (getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n c.a + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi) (c.w_hi - c.w_lo)) := by
  dsimp only
  rcases ctx.hc.hulo_flag with hu0 | hu1
  · simp only [hu0, ↓reduceIte]
    exact pm_stage5_noulo ctx inv hkt hu0 hpc hs2
  · simp only [hu1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    exact pm_stage5_withulo ctx inv hk1 hkt hu1 hpc hs2 (hulo_fit hu1)

-- =====================================================================
-- Section 4: Stage 6 (`compRoundTriStridedCode`, PC `116..143 -> 144`)
-- =====================================================================

private theorem pm_stage6_ok {regions image base c m s0 k_out}
    (ctx : PMCtx regions image base c m s0) (hk1 : 1 ≤ k_out) (hkt : k_out ≤ c.k) :
    let cr := c.crCfg k_out
    let ulo_use := if c.enable_ulo = 0 then muSubPtr m.MU_base c.L_mu_hi c.n c.a else m.u_lo_buf
    let cm : CompRoundStridedMem := { desc_ptr := m.subDescPtr, d_ptr := m.d_buf, u_hi_ptr := muSubPtr m.MU_base c.L_mu_hi c.n c.a, u_lo_ptr := ulo_use, z_ptr := m.z_buf, scratch_ptr := m.subScrPtr }
    cm.Ok regions image cr := by
  dsimp only
  let cr := c.crCfg k_out
  let ulo_use := if c.enable_ulo = 0 then muSubPtr m.MU_base c.L_mu_hi c.n c.a else m.u_lo_buf
  have hcr_scr_le : cr.scratchWords ≤ c.subScratchWords :=
    le_trans (PrimalCompressCfg.crCfg_scratch_le hkt) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hkkZ : k_out * k_out * c.L_Z ≤ c.k * c.k * c.L_Z := Nat.mul_le_mul_right c.L_Z (Nat.mul_le_mul hkt hkt)
  have hkd_le : k_out * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hkt
  have hspan_hi : (c.a * c.n + c.a) * c.L_mu_hi + stridedSpan k_out c.n * c.L_mu_hi ≤ c.n * c.n * c.L_mu_hi := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right c.L_mu_hi (stridedSpan_window_le hk1 (by have := ctx.hc.hak_le_n; omega))
  have ⟨hsd, _, hscr⟩ := ctx.work_sub_ok
  have hulo_buf_ok : BufOk regions image ulo_use (stridedSpan k_out cr.row_stride_lo * c.L_mu_lo) false := by
    rcases ctx.hc.hulo_flag with hu0 | hu1
    · have ⟨hLeq, _⟩ := ctx.hc.hulo0_eq hu0
      dsimp only [ulo_use, cr, PrimalCompressCfg.crCfg]; simp only [hu0, ↓reduceIte, hLeq]
      exact muSub_prefix_buf ctx.hm.hMU hk1 hkt ctx.hc.hak_le_n
    · dsimp only [ulo_use, cr, PrimalCompressCfg.crCfg]; simp only [hu1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      rw [stridedSpan_dense k_out hk1]
      exact (ctx.hm.hulo hu1).toRead.sub (off := 0) (by have := Nat.mul_le_mul_right c.L_mu_lo (Nat.mul_le_mul hkt hkt); omega)
  have hpos_Z : 0 < k_out * k_out * c.L_Z := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) ctx.hc.hLZ_pos
  have hpos_hi : 0 < stridedSpan k_out c.n * c.L_mu_hi := Nat.mul_pos (by have := stridedSpan_entry_le (row_stride := c.n) (show 0 < k_out by omega) (show 0 < k_out by omega); omega) ctx.hc.hLhi_pos
  have hpos_scr : 0 < cr.scratchWords := by unfold CompRoundStridedCfg.scratchWords; omega
  have hscr_le' : (c.crCfg k_out).scratchWords ≤ c.subScratchWords := hcr_scr_le
  refine ⟨hsd.toRead.sub (off := 0) (n := 15) (by decide),
    ctx.hm.hd.toRead.sub (off := 0) (by dsimp only [PrimalCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_u0, CompRoundCfg.L_u0]; unfold PrimalCompressCfg.L_u0 at hkd_le ⊢; omega),
    muSub_prefix_buf ctx.hm.hMU hk1 hkt ctx.hc.hak_le_n, hulo_buf_ok,
    ctx.hm.hz.sub (off := 0) (by dsimp only [PrimalCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z]; omega),
    hscr.sub (off := 0) (by omega),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [PrimalCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z, CompRoundStridedCfg.L_u0, CompRoundCfg.L_u0]
    unfold PrimalCompressCfg.L_u0 at hkd_le
    rcases ctx.hm.hdisj_z_d with h | h <;> [left; right] <;> (try unfold PrimalCompressCfg.L_u0 at h) <;> omega
  · dsimp only [PrimalCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z, CompRoundStridedCfg.L_mu_hi]
    unfold CompRoundMem.Disj; by_contra h; push Not at h; unfold muSubPtr at h
    have h1 : InRange (max m.z_buf (muSubPtr m.MU_base c.L_mu_hi c.n c.a)) m.MU_base (m.MU_base + 8 * (c.n * c.n * c.L_mu_hi)) := by unfold muSubPtr InRange; omega
    exact ctx.hm.hro_MU _ h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold muSubPtr; omega, by unfold muSubPtr; omega⟩))))))
  · rcases ctx.hc.hulo_flag with hu0 | hu1
    · have ⟨hLeq, _⟩ := ctx.hc.hulo0_eq hu0
      dsimp only [ulo_use, cr, PrimalCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z, CompRoundStridedCfg.L_mu_lo]; simp only [hu0, ↓reduceIte, hLeq]
      unfold CompRoundMem.Disj; by_contra h; push Not at h; unfold muSubPtr at h
      have h1 : InRange (max m.z_buf (muSubPtr m.MU_base c.L_mu_hi c.n c.a)) m.MU_base (m.MU_base + 8 * (c.n * c.n * c.L_mu_hi)) := by unfold muSubPtr InRange; omega
      exact ctx.hm.hro_MU _ h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold muSubPtr; omega, by unfold muSubPtr; omega⟩))))))
    · dsimp only [ulo_use, cr, PrimalCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z, CompRoundStridedCfg.L_mu_lo]; simp only [hu1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; rw [stridedSpan_dense k_out hk1]
      have : k_out * k_out * c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo := Nat.mul_le_mul_right c.L_mu_lo (Nat.mul_le_mul hkt hkt)
      rcases ctx.hm.hdisj_z_ulo hu1 with h | h <;> [left; right] <;> omega
  · dsimp only [PrimalCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z]
    rcases ctx.hm.hdisj_z_w with h | h <;> [left; right] <;> unfold PrimalCompressMem.subDescPtr at * <;> (try unfold PrimalCompressCfg.workWords at h) <;> omega
  · dsimp only [PrimalCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z]
    dsimp only [PrimalCompressCfg.crCfg] at hscr_le'
    rcases ctx.hm.hdisj_z_w with h | h <;> [left; right] <;> unfold PrimalCompressMem.subScrPtr at * <;> (try unfold PrimalCompressCfg.workWords at h) <;> omega
  · dsimp only [PrimalCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_u0, CompRoundCfg.L_u0]
    dsimp only [PrimalCompressCfg.crCfg] at hscr_le'
    unfold PrimalCompressCfg.L_u0 at hkd_le
    rcases ctx.hm.hdisj_d_w with h | h <;> [right; left] <;> unfold PrimalCompressMem.subScrPtr at * <;> (try unfold PrimalCompressCfg.workWords at h) <;> (try unfold PrimalCompressCfg.L_u0 at h) <;> omega
  · dsimp only [PrimalCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_mu_hi]
    dsimp only [PrimalCompressCfg.crCfg] at hscr_le'
    unfold CompRoundMem.Disj; by_contra h; push Not at h; unfold muSubPtr at h
    have h1 : InRange (max m.subScrPtr (muSubPtr m.MU_base c.L_mu_hi c.n c.a)) m.MU_base (m.MU_base + 8 * (c.n * c.n * c.L_mu_hi)) := by unfold muSubPtr InRange; omega
    exact ctx.hm.hro_MU _ h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold PrimalCompressMem.subScrPtr at h ⊢; unfold muSubPtr; omega, by unfold PrimalCompressMem.subScrPtr at h ⊢; unfold muSubPtr PrimalCompressCfg.workWords; omega⟩)))))))
  · rcases ctx.hc.hulo_flag with hu0 | hu1
    · have ⟨hLeq, _⟩ := ctx.hc.hulo0_eq hu0
      dsimp only [ulo_use, cr, PrimalCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_mu_lo] at hscr_le' ⊢
      simp only [hu0, ↓reduceIte, hLeq] at hscr_le' ⊢
      unfold CompRoundMem.Disj; by_contra h; push Not at h; unfold muSubPtr at h
      have h1 : InRange (max m.subScrPtr (muSubPtr m.MU_base c.L_mu_hi c.n c.a)) m.MU_base (m.MU_base + 8 * (c.n * c.n * c.L_mu_hi)) := by unfold muSubPtr InRange; omega
      exact ctx.hm.hro_MU _ h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold PrimalCompressMem.subScrPtr at h ⊢; unfold muSubPtr; omega, by unfold PrimalCompressMem.subScrPtr at h ⊢; unfold muSubPtr PrimalCompressCfg.workWords; omega⟩)))))))
    · dsimp only [ulo_use, cr, PrimalCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_mu_lo] at hscr_le' ⊢
      simp only [hu1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hscr_le' ⊢; rw [stridedSpan_dense k_out hk1]
      have : k_out * k_out * c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo := Nat.mul_le_mul_right c.L_mu_lo (Nat.mul_le_mul hkt hkt)
      rcases ctx.hm.hdisj_ulo_w hu1 with h | h <;> [right; left] <;> unfold PrimalCompressMem.subScrPtr at * <;> (try unfold PrimalCompressCfg.workWords at h) <;> omega
  · right; dsimp only; unfold PrimalCompressMem.subDescPtr PrimalCompressMem.subScrPtr; omega

private theorem pm_stage6_compround_spec {regions image base c m s0 s6 k_out}
    (ctx : PMCtx regions image base c m s0) (inv : PMInv c m s0 s6)
    (hk1 : 1 ≤ k_out) (hkt : k_out ≤ c.k)
    (hpc : s6.pc = pcAt (base + 116))
    (hs2 : s6.getReg .x18 = BitVec.ofNat 64 k_out)
    (hs3 : s6.getReg .x19 = BitVec.ofNat 64 (if c.enable_ulo = 0 then muSubPtr m.MU_base c.L_mu_hi c.n c.a else m.u_lo_buf))
    (hs5 : s6.getReg .x21 = BitVec.ofNat 64 (if c.enable_ulo = 0 then c.n else k_out))
    (hcr_fit : CompRoundFit (c.crCfg k_out).base
      (fun i => getS s6 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0)
      (fun i j => getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n c.a + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi)
      (fun i j => getS s6 ((if c.enable_ulo = 0 then muSubPtr m.MU_base c.L_mu_hi c.n c.a else m.u_lo_buf) +
        8 * ((i * (if c.enable_ulo = 0 then c.n else k_out) + j) * c.L_mu_lo)) c.L_mu_lo)) :
    ∃ s7 : State, GuardedRunsLe regions image s6 s7 (28 + crsTotalCyc (c.crCfg k_out)) (28 + crsTotalCyc (c.crCfg k_out)) ∧
      s7.pc = pcAt (base + 144) ∧ PMInv c m s0 s7 ∧
      s7.getReg .x18 = BitVec.ofNat 64 k_out ∧
      ∀ i < k_out, ∀ j < k_out,
        getS s7 (m.z_buf + 8 * ((i * k_out + j) * c.L_Z)) c.L_Z =
          compRoundZRef (c.crCfg k_out).base
            (fun r => getS s6 (m.d_buf + 8 * (r * c.L_u0)) c.L_u0)
            (fun r col => getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n c.a + 8 * ((r * c.n + col) * c.L_mu_hi)) c.L_mu_hi)
            (fun r col => getS s6 ((if c.enable_ulo = 0 then muSubPtr m.MU_base c.L_mu_hi c.n c.a else m.u_lo_buf) +
              8 * ((r * (if c.enable_ulo = 0 then c.n else k_out) + col) * c.L_mu_lo)) c.L_mu_lo)
            i j := by
  have hsl := ctx.sl_b6; have hpc0 : s6.pc = pcAt (base + 116 + 0) := hpc
  have hw_lt : 23 ≤ c.workWords := by unfold PrimalCompressCfg.workWords; omega
  obtain ⟨t1, rt1, hp1, hw1, hf1, hr1⟩ := step_sd_word (i := 7) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hwork (by omega) (by decide) inv.hs1
  have hinv1 := inv.preserve ctx (fun a ha hne => hf1 a ha hne) (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩) (fun _ ⟨_, h2⟩ heq => by omega) (fun r _ _ _ _ _ => hr1 r)
  obtain ⟨t2, rt2, hp2, hw2, _, hf2, hr2, hinv2⟩ := pm_copy_desc_to_sub ctx hinv1 hsl (off := 1) (srcIdx := 9) (dstIdx := 8) (fetch_of_slice hsl (k := 1) (by decide) hp1) (fun u hu => fetch_of_slice hsl (k := 2) (by decide) hu) hp1 (by decide) (by decide) (by decide)
  obtain ⟨t3, rt3, hp3, hw3, _, hf3, hr3, hinv3⟩ := pm_copy_desc_to_sub ctx hinv2 hsl (off := 3) (srcIdx := 10) (dstIdx := 9) (fetch_of_slice hsl (k := 3) (by decide) hp2) (fun u hu => fetch_of_slice hsl (k := 4) (by decide) hu) hp2 (by decide) (by decide) (by decide)
  obtain ⟨t4, rt4, hp4, hw4, _, hf4, hr4, hinv4⟩ := pm_copy_desc_to_sub ctx hinv3 hsl (off := 5) (srcIdx := 11) (dstIdx := 10) (fetch_of_slice hsl (k := 5) (by decide) hp3) (fun u hu => fetch_of_slice hsl (k := 6) (by decide) hu) hp3 (by decide) (by decide) (by decide)
  obtain ⟨t5, rt5, hp5, hw5, _, hf5, hr5, hinv5⟩ := pm_copy_desc_to_sub ctx hinv4 hsl (off := 7) (srcIdx := 12) (dstIdx := 11) (fetch_of_slice hsl (k := 7) (by decide) hp4) (fun u hu => fetch_of_slice hsl (k := 8) (by decide) hu) hp4 (by decide) (by decide) (by decide)
  obtain ⟨t6, rt6, hp6, hw6, _, hf6, hr6, hinv6⟩ := pm_copy_desc_to_sub ctx hinv5 hsl (off := 9) (srcIdx := 13) (dstIdx := 12) (fetch_of_slice hsl (k := 9) (by decide) hp5) (fun u hu => fetch_of_slice hsl (k := 10) (by decide) hu) hp5 (by decide) (by decide) (by decide)
  obtain ⟨t7, rt7, hp7, hw7, _, hf7, hr7, hinv7⟩ := pm_copy_desc_to_sub ctx hinv6 hsl (off := 11) (srcIdx := 14) (dstIdx := 13) (fetch_of_slice hsl (k := 11) (by decide) hp6) (fun u hu => fetch_of_slice hsl (k := 12) (by decide) hu) hp6 (by decide) (by decide) (by decide)
  obtain ⟨t8, rt8, hp8, hw8, _, hf8, hr8, hinv8⟩ := pm_copy_desc_to_sub ctx hinv7 hsl (off := 13) (srcIdx := 15) (dstIdx := 14) (fetch_of_slice hsl (k := 13) (by decide) hp7) (fun u hu => fetch_of_slice hsl (k := 14) (by decide) hu) hp7 (by decide) (by decide) (by decide)
  obtain ⟨t9, rt9, hp9, hw9, _, hf9, hr9, hinv9⟩ := pm_copy_desc_to_sub ctx hinv8 hsl (off := 15) (srcIdx := 24) (dstIdx := 15) (fetch_of_slice hsl (k := 15) (by decide) hp8) (fun u hu => fetch_of_slice hsl (k := 16) (by decide) hu) hp8 (by decide) (by decide) (by decide)
  obtain ⟨t10, rt10, hp10, hw10, hf10, hr10⟩ := step_sd_word (i := 16) (fetch_of_slice hsl (k := 17) (by decide) hp9) hp9 ctx.hm.hwork (by omega) (by decide) hinv9.hs1
  have hinv10 := hinv9.preserve ctx (fun a ha hne => hf10 a ha hne) (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩) (fun _ ⟨_, h2⟩ heq => by omega) (fun r _ _ _ _ _ => hr10 r)
  obtain ⟨t11, rt11, hp11, hw11, hf11, hr11⟩ := step_sd_word (i := 17) (fetch_of_slice hsl (k := 18) (by decide) hp10) hp10 ctx.hm.hwork (by omega) (by decide) hinv10.hs1
  have hinv11 := hinv10.preserve ctx (fun a ha hne => hf11 a ha hne) (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩) (fun _ ⟨_, h2⟩ heq => by omega) (fun r _ _ _ _ _ => hr11 r)
  obtain ⟨t12, rt12, hp12, hw12, _, hf12, hr12, hinv12⟩ := pm_copy_desc_to_sub ctx hinv11 hsl (off := 19) (srcIdx := 26) (dstIdx := 18) (fetch_of_slice hsl (k := 19) (by decide) hp11) (fun u hu => fetch_of_slice hsl (k := 20) (by decide) hu) hp11 (by decide) (by decide) (by decide)
  obtain ⟨t13a, rt13a, hp13a, hm13a, hx5_13a, hr13a⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 21) (by decide) hp12) hp12 (by decide)
  obtain ⟨t13, rt13b, hp13, hw13, hf13, hr13b⟩ := step_sd_word (i := 19) (fetch_of_slice hsl (k := 22) (by decide) hp13a) hp13a ctx.hm.hwork (by omega) (by decide) ((hr13a .x9 (by decide)).trans hinv12.hs1)
  have hinv13 := hinv12.preserve ctx (fun a ha hne => by rw [hf13 a ha hne]; unfold rdW MachineState.getMem; rw [hm13a])
    (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩)
    (fun _ ⟨_, h2⟩ heq => by omega)
    (fun r hr _ _ _ _ => (hr13b r).trans (hr13a r (fullCalleeSaved_ne_temp hr).1))
  obtain ⟨t14, rt14, hp14, hw14, _, hf14, hr14, hinv14⟩ := pm_copy_desc_to_sub ctx hinv13 hsl (off := 23) (srcIdx := 0) (dstIdx := 20) (fetch_of_slice hsl (k := 23) (by decide) hp13) (fun u hu => fetch_of_slice hsl (k := 24) (by decide) hu) hp13 (by decide) (by decide) (by decide)
  obtain ⟨t15, rt15, hp15, hw15, hf15, hr15⟩ := step_sd_word (i := 21) (fetch_of_slice hsl (k := 25) (by decide) hp14) hp14 ctx.hm.hwork (by omega) (by decide) hinv14.hs1
  have hinv15 := hinv14.preserve ctx (fun a ha hne => hf15 a ha hne) (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩) (fun _ ⟨_, h2⟩ heq => by omega) (fun r _ _ _ _ _ => hr15 r)
  obtain ⟨t16, rt16, hp16, hm16, hx10_16, hr16⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 26) (by decide) hp15) hp15 (by decide)
  obtain ⟨t17, rt17, hp17, hm17, hx1_17, hr17⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 27) (by decide) hp16) hp16 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hinv17 := hinv15.preserve ctx (MemExcept.of_mem_eq (hm17.trans hm16) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
    (fun r hr h1 _ _ _ => (hr17 r h1).trans (hr16 r (fullCalleeSaved_ne_temp hr).2.2.2.1))
  let cr := c.crCfg k_out
  let ulo_use := if c.enable_ulo = 0 then muSubPtr m.MU_base c.L_mu_hi c.n c.a else m.u_lo_buf
  let cm : CompRoundStridedMem := { desc_ptr := m.subDescPtr, d_ptr := m.d_buf, u_hi_ptr := muSubPtr m.MU_base c.L_mu_hi c.n c.a, u_lo_ptr := ulo_use, z_ptr := m.z_buf, scratch_ptr := m.subScrPtr }
  have hcm_ok : cm.Ok regions image cr := pm_stage6_ok ctx hk1 hkt
  have hlt64 := ctx.hm.hwork.lt_pow64
  have hcm_desc : cm.DescMatches cr t17 := by
    have hmeq : ∀ a, rdW t17 a = rdW t15 a := fun a => by unfold rdW MachineState.getMem; rw [hm17, hm16]
    have hmeq13 : ∀ a, rdW t13a a = rdW t12 a := fun a => by unfold rdW MachineState.getMem; rw [hm13a]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [cm, cr, PrimalCompressCfg.crCfg, PrimalCompressMem.subDescPtr]
    · rw [hmeq, hf15 _ (by omega) (by omega), hf14 _ (by omega) (by omega), hf13 _ (by omega) (by omega), hmeq13, hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), show m.work_ptr + 56 + 0 = m.work_ptr + 8 * 7 by omega, hw1, hs2]
    · rw [hmeq, hf15 _ (by omega) (by omega), hf14 _ (by omega) (by omega), hf13 _ (by omega) (by omega), hmeq13, hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), show m.work_ptr + 56 + 8 = m.work_ptr + 8 * 8 by omega, hw2]; exact ctx.hdesc.hLZ
    · rw [hmeq, hf15 _ (by omega) (by omega), hf14 _ (by omega) (by omega), hf13 _ (by omega) (by omega), hmeq13, hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), show m.work_ptr + 56 + 16 = m.work_ptr + 8 * 9 by omega, hw3]; exact ctx.hdesc.hLres
    · rw [hmeq, hf15 _ (by omega) (by omega), hf14 _ (by omega) (by omega), hf13 _ (by omega) (by omega), hmeq13, hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), show m.work_ptr + 56 + 24 = m.work_ptr + 8 * 10 by omega, hw4]; exact ctx.hdesc.hLhi
    · rw [hmeq, hf15 _ (by omega) (by omega), hf14 _ (by omega) (by omega), hf13 _ (by omega) (by omega), hmeq13, hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), show m.work_ptr + 56 + 32 = m.work_ptr + 8 * 11 by omega, hw5]; exact ctx.hdesc.hwhi
    · rw [hmeq, hf15 _ (by omega) (by omega), hf14 _ (by omega) (by omega), hf13 _ (by omega) (by omega), hmeq13, hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), show m.work_ptr + 56 + 40 = m.work_ptr + 8 * 12 by omega, hw6]; exact ctx.hdesc.hLlo
    · rw [hmeq, hf15 _ (by omega) (by omega), hf14 _ (by omega) (by omega), hf13 _ (by omega) (by omega), hmeq13, hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), show m.work_ptr + 56 + 48 = m.work_ptr + 8 * 13 by omega, hw7]; exact ctx.hdesc.hwlo
    · rw [hmeq, hf15 _ (by omega) (by omega), hf14 _ (by omega) (by omega), hf13 _ (by omega) (by omega), hmeq13, hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), show m.work_ptr + 56 + 56 = m.work_ptr + 8 * 14 by omega, hw8]; exact ctx.hdesc.hLacc
    · rw [hmeq, hf15 _ (by omega) (by omega), hf14 _ (by omega) (by omega), hf13 _ (by omega) (by omega), hmeq13, hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), show m.work_ptr + 56 + 64 = m.work_ptr + 8 * 15 by omega, hw9]; exact ctx.hdesc.hd_buf
    · rw [hmeq, hf15 _ (by omega) (by omega), hf14 _ (by omega) (by omega), hf13 _ (by omega) (by omega), hmeq13, hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), show m.work_ptr + 56 + 72 = m.work_ptr + 8 * 16 by omega, hw10, hinv9.hs4]
    · rw [hmeq, hf15 _ (by omega) (by omega), hf14 _ (by omega) (by omega), hf13 _ (by omega) (by omega), hmeq13, hf12 _ (by omega) (by omega), show m.work_ptr + 56 + 80 = m.work_ptr + 8 * 17 by omega, hw11, hr10 .x19, hr9 .x19 (by decide), hr8 .x19 (by decide), hr7 .x19 (by decide), hr6 .x19 (by decide), hr5 .x19 (by decide), hr4 .x19 (by decide), hr3 .x19 (by decide), hr2 .x19 (by decide), hr1 .x19, hs3]
    · rw [hmeq, hf15 _ (by omega) (by omega), hf14 _ (by omega) (by omega), hf13 _ (by omega) (by omega), hmeq13, show m.work_ptr + 56 + 88 = m.work_ptr + 8 * 18 by omega, hw12]; exact ctx.hdesc.hz_buf
    · rw [hmeq, hf15 _ (by omega) (by omega), hf14 _ (by omega) (by omega), show m.work_ptr + 56 + 96 = m.work_ptr + 8 * 19 by omega, hw13, hx5_13a, hinv12.hs1, pm_sext12_240, bv64_add]
    · rw [hmeq, hf15 _ (by omega) (by omega), show m.work_ptr + 56 + 104 = m.work_ptr + 8 * 20 by omega, hw14]; exact ctx.hdesc.hn
    · rw [hmeq, show m.work_ptr + 56 + 112 = m.work_ptr + 8 * 21 by omega, hw15, hr14 .x21 (by decide), hr13b .x21, hr13a .x21 (by decide), hr12 .x21 (by decide), hr11 .x21, hr10 .x21, hr9 .x21 (by decide), hr8 .x21 (by decide), hr7 .x21 (by decide), hr6 .x21 (by decide), hr5 .x21 (by decide), hr4 .x21 (by decide), hr3 .x21 (by decide), hr2 .x21 (by decide), hr1 .x21, hs5]
  have hmem_t17_s6 : MemOnlyIn s6 t17 m.subDescPtr (m.subDescPtr + 120) := fun a ha hdisj => by
    have hnw : ∀ j, 7 ≤ j → j < 22 → a ≠ m.work_ptr + 8 * j := fun j hj1 hj2 heq => by unfold PrimalCompressMem.subDescPtr at hdisj; omega
    rw [show rdW t17 a = rdW t15 a by unfold rdW MachineState.getMem; rw [hm17, hm16],
        hf15 a ha (hnw 21 (by decide) (by decide)), hf14 a ha (hnw 20 (by decide) (by decide)),
        hf13 a ha (hnw 19 (by decide) (by decide)), show rdW t13a a = rdW t12 a by unfold rdW MachineState.getMem; rw [hm13a],
        hf12 a ha (hnw 18 (by decide) (by decide)), hf11 a ha (hnw 17 (by decide) (by decide)),
        hf10 a ha (hnw 16 (by decide) (by decide)), hf9 a ha (hnw 15 (by decide) (by decide)),
        hf8 a ha (hnw 14 (by decide) (by decide)), hf7 a ha (hnw 13 (by decide) (by decide)),
        hf6 a ha (hnw 12 (by decide) (by decide)), hf5 a ha (hnw 11 (by decide) (by decide)),
        hf4 a ha (hnw 10 (by decide) (by decide)), hf3 a ha (hnw 9 (by decide) (by decide)),
        hf2 a ha (hnw 8 (by decide) (by decide)), hf1 a ha (hnw 7 (by decide) (by decide))]
  have hd_t17 : ∀ i < k_out, getS t17 (cm.dEntry cr i) cr.L_u0 = getS s6 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0 := fun i hi =>
    getS_congr_ptr fun w hw => hmem_t17_s6.rdW_eq (by
      dsimp only [CompRoundStridedMem.dEntry, cm, cr, PrimalCompressCfg.crCfg, CompRoundStridedCfg.L_u0, CompRoundCfg.L_u0] at hw ⊢
      have := ctx.hm.hd.lt_pow64; have h1 : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 (by omega); rw [Nat.succ_mul] at h1
      unfold PrimalCompressCfg.L_u0 at h1 this; omega) (by
      dsimp only [CompRoundStridedMem.dEntry, cm, cr, PrimalCompressCfg.crCfg, CompRoundStridedCfg.L_u0, CompRoundCfg.L_u0] at hw ⊢
      have h1 : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 (by omega); rw [Nat.succ_mul] at h1
      rcases ctx.hm.hdisj_d_w with hd | hd <;> [left; right] <;> unfold PrimalCompressMem.subDescPtr at * <;> (try unfold PrimalCompressCfg.workWords at hd) <;> unfold PrimalCompressCfg.L_u0 at * <;> omega)
  have huhi_t17 : ∀ i < k_out, ∀ j < k_out, getS t17 (cm.uHiEntry cr i j) cr.L_mu_hi =
      getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n c.a + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi := fun i hi j hj =>
    getS_congr_ptr fun w hw => by
      dsimp only [CompRoundStridedMem.uHiEntry, cm, cr, PrimalCompressCfg.crCfg, CompRoundStridedCfg.L_mu_hi] at hw ⊢
      rw [muSub_entry_eq, show m.MU_base + 8 * (((c.a + i) * c.n + (c.a + j)) * c.L_mu_hi) + 8 * w = m.MU_base + 8 * (((c.a + i) * c.n + (c.a + j)) * c.L_mu_hi + w) by omega]
      have hlt : ((c.a + i) * c.n + (c.a + j)) * c.L_mu_hi + w < c.n * c.n * c.L_mu_hi := by
        have h1 : (c.a + i + 1) * c.n ≤ c.n * c.n := Nat.mul_le_mul_right c.n (by have := ctx.hc.hak_le_n; omega); rw [Nat.succ_mul] at h1
        have h2 : ((c.a + i) * c.n + (c.a + j) + 1) * c.L_mu_hi ≤ c.n * c.n * c.L_mu_hi := Nat.mul_le_mul_right c.L_mu_hi (by have := ctx.hc.hak_le_n; omega)
        rw [Nat.succ_mul] at h2; omega
      exact hinv17.mu_rdW ctx hlt
  have hulo_t17 : ∀ i < k_out, ∀ j < k_out, i < j → getS t17 (cm.uLoEntry cr i j) cr.L_mu_lo =
      getS s6 (ulo_use + 8 * ((i * cr.row_stride_lo + j) * c.L_mu_lo)) c.L_mu_lo := fun i hi j hj _ =>
    getS_congr_ptr fun w hw => hmem_t17_s6.rdW_eq (by have := (hcm_ok.uLoEntry_buf hi hj).lt_pow64; omega) (by
      dsimp only [CompRoundStridedMem.uLoEntry, cm, cr, ulo_use, PrimalCompressCfg.crCfg, CompRoundStridedCfg.L_mu_lo] at hw ⊢
      rcases ctx.hc.hulo_flag with hu0 | hu1
      · have ⟨hLeq, _⟩ := ctx.hc.hulo0_eq hu0
        simp only [hu0, ↓reduceIte, hLeq] at hw ⊢
        have hspan_hi : (c.a * c.n + c.a) * c.L_mu_hi + stridedSpan k_out c.n * c.L_mu_hi ≤ c.n * c.n * c.L_mu_hi := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right c.L_mu_hi (stridedSpan_window_le hk1 (by have := ctx.hc.hak_le_n; omega))
        have h1 : (i * c.n + j) * c.L_mu_hi + w < stridedSpan k_out c.n * c.L_mu_hi := by
          have := Nat.mul_le_mul_right c.L_mu_hi (stridedSpan_entry_le (row_stride := c.n) hi hj); rw [Nat.succ_mul] at this; omega
        by_contra h; push Not at h
        have hin : InRange (muSubPtr m.MU_base c.L_mu_hi c.n c.a + 8 * ((i * c.n + j) * c.L_mu_hi) + 8 * w) m.MU_base (m.MU_base + 8 * (c.n * c.n * c.L_mu_hi)) := by
          unfold muSubPtr InRange; omega
        exact ctx.hm.hro_MU _ hin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold PrimalCompressMem.subDescPtr at h; omega, by unfold PrimalCompressMem.subDescPtr at h; unfold PrimalCompressCfg.workWords; omega⟩)))))))
      · simp only [hu1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hw ⊢
        have h1 : (i * k_out + j) * c.L_mu_lo + w < c.k * c.k * c.L_mu_lo := by
          have ha : (i + 1) * k_out ≤ k_out * k_out := Nat.mul_le_mul_right k_out hi; rw [Nat.succ_mul] at ha
          have hb : (i * k_out + j + 1) * c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo := Nat.mul_le_mul_right c.L_mu_lo (by have := Nat.mul_le_mul hkt hkt; omega)
          rw [Nat.succ_mul] at hb; omega
        rcases ctx.hm.hdisj_ulo_w hu1 with hd | hd <;> [left; right] <;> unfold PrimalCompressMem.subDescPtr at * <;> (try unfold PrimalCompressCfg.workWords at hd) <;> omega)
  have hfit_t17 := compRoundFit_congr hd_t17 huhi_t17 hulo_t17 hcr_fit
  have hsl_cr := ctx.sl_sub.2.2.2.2.2.2.1
  obtain ⟨s7, rs7, hps7, hfull7, hmod7, hz_out⟩ :=
    compRoundTriStrided_spec (ret := base + 144) hsl_cr (ctx.hc.cr_valid hk1 hkt) hcm_ok hcm_desc
      (by rw [compRoundTriStridedCode_length]; exact pm_base_add_lt ctx.hbase (by unfold pcOffCompRound; decide))
      (pm_base_lt ctx.hbase (by decide)) hp17 (by rw [hx1_17])
      (by rw [hr17 .x10 (by decide), hx10_16, hinv15.hs1, pm_sext12_56, bv64_add]) hfit_t17
  have hcr_scr_le : (c.crCfg k_out).scratchWords ≤ c.subScratchWords :=
    le_trans (PrimalCompressCfg.crCfg_scratch_le hkt) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hkkZ : k_out * k_out * c.L_Z ≤ c.k * c.k * c.L_Z := Nat.mul_le_mul_right c.L_Z (Nat.mul_le_mul hkt hkt)
  have hinv_s7 := hinv17.preserve ctx hmod7
    (fun a ha => by
      unfold CompRoundStridedMem.ModRange at ha; dsimp only [cm, cr, PrimalCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z] at ha
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))))
      · right; right; right; right; right; right; right
        dsimp only [PrimalCompressCfg.crCfg] at hcr_scr_le
        unfold PrimalCompressMem.subScrPtr PrimalCompressCfg.workWords at *; exact ⟨by omega, by omega⟩)
    (fun a ⟨h1, h2⟩ ha => by
      unfold CompRoundStridedMem.ModRange at ha; dsimp only [cm, cr, PrimalCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z] at ha
      rcases ha with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rcases ctx.hm.hdisj_z_w with hd | hd <;> (try unfold PrimalCompressCfg.workWords at hd) <;> omega
      · unfold PrimalCompressMem.subScrPtr at h3; omega)
    (fun r hr _ _ _ _ => hfull7 r hr)
  have r1_10 := ((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10
  have r11_17 := (((((rt11.thenDo rt12).thenDo (rt13a.thenDo rt13b)).thenDo rt14).thenDo rt15).thenDo rt16).thenDo rt17
  refine ⟨s7, ((GuardedRunsLe.of_exact (r1_10.thenDo r11_17)).thenDo rs7).mono (by omega) (by omega),
    hps7, hinv_s7,
    (hfull7 .x18 (Or.inr (by decide))).trans ((hr17 .x18 (by decide)).trans ((hr16 .x18 (by decide)).trans ((hr15 .x18).trans ((hr14 .x18 (by decide)).trans ((hr13b .x18).trans ((hr13a .x18 (by decide)).trans ((hr12 .x18 (by decide)).trans ((hr11 .x18).trans ((hr10 .x18).trans ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18).trans hs2)))))))))))))))))),
    fun i hi j hj => by
      have hz := hz_out i hi j hj
      dsimp only [CompRoundStridedMem.zEntry, cm, cr, PrimalCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z] at hz
      rw [hz]; unfold compRoundZRef
      exact congrArg (fun p => p.1 j) (compRoundRowAux_congr (s := k_out) hd_t17 huhi_t17 hulo_t17 hi le_rfl)⟩

-- =====================================================================
-- Section 5: Stage 7 (`formatYukonInputCode` + Epilogue, PC `144..157 -> 158`)
-- =====================================================================

private theorem pm_stage7_yukon_epi_spec {regions image base c m s0 s7 k_out}
    (ctx : PMCtx regions image base c m s0) (inv : PMInv c m s0 s7)
    (_hk1 : 1 ≤ k_out) (hkt : k_out ≤ c.k)
    (hpc : s7.pc = pcAt (base + 144)) (hs2 : s7.getReg .x18 = BitVec.ofNat 64 k_out) :
    ∃ s8 : State, GuardedRunsLe regions image s7 s8 (14 + formatYukonInputCyc k_out c.L_Z c.L_out) (14 + formatYukonInputCyc k_out c.L_Z c.L_out) ∧
      s8.pc = pcAt (base + 158) ∧
      s8.getReg .x10 = BitVec.ofNat 64 k_out ∧
      (∀ r, IsFullCalleeSaved r → s8.getReg r = s0.getReg r) ∧
      MemExcept s0 s8 (m.ModRange c) ∧
      (∀ i < k_out, ∀ j < k_out, getS s8 (m.z_buf + 8 * ((i * k_out + j) * c.L_Z)) c.L_Z =
        getS s7 (m.z_buf + 8 * ((i * k_out + j) * c.L_Z)) c.L_Z) ∧
      rdW s8 m.yukon_in_ptr = BitVec.ofNat 64 k_out ∧
      (∀ i < k_out, ∀ j < k_out,
        getS s8 (yukonOutEntry m.yukon_in_ptr k_out c.L_out i j) c.L_out =
          if i ≤ j then getS s7 (yukonZEntry m.z_buf k_out c.L_Z i j) c.L_Z else 0) := by
  have hsl := ctx.sl_b7; have hpc0 : s7.pc = pcAt (base + 144 + 0) := hpc
  have hw_ge : 7 ≤ c.workWords := by unfold PrimalCompressCfg.workWords; omega
  obtain ⟨t1, rt1, hp1, hm1, hx10_1, hr1⟩ := step_ld_word (i := 27) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hdesc (by decide) (by decide) inv.hs0 (by decide)
  obtain ⟨t2, rt2, hp2, hm2, hx11_2, hr2⟩ := step_ld_word (i := 26) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 ctx.hm.hdesc (by decide) (by decide) ((hr1 .x8 (by decide)).trans inv.hs0) (by decide)
  obtain ⟨t3, rt3, hp3, hm3, hx12_3, hr3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 (by decide)
  obtain ⟨t4, rt4, hp4, hm4, hx13_4, hr4⟩ := step_ld_word (i := 9) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 ctx.hm.hdesc (by decide) (by decide) ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0))) (by decide)
  obtain ⟨t5, rt5, hp5, hm5, hx14_5, hr5⟩ := step_ld_word (i := 16) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 ctx.hm.hdesc (by decide) (by decide) ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0)))) (by decide)
  obtain ⟨t6, rt6, hp6, hm6, hx1_6, hr6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm6_7 : t6.mem = s7.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  have hkkO : 1 + k_out * k_out * c.L_out ≤ 1 + c.k * c.k * c.L_out := Nat.add_le_add_left (Nat.mul_le_mul_right c.L_out (Nat.mul_le_mul hkt hkt)) 1
  have hkkZ : k_out * k_out * c.L_Z ≤ c.k * c.k * c.L_Z := Nat.mul_le_mul_right c.L_Z (Nat.mul_le_mul hkt hkt)
  have hsl_yk := ctx.sl_sub.2.2.2.2.2.2.2
  obtain ⟨u1, ru1, hpu1, _, hfull_u1, hmem_u1, hhdr_u1, hmat_u1⟩ :=
    formatYukonInput_spec (retPC := pcAt (base + 150)) hsl_yk
      (by simpa only [Nat.mul_zero, Nat.add_zero] using ctx.hm.hyukon.sub (off := 0) (by omega))
      (by simpa only [Nat.mul_zero, Nat.add_zero] using ctx.hm.hz.toRead.sub (off := 0) (by omega))
      (by rcases ctx.hm.hdisj_yk_z with h | h <;> [left; right] <;> omega)
      (by have := ctx.hc.hak_le_n; have := ctx.hc.hn_bound; omega)
      ctx.hc.hLZ_pos ctx.hc.hLout_ge (by have := ctx.hc.hLout_bound; omega)
      hp6 (by rw [hx1_6]) (pcAt_aligned4 _)
      ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans (hx10_1.trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hyukon)))))))
      ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans (hx11_2.trans ((by unfold rdW MachineState.getMem; rw [hm1] : rdW t1 _ = rdW s7 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hz_buf)))))))
      ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans ((hr4 .x12 (by decide)).trans (hx12_3.trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hs2))))))
      ((hr6 .x13 (by decide)).trans ((hr5 .x13 (by decide)).trans (hx13_4.trans ((by unfold rdW MachineState.getMem; rw [hm3, hm2, hm1] : rdW t3 _ = rdW s7 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hLZ)))))
      ((hr6 .x14 (by decide)).trans (hx14_5.trans ((by unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1] : rdW t4 _ = rdW s7 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hLout))))
  have hinv_u1 := inv.preserve ctx
    ((MemExcept.of_mem_eq hm6_7 _).trans (MemExcept.of_memOnlyIn (P := fun a => InRange a m.yukon_in_ptr (m.yukon_in_ptr + 8 * (1 + k_out * k_out * c.L_out))) hmem_u1 (fun _ h1 h2 => ⟨h1, h2⟩)))
    (fun a ⟨h1, h2⟩ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))))))
    (fun a ⟨h1, h2⟩ ⟨h3, h4⟩ => by rcases ctx.hm.hdisj_yk_w with hd | hd <;> (try unfold PrimalCompressCfg.workWords at hd) <;> omega)
    (fun r hr h1 _ _ _ => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
        rcases hr with rfl | hcs; · decide
        · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hfull_u1 r hr).trans ((hr6 r h1).trans ((hr5 r hne.2.2.2.2).trans ((hr4 r hne.2.2.2.1).trans ((hr3 r hne.2.2.1).trans ((hr2 r hne.2.1).trans (hr1 r hne.1)))))))
  have hx18_u1 : u1.getReg .x18 = BitVec.ofNat 64 k_out :=
    (hfull_u1 .x18 (Or.inr (by decide))).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hs2))))))
  have hpu1' : u1.pc = pcAt (base + 144 + 6) := hpu1
  obtain ⟨e0, re0, hpe0, hme0, hx10_e0, hre0⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hpu1') hpu1' (by decide)
  obtain ⟨e1, re1, hpe1, hme1, hx1_e1, hre1⟩ := step_ld_word (i := 0) (fetch_of_slice hsl (k := 7) (by decide) hpe0) hpe0 ctx.hm.hwork.toRead (by omega) (by decide) ((hre0 .x9 (by decide)).trans hinv_u1.hs1) (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx8_e2, hre2⟩ := step_ld_word (i := 1) (fetch_of_slice hsl (k := 8) (by decide) hpe1) hpe1 ctx.hm.hwork.toRead (by omega) (by decide) ((hre1 .x9 (by decide)).trans ((hre0 .x9 (by decide)).trans hinv_u1.hs1)) (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hx18_e3, hre3⟩ := step_ld_word (i := 3) (fetch_of_slice hsl (k := 9) (by decide) hpe2) hpe2 ctx.hm.hwork.toRead (by omega) (by decide) ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9 (by decide)).trans hinv_u1.hs1))) (by decide)
  obtain ⟨e4, re4, hpe4, hme4, hx19_e4, hre4⟩ := step_ld_word (i := 4) (fetch_of_slice hsl (k := 10) (by decide) hpe3) hpe3 ctx.hm.hwork.toRead (by omega) (by decide) ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9 (by decide)).trans hinv_u1.hs1)))) (by decide)
  obtain ⟨e5, re5, hpe5, hme5, hx20_e5, hre5⟩ := step_ld_word (i := 5) (fetch_of_slice hsl (k := 11) (by decide) hpe4) hpe4 ctx.hm.hwork.toRead (by omega) (by decide) ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9 (by decide)).trans hinv_u1.hs1))))) (by decide)
  obtain ⟨e6, re6, hpe6, hme6, hx21_e6, hre6⟩ := step_ld_word (i := 6) (fetch_of_slice hsl (k := 12) (by decide) hpe5) hpe5 ctx.hm.hwork.toRead (by omega) (by decide) ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9 (by decide)).trans hinv_u1.hs1)))))) (by decide)
  obtain ⟨s8, re7, hps8, hme7, hx9_s8, hre7⟩ := step_ld_word (i := 2) (fetch_of_slice hsl (k := 13) (by decide) hpe6) hpe6 ctx.hm.hwork.toRead (by omega) (by decide) ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9 (by decide)).trans hinv_u1.hs1))))))) (by decide)
  have hm_s8_u1 : s8.mem = u1.mem := hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hme0))))))
  have hpre := ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6
  have hepi := ((((((re0.thenDo re1).thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7
  have hrun := ((GuardedRunsLe.of_exact hpre).thenDo ru1).thenDo (GuardedRunsLe.of_exact hepi)
  refine ⟨s8, hrun.mono (by omega) (by omega), by simpa only [Nat.add_assoc] using hps8,
    (hre7 .x10 (by decide)).trans ((hre6 .x10 (by decide)).trans ((hre5 .x10 (by decide)).trans ((hre4 .x10 (by decide)).trans ((hre3 .x10 (by decide)).trans ((hre2 .x10 (by decide)).trans ((hre1 .x10 (by decide)).trans (hx10_e0.trans hx18_u1))))))),
    ?_, hinv_u1.hmod.trans (MemExcept.of_mem_eq hm_s8_u1 _), ?_,
    (by unfold rdW MachineState.getMem; rw [hm_s8_u1] : rdW s8 _ = rdW u1 _).trans hhdr_u1, ?_⟩
  · intro r hr
    rcases hr with rfl | hcs
    · exact (hre7 .x2 (by decide)).trans ((hre6 .x2 (by decide)).trans ((hre5 .x2 (by decide)).trans ((hre4 .x2 (by decide)).trans ((hre3 .x2 (by decide)).trans ((hre2 .x2 (by decide)).trans ((hre1 .x2 (by decide)).trans ((hre0 .x2 (by decide)).trans (hinv_u1.hhi .x2 ⟨Or.inl rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩))))))))
    · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hre7 .x1 (by decide), hre6 .x1 (by decide), hre5 .x1 (by decide), hre4 .x1 (by decide), hre3 .x1 (by decide), hre2 .x1 (by decide), hx1_e1, show rdW e0 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hme0]]; exact hinv_u1.hsv0
      · rw [hre7 .x8 (by decide), hre6 .x8 (by decide), hre5 .x8 (by decide), hre4 .x8 (by decide), hre3 .x8 (by decide), hx8_e2, show rdW e1 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hme1, hme0]]; exact hinv_u1.hsv1
      · rw [hx9_s8, show rdW e6 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hme6, hme5, hme4, hme3, hme2, hme1, hme0]]; exact hinv_u1.hsv2
      · rw [hre7 .x18 (by decide), hre6 .x18 (by decide), hre5 .x18 (by decide), hre4 .x18 (by decide), hx18_e3, show rdW e2 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hme2, hme1, hme0]]; exact hinv_u1.hsv3
      · rw [hre7 .x19 (by decide), hre6 .x19 (by decide), hre5 .x19 (by decide), hx19_e4, show rdW e3 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hme3, hme2, hme1, hme0]]; exact hinv_u1.hsv4
      · rw [hre7 .x20 (by decide), hre6 .x20 (by decide), hx20_e5, show rdW e4 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hme4, hme3, hme2, hme1, hme0]]; exact hinv_u1.hsv5
      · rw [hre7 .x21 (by decide), hx21_e6, show rdW e5 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hme5, hme4, hme3, hme2, hme1, hme0]]; exact hinv_u1.hsv6
      · exact (hre7 .x22 (by decide)).trans ((hre6 .x22 (by decide)).trans ((hre5 .x22 (by decide)).trans ((hre4 .x22 (by decide)).trans ((hre3 .x22 (by decide)).trans ((hre2 .x22 (by decide)).trans ((hre1 .x22 (by decide)).trans ((hre0 .x22 (by decide)).trans (hinv_u1.hhi .x22 ⟨Or.inr (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩))))))))
      · exact (hre7 .x23 (by decide)).trans ((hre6 .x23 (by decide)).trans ((hre5 .x23 (by decide)).trans ((hre4 .x23 (by decide)).trans ((hre3 .x23 (by decide)).trans ((hre2 .x23 (by decide)).trans ((hre1 .x23 (by decide)).trans ((hre0 .x23 (by decide)).trans (hinv_u1.hhi .x23 ⟨Or.inr (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩))))))))
      · exact (hre7 .x24 (by decide)).trans ((hre6 .x24 (by decide)).trans ((hre5 .x24 (by decide)).trans ((hre4 .x24 (by decide)).trans ((hre3 .x24 (by decide)).trans ((hre2 .x24 (by decide)).trans ((hre1 .x24 (by decide)).trans ((hre0 .x24 (by decide)).trans (hinv_u1.hhi .x24 ⟨Or.inr (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩))))))))
      · exact (hre7 .x25 (by decide)).trans ((hre6 .x25 (by decide)).trans ((hre5 .x25 (by decide)).trans ((hre4 .x25 (by decide)).trans ((hre3 .x25 (by decide)).trans ((hre2 .x25 (by decide)).trans ((hre1 .x25 (by decide)).trans ((hre0 .x25 (by decide)).trans (hinv_u1.hhi .x25 ⟨Or.inr (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩))))))))
      · exact (hre7 .x26 (by decide)).trans ((hre6 .x26 (by decide)).trans ((hre5 .x26 (by decide)).trans ((hre4 .x26 (by decide)).trans ((hre3 .x26 (by decide)).trans ((hre2 .x26 (by decide)).trans ((hre1 .x26 (by decide)).trans ((hre0 .x26 (by decide)).trans (hinv_u1.hhi .x26 ⟨Or.inr (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩))))))))
      · exact (hre7 .x27 (by decide)).trans ((hre6 .x27 (by decide)).trans ((hre5 .x27 (by decide)).trans ((hre4 .x27 (by decide)).trans ((hre3 .x27 (by decide)).trans ((hre2 .x27 (by decide)).trans ((hre1 .x27 (by decide)).trans ((hre0 .x27 (by decide)).trans (hinv_u1.hhi .x27 ⟨Or.inr (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩))))))))
  · intro i hi j hj
    refine getS_congr_ptr fun w hw => ?_
    have hidx : (i * k_out + j) * c.L_Z + w < k_out * k_out * c.L_Z := by
      have h1 : (i + 1) * k_out ≤ k_out * k_out := Nat.mul_le_mul_right k_out hi; rw [Nat.succ_mul] at h1
      have h2 : (i * k_out + j + 1) * c.L_Z ≤ k_out * k_out * c.L_Z := Nat.mul_le_mul_right c.L_Z (by omega)
      rw [Nat.succ_mul] at h2; omega
    rw [show rdW s8 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hm_s8_u1],
        hmem_u1.rdW_eq (by have := ctx.hm.hz.lt_pow64; omega) (by rcases ctx.hm.hdisj_yk_z with hd | hd <;> [right; left] <;> omega)]
    unfold rdW MachineState.getMem; rw [hm6_7]
  · intro i hi j hj
    rw [show getS s8 _ c.L_out = getS u1 _ c.L_out from getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_s8_u1],
        hmat_u1 i hi j hj]
    split_ifs
    · exact getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm6_7]
    · rfl

-- =====================================================================
-- Section 6: Master Single-Call `primalCompressJalr_spec` & Yukon Bridge
-- =====================================================================

/-- Pure reference output value of Stage 2 + Stage 3 (`R_use[i]`):
`R[i] = Nat.sqrt (D[a + i] * 2^(64 * shiftQ))`, optionally floored by `tau`. -/
def primalRefR (c : PrimalCompressCfg) (m : PrimalCompressMem) (s0 : State) (i : Nat) : Nat :=
  let r := Nat.sqrt (getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * (i * c.L_D)) c.L_D * 2 ^ (64 * c.shiftQ))
  if c.enable_floor = 1 then max r (getU s0 m.tau_ptr c.L_r) else r

/-- Pure reference max diagonal `M` across `0 ≤ i < k_out`. -/
def primalRefM (c : PrimalCompressCfg) (m : PrimalCompressMem) (s0 : State) (k_out : Nat) : Nat :=
  (Finset.range k_out).sup (primalRefR c m s0)

/-- Pure reference scaled diagonal `d_tilde[i]`. -/
def primalRefD (c : PrimalCompressCfg) (m : PrimalCompressMem) (s0 : State) (k_out i : Nat) : Int :=
  (diagScaleRef (getU s0 m.h_ptr c.L_r) (primalRefM c m s0 k_out) c.L_res (primalRefR c m s0 i) : Int)

/-- Pure reference low-precision `U_lo[i, j]` (`enable_ulo = 0` aliases `MU`; `1` rounds by `w_hi - w_lo`). -/
def primalRefULo (c : PrimalCompressCfg) (m : PrimalCompressMem) (s0 : State) (i j : Nat) : Int :=
  let hi := getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n c.a + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi
  if c.enable_ulo = 0 then hi else roundShiftWords hi (c.w_hi - c.w_lo)

theorem sup_eq_of_le_and_mem {k M : Nat} {f : Nat → Nat}
    (hle : ∀ i < k, f i ≤ M) (hex : ∃ i₀ < k, M = f i₀) :
    M = (Finset.range k).sup f := by
  obtain ⟨i₀, hi₀, hM⟩ := hex
  exact le_antisymm (hM ▸ Finset.le_sup (Finset.mem_range.mpr hi₀))
    (Finset.sup_le fun i hi => hle i (Finset.mem_range.mp hi))

/-- **Master Relocatable Single-Call Spec for `primalCompressJalrCode` (`1,245` instrs):**
Executes `[optional prefixSelect] → diagIsqrt → [optional diagFloorMax / zero-copy max] →
diagScale → [optional dualPrepULoStrided] → compRoundTriStrided → formatYukonInput` in ONE
`JALR x0, ra, 0` call on zero-copy strided window `[a, a + k)` of host `(D_base, MU_base)`.
Returns `a0 = k_out`, preserves `IsFullCalleeSaved` (`sp + all 13 IsCalleeSaved`), frames
memory via `MemExcept s0 sf (m.ModRange c)` (host `D_base`, `MU_base` 100% read-only), and
populates BOTH `z_buf` (exact `compRoundZRef`) AND `yukon_in_ptr` (`Challenge.lean` format)! -/
theorem primalCompressJalr_spec {regions : MemoryRegions} {image : Image}
    {base : Nat} {c : PrimalCompressCfg} {m : PrimalCompressMem} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base primalCompressBundleCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + primalCompressBundleCode.length) < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hDpos : c.enable_trim = 1 → ∀ i < c.k, 0 < getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * (i * c.L_D)) c.L_D)
    (hM_pos : let logs := fun i => intLog2BinSq (getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * (i * c.L_D)) c.L_D) 24
              let k_out := primalWindowRank c.k (prefixSelectRef logs c.k) c.enable_trim
              0 < primalRefM c m s0 k_out)
    (hscale_fit : let logs := fun i => intLog2BinSq (getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * (i * c.L_D)) c.L_D) 24
                  let k_out := primalWindowRank c.k (prefixSelectRef logs c.k) c.enable_trim
                  ∀ i < k_out, diagScaleRef (getU s0 m.h_ptr c.L_r) (primalRefM c m s0 k_out) c.L_res (primalRefR c m s0 i) < 2 ^ (64 * c.L_u0 - 1))
    (hulo_fit : let logs := fun i => intLog2BinSq (getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * (i * c.L_D)) c.L_D) 24
                let k_out := primalWindowRank c.k (prefixSelectRef logs c.k) c.enable_trim
                c.enable_ulo = 1 → ∀ i < k_out, ∀ j < k_out, i < j →
                  let val := roundShiftWords (getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n c.a + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi) (c.w_hi - c.w_lo);
                  -(2 ^ (64 * c.L_mu_lo - 1) : Int) ≤ val ∧ val < (2 ^ (64 * c.L_mu_lo - 1) : Int))
    (hcr_fit : let logs := fun i => intLog2BinSq (getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * (i * c.L_D)) c.L_D) 24
               let k_out := primalWindowRank c.k (prefixSelectRef logs c.k) c.enable_trim
               CompRoundFit (c.crCfg k_out).base
                 (primalRefD c m s0 k_out)
                 (fun i j => getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n c.a + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi)
                 (primalRefULo c m s0)) :
    let logs := fun i => intLog2BinSq (getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * (i * c.L_D)) c.L_D) 24
    let k_out := primalWindowRank c.k (prefixSelectRef logs c.k) c.enable_trim
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (primalCompressJalrCyc c k_out) (primalCompressJalrCyc c k_out) ∧
      sf.pc = retPC ∧
      sf.getReg .x10 = BitVec.ofNat 64 k_out ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      1 ≤ k_out ∧ k_out ≤ c.k ∧
      (c.enable_trim = 1 → ∀ j, 1 ≤ j → j ≤ c.k → prefixLogSum logs k_out * j ≤ prefixLogSum logs j * k_out) ∧
      (∀ i < k_out, ∀ j < k_out,
        getS sf (m.z_buf + 8 * ((i * k_out + j) * c.L_Z)) c.L_Z =
          compRoundZRef (c.crCfg k_out).base (primalRefD c m s0 k_out)
            (fun r col => getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n c.a + 8 * ((r * c.n + col) * c.L_mu_hi)) c.L_mu_hi)
            (primalRefULo c m s0) i j) ∧
      rdW sf m.yukon_in_ptr = BitVec.ofNat 64 k_out ∧
      (∀ i < k_out, ∀ j < k_out,
        getS sf (yukonOutEntry m.yukon_in_ptr k_out c.L_out i j) c.L_out =
          if i ≤ j then getS sf (yukonZEntry m.z_buf k_out c.L_Z i j) c.L_Z else 0) := by
  dsimp only
  set logs := fun i => intLog2BinSq (getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * (i * c.L_D)) c.L_D) 24
  set k_out := primalWindowRank c.k (prefixSelectRef logs c.k) c.enable_trim
  have ctx : PMCtx regions image base c m s0 :=
    ⟨hslice, hc, hm, hdesc, by rw [primalCompressBundleCode_length] at hbase; exact hbase⟩
  obtain ⟨s1, r0, hp1, hinv1, hs3_1⟩ := pm_prologue_spec ctx hpc hx10
  obtain ⟨s2, r1, hp2, _, hinv2, hk1, hkt, hs2_2, hs3_2, htrim_opt⟩ := pm_stage1_trim_spec ctx hinv1 hp1 hs3_1 hDpos
  obtain ⟨s3, r2, hp3, hinv3, hs2_3, hr_3⟩ := pm_stage2_isqrt_spec ctx hinv2 hk1 hkt hp2 hs2_2 hs3_2
  obtain ⟨s4, r_use, m_use, r3, hp4, hinv4, hs2_4, hs3_4, hs5_4, hrok, hmok, hdr, hdm, hwr, hwm, hr_4, hle_4, hex_4⟩ :=
    pm_stage3_floor_spec ctx hinv3 hk1 hkt hp3 hs2_3
  have hr4_ref : ∀ i < k_out, getU s4 (r_use + 8 * (i * c.L_r)) c.L_r = primalRefR c m s0 i := fun i hi => by
    rw [hr_4 i hi, hr_3 i hi]; rfl
  have hM4_ref : getU s4 m_use c.L_r = primalRefM c m s0 k_out :=
    sup_eq_of_le_and_mem (fun i hi => by rw [← hr4_ref i hi]; exact hle_4 i hi)
      (by obtain ⟨i₀, hi₀, heq⟩ := hex_4; exact ⟨i₀, hi₀, by rw [heq, hr4_ref i₀ hi₀]⟩)
  obtain ⟨s5, r4, hp5, hinv5, hs2_5, hd_5⟩ :=
    pm_stage4_scale_spec ctx hinv4 hk1 hkt hp4 hs2_4 hs3_4 hs5_4 hrok hmok hdr hdm hwr hwm
      (by rw [hM4_ref]; exact hM_pos) (fun i hi => by rw [hM4_ref, hr4_ref i hi]; exact hscale_fit i hi)
  have hd5_ref : ∀ i < k_out, getS s5 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0 = primalRefD c m s0 k_out i := fun i hi => by
    rw [hd_5 i hi, hM4_ref, hr4_ref i hi]; rfl
  obtain ⟨s6, r5, hp6, hinv6, hs2_6, hs3_6, hs5_6, hd_6, hulo_6⟩ :=
    pm_stage5_ulo_spec ctx hinv5 hk1 hkt hp5 hs2_5 hulo_fit
  have hd6_ref : ∀ i < k_out, getS s6 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0 = primalRefD c m s0 k_out i := fun i hi =>
    (hd_6 i hi).trans (hd5_ref i hi)
  have hulo6_ref : ∀ i < k_out, ∀ j < k_out, i < j →
      getS s6 ((if c.enable_ulo = 0 then muSubPtr m.MU_base c.L_mu_hi c.n c.a else m.u_lo_buf) +
        8 * ((i * (if c.enable_ulo = 0 then c.n else k_out) + j) * c.L_mu_lo)) c.L_mu_lo =
      primalRefULo c m s0 i j := fun i hi j hj hij => hulo_6 i hi j hj hij
  have hfit_s6 := compRoundFit_congr hd6_ref (fun _ _ _ _ => rfl) hulo6_ref hcr_fit
  obtain ⟨s7, r6, hp7, hinv7, hs2_7, hz_7⟩ := pm_stage6_compround_spec ctx hinv6 hk1 hkt hp6 hs2_6 hs3_6 hs5_6 hfit_s6
  obtain ⟨s8, r7, hp8, hx10_8, hfull_8, hmod_8, hz_8, hhdr_8, hmat_8⟩ := pm_stage7_yukon_epi_spec ctx hinv7 hk1 hkt hp7 hs2_7
  have r_core := ((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7
  obtain ⟨sf, r_tot, hpf, hmf, hrf, hfull_f, hmod_f⟩ :=
    jalrWrap_spec ctx.sl_drv r_core (by rw [primalCompressCore_length]; exact hp8)
      ((hfull_8 .x1 (Or.inr (Or.inl rfl))).trans hra) halign hfull_8 hmod_8
  have hcyc_trim : c.k * (555 + 6 * c.L_D) ≤ c.k * (605 + 6 * c.L_D) := Nat.mul_le_mul_left c.k (by omega)
  refine ⟨sf, r_tot.mono (by unfold primalCompressJalrCyc; dsimp only [k_out, logs]; omega) (by unfold primalCompressJalrCyc; dsimp only [k_out, logs]; omega),
    hpf, (hrf .x10).trans hx10_8, hfull_f, hmod_f, hk1, hkt, htrim_opt, ?_,
    (by unfold rdW MachineState.getMem; rw [hmf] : rdW sf _ = rdW s8 _).trans hhdr_8, ?_⟩
  · intro i hi j hj
    rw [show getS sf _ c.L_Z = getS s8 _ c.L_Z from getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf],
        hz_8 i hi j hj, hz_7 i hi j hj]
    unfold compRoundZRef; dsimp only [PrimalCompressCfg.crCfg]
    dsimp only [k_out, logs] at hd6_ref hulo6_ref hi ⊢
    exact congrArg (fun p => p.1 j)
      (compRoundRowAux_congr (s := _)
        (uHi₁ := fun r col => getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n c.a + 8 * ((r * c.n + col) * c.L_mu_hi)) c.L_mu_hi)
        hd6_ref (fun _ _ _ _ => rfl) hulo6_ref hi le_rfl)
  · intro i hi j hj
    rw [show getS sf (yukonOutEntry _ _ _ _ _) c.L_out = getS s8 (yukonOutEntry _ _ _ _ _) c.L_out from getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf],
        hmat_8 i hi j hj]
    split_ifs
    · unfold yukonZEntry
      exact (hz_8 i hi j hj).symm.trans (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]).symm
    · rfl

/-- **Yukon `Challenge.lean` Exact Payload Bridge for `primalCompressJalrCode`:**
Whenever `c.L_out = HermiteSVP.inputLimbs p` (`c.k ≤ p ≤ 1024`), the output buffer at
`m.yukon_in_ptr` written by `primalCompressJalr_spec` matches `HermiteSVP.dimensionInputWord p Z_basis`
word-for-word, satisfies `HermiteSVP.RiscvDimensionInput p Z_basis`, and directly invokes ANY
`HermiteSVP.RiscvPrefixCertificate`! -/
theorem primalCompressJalr_yukon_bridge {p k_out L_Z z_buf yukon_in_ptr : Nat} {sf : State}
    (hk_pos : 0 < k_out) (_hkp : k_out ≤ p) (_hp : p ≤ 1024)
    (_hLZ_pos : 1 ≤ L_Z) (_hLZ_le : L_Z ≤ HermiteSVP.inputLimbs p)
    (hhdr : rdW sf yukon_in_ptr = BitVec.ofNat 64 k_out)
    (hmat : ∀ i < k_out, ∀ j < k_out,
      getS sf (yukonOutEntry yukon_in_ptr k_out (HermiteSVP.inputLimbs p) i j) (HermiteSVP.inputLimbs p) =
        if i ≤ j then getS sf (yukonZEntry z_buf k_out L_Z i j) L_Z else 0)
    (hdiag : ∀ i : Fin k_out, getS sf (yukonZEntry z_buf k_out L_Z i.val i.val) L_Z ≠ 0)
    (hfit : ∀ i j : Fin k_out, i.val ≤ j.val →
      (getS sf (yukonZEntry z_buf k_out L_Z i.val j.val) L_Z).natAbs < 2 ^ HermiteSVP.riscvDimensionEntryBits p) :
    let L_out := HermiteSVP.inputLimbs p
    let Z_basis := upperTriBasisOfMem sf z_buf k_out L_Z
    Z_basis.IsUpperTriangular ∧
    HermiteSVP.RiscvDimensionInput p Z_basis ∧
    (∀ idx < 1 + k_out * k_out * L_out,
      rdW sf (yukon_in_ptr + 8 * idx) = HermiteSVP.dimensionInputWord p Z_basis idx) ∧
    (∀ i j : Fin k_out,
      HermiteSVP.decodeSigned L_out
        (fun w => rdW sf (yukonOutEntry yukon_in_ptr k_out L_out i.val j.val + 8 * w)) = Z_basis i j) := by
  intro L_out Z_basis
  have hLout_pos : 0 < L_out := inputLimbs_pos p
  have hgetS_Z : ∀ i j : Fin k_out,
      getS sf (yukonOutEntry yukon_in_ptr k_out L_out i.val j.val) L_out = Z_basis i j := fun i j =>
    hmat i.val i.isLt j.val j.isLt
  refine ⟨upperTriBasisOfMem_isUpperTriangular sf z_buf k_out L_Z,
    upperTriBasisOfMem_riscvDimensionInput hdiag hfit, ?_,
    fun i j => (decodeSigned_eq_getS sf L_out (yukonOutEntry yukon_in_ptr k_out L_out i.val j.val)).trans (hgetS_Z i j)⟩
  intro idx hidx
  cases idx with
  | zero => rw [Nat.mul_zero, Nat.add_zero]; exact hhdr
  | succ m =>
    have hm_lt : m < k_out * k_out * L_out := by omega
    set entry := m / L_out; set w := m % L_out
    have hw_lt : w < L_out := Nat.mod_lt m hLout_pos
    have hentry_lt : entry < k_out * k_out := (Nat.div_lt_iff_lt_mul hLout_pos).mpr hm_lt
    set i := entry / k_out; set j := entry % k_out
    have hj_lt : j < k_out := Nat.mod_lt entry hk_pos
    have hi_lt : i < k_out := (Nat.div_lt_iff_lt_mul hk_pos).mpr hentry_lt
    have hentry_eq : i * k_out + j = entry := by rw [Nat.mul_comm i k_out]; exact Nat.div_add_mod entry k_out
    have hm_eq : (i * k_out + j) * L_out + w = m := by rw [hentry_eq, Nat.mul_comm entry L_out]; exact Nat.div_add_mod m L_out
    have haddr_eq : yukon_in_ptr + 8 * (m + 1) = yukonOutEntry yukon_in_ptr k_out L_out i j + 8 * w := by
      unfold yukonOutEntry; omega
    rw [haddr_eq, rdW_eq_signedLimb_of_getS hLout_pos (hgetS_Z ⟨i, hi_lt⟩ ⟨j, hj_lt⟩) w hw_lt]
    unfold HermiteSVP.dimensionInputWord; dsimp only
    rw [dite_eq_left ⟨hi_lt, hj_lt⟩]

end Compressor.Adapters
