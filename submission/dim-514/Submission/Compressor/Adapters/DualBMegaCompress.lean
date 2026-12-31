import Submission.Compressor.Adapters.DualBMegaCore

/-!
# Dual Mode B Single-Call `JALR` Compression Pipeline (`Compressor.Adapters.DualBMegaCompress`)

Completes **Stages 4–7** and the master specification `dualBCompressJalr_spec` of the
relocatable, zero-stack, `IsFullCalleeSaved`-preserving Dual Mode B single-call `JALR`
compressor (`dualBCompressJalrCode`, `174` instrs; `dualBCompressBundleCode`, `1,504` instrs):
- **Stage 4 (`db_stage4_ext_scale_spec`, `77..102`):** `dualFindExtremum(findMin=1)` +
  `dualScalePrep(modeB=1)` producing reversed reciprocal scales `d_buf[i]`, preserving `T_buf` & `U_buf`.
- **Stage 5 (`db_stage5_ulo_spec`, `103..123`):** optional `dualPrepULoStridedCode` on dense `T_buf`.
- **Stage 6 (`db_stage6_compround_spec`, `124..156`):** `compRoundTriStridedCode` (`stride = k_out`)
  producing compressed `Z'` in `z_buf`, preserving `U_buf`.
- **Stage 7 (`db_stage7_yukon_epi_spec`, `157..172`):** `formatYukonInputCode` + epilogue returning
  `a0 = k_out`, `a1 = s0_rel`, preserving `sp + all 13 IsCalleeSaved` and `U_buf`.
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal Compressor.Dual
open Matrix

-- =====================================================================
-- Section 1: Stage 4 (`dualFindExtremum(1)` + `dualScalePrep(modeB=1)`)
-- =====================================================================

private theorem db_alignToDword_ofNat {a : Nat} (_ha : a < 2 ^ 64) :
    alignToDword (BitVec.ofNat 64 a) = BitVec.ofNat 64 ((a / 8) * 8) := by
  unfold alignToDword
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
      BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · have ht7 : Nat.testBit 7 i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    rw [ht7, Bool.not_true, Bool.and_false, Nat.testBit_eq_decide_div_mod_eq]
    have hmul : ((a / 8) * 8) / 2 ^ i % 2 = 0 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    exact (decide_eq_false (by omega)).symm
  · have ht7 : Nat.testBit 7 i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 8 ≤ 2 ^ i := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt (by omega)]; decide
    rw [ht7, Bool.not_false, Bool.and_true,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 8 * 2 ^ (i - 3) := by
      rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, show 3 + (i - 3) = i by omega]
    have hd1 : a / 2 ^ i = (a / 8) / 2 ^ (i - 3) := by rw [hpow, Nat.div_div_eq_div_mul]
    have hd2 : ((a / 8) * 8) / 2 ^ i = (a / 8) / 2 ^ (i - 3) := by
      rw [hpow, Nat.mul_comm (a / 8) 8, Nat.mul_div_mul_left _ _ (by decide : 0 < 8)]
    rw [hd1, hd2]

/-- If `MemExcept s s' P` never touches `U_ptr`'s 8-byte dword array, `readUnitUpperH16Mat` is preserved. -/
theorem readUnitUpperH16Mat_eq_of_memExcept {regions : MemoryRegions} {image : Image}
    {U_ptr k_max k_out : Nat} {wr : Bool} {s s' : State} {P : Nat → Prop}
    (hU : HalfBufOk regions image U_ptr (colUpperCount k_max) wr)
    (hkt : k_out ≤ k_max) (hm : MemExcept s s' P)
    (hdisj : ∀ dw, dw < halfWordsFor (colUpperCount k_max) → ¬P (U_ptr + 8 * dw)) :
    readUnitUpperH16Mat s' U_ptr k_out = readUnitUpperH16Mat s U_ptr k_out := by
  ext i j; unfold readUnitUpperH16Mat; simp only [Matrix.of_apply]; split_ifs
  · rfl
  · rename_i hne hlt
    have hidx : colUpperIdx i.val j.val < colUpperCount k_max :=
      lt_of_lt_of_le (colUpperIdx_lt hlt j.isLt) (colUpperCount_mono hkt)
    have hlt64 := hU.lt_pow64
    have hdw_align : ((U_ptr + 2 * colUpperIdx i.val j.val) / 8) * 8 = U_ptr + 8 * (colUpperIdx i.val j.val / 4) := by
      have := hU.1; omega
    have hdw_lt : colUpperIdx i.val j.val / 4 < halfWordsFor (colUpperCount k_max) := by
      unfold halfWordsFor; omega
    have ha64 : U_ptr + 2 * colUpperIdx i.val j.val < 2 ^ 64 := by
      unfold halfWordsFor at hlt64; omega
    have hdw_eq : rdW s' (((U_ptr + 2 * colUpperIdx i.val j.val) / 8) * 8) =
        rdW s (((U_ptr + 2 * colUpperIdx i.val j.val) / 8) * 8) := by
      rw [hdw_align]; exact hm.rdW_eq (by omega) (hdisj _ hdw_lt)
    unfold getH16 rdH MachineState.getHalfword
    rw [db_alignToDword_ofNat ha64]
    exact congrArg (fun w => (extractHalfword w (byteOffset (BitVec.ofNat 64 (U_ptr + 2 * colUpperIdx i.val j.val)) / 2)).toInt) hdw_eq
  · rfl

private theorem db_stage4_scale_ok {regions image base c m s0 s0_rel best}
    (ctx : DBCtx regions image base c m s0) (hs0_lt : s0_rel < c.k) (hbest : best < c.k - s0_rel) :
    let k_out := c.k - s0_rel
    let d_use := if c.enable_cap = 0 then dSubPtr m.D_base c.L_D (c.a + s0_rel) else m.d_cap_buf
    let sm : ScaleMem := { desc_ptr := m.subDescPtr, D_ptr := d_use, d_ref_ptr := d_use + 8 * c.L_D * best, H_ptr := m.H_ptr, d_out_ptr := m.d_buf, scratch_ptr := m.subScrPtr }
    sm.Ok regions (maskImage image (base + dbOffScale) dualScalePrepCode.length) (c.scaleCfg k_out) := by
  dsimp only; set k_out := c.k - s0_rel; set a_act := c.a + s0_rel
  set d_use := if c.enable_cap = 0 then dSubPtr m.D_base c.L_D a_act else m.d_cap_buf
  set sc := c.scaleCfg k_out
  have ⟨hsd, _, hscr⟩ := ctx.work_sub_ok
  have hscr_le : sc.scratchWords ≤ c.subScratchWords := le_trans (le_max_left _ _) (le_max_right _ _)
  have hkd_le : k_out * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right c.L_D (by omega)
  have hku0_le : k_out * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 (by omega)
  have hbest_le : (best + 1) * c.L_D ≤ k_out * c.L_D := Nat.mul_le_mul_right c.L_D hbest
  rw [Nat.succ_mul] at hbest_le
  have hD_buf : BufOk regions (maskImage image (base + dbOffScale) dualScalePrepCode.length) d_use (k_out * c.L_D) false := by
    rcases ctx.hc.hcap_flag with hc0 | hc1
    · dsimp only [d_use]; simp only [hc0, ↓reduceIte]; exact dSub_trim_buf ctx.hm.hD ctx.hc.hak_le_n hs0_lt
    · dsimp only [d_use]; simp only [hc1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; exact (ctx.hm.hdcap hc1).toRead.sub (off := 0) (by omega)
  have href_buf : BufOk regions (maskImage image (base + dbOffScale) dualScalePrepCode.length) (d_use + 8 * c.L_D * best) c.L_D false := by
    rw [show d_use + 8 * c.L_D * best = d_use + 8 * (best * c.L_D) by ring]; exact hD_buf.sub (by omega)
  have hpos_du : 0 < k_out * c.L_u0 := Nat.mul_pos (by omega) (by unfold DualBCompressCfg.L_u0; have := ctx.hc.hLZ_pos; omega)
  have hpos_kd : 0 < k_out * c.L_D := Nat.mul_pos (by omega) ctx.hc.hLD_pos
  have hpos_scr : 0 < sc.scratchWords := by unfold ScaleCfg.scratchWords; omega
  have hkd_n : (a_act + k_out) * c.L_D ≤ c.n * c.L_D := Nat.mul_le_mul_right c.L_D (by have := ctx.hc.hak_le_n; omega)
  have hdisj_oD : m.d_buf + 8 * (k_out * c.L_u0) ≤ d_use ∨ d_use + 8 * (k_out * c.L_D) ≤ m.d_buf := by
    rcases ctx.hc.hcap_flag with hc0 | hc1
    · dsimp only [d_use]; simp only [hc0, ↓reduceIte]; by_contra h; push Not at h; unfold dSubPtr at h
      have h1' : InRange (max m.d_buf (dSubPtr m.D_base c.L_D a_act)) m.D_base (m.D_base + 8 * (c.n * c.L_D)) := by unfold dSubPtr InRange; rw [Nat.add_mul] at hkd_n; omega
      exact ctx.hm.hro_D _ h1' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold dSubPtr; omega, by unfold dSubPtr; omega⟩))))))
    · dsimp only [d_use]; simp only [hc1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      rcases ctx.hm.hdisj_dcap_d hc1 with h | h <;> [right; left] <;> omega
  have hdisj_sD : m.subScrPtr + 8 * sc.scratchWords ≤ d_use ∨ d_use + 8 * (k_out * c.L_D) ≤ m.subScrPtr := by
    rcases ctx.hc.hcap_flag with hc0 | hc1
    · dsimp only [d_use]; simp only [hc0, ↓reduceIte]; by_contra h; push Not at h; unfold dSubPtr at h
      have h1' : InRange (max m.subScrPtr (dSubPtr m.D_base c.L_D a_act)) m.D_base (m.D_base + 8 * (c.n * c.L_D)) := by unfold dSubPtr InRange; rw [Nat.add_mul] at hkd_n; omega
      exact ctx.hm.hro_D _ h1' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold DualBCompressMem.subScrPtr at h ⊢; unfold dSubPtr; omega, by unfold DualBCompressMem.subScrPtr at h ⊢; unfold dSubPtr DualBCompressCfg.workWords; omega⟩)))))))))
    · dsimp only [d_use]; simp only [hc1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      rcases ctx.hm.hdisj_dcap_w hc1 with h | h <;> [right; left] <;> unfold DualBCompressMem.subScrPtr at * <;> (try unfold DualBCompressCfg.workWords at h) <;> omega
  have hku0_le' : k_out * (c.L_Z + c.L_res) ≤ c.k * (c.L_Z + c.L_res) := hku0_le
  have hpos_du' : 0 < k_out * (c.L_Z + c.L_res) := hpos_du
  have hsd_m : BufOk regions (maskImage image (base + dbOffScale) dualScalePrepCode.length) m.subDescPtr 11 false :=
    hsd.toRead.sub (off := 0) (n := 11) (by decide)
  have hd_m : BufOk regions (maskImage image (base + dbOffScale) dualScalePrepCode.length) m.d_buf (k_out * sc.L_u0) true :=
    ctx.hm.hd.sub (off := 0) (by dsimp only [sc, DualBCompressCfg.scaleCfg, ScaleCfg.L_u0]; unfold DualBCompressCfg.L_u0; omega)
  have hscr_m : BufOk regions (maskImage image (base + dbOffScale) dualScalePrepCode.length) m.subScrPtr sc.scratchWords true :=
    hscr.sub (off := 0) (by omega)
  refine ⟨hsd_m, hD_buf, href_buf, ctx.hm.hH, hd_m, hscr_m, ?_, ?_, hdisj_oD, hdisj_sD, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [sc, DualBCompressCfg.scaleCfg, ScaleCfg.L_u0]
    rcases ctx.hm.hdisj_d_w with h | h <;> [left; right] <;> unfold DualBCompressMem.subDescPtr at * <;> (try unfold DualBCompressCfg.workWords at h) <;> (try unfold DualBCompressCfg.L_u0 at h) <;> omega
  · right; dsimp only; unfold DualBCompressMem.subDescPtr DualBCompressMem.subScrPtr; omega
  · have : 8 * c.L_D * best = 8 * (best * c.L_D) := by ring
    dsimp only [sc, DualBCompressCfg.scaleCfg, ScaleCfg.L_u0] at hdisj_oD ⊢
    unfold DualBCompressCfg.L_u0 at hdisj_oD
    rcases hdisj_oD with h | h <;> [left; right] <;> omega
  · have : 8 * c.L_D * best = 8 * (best * c.L_D) := by ring
    dsimp only [sc, DualBCompressCfg.scaleCfg] at hdisj_sD ⊢
    rcases hdisj_sD with h | h <;> [left; right] <;> omega
  · dsimp only [sc, DualBCompressCfg.scaleCfg, ScaleCfg.L_u0]
    by_contra h; push Not at h
    exact ctx.hm.hro_H (max m.d_buf m.H_ptr) ⟨by have := ctx.hc.hLZ_pos; omega, by have := ctx.hc.hLZ_pos; omega⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by unfold DualBCompressCfg.L_u0; omega⟩))))))
  · dsimp only [sc, DualBCompressCfg.scaleCfg] at hscr_le hpos_scr ⊢
    by_contra h; push Not at h
    exact ctx.hm.hro_H (max m.subScrPtr m.H_ptr) ⟨by have := ctx.hc.hLZ_pos; omega, by have := ctx.hc.hLZ_pos; omega⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold DualBCompressMem.subScrPtr at h ⊢; omega, by unfold DualBCompressMem.subScrPtr at h; unfold DualBCompressMem.subScrPtr DualBCompressCfg.workWords; omega⟩)))))))))
  · dsimp only [sc, DualBCompressCfg.scaleCfg, ScaleCfg.L_u0] at hscr_le ⊢
    rcases ctx.hm.hdisj_d_w with h | h <;> [left; right] <;> unfold DualBCompressMem.subScrPtr at * <;> (try unfold DualBCompressCfg.workWords at h) <;> (try unfold DualBCompressCfg.L_u0 at h) <;> omega

private theorem db_stage4_ext_scale_spec {regions image base c m s0 s4 s0_rel}
    (ctx : DBCtx regions image base c m s0) (inv : DBInv c m s0 s4)
    (hs0_lt : s0_rel < c.k) (hpc : s4.pc = pcAt (base + 77))
    (hs2 : s4.getReg .x18 = BitVec.ofNat 64 (c.k - s0_rel))
    (hs3 : s4.getReg .x19 = BitVec.ofNat 64 s0_rel)
    (hs4 : s4.getReg .x20 = BitVec.ofNat 64 (if c.enable_cap = 0 then dSubPtr m.D_base c.L_D (c.a + s0_rel) else m.d_cap_buf))
    (hH_pos : 0 < getU s0 m.H_ptr c.L_Z) (hH_lt : getU s0 m.H_ptr c.L_Z < 2 ^ (64 * c.L_Z - 1))
    (hD_pos : ∀ i < c.k - s0_rel, 0 < getU s4 ((if c.enable_cap = 0 then dSubPtr m.D_base c.L_D (c.a + s0_rel) else m.d_cap_buf) + 8 * (i * c.L_D)) c.L_D) :
    let k_out := c.k - s0_rel
    let d_use := if c.enable_cap = 0 then dSubPtr m.D_base c.L_D (c.a + s0_rel) else m.d_cap_buf
    let d_min := (Finset.range k_out).inf' (Finset.nonempty_range_iff.mpr (by omega)) (fun i => getU s4 (d_use + 8 * (i * c.L_D)) c.L_D)
    ∃ s5 : State,
      GuardedRunsLe regions image s4 s5
        (26 + findExtremumCyc k_out c.L_D + scaleTotalCyc (c.scaleCfg k_out))
        (26 + findExtremumCyc k_out c.L_D + scaleTotalCyc (c.scaleCfg k_out)) ∧
      s5.pc = pcAt (base + 103) ∧ DBInv c m s0 s5 ∧
      s5.getReg .x18 = BitVec.ofNat 64 k_out ∧ s5.getReg .x19 = BitVec.ofNat 64 s0_rel ∧
      (∀ i < k_out, getS s5 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0 =
        ((getU s0 m.H_ptr c.L_Z * Nat.sqrt ((2 ^ (128 * c.w_sqrt) * d_min) / getU s4 (d_use + 8 * ((k_out - 1 - i) * c.L_D)) c.L_D) *
          2 ^ (64 * (c.L_res - c.w_sqrt)) : Nat) : Int)) ∧
      (∀ i j, i ≤ j → j < k_out → getS s5 (m.T_buf + 8 * ((i * k_out + j) * c.L_inv)) c.L_inv = getS s4 (m.T_buf + 8 * ((i * k_out + j) * c.L_inv)) c.L_inv) ∧
      readUnitUpperH16Mat s5 m.U_buf k_out = readUnitUpperH16Mat s4 m.U_buf k_out := by
  dsimp only; have hsl := ctx.sl_b4
  set k_out := c.k - s0_rel; set a_act := c.a + s0_rel
  set d_use := if c.enable_cap = 0 then dSubPtr m.D_base c.L_D a_act else m.d_cap_buf
  have hkt : k_out ≤ c.k := by omega
  have hpc0 : s4.pc = pcAt (base + 77 + 0) := hpc
  obtain ⟨t1, rt1, hp1, hm1, hx10_1, hr1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨t2, rt2, hp2, hm2, hx11_2, hr2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by decide)
  obtain ⟨t3, rt3, hp3, hm3, hx12_3, hr3⟩ := step_ld_word (i := 6) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 ctx.hm.hdesc (by decide) (by decide) ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0)) (by decide)
  obtain ⟨t4, rt4, hp4, hm4, hx13_4, hr4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 (by decide)
  rw [sext12_one] at hx13_4
  obtain ⟨t5, rt5, hp5, hm5, hx1_5, hr5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm5_4 : t5.mem = s4.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hsl_ext := ctx.sl_sub.2.2.2.2.2.1
  have hD_ext : BufOk regions (maskImage image (base + dbOffExt) dualFindExtremumCode.length) d_use (k_out * c.L_D) false := by
    have hkd_le : k_out * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right c.L_D hkt
    rcases ctx.hc.hcap_flag with hc0 | hc1
    · dsimp only [d_use]; simp only [hc0, ↓reduceIte]; exact dSub_trim_buf ctx.hm.hD ctx.hc.hak_le_n hs0_lt
    · dsimp only [d_use]; simp only [hc1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; exact (ctx.hm.hdcap hc1).toRead.sub (off := 0) (by omega)
  obtain ⟨u1, best, ru1_m, hpu1, hmu1, hcs_u1, hbest_lt, _, hx11_u1, _, hmin_u1⟩ :=
    dualFindExtremum_spec (ret := base + 82) (sliceAt_maskImage hsl_ext) hD_ext
      (by omega) (by have := ctx.hc.hak_le_n; have := ctx.hc.hn_bound; omega)
      ctx.hc.hLD_pos (by have := ctx.hc.hLD_bound; omega) (Or.inr rfl)
      (db_base_lt ctx.hbase (by decide)) hp5 (by rw [hx1_5])
      ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans (hx10_1.trans hs4)))))
      ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans (hx11_2.trans ((hr1 .x18 (by decide)).trans hs2)))))
      ((hr5 .x12 (by decide)).trans ((hr4 .x12 (by decide)).trans (hx12_3.trans ((by unfold rdW MachineState.getMem; rw [hm2, hm1] : rdW t2 _ = rdW s4 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hLD)))))
      ((hr5 .x13 (by decide)).trans hx13_4)
  obtain ⟨ru1, hfull_u1⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_ext dualFindExtremumCode_preservesSp ru1_m hcs_u1
  have hmu1_4 : u1.mem = s4.mem := hmu1.trans hm5_4
  have hinv_u1 := inv.preserve ctx (MemExcept.of_mem_eq hmu1_4 (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
    (fun r hr h1' _ _ _ _ => (hfull_u1 r hr).trans ((hr5 r h1').trans ((hr4 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.2.1).trans ((hr3 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.1).trans ((hr2 r (fullCalleeSaved_ne_temp hr).2.2.2.2.1).trans (hr1 r (fullCalleeSaved_ne_temp hr).2.2.2.1))))))
  have hpu1' : u1.pc = pcAt (base + 77 + 5) := by simpa only [Nat.add_assoc] using hpu1
  obtain ⟨q0, rq0, hpq0, hw0, hf0, hrq0, hinv0⟩ := db_sd_sub ctx hinv_u1 (dstIdx := 0) (fetch_of_slice hsl (k := 5) (by decide) hpu1') hpu1' (by decide)
  obtain ⟨q1, rq1, hpq1, hw1, _, hf1, hrq1, hinv1⟩ := db_copy_desc_to_sub ctx hinv0 hsl (off := 6) (srcIdx := 6) (dstIdx := 1) (fetch_of_slice hsl (k := 6) (by decide) hpq0) (fun u hu => fetch_of_slice hsl (k := 7) (by decide) hu) hpq0 (by decide) (by decide)
  obtain ⟨q2, rq2, hpq2, hw2, _, hf2, hrq2, hinv2⟩ := db_copy_desc_to_sub ctx hinv1 hsl (off := 8) (srcIdx := 7) (dstIdx := 2) (fetch_of_slice hsl (k := 8) (by decide) hpq1) (fun u hu => fetch_of_slice hsl (k := 9) (by decide) hu) hpq1 (by decide) (by decide)
  obtain ⟨q3, rq3, hpq3, hw3, _, hf3, hrq3, hinv3⟩ := db_copy_desc_to_sub ctx hinv2 hsl (off := 10) (srcIdx := 8) (dstIdx := 3) (fetch_of_slice hsl (k := 10) (by decide) hpq2) (fun u hu => fetch_of_slice hsl (k := 11) (by decide) hu) hpq2 (by decide) (by decide)
  obtain ⟨q4, rq4, hpq4, hw4, _, hf4, hrq4, hinv4⟩ := db_copy_desc_to_sub ctx hinv3 hsl (off := 12) (srcIdx := 9) (dstIdx := 4) (fetch_of_slice hsl (k := 12) (by decide) hpq3) (fun u hu => fetch_of_slice hsl (k := 13) (by decide) hu) hpq3 (by decide) (by decide)
  obtain ⟨q5a, rq5a, hpq5a, hmq5a, hx5_5a, hrq5a⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 14) (by decide) hpq4) hpq4 (by decide)
  rw [sext12_one] at hx5_5a
  have hinv5a := hinv4.preserve ctx (MemExcept.of_mem_eq hmq5a (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h) (fun r hr _ _ _ _ _ => hrq5a r (fullCalleeSaved_ne_temp hr).1)
  obtain ⟨q5, rq5b, hpq5, hw5, hf5, hrq5b, hinv5⟩ := db_sd_sub ctx hinv5a (dstIdx := 5) (fetch_of_slice hsl (k := 15) (by decide) (by simpa only [Nat.add_assoc] using hpq5a)) (by simpa only [Nat.add_assoc] using hpq5a) (by decide)
  obtain ⟨q6, rq6, hpq6, hw6, hf6, hrq6, hinv6⟩ := db_sd_sub ctx hinv5 (dstIdx := 6) (fetch_of_slice hsl (k := 16) (by decide) hpq5) hpq5 (by decide)
  obtain ⟨q7, rq7, hpq7, hw7, hf7, hrq7, hinv7⟩ := db_sd_sub ctx hinv6 (dstIdx := 7) (fetch_of_slice hsl (k := 17) (by decide) hpq6) hpq6 (by decide)
  obtain ⟨q8, rq8, hpq8, hw8, _, hf8, hrq8, hinv8⟩ := db_copy_desc_to_sub ctx hinv7 hsl (off := 18) (srcIdx := 18) (dstIdx := 8) (fetch_of_slice hsl (k := 18) (by decide) hpq7) (fun u hu => fetch_of_slice hsl (k := 19) (by decide) hu) hpq7 (by decide) (by decide)
  obtain ⟨q9, rq9, hpq9, hw9, _, hf9, hrq9, hinv9⟩ := db_copy_desc_to_sub ctx hinv8 hsl (off := 20) (srcIdx := 23) (dstIdx := 9) (fetch_of_slice hsl (k := 20) (by decide) hpq8) (fun u hu => fetch_of_slice hsl (k := 21) (by decide) hu) hpq8 (by decide) (by decide)
  obtain ⟨q10a, rq10a, hpq10a, hmq10a, hx5_10a, hrq10a⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 22) (by decide) hpq9) hpq9 (by decide)
  have hinv10a := hinv9.preserve ctx (MemExcept.of_mem_eq hmq10a (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h) (fun r hr _ _ _ _ _ => hrq10a r (fullCalleeSaved_ne_temp hr).1)
  obtain ⟨q10, rq10b, hpq10, hw10, hf10, hrq10b, hinv10⟩ := db_sd_sub ctx hinv10a (dstIdx := 10) (fetch_of_slice hsl (k := 23) (by decide) (by simpa only [Nat.add_assoc] using hpq10a)) (by simpa only [Nat.add_assoc] using hpq10a) (by decide)
  obtain ⟨q11, rq11, hpq11, hmq11, hx10_11, hrq11⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 24) (by decide) hpq10) hpq10 (by decide)
  obtain ⟨q12, rq12, hpq12, hmq12, hx1_12, hrq12⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 25) (by decide) hpq11) hpq11 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hinv12 := hinv10.preserve ctx (MemExcept.of_mem_eq (hmq12.trans hmq11) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h) (fun r hr h1' _ _ _ _ => (hrq12 r h1').trans (hrq11 r (fullCalleeSaved_ne_temp hr).2.2.2.1))
  let sc := c.scaleCfg k_out
  let sm : ScaleMem := { desc_ptr := m.subDescPtr, D_ptr := d_use, d_ref_ptr := d_use + 8 * c.L_D * best, H_ptr := m.H_ptr, d_out_ptr := m.d_buf, scratch_ptr := m.subScrPtr }
  have hsm_ok : sm.Ok regions (maskImage image (base + dbOffScale) dualScalePrepCode.length) sc :=
    db_stage4_scale_ok ctx hs0_lt hbest_lt
  have hlt64 := ctx.work_sub_ok.1.lt_pow64
  have hsm_desc : sm.DescMatches sc q12 := by
    have hmeq : ∀ a, rdW q12 a = rdW q10 a := fun a => by unfold rdW MachineState.getMem; rw [hmq12, hmq11]
    have hmeq10a : ∀ a, rdW q10a a = rdW q9 a := fun a => by unfold rdW MachineState.getMem; rw [hmq10a]
    have hmeq5a : ∀ a, rdW q5a a = rdW q4 a := fun a => by unfold rdW MachineState.getMem; rw [hmq5a]
    have hkeep_u1 : ∀ r, r = .x18 ∨ r = .x20 → u1.getReg r = s4.getReg r := fun r hr => by
      rcases hr with rfl | rfl <;> exact (hfull_u1 _ (Or.inr (by decide))).trans ((hr5 _ (by decide)).trans ((hr4 _ (by decide)).trans ((hr3 _ (by decide)).trans ((hr2 _ (by decide)).trans (hr1 _ (by decide))))))
    unfold ScaleMem.DescMatches; dsimp only [sc, sm, DualBCompressCfg.scaleCfg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hmeq5a, hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), hf1 _ (by omega) (by omega), show m.subDescPtr + 0 = m.subDescPtr + 8 * 0 by omega, hw0, hkeep_u1 .x18 (Or.inl rfl), hs2]
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hmeq5a, hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), show m.subDescPtr + 8 = m.subDescPtr + 8 * 1 by omega, hw1]; exact ctx.hdesc.hLD
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hmeq5a, hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), show m.subDescPtr + 16 = m.subDescPtr + 8 * 2 by omega, hw2]; exact ctx.hdesc.hLZ
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hmeq5a, hf4 _ (by omega) (by omega), show m.subDescPtr + 24 = m.subDescPtr + 8 * 3 by omega, hw3]; exact ctx.hdesc.hLres
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hmeq5a, show m.subDescPtr + 32 = m.subDescPtr + 8 * 4 by omega, hw4]; exact ctx.hdesc.hwsqrt
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), show m.subDescPtr + 40 = m.subDescPtr + 8 * 5 by omega, hw5, hx5_5a]
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), show m.subDescPtr + 48 = m.subDescPtr + 8 * 6 by omega, hw6, hrq5b .x20, hrq5a .x20 (by decide), hrq4 .x20 (by decide), hrq3 .x20 (by decide), hrq2 .x20 (by decide), hrq1 .x20 (by decide), hrq0 .x20, hkeep_u1 .x20 (Or.inr rfl), hs4]
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), show m.subDescPtr + 56 = m.subDescPtr + 8 * 7 by omega, hw7, hrq6 .x11, hrq5b .x11, hrq5a .x11 (by decide), hrq4 .x11 (by decide), hrq3 .x11 (by decide), hrq2 .x11 (by decide), hrq1 .x11 (by decide), hrq0 .x11, hx11_u1]
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, hf9 _ (by omega) (by omega), show m.subDescPtr + 64 = m.subDescPtr + 8 * 8 by omega, hw8]; exact ctx.hdesc.hH_ptr
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, show m.subDescPtr + 72 = m.subDescPtr + 8 * 9 by omega, hw9]; exact ctx.hdesc.hd_buf
    · rw [hmeq, show m.subDescPtr + 80 = m.subDescPtr + 8 * 10 by omega, hw10, hx5_10a, hinv9.hs1, da_sext12_256, bv64_add]
  have hmem_q12_s4 : MemOnlyIn s4 q12 m.subDescPtr (m.subDescPtr + 88) := fun a ha hd => by
    have hnw : ∀ j < 11, a ≠ m.subDescPtr + 8 * j := fun j hj heq => by omega
    rw [show rdW q12 a = rdW q10 a by unfold rdW MachineState.getMem; rw [hmq12, hmq11],
        hf10 a ha (hnw 10 (by decide)), show rdW q10a a = rdW q9 a by unfold rdW MachineState.getMem; rw [hmq10a],
        hf9 a ha (hnw 9 (by decide)), hf8 a ha (hnw 8 (by decide)), hf7 a ha (hnw 7 (by decide)),
        hf6 a ha (hnw 6 (by decide)), hf5 a ha (hnw 5 (by decide)), show rdW q5a a = rdW q4 a by unfold rdW MachineState.getMem; rw [hmq5a],
        hf4 a ha (hnw 4 (by decide)), hf3 a ha (hnw 3 (by decide)), hf2 a ha (hnw 2 (by decide)),
        hf1 a ha (hnw 1 (by decide)), hf0 a ha (hnw 0 (by decide))]
    unfold rdW MachineState.getMem; rw [hmu1_4]
  have hD_q12 : ∀ i < k_out, getU q12 (sm.dEntry sc i) c.L_D = getU s4 (d_use + 8 * (i * c.L_D)) c.L_D := fun i hi =>
    getU_congr fun w hw => hmem_q12_s4.rdW_eq (by have hlt := hsm_ok.hD.lt_pow64; have h1 := Nat.mul_le_mul_right c.L_D (show i + 1 ≤ k_out by omega); rw [Nat.succ_mul] at h1; dsimp only [ScaleMem.dEntry, sm, sc, DualBCompressCfg.scaleCfg] at hlt ⊢; omega) (by
      have h1 := Nat.mul_le_mul_right c.L_D (show i + 1 ≤ k_out by omega); rw [Nat.succ_mul] at h1
      have hkd_le : k_out * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right c.L_D hkt
      have hkd_n : (a_act + k_out) * c.L_D ≤ c.n * c.L_D := Nat.mul_le_mul_right c.L_D (by have := ctx.hc.hak_le_n; omega)
      rcases ctx.hc.hcap_flag with hc0 | hc1
      · dsimp only [ScaleMem.dEntry, sm, sc, d_use, DualBCompressCfg.scaleCfg]; simp only [hc0, ↓reduceIte]
        by_contra h; push Not at h
        have hin : InRange (dSubPtr m.D_base c.L_D a_act + 8 * (i * c.L_D) + 8 * w) m.D_base (m.D_base + 8 * (c.n * c.L_D)) := by unfold dSubPtr InRange; rw [Nat.add_mul] at hkd_n; omega
        exact ctx.hm.hro_D _ hin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold DualBCompressMem.subDescPtr at h; unfold dSubPtr at h ⊢; omega, by unfold DualBCompressMem.subDescPtr at h; unfold DualBCompressCfg.workWords; unfold dSubPtr at h ⊢; omega⟩)))))))))
      · dsimp only [ScaleMem.dEntry, sm, sc, d_use, DualBCompressCfg.scaleCfg]; simp only [hc1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        rcases ctx.hm.hdisj_dcap_w hc1 with hd | hd <;> [left; right] <;> unfold DualBCompressMem.subDescPtr at * <;> (try unfold DualBCompressCfg.workWords at hd) <;> omega)
  have hH_q12 : getU q12 m.H_ptr c.L_Z = getU s0 m.H_ptr c.L_Z := getU_congr fun w hw => hinv12.H_rdW ctx hw
  have href_q12 : getU q12 sm.d_ref_ptr c.L_D = getU s4 (d_use + 8 * (best * c.L_D)) c.L_D := by
    rw [show sm.d_ref_ptr = sm.dEntry sc best by dsimp only [sm, ScaleMem.dEntry, sc, DualBCompressCfg.scaleCfg]; ring]
    exact hD_q12 best hbest_lt
  have hmin_s4 : ∀ i < k_out, getU s4 (d_use + 8 * (best * c.L_D)) c.L_D ≤ getU s4 (d_use + 8 * (i * c.L_D)) c.L_D := fun i hi => by
    have h := hmin_u1 rfl i hi
    rw [show 8 * c.L_D * i = 8 * (i * c.L_D) by ring, show 8 * c.L_D * best = 8 * (best * c.L_D) by ring] at h
    exact (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm5_4]).symm.trans_le (h.trans_eq (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm5_4]))
  have hdmin_eq : getU s4 (d_use + 8 * (best * c.L_D)) c.L_D = (Finset.range k_out).inf' (Finset.nonempty_range_iff.mpr (by omega)) (fun i => getU s4 (d_use + 8 * (i * c.L_D)) c.L_D) :=
    le_antisymm (Finset.le_inf' _ _ fun i hi => hmin_s4 i (Finset.mem_range.mp hi))
      (Finset.inf'_le (f := fun i => getU s4 (d_use + 8 * (i * c.L_D)) c.L_D) (Finset.mem_range.mpr hbest_lt))
  have hsl_sc := ctx.sl_sub.2.2.2.2.2.2.1
  obtain ⟨s5, rs5_m, hps5, hcs5, hmod5, hout5, _⟩ :=
    dualScalePrep_spec (ret := base + 103) (sliceAt_maskImage hsl_sc) (ctx.hc.scale_valid (by omega) hkt) hsm_ok hsm_desc
      (by rw [dualScalePrepCode_length]; exact db_base_add_lt ctx.hbase (by unfold dbOffScale; decide))
      (db_base_lt ctx.hbase (by decide)) hpq12 (by rw [hx1_12])
      (by rw [hrq12 .x10 (by decide), hx10_11, hinv10.hs6])
      (by dsimp only [sm, sc, DualBCompressCfg.scaleCfg]; rw [hH_q12]; exact hH_pos)
      (by dsimp only [sm, sc, DualBCompressCfg.scaleCfg]; rw [hH_q12]; exact hH_lt)
      (fun i hi => by dsimp only [ScaleMem.dEntry, sm, sc, DualBCompressCfg.scaleCfg] at hD_q12 ⊢; rw [hD_q12 i hi]; exact hD_pos i hi)
      (by dsimp only [sm, sc, DualBCompressCfg.scaleCfg] at href_q12 ⊢; rw [href_q12]; exact hD_pos best hbest_lt)
      (fun i hi => ⟨fun h0' => by dsimp only [DualBCompressCfg.scaleCfg] at h0'; exact absurd h0' (by decide), fun _ => by dsimp only [ScaleMem.dEntry, sm, sc, DualBCompressCfg.scaleCfg] at hD_q12 href_q12 ⊢; rw [href_q12, hD_q12 (k_out - 1 - i) (by omega)]; exact hmin_s4 (k_out - 1 - i) (by omega)⟩)
  obtain ⟨rs5, hfull5⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_sc dualScalePrepCode_preservesSp rs5_m hcs5
  have hscr_le : sc.scratchWords ≤ c.subScratchWords := le_trans (le_max_left _ _) (le_max_right _ _)
  have hku0_le : k_out * (c.L_Z + c.L_res) ≤ c.k * (c.L_Z + c.L_res) := Nat.mul_le_mul_right (c.L_Z + c.L_res) hkt
  have hinv_s5 := hinv12.preserve ctx hmod5
    (fun a ha => by
      unfold ScaleMem.ModRange at ha; dsimp only [sm, sc, DualBCompressCfg.scaleCfg, ScaleCfg.L_u0] at ha hscr_le
      rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · right; right; right; right; right; left; exact ⟨h1', by unfold DualBCompressCfg.L_u0; omega⟩
      · right; right; right; right; right; right; right; right; right; unfold DualBCompressMem.subScrPtr DualBCompressCfg.workWords at *; exact ⟨by omega, by omega⟩)
    (fun a ⟨h1', h2'⟩ ha => by
      unfold ScaleMem.ModRange at ha; dsimp only [sm, sc, DualBCompressCfg.scaleCfg, ScaleCfg.L_u0] at ha
      rcases ha with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rcases ctx.hm.hdisj_d_w with hd | hd <;> (try unfold DualBCompressCfg.workWords at hd) <;> (try unfold DualBCompressCfg.L_u0 at hd) <;> omega
      · unfold DualBCompressMem.subScrPtr at h3; omega)
    (fun r hr _ _ _ _ _ => hfull5 r hr)
  have r1_5 := (((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5
  have rq_a := (((((rq0.thenDo rq1).thenDo rq2).thenDo rq3).thenDo rq4).thenDo (rq5a.thenDo rq5b)).thenDo rq6
  have rq_b := ((((rq7.thenDo rq8).thenDo rq9).thenDo (rq10a.thenDo rq10b)).thenDo rq11).thenDo rq12
  have hrun := (((GuardedRunsLe.of_exact r1_5).thenDo ru1).thenDo (GuardedRunsLe.of_exact (rq_a.thenDo rq_b))).thenDo rs5
  have hkeep_q12 : ∀ r, r = .x18 ∨ r = .x19 → q12.getReg r = s4.getReg r := fun r hr => by
    rcases hr with rfl | rfl <;>
      exact (hrq12 _ (by decide)).trans ((hrq11 _ (by decide)).trans ((hrq10b _).trans ((hrq10a _ (by decide)).trans ((hrq9 _ (by decide)).trans ((hrq8 _ (by decide)).trans ((hrq7 _).trans ((hrq6 _).trans ((hrq5b _).trans ((hrq5a _ (by decide)).trans ((hrq4 _ (by decide)).trans ((hrq3 _ (by decide)).trans ((hrq2 _ (by decide)).trans ((hrq1 _ (by decide)).trans ((hrq0 _).trans ((hfull_u1 _ (Or.inr (by decide))).trans ((hr5 _ (by decide)).trans ((hr4 _ (by decide)).trans ((hr3 _ (by decide)).trans ((hr2 _ (by decide)).trans (hr1 _ (by decide)))))))))))))))))))))
  have hmem_s5_s4 : MemExcept s4 s5 (fun a => InRange a m.d_buf (m.d_buf + 8 * (c.k * c.L_u0)) ∨ InRange a m.work_ptr (m.work_ptr + 8 * c.workWords)) :=
    (MemExcept.of_memOnlyIn (P := fun a => InRange a m.work_ptr (m.work_ptr + 8 * c.workWords)) hmem_q12_s4 (fun _ h1' h2' => by unfold DualBCompressMem.subDescPtr DualBCompressCfg.workWords at *; exact ⟨by omega, by omega⟩)).mono (fun _ h => Or.inr h) |>.trans
      (hmod5.mono fun _ ha => by
        unfold ScaleMem.ModRange at ha; dsimp only [sm] at ha
        rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · left; exact ⟨h1', by dsimp only [sc, DualBCompressCfg.scaleCfg, ScaleCfg.L_u0] at h2'; unfold DualBCompressCfg.L_u0; omega⟩
        · right; dsimp only [sc, DualBCompressCfg.scaleCfg] at hscr_le h2'; unfold DualBCompressMem.subScrPtr DualBCompressCfg.workWords at *; exact ⟨by omega, by omega⟩)
  refine ⟨s5, hrun.mono (by dsimp only [k_out]; omega) (by dsimp only [k_out]; omega), hps5, hinv_s5,
    (hfull5 .x18 (Or.inr (by decide))).trans ((hkeep_q12 .x18 (Or.inl rfl)).trans hs2),
    (hfull5 .x19 (Or.inr (by decide))).trans ((hkeep_q12 .x19 (Or.inr rfl)).trans hs3),
    fun i hi => ?_,
    fun i j hij hj => getS_congr_ptr fun w hw => hmem_s5_s4.rdW_eq (by
      have := ctx.hm.hT.lt_pow64; have h1 := Nat.mul_le_mul_right k_out (show i + 1 ≤ k_out by omega); rw [Nat.succ_mul] at h1
      have h2 := Nat.mul_le_mul_right c.L_inv (show i * k_out + j + 1 ≤ c.k * c.k by have := Nat.mul_le_mul hkt hkt; omega); rw [Nat.succ_mul] at h2; dsimp only [k_out] at h2; omega) (by
      have h1 := Nat.mul_le_mul_right k_out (show i + 1 ≤ k_out by omega); rw [Nat.succ_mul] at h1
      have h2 := Nat.mul_le_mul_right c.L_inv (show i * k_out + j + 1 ≤ c.k * c.k by have := Nat.mul_le_mul hkt hkt; omega); rw [Nat.succ_mul] at h2; dsimp only [k_out] at h2
      rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · rcases ctx.hm.hdisj_T_d with hd | hd <;> omega
      · rcases ctx.hm.hdisj_T_w with hd | hd <;> omega),
    readUnitUpperH16Mat_eq_of_memExcept ctx.hm.hU hkt hmem_s5_s4 (fun dw hdw h => by
      rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rcases ctx.hm.hdisj_U_d with hd | hd <;> omega
      · rcases ctx.hm.hdisj_U_w with hd | hd <;> omega)⟩
  have ho := hout5 i hi
  unfold scaleEntryVal ScaleMem.outEntry at ho
  dsimp only [ScaleMem.dEntry, sc, sm, DualBCompressCfg.scaleCfg, ScaleCfg.L_u0] at ho hD_q12 href_q12
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at ho
  rw [ho, hH_q12, href_q12, hD_q12 (k_out - 1 - i) (by omega), hdmin_eq]

-- =====================================================================
-- Section 2: Stage 5 (`dualPrepULoStridedCode` on `T_buf`, `103..123`)
-- =====================================================================

private theorem db_bv64_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  omega

private theorem db_stage5_ulo_spec {regions image base c m s0 s5 s0_rel}
    (ctx : DBCtx regions image base c m s0) (inv : DBInv c m s0 s5)
    (hs0_lt : s0_rel < c.k) (hpc : s5.pc = pcAt (base + 103))
    (hs2 : s5.getReg .x18 = BitVec.ofNat 64 (c.k - s0_rel))
    (hs3 : s5.getReg .x19 = BitVec.ofNat 64 s0_rel)
    (hulo_fit : c.enable_ulo = 1 → ∀ i < c.k - s0_rel, ∀ j < c.k - s0_rel, i < j →
      let val := roundShiftWords (getS s5 (m.T_buf + 8 * ((i * (c.k - s0_rel) + j) * c.L_inv)) c.L_inv) (c.w_inv - c.w_lo);
      -(2 ^ (64 * c.L_mu_lo - 1) : Int) ≤ val ∧ val < (2 ^ (64 * c.L_mu_lo - 1) : Int)) :
    let k_out := c.k - s0_rel
    let ulo_use := if c.enable_ulo = 0 then m.T_buf else m.u_lo_buf
    ∃ s6 : State, GuardedRunsLe regions image s5 s6 (21 + prepULoStridedCyc k_out c.L_mu_lo) (21 + prepULoStridedCyc k_out c.L_mu_lo) ∧
      s6.pc = pcAt (base + 124) ∧ DBInv c m s0 s6 ∧
      s6.getReg .x18 = BitVec.ofNat 64 k_out ∧ s6.getReg .x19 = BitVec.ofNat 64 s0_rel ∧
      (∀ i < k_out, getS s6 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0 = getS s5 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0) ∧
      (∀ i j, i ≤ j → j < k_out → getS s6 (m.T_buf + 8 * ((i * k_out + j) * c.L_inv)) c.L_inv = getS s5 (m.T_buf + 8 * ((i * k_out + j) * c.L_inv)) c.L_inv) ∧
      readUnitUpperH16Mat s6 m.U_buf k_out = readUnitUpperH16Mat s5 m.U_buf k_out ∧
      (∀ i < k_out, ∀ j < k_out, i < j →
        getS s6 (ulo_use + 8 * ((i * k_out + j) * c.L_mu_lo)) c.L_mu_lo =
          if c.enable_ulo = 0 then getS s5 (m.T_buf + 8 * ((i * k_out + j) * c.L_inv)) c.L_inv
          else roundShiftWords (getS s5 (m.T_buf + 8 * ((i * k_out + j) * c.L_inv)) c.L_inv) (c.w_inv - c.w_lo)) := by
  dsimp only; have hsl := ctx.sl_b5
  set k_out := c.k - s0_rel
  have hk1 : 1 ≤ k_out := by omega
  have hkt : k_out ≤ c.k := by omega
  have hpc0 : s5.pc = pcAt (base + 103 + 0) := hpc
  obtain ⟨t1, rt1, hp1, hm1, hx5_1, hr1⟩ := step_ld_word (i := 5) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hdesc (by decide) (by decide) inv.hs0 (by decide)
  have hx5_v : t1.getReg .x5 = BitVec.ofNat 64 c.enable_ulo := by rw [hx5_1, inv.desc_rdW ctx (by decide)]; exact ctx.hdesc.hulo
  rcases ctx.hc.hulo_flag with hu0 | hu1
  · simp only [hu0, ↓reduceIte]
    have ⟨hLeq, _⟩ := ctx.hc.hulo0_eq hu0
    obtain ⟨t2, rt2, hp2, hm2, hr2⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by rw [hx5_v, hu0, getReg_x0]) (pm_pcAt_br base (by omega) (by decide) (by decide))
    have hinv2 := inv.preserve ctx (MemExcept.of_mem_eq (hm2.trans hm1) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r hr _ _ _ _ _ => (hr2 r).trans (hr1 r (fullCalleeSaved_ne_temp hr).1))
    refine ⟨t2, (GuardedRunsLe.of_exact (rt1.thenDo rt2)).mono (by omega) (by omega), hp2, hinv2,
      (hr2 .x18).trans ((hr1 .x18 (by decide)).trans hs2), (hr2 .x19).trans ((hr1 .x19 (by decide)).trans hs3),
      fun i _ => getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm2, hm1],
      fun i j _ _ => getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm2, hm1],
      readUnitUpperH16Mat_eq_of_memExcept ctx.hm.hU hkt (MemExcept.of_mem_eq (hm2.trans hm1) (fun _ => False)) (fun _ _ h => h),
      fun i _ j _ _ => by rw [hLeq]; exact getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm2, hm1]⟩
  · simp only [hu1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    obtain ⟨t2, rt2, hp2, hm2, hr2⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by rw [hx5_v, hu1, getReg_x0]; decide)
    have hinv2 := inv.preserve ctx (MemExcept.of_mem_eq (hm2.trans hm1) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r hr _ _ _ _ _ => (hr2 r).trans (hr1 r (fullCalleeSaved_ne_temp hr).1))
    obtain ⟨t3, rt3, hp3, hw3, hf3, hr3, hinv3⟩ := db_sd_sub ctx hinv2 (dstIdx := 0) (fetch_of_slice hsl (k := 2) (by decide) (by simpa only [Nat.add_assoc] using hp2)) (by simpa only [Nat.add_assoc] using hp2) (by decide)
    obtain ⟨t4a, rt4a, hp4a, hm4a, hx5_4a, hr4a⟩ := step_ld_word (i := 10) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 ctx.hm.hdesc (by decide) (by decide) hinv3.hs0 (by decide)
    obtain ⟨t4b, rt4b, hp4b, hm4b, hx6_4b, hr4b⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp4a) hp4a (by decide)
    have hinv4b := hinv3.preserve ctx (MemExcept.of_mem_eq (hm4b.trans hm4a) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r hr _ _ _ _ _ => (hr4b r (fullCalleeSaved_ne_temp hr).2.1).trans (hr4a r (fullCalleeSaved_ne_temp hr).1))
    obtain ⟨t4, rt4c, hp4, hw4, hf4, hr4c, hinv4⟩ := db_sd_sub ctx hinv4b (dstIdx := 1) (fetch_of_slice hsl (k := 5) (by decide) (by simpa only [Nat.add_assoc] using hp4b)) (by simpa only [Nat.add_assoc] using hp4b) (by decide)
    obtain ⟨t5a, rt5a, hp5a, hm5a, hx6_5a, hr5a⟩ := step_ld_word (i := 11) (fetch_of_slice hsl (k := 6) (by decide) hp4) hp4 ctx.hm.hdesc (by decide) (by decide) hinv4.hs0 (by decide)
    have hinv5a := hinv4.preserve ctx (MemExcept.of_mem_eq hm5a (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r hr _ _ _ _ _ => hr5a r (fullCalleeSaved_ne_temp hr).2.1)
    obtain ⟨t5, rt5b, hp5, hw5, hf5, hr5b, hinv5⟩ := db_sd_sub ctx hinv5a (dstIdx := 2) (fetch_of_slice hsl (k := 7) (by decide) (by simpa only [Nat.add_assoc] using hp5a)) (by simpa only [Nat.add_assoc] using hp5a) (by decide)
    obtain ⟨t6a, rt6a, hp6a, hm6a, hx6_6a, hr6a⟩ := step_ld_word (i := 12) (fetch_of_slice hsl (k := 8) (by decide) hp5) hp5 ctx.hm.hdesc (by decide) (by decide) hinv5.hs0 (by decide)
    obtain ⟨t6b, rt6b, hp6b, hm6b, hx5_6b, hr6b⟩ := step_sub_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hp6a) hp6a (by decide)
    have hinv6b := hinv5.preserve ctx (MemExcept.of_mem_eq (hm6b.trans hm6a) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r hr _ _ _ _ _ => (hr6b r (fullCalleeSaved_ne_temp hr).1).trans (hr6a r (fullCalleeSaved_ne_temp hr).2.1))
    obtain ⟨t6, rt6c, hp6, hw6, hf6, hr6c, hinv6⟩ := db_sd_sub ctx hinv6b (dstIdx := 3) (fetch_of_slice hsl (k := 10) (by decide) (by simpa only [Nat.add_assoc] using hp6b)) (by simpa only [Nat.add_assoc] using hp6b) (by decide)
    obtain ⟨t7, rt7, hp7, hw7, _, hf7, hr7, hinv7⟩ := db_copy_desc_to_sub ctx hinv6 hsl (off := 11) (srcIdx := 21) (dstIdx := 4) (fetch_of_slice hsl (k := 11) (by decide) hp6) (fun u hu => fetch_of_slice hsl (k := 12) (by decide) hu) hp6 (by decide) (by decide)
    obtain ⟨t8, rt8, hp8, hw8, _, hf8, hr8, hinv8⟩ := db_copy_desc_to_sub ctx hinv7 hsl (off := 13) (srcIdx := 24) (dstIdx := 5) (fetch_of_slice hsl (k := 13) (by decide) hp7) (fun u hu => fetch_of_slice hsl (k := 14) (by decide) hu) hp7 (by decide) (by decide)
    obtain ⟨t9a, rt9a, hp9a, hm9a, hx5_9a, hr9a⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hp8) hp8 (by decide)
    have hinv9a := hinv8.preserve ctx (MemExcept.of_mem_eq hm9a (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r hr _ _ _ _ _ => hr9a r (fullCalleeSaved_ne_temp hr).1)
    obtain ⟨t9, rt9b, hp9, hw9, hf9, hr9b, hinv9⟩ := db_sd_sub ctx hinv9a (dstIdx := 6) (fetch_of_slice hsl (k := 16) (by decide) (by simpa only [Nat.add_assoc] using hp9a)) (by simpa only [Nat.add_assoc] using hp9a) (by decide)
    obtain ⟨t10, rt10, hp10, hw10, hf10, hr10, hinv10⟩ := db_sd_sub ctx hinv9 (dstIdx := 7) (fetch_of_slice hsl (k := 17) (by decide) hp9) hp9 (by decide)
    obtain ⟨t11, rt11, hp11, hm11, hx10_11, hr11⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hp10) hp10 (by decide)
    obtain ⟨t12, rt12, hp12, hm12, hx1_12, hr12⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 19) (by decide) hp11) hp11 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
    have hinv12 := hinv10.preserve ctx (MemExcept.of_mem_eq (hm12.trans hm11) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r hr h1' _ _ _ _ => (hr12 r h1').trans (hr11 r (fullCalleeSaved_ne_temp hr).2.2.2.1))
    let pd : PrepULoStridedDesc := { desc_ptr := m.subDescPtr, k := k_out, L_hi := c.L_inv, L_lo := c.L_mu_lo, sh := c.w_inv - c.w_lo, u_hi_ptr := m.T_buf, u_lo_ptr := m.u_lo_buf, save_ptr := m.regSavePtr, row_stride_hi := k_out }
    have hkk_inv : k_out * k_out * c.L_inv ≤ c.k * c.k * c.L_inv := Nat.mul_le_mul_right c.L_inv (Nat.mul_le_mul hkt hkt)
    have hkk_lo : k_out * k_out * c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo := Nat.mul_le_mul_right c.L_mu_lo (Nat.mul_le_mul hkt hkt)
    have hpd_ok : pd.Ok regions image := by
      have ⟨hsd, hpsv, _⟩ := ctx.work_sub_ok
      have ⟨_, hsh_fit⟩ := ctx.hc.hulo1_fit hu1
      refine ⟨by dsimp only [pd]; omega, by dsimp only [pd]; have := ctx.hc.hak_le_n; have := ctx.hc.hn_bound; omega,
        ctx.hc.hLlo_pos, hsh_fit, by dsimp only [pd]; have := ctx.hc.hL_sum; omega,
        hsd.toRead.sub (off := 0) (n := 8) (by decide),
        by dsimp only [pd]; rw [stridedSpan_dense k_out hk1]; exact ctx.hm.hT.toRead.sub (off := 0) (by omega),
        (ctx.hm.hulo hu1).sub (off := 0) (by dsimp only [pd]; omega),
        hpsv.sub (off := 0) (n := 7) (by decide), ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [pd]; rcases ctx.hm.hdisj_ulo_w hu1 with h | h <;> [left; right] <;> unfold DualBCompressMem.subDescPtr at * <;> (try unfold DualBCompressCfg.workWords at h) <;> omega
      · right; dsimp only [pd]; unfold DualBCompressMem.subDescPtr DualBCompressMem.regSavePtr; omega
      · dsimp only [pd]; rw [stridedSpan_dense k_out hk1]; rcases ctx.hm.hdisj_T_ulo hu1 with h | h <;> [right; left] <;> omega
      · dsimp only [pd]; rw [stridedSpan_dense k_out hk1]; rcases ctx.hm.hdisj_T_w with h | h <;> [right; left] <;> unfold DualBCompressMem.regSavePtr at * <;> (try unfold DualBCompressCfg.workWords at h) <;> omega
      · dsimp only [pd]; rcases ctx.hm.hdisj_ulo_w hu1 with h | h <;> [left; right] <;> unfold DualBCompressMem.regSavePtr at * <;> (try unfold DualBCompressCfg.workWords at h) <;> omega
    have hlt64 := ctx.work_sub_ok.1.lt_pow64
    have hkeep_s5 : ∀ r, r = .x18 ∨ r = .x19 → t12.getReg r = s5.getReg r := fun r hr => by
      rcases hr with rfl | rfl <;>
        exact (hr12 _ (by decide)).trans ((hr11 _ (by decide)).trans ((hr10 _).trans ((hr9b _).trans ((hr9a _ (by decide)).trans ((hr8 _ (by decide)).trans ((hr7 _ (by decide)).trans ((hr6c _).trans ((hr6b _ (by decide)).trans ((hr6a _ (by decide)).trans ((hr5b _).trans ((hr5a _ (by decide)).trans ((hr4c _).trans ((hr4b _ (by decide)).trans ((hr4a _ (by decide)).trans ((hr3 _).trans ((hr2 _).trans (hr1 _ (by decide))))))))))))))))))
    have hpd_desc : pd.Matches t12 := by
      have hmeq : ∀ a, rdW t12 a = rdW t10 a := fun a => by unfold rdW MachineState.getMem; rw [hm12, hm11]
      have hmeq9a : ∀ a, rdW t9a a = rdW t8 a := fun a => by unfold rdW MachineState.getMem; rw [hm9a]
      have hmeq6b : ∀ a, rdW t6b a = rdW t5 a := fun a => by unfold rdW MachineState.getMem; rw [hm6b, hm6a]
      have hmeq5a : ∀ a, rdW t5a a = rdW t4 a := fun a => by unfold rdW MachineState.getMem; rw [hm5a]
      have hmeq4b : ∀ a, rdW t4b a = rdW t3 a := fun a => by unfold rdW MachineState.getMem; rw [hm4b, hm4a]
      have ⟨hwle, _⟩ := ctx.hc.hulo1_fit hu1
      have hwinv_lt : c.w_inv < 2 ^ 64 := by have := ctx.hc.hwinv_bound; omega
      have hx5_4a' : t4a.getReg .x5 = BitVec.ofNat 64 c.w_inv := hx5_4a.trans ((hinv3.desc_rdW ctx (by decide)).trans ctx.hdesc.hwinv)
      have hx5_6a : t6a.getReg .x5 = BitVec.ofNat 64 c.w_inv :=
        (hr6a .x5 (by decide)).trans ((hr5b .x5).trans ((hr5a .x5 (by decide)).trans ((hr4c .x5).trans ((hr4b .x5 (by decide)).trans hx5_4a'))))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [pd]
      · rw [hmeq, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hmeq9a, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hmeq6b, hf5 _ (by omega) (by omega), hmeq5a, hf4 _ (by omega) (by omega), hmeq4b, show m.subDescPtr + 0 = m.subDescPtr + 8 * 0 by omega, hw3, hr2 .x18, hr1 .x18 (by decide), hs2]
      · rw [hmeq, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hmeq9a, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hmeq6b, hf5 _ (by omega) (by omega), hmeq5a, show m.subDescPtr + 8 = m.subDescPtr + 8 * 1 by omega, hw4, hx6_4b, hx5_4a', sext12_one, bv64_add]
      · rw [hmeq, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hmeq9a, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hmeq6b, show m.subDescPtr + 16 = m.subDescPtr + 8 * 2 by omega, hw5, hx6_5a, hinv4.desc_rdW ctx (by decide)]; exact ctx.hdesc.hLlo
      · rw [hmeq, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hmeq9a, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), show m.subDescPtr + 24 = m.subDescPtr + 8 * 3 by omega, hw6, hx5_6b, hx5_6a, hx6_6a, hinv5.desc_rdW ctx (by decide), ctx.hdesc.hwlo, db_bv64_sub hwle hwinv_lt]
      · rw [hmeq, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hmeq9a, hf8 _ (by omega) (by omega), show m.subDescPtr + 32 = m.subDescPtr + 8 * 4 by omega, hw7]; exact ctx.hdesc.hT_buf
      · rw [hmeq, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hmeq9a, show m.subDescPtr + 40 = m.subDescPtr + 8 * 5 by omega, hw8]; exact ctx.hdesc.hulo_buf
      · rw [hmeq, hf10 _ (by omega) (by omega), show m.subDescPtr + 48 = m.subDescPtr + 8 * 6 by omega, hw9, hx5_9a, hinv8.hs1, da_sext12_192, bv64_add]
      · rw [hmeq, show m.subDescPtr + 56 = m.subDescPtr + 8 * 7 by omega, hw10, hr9b .x18, hr9a .x18 (by decide), hr8 .x18 (by decide), hr7 .x18 (by decide), hr6c .x18, hr6b .x18 (by decide), hr6a .x18 (by decide), hr5b .x18, hr5a .x18 (by decide), hr4c .x18, hr4b .x18 (by decide), hr4a .x18 (by decide), hr3 .x18, hr2 .x18, hr1 .x18 (by decide), hs2]
    have hmem_t12_s5 : MemOnlyIn s5 t12 m.subDescPtr (m.subDescPtr + 64) := fun a ha hdisj => by
      have hnw : ∀ j < 8, a ≠ m.subDescPtr + 8 * j := fun j hj heq => by omega
      rw [show rdW t12 a = rdW t10 a by unfold rdW MachineState.getMem; rw [hm12, hm11],
          hf10 a ha (hnw 7 (by decide)), hf9 a ha (hnw 6 (by decide)), show rdW t9a a = rdW t8 a by unfold rdW MachineState.getMem; rw [hm9a],
          hf8 a ha (hnw 5 (by decide)), hf7 a ha (hnw 4 (by decide)), hf6 a ha (hnw 3 (by decide)),
          show rdW t6b a = rdW t5 a by unfold rdW MachineState.getMem; rw [hm6b, hm6a],
          hf5 a ha (hnw 2 (by decide)), show rdW t5a a = rdW t4 a by unfold rdW MachineState.getMem; rw [hm5a],
          hf4 a ha (hnw 1 (by decide)), show rdW t4b a = rdW t3 a by unfold rdW MachineState.getMem; rw [hm4b, hm4a],
          hf3 a ha (hnw 0 (by decide))]
      unfold rdW MachineState.getMem; rw [hm2, hm1]
    have hT_t12 : ∀ i < k_out, ∀ j < k_out, getS t12 (pd.u_hi_ptr + 8 * ((i * k_out + j) * c.L_inv)) c.L_inv =
        getS s5 (m.T_buf + 8 * ((i * k_out + j) * c.L_inv)) c.L_inv := fun i hi j hj =>
      getS_congr_ptr fun w hw => hmem_t12_s5.rdW_eq (by
        dsimp only [pd]; have := ctx.hm.hT.lt_pow64
        have h1 : (i + 1) * k_out ≤ k_out * k_out := Nat.mul_le_mul_right k_out hi; rw [Nat.succ_mul] at h1
        have h2 : (i * k_out + j + 1) * c.L_inv ≤ c.k * c.k * c.L_inv := Nat.mul_le_mul_right c.L_inv (by have := Nat.mul_le_mul hkt hkt; omega); rw [Nat.succ_mul] at h2; omega) (by
        dsimp only [pd]
        have h1 : (i + 1) * k_out ≤ k_out * k_out := Nat.mul_le_mul_right k_out hi; rw [Nat.succ_mul] at h1
        have h2 : (i * k_out + j + 1) * c.L_inv ≤ c.k * c.k * c.L_inv := Nat.mul_le_mul_right c.L_inv (by have := Nat.mul_le_mul hkt hkt; omega); rw [Nat.succ_mul] at h2
        rcases ctx.hm.hdisj_T_w with hd | hd <;> [left; right] <;> unfold DualBCompressMem.subDescPtr at * <;> (try unfold DualBCompressCfg.workWords at hd) <;> omega)
    have hsl_pl := ctx.sl_sub.2.2.2.2.2.2.2.1
    obtain ⟨u1, ru1, hpu1, hfull_u1, hmod_u1, hulo_u1⟩ :=
      dualPrepULoStrided_spec (retPC := pcAt (base + 123)) hsl_pl hpd_ok hpd_desc
        (by rw [dualPrepULoStridedCode_length]; exact db_base_add_lt ctx.hbase (by unfold dbOffPrepLo; decide))
        (pcAt_aligned4 _) hp12 (by rw [hx1_12]) (by rw [hr12 .x10 (by decide), hx10_11, hinv10.hs6])
        (fun i hi j hj hij => by dsimp only [pd]; rw [hT_t12 i hi j hj]; exact hulo_fit hu1 i hi j hj hij)
    have hpu1' : u1.pc = pcAt (base + 103 + 20) := by simpa only [Nat.add_assoc] using hpu1
    obtain ⟨s6, rs6, hps6, hms6, hrs6⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl (k := 20) (by decide) hpu1') hpu1' (pm_pcAt_jl base (by omega) (by decide) (by decide))
    have hmod_tot : MemExcept t12 s6 pd.ModRange := hmod_u1.trans (MemExcept.of_mem_eq hms6 _)
    have hinv_s6 := hinv12.preserve ctx hmod_tot
      (fun a ha => by
        unfold PrepULoStridedDesc.ModRange at ha; dsimp only [pd] at ha
        rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · right; right; right; right; right; right; left; exact ⟨hu1, h1', by omega⟩
        · right; right; right; right; right; right; right; right; right; unfold DualBCompressMem.regSavePtr DualBCompressCfg.workWords at *; exact ⟨by omega, by omega⟩)
      (fun a ⟨h1', h2'⟩ ha => by
        unfold PrepULoStridedDesc.ModRange at ha; dsimp only [pd] at ha
        rcases ha with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rcases ctx.hm.hdisj_ulo_w hu1 with hd | hd <;> (try unfold DualBCompressCfg.workWords at hd) <;> omega
        · unfold DualBCompressMem.regSavePtr at h3; omega)
      (fun r hr _ _ _ _ _ => (hrs6 r).trans (hfull_u1 r hr))
    have hmem_s6_s5 : MemExcept s5 s6 (fun a => InRange a m.u_lo_buf (m.u_lo_buf + 8 * (c.k * c.k * c.L_mu_lo)) ∨ InRange a m.work_ptr (m.work_ptr + 8 * c.workWords)) :=
      (MemExcept.of_memOnlyIn (P := fun a => InRange a m.work_ptr (m.work_ptr + 8 * c.workWords)) hmem_t12_s5 (fun _ h1' h2' => by unfold DualBCompressMem.subDescPtr DualBCompressCfg.workWords at *; exact ⟨by omega, by omega⟩)).mono (fun _ h => Or.inr h) |>.trans
        (hmod_tot.mono fun _ ha => by
          unfold PrepULoStridedDesc.ModRange at ha; dsimp only [pd] at ha
          rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · left; exact ⟨h1', by omega⟩
          · right; unfold DualBCompressMem.regSavePtr DualBCompressCfg.workWords at *; exact ⟨by omega, by omega⟩)
    have hpre_a := (((((rt1.thenDo rt2).thenDo rt3).thenDo ((rt4a.thenDo rt4b).thenDo rt4c)).thenDo (rt5a.thenDo rt5b)).thenDo ((rt6a.thenDo rt6b).thenDo rt6c)).thenDo rt7
    have hpre_b := (((rt8.thenDo (rt9a.thenDo rt9b)).thenDo rt10).thenDo rt11).thenDo rt12
    refine ⟨s6, (((GuardedRunsLe.of_exact (hpre_a.thenDo hpre_b)).thenDo ru1).thenDo (GuardedRunsLe.of_exact rs6)).mono (by dsimp only [pd]; omega) (by dsimp only [pd]; omega),
      hps6, hinv_s6,
      (hrs6 .x18).trans ((hfull_u1 .x18 (Or.inr (by decide))).trans ((hkeep_s5 .x18 (Or.inl rfl)).trans hs2)),
      (hrs6 .x19).trans ((hfull_u1 .x19 (Or.inr (by decide))).trans ((hkeep_s5 .x19 (Or.inr rfl)).trans hs3)),
      fun i hi => getS_congr_ptr fun w hw => hmem_s6_s5.rdW_eq (by
        have := ctx.hm.hd.lt_pow64; have h1 : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 (by omega); rw [Nat.succ_mul] at h1; omega) (by
        have h1 : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 (by omega); rw [Nat.succ_mul] at h1
        rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
        · rcases ctx.hm.hdisj_ulo_d hu1 with hd | hd <;> omega
        · rcases ctx.hm.hdisj_d_w with hd | hd <;> omega),
      fun i j hij hj => getS_congr_ptr fun w hw => hmem_s6_s5.rdW_eq (by
        have := ctx.hm.hT.lt_pow64; have h1 : (i + 1) * k_out ≤ k_out * k_out := Nat.mul_le_mul_right k_out (by omega); rw [Nat.succ_mul] at h1
        have h2 : (i * k_out + j + 1) * c.L_inv ≤ c.k * c.k * c.L_inv := Nat.mul_le_mul_right c.L_inv (by have := Nat.mul_le_mul hkt hkt; omega); rw [Nat.succ_mul] at h2; omega) (by
        have h1 : (i + 1) * k_out ≤ k_out * k_out := Nat.mul_le_mul_right k_out (by omega); rw [Nat.succ_mul] at h1
        have h2 : (i * k_out + j + 1) * c.L_inv ≤ c.k * c.k * c.L_inv := Nat.mul_le_mul_right c.L_inv (by have := Nat.mul_le_mul hkt hkt; omega); rw [Nat.succ_mul] at h2
        rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
        · rcases ctx.hm.hdisj_T_ulo hu1 with hd | hd <;> omega
        · rcases ctx.hm.hdisj_T_w with hd | hd <;> omega),
      readUnitUpperH16Mat_eq_of_memExcept ctx.hm.hU hkt hmem_s6_s5 (fun dw hdw h => by
        rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rcases ctx.hm.hdisj_U_ulo hu1 with hd | hd <;> omega
        · rcases ctx.hm.hdisj_U_w with hd | hd <;> omega),
      fun i hi j hj hij => by
        rw [show getS s6 _ c.L_mu_lo = getS u1 _ c.L_mu_lo from getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hms6],
            hulo_u1 i hi j hj hij, hT_t12 i hi j hj]⟩

-- =====================================================================
-- Section 3: Stage 6 (`compRoundTriStridedCode`, PC `124..156 -> 157`)
-- =====================================================================

private theorem db_stage6_ok {regions image base c m s0 s0_rel}
    (ctx : DBCtx regions image base c m s0) (hs0_lt : s0_rel < c.k) :
    let k_out := c.k - s0_rel
    let cr := c.crCfg k_out
    let ulo_use := if c.enable_ulo = 0 then m.T_buf else m.u_lo_buf
    let cm : CompRoundStridedMem := { desc_ptr := m.subDescPtr, d_ptr := m.d_buf, u_hi_ptr := m.T_buf, u_lo_ptr := ulo_use, z_ptr := m.z_buf, scratch_ptr := m.subScrPtr }
    cm.Ok regions image cr := by
  dsimp only
  set k_out := c.k - s0_rel
  have hk1 : 1 ≤ k_out := by omega
  have hkt : k_out ≤ c.k := by omega
  let cr := c.crCfg k_out
  let ulo_use := if c.enable_ulo = 0 then m.T_buf else m.u_lo_buf
  have hscr_le : (c.crCfg k_out).scratchWords ≤ c.subScratchWords :=
    le_trans (DualBCompressCfg.crCfg_scratch_le hkt) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hkkZ : k_out * k_out * c.L_Z ≤ c.k * c.k * c.L_Z := Nat.mul_le_mul_right c.L_Z (Nat.mul_le_mul hkt hkt)
  have hkkT : k_out * k_out * c.L_inv ≤ c.k * c.k * c.L_inv := Nat.mul_le_mul_right c.L_inv (Nat.mul_le_mul hkt hkt)
  have hkd_le : k_out * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hkt
  have ⟨hsd, _, hscr⟩ := ctx.work_sub_ok
  have hulo_buf_ok : BufOk regions image ulo_use (stridedSpan k_out cr.row_stride_lo * c.L_mu_lo) false := by
    dsimp only [ulo_use, cr, DualBCompressCfg.crCfg]; rw [stridedSpan_dense k_out hk1]
    rcases ctx.hc.hulo_flag with hu0 | hu1
    · have ⟨hLeq, _⟩ := ctx.hc.hulo0_eq hu0
      simp only [hu0, ↓reduceIte, hLeq]
      exact ctx.hm.hT.toRead.sub (off := 0) (by omega)
    · simp only [hu1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      have hkk_lo : k_out * k_out * c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo := Nat.mul_le_mul_right c.L_mu_lo (Nat.mul_le_mul hkt hkt)
      exact (ctx.hm.hulo hu1).toRead.sub (off := 0) (by omega)
  refine ⟨hsd.toRead.sub (off := 0) (n := 15) (by decide),
    ctx.hm.hd.toRead.sub (off := 0) (by dsimp only [DualBCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_u0, CompRoundCfg.L_u0]; unfold DualBCompressCfg.L_u0 at hkd_le ⊢; omega),
    by dsimp only [DualBCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_mu_hi]; rw [stridedSpan_dense k_out hk1]; exact ctx.hm.hT.toRead.sub (off := 0) (by omega),
    hulo_buf_ok,
    ctx.hm.hz.sub (off := 0) (by dsimp only [DualBCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z]; omega),
    hscr.sub (off := 0) (by omega),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [DualBCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z, CompRoundStridedCfg.L_u0, CompRoundCfg.L_u0]
    unfold DualBCompressCfg.L_u0 at hkd_le
    rcases ctx.hm.hdisj_z_d with h | h <;> [left; right] <;> (try unfold DualBCompressCfg.L_u0 at h) <;> omega
  · dsimp only [DualBCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z, CompRoundStridedCfg.L_mu_hi]
    rw [stridedSpan_dense k_out hk1]
    rcases ctx.hm.hdisj_T_z with h | h <;> [right; left] <;> omega
  · dsimp only [ulo_use, cr, DualBCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z, CompRoundStridedCfg.L_mu_lo]
    rw [stridedSpan_dense k_out hk1]
    rcases ctx.hc.hulo_flag with hu0 | hu1
    · have ⟨hLeq, _⟩ := ctx.hc.hulo0_eq hu0; simp only [hu0, ↓reduceIte, hLeq] at hscr_le ⊢
      rcases ctx.hm.hdisj_T_z with h | h <;> [right; left] <;> omega
    · simp only [hu1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      have : k_out * k_out * c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo := Nat.mul_le_mul_right c.L_mu_lo (Nat.mul_le_mul hkt hkt)
      rcases ctx.hm.hdisj_z_ulo hu1 with h | h <;> [left; right] <;> omega
  · dsimp only [DualBCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z]
    rcases ctx.hm.hdisj_z_w with h | h <;> [left; right] <;> unfold DualBCompressMem.subDescPtr at * <;> (try unfold DualBCompressCfg.workWords at h) <;> omega
  · dsimp only [DualBCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z]
    dsimp only [DualBCompressCfg.crCfg] at hscr_le
    rcases ctx.hm.hdisj_z_w with h | h <;> [left; right] <;> unfold DualBCompressMem.subScrPtr at * <;> (try unfold DualBCompressCfg.workWords at h) <;> omega
  · dsimp only [DualBCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_u0, CompRoundCfg.L_u0]
    dsimp only [DualBCompressCfg.crCfg] at hscr_le; unfold DualBCompressCfg.L_u0 at hkd_le
    rcases ctx.hm.hdisj_d_w with h | h <;> [right; left] <;> unfold DualBCompressMem.subScrPtr at * <;> (try unfold DualBCompressCfg.workWords at h) <;> (try unfold DualBCompressCfg.L_u0 at h) <;> omega
  · dsimp only [DualBCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_mu_hi]
    dsimp only [DualBCompressCfg.crCfg] at hscr_le; rw [stridedSpan_dense k_out hk1]
    rcases ctx.hm.hdisj_T_w with h | h <;> [right; left] <;> unfold DualBCompressMem.subScrPtr at * <;> (try unfold DualBCompressCfg.workWords at h) <;> omega
  · dsimp only [ulo_use, cr, DualBCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_mu_lo] at hscr_le ⊢
    rw [stridedSpan_dense k_out hk1]
    rcases ctx.hc.hulo_flag with hu0 | hu1
    · have ⟨hLeq, _⟩ := ctx.hc.hulo0_eq hu0; simp only [hu0, ↓reduceIte, hLeq] at hscr_le ⊢
      rcases ctx.hm.hdisj_T_w with h | h <;> [right; left] <;> unfold DualBCompressMem.subScrPtr at * <;> (try unfold DualBCompressCfg.workWords at h) <;> omega
    · simp only [hu1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      have : k_out * k_out * c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo := Nat.mul_le_mul_right c.L_mu_lo (Nat.mul_le_mul hkt hkt)
      rcases ctx.hm.hdisj_ulo_w hu1 with h | h <;> [right; left] <;> unfold DualBCompressMem.subScrPtr at * <;> (try unfold DualBCompressCfg.workWords at h) <;> omega
  · right; dsimp only; unfold DualBCompressMem.subDescPtr DualBCompressMem.subScrPtr; omega

private theorem db_stage6_build_desc {regions image base c m s0 s6 s0_rel}
    (ctx : DBCtx regions image base c m s0) (inv : DBInv c m s0 s6)
    (_hs0_lt : s0_rel < c.k) (hpc : s6.pc = pcAt (base + 124))
    (hs2 : s6.getReg .x18 = BitVec.ofNat 64 (c.k - s0_rel))
    (hs3 : s6.getReg .x19 = BitVec.ofNat 64 s0_rel) :
    let k_out := c.k - s0_rel
    let cr := c.crCfg k_out
    let ulo_use := if c.enable_ulo = 0 then m.T_buf else m.u_lo_buf
    let cm : CompRoundStridedMem := { desc_ptr := m.subDescPtr, d_ptr := m.d_buf, u_hi_ptr := m.T_buf, u_lo_ptr := ulo_use, z_ptr := m.z_buf, scratch_ptr := m.subScrPtr }
    ∃ t : State, GuardedRunsLe regions image s6 t 31 31 ∧
      t.pc = pcAt (base + dbOffCR) ∧ t.getReg .x1 = pcAt (base + 155) ∧
      t.getReg .x10 = BitVec.ofNat 64 m.subDescPtr ∧
      t.getReg .x18 = BitVec.ofNat 64 k_out ∧ t.getReg .x19 = BitVec.ofNat 64 s0_rel ∧
      DBInv c m s0 t ∧ cm.DescMatches cr t ∧
      MemOnlyIn s6 t m.subDescPtr (m.subDescPtr + 120) := by
  dsimp only; have hsl := ctx.sl_b6; set k_out := c.k - s0_rel
  have hpc0 : s6.pc = pcAt (base + 124 + 0) := hpc
  obtain ⟨q0, rq0, hp0, hw0, hf0, hr0, hinv0⟩ := db_sd_sub ctx inv (dstIdx := 0) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨q1, rq1, hp1, hw1, _, hf1, hr1, hinv1⟩ := db_copy_desc_to_sub ctx hinv0 hsl (off := 1) (srcIdx := 7) (dstIdx := 1) (fetch_of_slice hsl (k := 1) (by decide) hp0) (fun u hu => fetch_of_slice hsl (k := 2) (by decide) hu) hp0 (by decide) (by decide)
  obtain ⟨q2, rq2, hp2, hw2, _, hf2, hr2, hinv2⟩ := db_copy_desc_to_sub ctx hinv1 hsl (off := 3) (srcIdx := 8) (dstIdx := 2) (fetch_of_slice hsl (k := 3) (by decide) hp1) (fun u hu => fetch_of_slice hsl (k := 4) (by decide) hu) hp1 (by decide) (by decide)
  obtain ⟨q3a, rq3a, hp3a, hm3a, hx5_3a, hr3a⟩ := step_ld_word (i := 10) (fetch_of_slice hsl (k := 5) (by decide) hp2) hp2 ctx.hm.hdesc (by decide) (by decide) hinv2.hs0 (by decide)
  obtain ⟨q3b, rq3b, hp3b, hm3b, hx6_3b, hr3b⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hp3a) hp3a (by decide)
  have hinv3b := hinv2.preserve ctx (MemExcept.of_mem_eq (hm3b.trans hm3a) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
    (fun r hr _ _ _ _ _ => (hr3b r (fullCalleeSaved_ne_temp hr).2.1).trans (hr3a r (fullCalleeSaved_ne_temp hr).1))
  obtain ⟨q3, rq3c, hp3, hw3, hf3, hr3c, hinv3⟩ := db_sd_sub ctx hinv3b (dstIdx := 3) (fetch_of_slice hsl (k := 7) (by decide) (by simpa only [Nat.add_assoc] using hp3b)) (by simpa only [Nat.add_assoc] using hp3b) (by decide)
  obtain ⟨q4, rq4, hp4, hw4, hf4, hr4, hinv4⟩ := db_sd_sub ctx hinv3 (dstIdx := 4) (fetch_of_slice hsl (k := 8) (by decide) hp3) hp3 (by decide)
  obtain ⟨q5, rq5, hp5, hw5, _, hf5, hr5, hinv5⟩ := db_copy_desc_to_sub ctx hinv4 hsl (off := 9) (srcIdx := 11) (dstIdx := 5) (fetch_of_slice hsl (k := 9) (by decide) hp4) (fun u hu => fetch_of_slice hsl (k := 10) (by decide) hu) hp4 (by decide) (by decide)
  obtain ⟨q6, rq6, hp6, hw6, _, hf6, hr6, hinv6⟩ := db_copy_desc_to_sub ctx hinv5 hsl (off := 11) (srcIdx := 12) (dstIdx := 6) (fetch_of_slice hsl (k := 11) (by decide) hp5) (fun u hu => fetch_of_slice hsl (k := 12) (by decide) hu) hp5 (by decide) (by decide)
  obtain ⟨q7, rq7, hp7, hw7, _, hf7, hr7, hinv7⟩ := db_copy_desc_to_sub ctx hinv6 hsl (off := 13) (srcIdx := 13) (dstIdx := 7) (fetch_of_slice hsl (k := 13) (by decide) hp6) (fun u hu => fetch_of_slice hsl (k := 14) (by decide) hu) hp6 (by decide) (by decide)
  obtain ⟨q8, rq8, hp8, hw8, _, hf8, hr8, hinv8⟩ := db_copy_desc_to_sub ctx hinv7 hsl (off := 15) (srcIdx := 23) (dstIdx := 8) (fetch_of_slice hsl (k := 15) (by decide) hp7) (fun u hu => fetch_of_slice hsl (k := 16) (by decide) hu) hp7 (by decide) (by decide)
  obtain ⟨q9, rq9, hp9, hw9, hx5_9, hf9, hr9, hinv9⟩ := db_copy_desc_to_sub ctx hinv8 hsl (off := 17) (srcIdx := 21) (dstIdx := 9) (fetch_of_slice hsl (k := 17) (by decide) hp8) (fun u hu => fetch_of_slice hsl (k := 18) (by decide) hu) hp8 (by decide) (by decide)
  obtain ⟨q10a, rq10a, hp10a, hm10a, hx6_10a, hr10a⟩ := step_ld_word (i := 5) (fetch_of_slice hsl (k := 19) (by decide) hp9) hp9 ctx.hm.hdesc (by decide) (by decide) hinv9.hs0 (by decide)
  have hx6_v : q10a.getReg .x6 = BitVec.ofNat 64 c.enable_ulo := by rw [hx6_10a, hinv9.desc_rdW ctx (by decide)]; exact ctx.hdesc.hulo
  have hinv10a := hinv9.preserve ctx (MemExcept.of_mem_eq hm10a (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h) (fun r hr _ _ _ _ _ => hr10a r (fullCalleeSaved_ne_temp hr).2.1)
  have hbr : ∃ qb : State, GuardedRunsLe regions image q10a qb 2 2 ∧
      qb.pc = pcAt (base + 124 + 22) ∧ qb.mem = q10a.mem ∧ DBInv c m s0 qb ∧
      qb.getReg .x5 = BitVec.ofNat 64 (if c.enable_ulo = 0 then m.T_buf else m.u_lo_buf) ∧
      qb.getReg .x18 = q10a.getReg .x18 ∧ qb.getReg .x19 = q10a.getReg .x19 := by
    rcases ctx.hc.hulo_flag with hu0 | hu1
    · simp only [hu0, ↓reduceIte]
      obtain ⟨b1, rb1, hpb1, hmb1, hrb1⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hsl (k := 20) (by decide) hp10a) hp10a (by rw [hx6_v, hu0, getReg_x0]) (pm_pcAt_br base (by omega) (by decide) (by decide))
      have hinvb1 := hinv10a.preserve ctx (MemExcept.of_mem_eq hmb1 (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h) (fun r _ _ _ _ _ _ => hrb1 r)
      exact ⟨b1, (GuardedRunsLe.of_exact rb1).mono (by decide) (by decide), by simpa only [Nat.add_assoc] using hpb1, hmb1, hinvb1,
        (hrb1 .x5).trans ((hr10a .x5 (by decide)).trans (hx5_9.trans ctx.hdesc.hT_buf)), hrb1 .x18, hrb1 .x19⟩
    · simp only [hu1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      obtain ⟨b1, rb1, hpb1, hmb1, hrb1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hsl (k := 20) (by decide) hp10a) hp10a (by rw [hx6_v, hu1, getReg_x0]; decide)
      obtain ⟨b2, rb2, hpb2, hmb2, hx5_b2, hrb2⟩ := step_ld_word (i := 24) (fetch_of_slice hsl (k := 21) (by decide) hpb1) hpb1 ctx.hm.hdesc (by decide) (by decide) ((hrb1 .x8).trans hinv10a.hs0) (by decide)
      have hinvb2 := hinv10a.preserve ctx (MemExcept.of_mem_eq (hmb2.trans hmb1) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
        (fun r hr _ _ _ _ _ => (hrb2 r (fullCalleeSaved_ne_temp hr).1).trans (hrb1 r))
      exact ⟨b2, GuardedRunsLe.of_exact (rb1.thenDo rb2), by simpa only [Nat.add_assoc] using hpb2, hmb2.trans hmb1, hinvb2,
        hx5_b2.trans ((by unfold rdW MachineState.getMem; rw [hmb1] : rdW b1 _ = rdW q10a _).trans ((hinv10a.desc_rdW ctx (by decide)).trans ctx.hdesc.hulo_buf)),
        (hrb2 .x18 (by decide)).trans (hrb1 .x18), (hrb2 .x19 (by decide)).trans (hrb1 .x19)⟩
  obtain ⟨qb, rbr, hpb, hmb, hinvb, hx5_b, hx18_b, hx19_b⟩ := hbr
  obtain ⟨q10, rq10, hp10, hw10, hf10, hr10, hinv10⟩ := db_sd_sub ctx hinvb (dstIdx := 10) (fetch_of_slice hsl (k := 22) (by decide) hpb) hpb (by decide)
  obtain ⟨q11, rq11, hp11, hw11, _, hf11, hr11, hinv11⟩ := db_copy_desc_to_sub ctx hinv10 hsl (off := 23) (srcIdx := 25) (dstIdx := 11) (fetch_of_slice hsl (k := 23) (by decide) hp10) (fun u hu => fetch_of_slice hsl (k := 24) (by decide) hu) hp10 (by decide) (by decide)
  obtain ⟨q12a, rq12a, hp12a, hm12a, hx5_12a, hr12a⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 25) (by decide) hp11) hp11 (by decide)
  have hinv12a := hinv11.preserve ctx (MemExcept.of_mem_eq hm12a (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h) (fun r hr _ _ _ _ _ => hr12a r (fullCalleeSaved_ne_temp hr).1)
  obtain ⟨q12, rq12b, hp12, hw12, hf12, hr12b, hinv12⟩ := db_sd_sub ctx hinv12a (dstIdx := 12) (fetch_of_slice hsl (k := 26) (by decide) (by simpa only [Nat.add_assoc] using hp12a)) (by simpa only [Nat.add_assoc] using hp12a) (by decide)
  obtain ⟨q13, rq13, hp13, hw13, hf13, hr13, hinv13⟩ := db_sd_sub ctx hinv12 (dstIdx := 13) (fetch_of_slice hsl (k := 27) (by decide) hp12) hp12 (by decide)
  obtain ⟨q14, rq14, hp14, hw14, hf14, hr14, hinv14⟩ := db_sd_sub ctx hinv13 (dstIdx := 14) (fetch_of_slice hsl (k := 28) (by decide) hp13) hp13 (by decide)
  obtain ⟨q15, rq15, hp15, hm15, hx10_15, hr15⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 29) (by decide) hp14) hp14 (by decide)
  obtain ⟨q16, rq16, hp16, hm16, hx1_16, hr16⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 30) (by decide) hp15) hp15 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hinv16 := hinv14.preserve ctx (MemExcept.of_mem_eq (hm16.trans hm15) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
    (fun r hr h1' _ _ _ _ => (hr16 r h1').trans (hr15 r (fullCalleeSaved_ne_temp hr).2.2.2.1))
  have hkeep9 : ∀ r, r = .x18 ∨ r = .x19 → q10a.getReg r = s6.getReg r := fun r hr => by
    rcases hr with rfl | rfl <;>
      exact (hr10a _ (by decide)).trans ((hr9 _ (by decide)).trans ((hr8 _ (by decide)).trans ((hr7 _ (by decide)).trans ((hr6 _ (by decide)).trans ((hr5 _ (by decide)).trans ((hr4 _).trans ((hr3c _).trans ((hr3b _ (by decide)).trans ((hr3a _ (by decide)).trans ((hr2 _ (by decide)).trans ((hr1 _ (by decide)).trans (hr0 _))))))))))))
  have hx18_14 : q14.getReg .x18 = BitVec.ofNat 64 k_out :=
    (hr14 .x18).trans ((hr13 .x18).trans ((hr12b .x18).trans ((hr12a .x18 (by decide)).trans ((hr11 .x18 (by decide)).trans ((hr10 .x18).trans (hx18_b.trans ((hkeep9 .x18 (Or.inl rfl)).trans hs2)))))))
  have hx19_14 : q14.getReg .x19 = BitVec.ofNat 64 s0_rel :=
    (hr14 .x19).trans ((hr13 .x19).trans ((hr12b .x19).trans ((hr12a .x19 (by decide)).trans ((hr11 .x19 (by decide)).trans ((hr10 .x19).trans (hx19_b.trans ((hkeep9 .x19 (Or.inr rfl)).trans hs3)))))))
  have hlt64 := ctx.work_sub_ok.1.lt_pow64
  have hmeq_16 : ∀ a, rdW q16 a = rdW q14 a := fun a => by unfold rdW MachineState.getMem; rw [hm16, hm15]
  have hmeq_12a : ∀ a, rdW q12a a = rdW q11 a := fun a => by unfold rdW MachineState.getMem; rw [hm12a]
  have hmeq_b : ∀ a, rdW qb a = rdW q9 a := fun a => by unfold rdW MachineState.getMem; rw [hmb, hm10a]
  have hmeq_3b : ∀ a, rdW q3b a = rdW q2 a := fun a => by unfold rdW MachineState.getMem; rw [hm3b, hm3a]
  have hfr_hi : ∀ a, a < 2 ^ 64 → a ≠ m.subDescPtr + 80 → a ≠ m.subDescPtr + 88 → a ≠ m.subDescPtr + 96 → a ≠ m.subDescPtr + 104 → a ≠ m.subDescPtr + 112 → rdW q16 a = rdW q9 a :=
    fun a ha h10 h11 h12 h13 h14 => by
      rw [hmeq_16, hf14 a ha (by omega), hf13 a ha (by omega), hf12 a ha (by omega), hmeq_12a, hf11 a ha (by omega), hf10 a ha (by omega), hmeq_b]
  have hx5_3a' : q3a.getReg .x5 = BitVec.ofNat 64 c.w_inv := hx5_3a.trans ((hinv2.desc_rdW ctx (by decide)).trans ctx.hdesc.hwinv)
  have hpre_a := ((((((rq0.thenDo rq1).thenDo rq2).thenDo ((rq3a.thenDo rq3b).thenDo rq3c)).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7
  have hpre_b := (rq8.thenDo rq9).thenDo rq10a
  have hpost := (((((rq10.thenDo rq11).thenDo (rq12a.thenDo rq12b)).thenDo rq13).thenDo rq14).thenDo rq15).thenDo rq16
  refine ⟨q16, (((GuardedRunsLe.of_exact (hpre_a.thenDo hpre_b)).thenDo rbr).thenDo (GuardedRunsLe.of_exact hpost)).mono (by omega) (by omega),
    hp16, hx1_16, (hr16 .x10 (by decide)).trans (hx10_15.trans hinv14.hs6),
    (hr16 .x18 (by decide)).trans ((hr15 .x18 (by decide)).trans hx18_14),
    (hr16 .x19 (by decide)).trans ((hr15 .x19 (by decide)).trans hx19_14), hinv16,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun a ha hd => by
      have hnw : ∀ j < 15, a ≠ m.subDescPtr + 8 * j := fun j hj heq => by omega
      rw [hfr_hi a ha (hnw 10 (by decide)) (hnw 11 (by decide)) (hnw 12 (by decide)) (hnw 13 (by decide)) (hnw 14 (by decide)),
          hf9 a ha (hnw 9 (by decide)), hf8 a ha (hnw 8 (by decide)), hf7 a ha (hnw 7 (by decide)), hf6 a ha (hnw 6 (by decide)),
          hf5 a ha (hnw 5 (by decide)), hf4 a ha (hnw 4 (by decide)), hf3 a ha (hnw 3 (by decide)), hmeq_3b,
          hf2 a ha (hnw 2 (by decide)), hf1 a ha (hnw 1 (by decide)), hf0 a ha (hnw 0 (by decide))]⟩ <;> dsimp only [DualBCompressCfg.crCfg]
  · rw [hfr_hi _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hmeq_3b, hf2 _ (by omega) (by omega), hf1 _ (by omega) (by omega), show m.subDescPtr + 0 = m.subDescPtr + 8 * 0 by omega, hw0, hs2]
  · rw [hfr_hi _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hmeq_3b, hf2 _ (by omega) (by omega), show m.subDescPtr + 8 = m.subDescPtr + 8 * 1 by omega, hw1]; exact ctx.hdesc.hLZ
  · rw [hfr_hi _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hmeq_3b, show m.subDescPtr + 16 = m.subDescPtr + 8 * 2 by omega, hw2]; exact ctx.hdesc.hLres
  · rw [hfr_hi _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), show m.subDescPtr + 24 = m.subDescPtr + 8 * 3 by omega, hw3, hx6_3b, hx5_3a', sext12_one, bv64_add]
  · rw [hfr_hi _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), show m.subDescPtr + 32 = m.subDescPtr + 8 * 4 by omega, hw4, hr3c .x5, hr3b .x5 (by decide), hx5_3a']
  · rw [hfr_hi _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), show m.subDescPtr + 40 = m.subDescPtr + 8 * 5 by omega, hw5]; exact ctx.hdesc.hLlo
  · rw [hfr_hi _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), show m.subDescPtr + 48 = m.subDescPtr + 8 * 6 by omega, hw6]; exact ctx.hdesc.hwlo
  · rw [hfr_hi _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), show m.subDescPtr + 56 = m.subDescPtr + 8 * 7 by omega, hw7]; exact ctx.hdesc.hLacc
  · rw [hfr_hi _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hf9 _ (by omega) (by omega), show m.subDescPtr + 64 = m.subDescPtr + 8 * 8 by omega, hw8]; exact ctx.hdesc.hd_buf
  · rw [hfr_hi _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), show m.subDescPtr + 72 = m.subDescPtr + 8 * 9 by omega, hw9]; exact ctx.hdesc.hT_buf
  · rw [hmeq_16, hf14 _ (by omega) (by omega), hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hmeq_12a, hf11 _ (by omega) (by omega), show m.subDescPtr + 80 = m.subDescPtr + 8 * 10 by omega, hw10, hx5_b]
  · rw [hmeq_16, hf14 _ (by omega) (by omega), hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hmeq_12a, show m.subDescPtr + 88 = m.subDescPtr + 8 * 11 by omega, hw11]; exact ctx.hdesc.hz_buf
  · rw [hmeq_16, hf14 _ (by omega) (by omega), hf13 _ (by omega) (by omega), show m.subDescPtr + 96 = m.subDescPtr + 8 * 12 by omega, hw12, hx5_12a, hinv11.hs1, da_sext12_256, bv64_add]
  · rw [hmeq_16, hf14 _ (by omega) (by omega), show m.subDescPtr + 104 = m.subDescPtr + 8 * 13 by omega, hw13, hr12b .x18, hr12a .x18 (by decide), hr11 .x18 (by decide), hr10 .x18, hx18_b, hkeep9 .x18 (Or.inl rfl), hs2]
  · rw [hmeq_16, show m.subDescPtr + 112 = m.subDescPtr + 8 * 14 by omega, hw14, hr13 .x18, hr12b .x18, hr12a .x18 (by decide), hr11 .x18 (by decide), hr10 .x18, hx18_b, hkeep9 .x18 (Or.inl rfl), hs2]

private theorem db_stage6_compround_spec {regions image base c m s0 s6 s0_rel}
    (ctx : DBCtx regions image base c m s0) (inv : DBInv c m s0 s6)
    (hs0_lt : s0_rel < c.k) (hpc : s6.pc = pcAt (base + 124))
    (hs2 : s6.getReg .x18 = BitVec.ofNat 64 (c.k - s0_rel))
    (hs3 : s6.getReg .x19 = BitVec.ofNat 64 s0_rel)
    (hcr_fit : CompRoundFit (c.crCfg (c.k - s0_rel)).base
      (fun i => getS s6 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0)
      (fun i j => getS s6 (m.T_buf + 8 * ((i * (c.k - s0_rel) + j) * c.L_inv)) c.L_inv)
      (fun i j => getS s6 ((if c.enable_ulo = 0 then m.T_buf else m.u_lo_buf) +
        8 * ((i * (c.k - s0_rel) + j) * c.L_mu_lo)) c.L_mu_lo)) :
    let k_out := c.k - s0_rel
    ∃ s7 : State, GuardedRunsLe regions image s6 s7 (32 + crsTotalCyc (c.crCfg k_out)) (32 + crsTotalCyc (c.crCfg k_out)) ∧
      s7.pc = pcAt (base + 157) ∧ DBInv c m s0 s7 ∧
      s7.getReg .x18 = BitVec.ofNat 64 k_out ∧ s7.getReg .x19 = BitVec.ofNat 64 s0_rel ∧
      readUnitUpperH16Mat s7 m.U_buf k_out = readUnitUpperH16Mat s6 m.U_buf k_out ∧
      ∀ i < k_out, ∀ j < k_out,
        getS s7 (m.z_buf + 8 * ((i * k_out + j) * c.L_Z)) c.L_Z =
          compRoundZRef (c.crCfg k_out).base
            (fun r => getS s6 (m.d_buf + 8 * (r * c.L_u0)) c.L_u0)
            (fun r col => getS s6 (m.T_buf + 8 * ((r * k_out + col) * c.L_inv)) c.L_inv)
            (fun r col => getS s6 ((if c.enable_ulo = 0 then m.T_buf else m.u_lo_buf) +
              8 * ((r * k_out + col) * c.L_mu_lo)) c.L_mu_lo)
            i j := by
  dsimp only
  set k_out := c.k - s0_rel
  have hk1 : 1 ≤ k_out := by omega
  have hkt : k_out ≤ c.k := by omega
  let cr := c.crCfg k_out
  let ulo_use := if c.enable_ulo = 0 then m.T_buf else m.u_lo_buf
  let cm : CompRoundStridedMem := { desc_ptr := m.subDescPtr, d_ptr := m.d_buf, u_hi_ptr := m.T_buf, u_lo_ptr := ulo_use, z_ptr := m.z_buf, scratch_ptr := m.subScrPtr }
  obtain ⟨t, rt, hpt, hra_t, hx10_t, hx18_t, hx19_t, hinv_t, hcm_desc, hmem_t⟩ := db_stage6_build_desc ctx inv hs0_lt hpc hs2 hs3
  have hcm_ok : cm.Ok regions image cr := db_stage6_ok ctx hs0_lt
  have hd_t : ∀ i < k_out, getS t (cm.dEntry cr i) cr.L_u0 = getS s6 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0 := fun i hi =>
    getS_congr_ptr fun w hw => hmem_t.rdW_eq (by
      dsimp only [CompRoundStridedMem.dEntry, cm, cr, DualBCompressCfg.crCfg, CompRoundStridedCfg.L_u0, CompRoundCfg.L_u0] at hw ⊢
      have := ctx.hm.hd.lt_pow64; have h1 : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 (by omega); rw [Nat.succ_mul] at h1; unfold DualBCompressCfg.L_u0 at h1 this; omega) (by
      dsimp only [CompRoundStridedMem.dEntry, cm, cr, DualBCompressCfg.crCfg, CompRoundStridedCfg.L_u0, CompRoundCfg.L_u0] at hw ⊢
      have h1 : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 (by omega); rw [Nat.succ_mul] at h1
      rcases ctx.hm.hdisj_d_w with hd | hd <;> [left; right] <;> unfold DualBCompressMem.subDescPtr at * <;> (try unfold DualBCompressCfg.workWords at hd) <;> unfold DualBCompressCfg.L_u0 at * <;> omega)
  have huhi_t : ∀ i < k_out, ∀ j < k_out, getS t (cm.uHiEntry cr i j) cr.L_mu_hi =
      getS s6 (m.T_buf + 8 * ((i * k_out + j) * c.L_inv)) c.L_inv := fun i hi j hj =>
    getS_congr_ptr fun w hw => hmem_t.rdW_eq (by have := (hcm_ok.uHiEntry_buf hi hj).lt_pow64; omega) (by
      dsimp only [CompRoundStridedMem.uHiEntry, cm, cr, DualBCompressCfg.crCfg, CompRoundStridedCfg.L_mu_hi] at hw ⊢
      have h1 : (i + 1) * k_out ≤ k_out * k_out := Nat.mul_le_mul_right k_out hi; rw [Nat.succ_mul] at h1
      have h2 : (i * k_out + j + 1) * c.L_inv ≤ c.k * c.k * c.L_inv := Nat.mul_le_mul_right c.L_inv (by have := Nat.mul_le_mul hkt hkt; omega); rw [Nat.succ_mul] at h2
      rcases ctx.hm.hdisj_T_w with hd | hd <;> [left; right] <;> unfold DualBCompressMem.subDescPtr at * <;> (try unfold DualBCompressCfg.workWords at hd) <;> omega)
  have hulo_t : ∀ i < k_out, ∀ j < k_out, i < j → getS t (cm.uLoEntry cr i j) cr.L_mu_lo =
      getS s6 (ulo_use + 8 * ((i * k_out + j) * c.L_mu_lo)) c.L_mu_lo := fun i hi j hj _ =>
    getS_congr_ptr fun w hw => hmem_t.rdW_eq (by have := (hcm_ok.uLoEntry_buf hi hj).lt_pow64; omega) (by
      dsimp only [CompRoundStridedMem.uLoEntry, cm, cr, ulo_use, DualBCompressCfg.crCfg, CompRoundStridedCfg.L_mu_lo] at hw ⊢
      have h1 : (i + 1) * k_out ≤ k_out * k_out := Nat.mul_le_mul_right k_out hi; rw [Nat.succ_mul] at h1
      rcases ctx.hc.hulo_flag with hu0 | hu1
      · have ⟨hLeq, _⟩ := ctx.hc.hulo0_eq hu0; simp only [hu0, ↓reduceIte, hLeq] at hw ⊢
        have h2 : (i * k_out + j + 1) * c.L_inv ≤ c.k * c.k * c.L_inv := Nat.mul_le_mul_right c.L_inv (by have := Nat.mul_le_mul hkt hkt; omega); rw [Nat.succ_mul] at h2
        rcases ctx.hm.hdisj_T_w with hd | hd <;> [left; right] <;> unfold DualBCompressMem.subDescPtr at * <;> (try unfold DualBCompressCfg.workWords at hd) <;> omega
      · simp only [hu1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hw ⊢
        have h2 : (i * k_out + j + 1) * c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo := Nat.mul_le_mul_right c.L_mu_lo (by have := Nat.mul_le_mul hkt hkt; omega); rw [Nat.succ_mul] at h2
        rcases ctx.hm.hdisj_ulo_w hu1 with hd | hd <;> [left; right] <;> unfold DualBCompressMem.subDescPtr at * <;> (try unfold DualBCompressCfg.workWords at hd) <;> omega)
  have hfit_t := compRoundFit_congr hd_t huhi_t hulo_t hcr_fit
  have hsl_cr := ctx.sl_sub.2.2.2.2.2.2.2.2.1
  obtain ⟨u1, ru1, hpu1, hfull_u1, hmod_u1, hz_out⟩ :=
    compRoundTriStrided_spec (ret := base + 155) hsl_cr (ctx.hc.cr_valid hk1 hkt) hcm_ok hcm_desc
      (by rw [compRoundTriStridedCode_length]; exact db_base_add_lt ctx.hbase (by unfold dbOffCR; decide))
      (db_base_lt ctx.hbase (by decide)) hpt hra_t hx10_t hfit_t
  have hpu1' : u1.pc = pcAt (base + 124 + 31) := by simpa only [Nat.add_assoc] using hpu1
  obtain ⟨s7, rs7, hps7, hms7, hrs7⟩ := step_j_ex (regions := regions) (fetch_of_slice ctx.sl_b6 (k := 31) (by decide) hpu1') hpu1' (pm_pcAt_jl base (by omega) (by decide) (by decide))
  have hscr_le : (c.crCfg k_out).scratchWords ≤ c.subScratchWords :=
    le_trans (DualBCompressCfg.crCfg_scratch_le hkt) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hkkZ : k_out * k_out * c.L_Z ≤ c.k * c.k * c.L_Z := Nat.mul_le_mul_right c.L_Z (Nat.mul_le_mul hkt hkt)
  have hmod_tot : MemExcept t s7 (cm.ModRange cr) := hmod_u1.trans (MemExcept.of_mem_eq hms7 _)
  have hinv_s7 := hinv_t.preserve ctx hmod_tot
    (fun a ha => by
      unfold CompRoundStridedMem.ModRange at ha; dsimp only [cm, cr, DualBCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z] at ha
      rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · right; right; right; right; right; right; right; left; exact ⟨h1', by omega⟩
      · right; right; right; right; right; right; right; right; right; dsimp only [DualBCompressCfg.crCfg] at hscr_le; unfold DualBCompressMem.subScrPtr DualBCompressCfg.workWords at *; exact ⟨by omega, by omega⟩)
    (fun a ⟨h1', h2'⟩ ha => by
      unfold CompRoundStridedMem.ModRange at ha; dsimp only [cm, cr, DualBCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z] at ha
      rcases ha with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rcases ctx.hm.hdisj_z_w with hd | hd <;> (try unfold DualBCompressCfg.workWords at hd) <;> omega
      · unfold DualBCompressMem.subScrPtr at h3; omega)
    (fun r hr _ _ _ _ _ => (hrs7 r).trans (hfull_u1 r hr))
  have hmem_s7_s6 : MemExcept s6 s7 (fun a => InRange a m.z_buf (m.z_buf + 8 * (c.k * c.k * c.L_Z)) ∨ InRange a m.work_ptr (m.work_ptr + 8 * c.workWords)) :=
    (MemExcept.of_memOnlyIn (P := fun a => InRange a m.work_ptr (m.work_ptr + 8 * c.workWords)) hmem_t (fun _ h1' h2' => by unfold DualBCompressMem.subDescPtr DualBCompressCfg.workWords at *; exact ⟨by omega, by omega⟩)).mono (fun _ h => Or.inr h) |>.trans
      (hmod_tot.mono fun _ ha => by
        unfold CompRoundStridedMem.ModRange at ha; dsimp only [cm, cr, DualBCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z] at ha
        rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · left; exact ⟨h1', by omega⟩
        · right; dsimp only [DualBCompressCfg.crCfg] at hscr_le; unfold DualBCompressMem.subScrPtr DualBCompressCfg.workWords at *; exact ⟨by omega, by omega⟩)
  refine ⟨s7, ((rt.thenDo ru1).thenDo (GuardedRunsLe.of_exact rs7)).mono (by omega) (by omega), hps7, hinv_s7,
    (hrs7 .x18).trans ((hfull_u1 .x18 (Or.inr (by decide))).trans hx18_t),
    (hrs7 .x19).trans ((hfull_u1 .x19 (Or.inr (by decide))).trans hx19_t),
    readUnitUpperH16Mat_eq_of_memExcept ctx.hm.hU hkt hmem_s7_s6 (fun dw hdw h => by
      rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rcases ctx.hm.hdisj_U_z with hd | hd <;> omega
      · rcases ctx.hm.hdisj_U_w with hd | hd <;> omega),
    fun i hi j hj => by
      rw [show getS s7 _ c.L_Z = getS u1 _ c.L_Z from getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hms7]]
      have hz := hz_out i hi j hj
      dsimp only [CompRoundStridedMem.zEntry, cm, cr, DualBCompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z] at hz
      rw [hz]; unfold compRoundZRef
      exact congrArg (fun p => p.1 j) (compRoundRowAux_congr (s := k_out) hd_t huhi_t hulo_t hi le_rfl)⟩

-- =====================================================================
-- Section 4: Stage 7 (`formatYukonInputCode` + Epilogue) & Master Spec
-- =====================================================================

private theorem db_stage7_yukon_epi_spec {regions image base c m s0 s7 s0_rel}
    (ctx : DBCtx regions image base c m s0) (inv : DBInv c m s0 s7)
    (hs0_lt : s0_rel < c.k) (hpc : s7.pc = pcAt (base + 157))
    (hs2 : s7.getReg .x18 = BitVec.ofNat 64 (c.k - s0_rel))
    (hs3 : s7.getReg .x19 = BitVec.ofNat 64 s0_rel) :
    let k_out := c.k - s0_rel
    ∃ s8 : State, GuardedRunsLe regions image s7 s8 (16 + formatYukonInputCyc k_out c.L_Z c.L_out) (16 + formatYukonInputCyc k_out c.L_Z c.L_out) ∧
      s8.pc = pcAt (base + 173) ∧
      s8.getReg .x10 = BitVec.ofNat 64 k_out ∧ s8.getReg .x11 = BitVec.ofNat 64 s0_rel ∧
      (∀ r, IsFullCalleeSaved r → s8.getReg r = s0.getReg r) ∧
      MemExcept s0 s8 (m.ModRange c) ∧
      readUnitUpperH16Mat s8 m.U_buf k_out = readUnitUpperH16Mat s7 m.U_buf k_out ∧
      (∀ i < k_out, ∀ j < k_out, getS s8 (m.z_buf + 8 * ((i * k_out + j) * c.L_Z)) c.L_Z = getS s7 (m.z_buf + 8 * ((i * k_out + j) * c.L_Z)) c.L_Z) ∧
      rdW s8 m.yukon_in_ptr = BitVec.ofNat 64 k_out ∧
      (∀ i < k_out, ∀ j < k_out,
        getS s8 (yukonOutEntry m.yukon_in_ptr k_out c.L_out i j) c.L_out =
          if i ≤ j then getS s7 (yukonZEntry m.z_buf k_out c.L_Z i j) c.L_Z else 0) := by
  dsimp only; have hsl := ctx.sl_b7; set k_out := c.k - s0_rel
  have hkt : k_out ≤ c.k := by omega
  have hpc0 : s7.pc = pcAt (base + 157 + 0) := hpc
  have hw_ge : 8 ≤ c.workWords := by unfold DualBCompressCfg.workWords; omega
  obtain ⟨t1, rt1, hp1, hm1, hx10_1, hr1⟩ := step_ld_word (i := 26) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hdesc (by decide) (by decide) inv.hs0 (by decide)
  obtain ⟨t2, rt2, hp2, hm2, hx11_2, hr2⟩ := step_ld_word (i := 25) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 ctx.hm.hdesc (by decide) (by decide) ((hr1 .x8 (by decide)).trans inv.hs0) (by decide)
  obtain ⟨t3, rt3, hp3, hm3, hx12_3, hr3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 (by decide)
  obtain ⟨t4, rt4, hp4, hm4, hx13_4, hr4⟩ := step_ld_word (i := 7) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 ctx.hm.hdesc (by decide) (by decide) ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0))) (by decide)
  obtain ⟨t5, rt5, hp5, hm5, hx14_5, hr5⟩ := step_ld_word (i := 14) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 ctx.hm.hdesc (by decide) (by decide) ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0)))) (by decide)
  obtain ⟨t6, rt6, hp6, hm6, hx1_6, hr6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm6_7 : t6.mem = s7.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  have hkkO : 1 + k_out * k_out * c.L_out ≤ 1 + c.k * c.k * c.L_out := Nat.add_le_add_left (Nat.mul_le_mul_right c.L_out (Nat.mul_le_mul hkt hkt)) 1
  have hkkZ : k_out * k_out * c.L_Z ≤ c.k * c.k * c.L_Z := Nat.mul_le_mul_right c.L_Z (Nat.mul_le_mul hkt hkt)
  have hsl_yk := ctx.sl_sub.2.2.2.2.2.2.2.2.2
  have hyk_sub : BufOk regions image m.yukon_in_ptr (1 + k_out * k_out * c.L_out) true := ctx.hm.hyukon.sub (off := 0) (by omega)
  have hz_sub : BufOk regions image m.z_buf (k_out * k_out * c.L_Z) false := ctx.hm.hz.toRead.sub (off := 0) (by omega)
  obtain ⟨u1, ru1, hpu1, _, hfull_u1, hmem_u1, hhdr_u1, hmat_u1⟩ :=
    formatYukonInput_spec (retPC := pcAt (base + 163)) hsl_yk hyk_sub hz_sub
      (by rcases ctx.hm.hdisj_yk_z with h | h <;> [left; right] <;> omega)
      (by have := ctx.hc.hak_le_n; have := ctx.hc.hn_bound; omega)
      ctx.hc.hLZ_pos ctx.hc.hLout_ge (by have := ctx.hc.hLout_bound; omega)
      hp6 (by rw [hx1_6]) (pcAt_aligned4 _)
      ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans (hx10_1.trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hyukon)))))))
      ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans (hx11_2.trans ((by unfold rdW MachineState.getMem; rw [hm1] : rdW t1 _ = rdW s7 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hz_buf)))))))
      ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans ((hr4 .x12 (by decide)).trans (hx12_3.trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hs2))))))
      ((hr6 .x13 (by decide)).trans ((hr5 .x13 (by decide)).trans (hx13_4.trans ((by unfold rdW MachineState.getMem; rw [hm3, hm2, hm1] : rdW t3 _ = rdW s7 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hLZ)))))
      ((hr6 .x14 (by decide)).trans (hx14_5.trans ((by unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1] : rdW t4 _ = rdW s7 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hLout))))
  have hmem_u1_s7 : MemExcept s7 u1 (fun a => InRange a m.yukon_in_ptr (m.yukon_in_ptr + 8 * (1 + k_out * k_out * c.L_out))) :=
    (MemExcept.of_mem_eq hm6_7 _).trans (MemExcept.of_memOnlyIn hmem_u1 (fun _ h1' h2' => ⟨h1', h2'⟩))
  have hinv_u1 := inv.preserve ctx hmem_u1_s7
    (fun a ⟨h1', h2'⟩ => by right; right; right; right; right; right; right; right; left; exact ⟨h1', by omega⟩)
    (fun a ⟨h1', h2'⟩ ⟨h3, h4⟩ => by rcases ctx.hm.hdisj_yk_w with hd | hd <;> (try unfold DualBCompressCfg.workWords at hd) <;> omega)
    (fun r hr h1' _ _ _ _ => (hfull_u1 r hr).trans ((hr6 r h1').trans ((hr5 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.2.2).trans ((hr4 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.2.1).trans ((hr3 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.1).trans ((hr2 r (fullCalleeSaved_ne_temp hr).2.2.2.2.1).trans (hr1 r (fullCalleeSaved_ne_temp hr).2.2.2.1)))))))
  have hx18_u1 : u1.getReg .x18 = BitVec.ofNat 64 k_out := (hfull_u1 .x18 (Or.inr (by decide))).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hs2))))))
  have hx19_u1 : u1.getReg .x19 = BitVec.ofNat 64 s0_rel := (hfull_u1 .x19 (Or.inr (by decide))).trans ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19 (by decide)).trans ((hr1 .x19 (by decide)).trans hs3))))))
  have hpu1' : u1.pc = pcAt (base + 157 + 6) := hpu1
  obtain ⟨e0, re0, hpe0, hme0, hx10_e0, hre0⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hpu1') hpu1' (by decide)
  obtain ⟨e1, re1, hpe1, hme1, hx11_e1, hre1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hpe0) hpe0 (by decide)
  have hx9_e1 : e1.getReg .x9 = BitVec.ofNat 64 m.work_ptr := (hre1 .x9 (by decide)).trans ((hre0 .x9 (by decide)).trans hinv_u1.hs1)
  obtain ⟨e2, re2, hpe2, hme2, hx1_e2, hre2⟩ := step_ld_word (i := 0) (fetch_of_slice hsl (k := 8) (by decide) hpe1) hpe1 ctx.hm.hwork.toRead (by omega) (by decide) hx9_e1 (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hx8_e3, hre3⟩ := step_ld_word (i := 1) (fetch_of_slice hsl (k := 9) (by decide) hpe2) hpe2 ctx.hm.hwork.toRead (by omega) (by decide) ((hre2 .x9 (by decide)).trans hx9_e1) (by decide)
  obtain ⟨e4, re4, hpe4, hme4, hx18_e4, hre4⟩ := step_ld_word (i := 3) (fetch_of_slice hsl (k := 10) (by decide) hpe3) hpe3 ctx.hm.hwork.toRead (by omega) (by decide) ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans hx9_e1)) (by decide)
  obtain ⟨e5, re5, hpe5, hme5, hx19_e5, hre5⟩ := step_ld_word (i := 4) (fetch_of_slice hsl (k := 11) (by decide) hpe4) hpe4 ctx.hm.hwork.toRead (by omega) (by decide) ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans hx9_e1))) (by decide)
  obtain ⟨e6, re6, hpe6, hme6, hx20_e6, hre6⟩ := step_ld_word (i := 5) (fetch_of_slice hsl (k := 12) (by decide) hpe5) hpe5 ctx.hm.hwork.toRead (by omega) (by decide) ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans hx9_e1)))) (by decide)
  obtain ⟨e7, re7, hpe7, hme7, hx21_e7, hre7⟩ := step_ld_word (i := 6) (fetch_of_slice hsl (k := 13) (by decide) hpe6) hpe6 ctx.hm.hwork.toRead (by omega) (by decide) ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans hx9_e1))))) (by decide)
  obtain ⟨e8, re8, hpe8, hme8, hx22_e8, hre8⟩ := step_ld_word (i := 7) (fetch_of_slice hsl (k := 14) (by decide) hpe7) hpe7 ctx.hm.hwork.toRead (by omega) (by decide) ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans hx9_e1)))))) (by decide)
  obtain ⟨e9, re9, hpe9, hme9, hx9_e9, hre9⟩ := step_ld_word (i := 2) (fetch_of_slice hsl (k := 15) (by decide) hpe8) hpe8 ctx.hm.hwork.toRead (by omega) (by decide) ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans hx9_e1))))))) (by decide)
  have hme9_u1 : e9.mem = u1.mem := hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hme0))))))))
  have hpre := ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6
  have hepi := ((((((((re0.thenDo re1).thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9
  refine ⟨e9, (((GuardedRunsLe.of_exact hpre).thenDo ru1).thenDo (GuardedRunsLe.of_exact hepi)).mono (by omega) (by omega),
    by simpa only [Nat.add_assoc] using hpe9,
    (hre9 .x10 (by decide)).trans ((hre8 .x10 (by decide)).trans ((hre7 .x10 (by decide)).trans ((hre6 .x10 (by decide)).trans ((hre5 .x10 (by decide)).trans ((hre4 .x10 (by decide)).trans ((hre3 .x10 (by decide)).trans ((hre2 .x10 (by decide)).trans ((hre1 .x10 (by decide)).trans (hx10_e0.trans hx18_u1))))))))),
    (hre9 .x11 (by decide)).trans ((hre8 .x11 (by decide)).trans ((hre7 .x11 (by decide)).trans ((hre6 .x11 (by decide)).trans ((hre5 .x11 (by decide)).trans ((hre4 .x11 (by decide)).trans ((hre3 .x11 (by decide)).trans ((hre2 .x11 (by decide)).trans (hx11_e1.trans ((hre0 .x19 (by decide)).trans hx19_u1))))))))),
    fun r hr => ?_, hinv_u1.hmod.trans (MemExcept.of_mem_eq hme9_u1 _),
    readUnitUpperH16Mat_eq_of_memExcept ctx.hm.hU hkt (hmem_u1_s7.trans (MemExcept.of_mem_eq hme9_u1 _)) (fun dw hdw ⟨h3, h4⟩ => by
      rcases ctx.hm.hdisj_U_yk with hd | hd <;> omega),
    fun i hi j hj => getS_congr_ptr fun w hw => by
      have hidx : (i * k_out + j) * c.L_Z + w < k_out * k_out * c.L_Z := by
        have h1 : (i + 1) * k_out ≤ k_out * k_out := Nat.mul_le_mul_right k_out hi; rw [Nat.succ_mul] at h1
        have h2 : (i * k_out + j + 1) * c.L_Z ≤ k_out * k_out * c.L_Z := Nat.mul_le_mul_right c.L_Z (by omega); rw [Nat.succ_mul] at h2; omega
      rw [show rdW e9 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hme9_u1],
          hmem_u1.rdW_eq (by have := ctx.hm.hz.lt_pow64; omega) (by rcases ctx.hm.hdisj_yk_z with hd | hd <;> [right; left] <;> omega)]
      unfold rdW MachineState.getMem; rw [hm6_7],
    (by unfold rdW MachineState.getMem; rw [hme9_u1] : rdW e9 _ = rdW u1 _).trans hhdr_u1,
    fun i hi j hj => by
      rw [show getS e9 (yukonOutEntry _ _ _ _ _) c.L_out = getS u1 (yukonOutEntry _ _ _ _ _) c.L_out from getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hme9_u1], hmat_u1 i hi j hj]
      split_ifs
      · exact getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm6_7]
      · rfl⟩
  have hre : ∀ reg, reg ≠ .x1 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x18 → reg ≠ .x19 → reg ≠ .x20 → reg ≠ .x21 → reg ≠ .x22 → e9.getReg reg = u1.getReg reg :=
    fun reg h1' h8 h9 h10 h11 h18 h19 h20 h21 h22 =>
      (hre9 reg h9).trans ((hre8 reg h22).trans ((hre7 reg h21).trans ((hre6 reg h20).trans ((hre5 reg h19).trans ((hre4 reg h18).trans ((hre3 reg h8).trans ((hre2 reg h1').trans ((hre1 reg h11).trans (hre0 reg h10)))))))))
  have hld_eq : ∀ idx, rdW e1 (m.work_ptr + 8 * idx) = rdW u1 (m.work_ptr + 8 * idx) := fun idx => by unfold rdW MachineState.getMem; rw [hme1, hme0]
  rcases hr with rfl | hcs
  · exact (hre .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hinv_u1.hhi .x2 ⟨Or.inl rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)
  · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hre9 .x1 (by decide), hre8 .x1 (by decide), hre7 .x1 (by decide), hre6 .x1 (by decide), hre5 .x1 (by decide), hre4 .x1 (by decide), hre3 .x1 (by decide), hx1_e2, hld_eq 0]; exact hinv_u1.hsv0
    · rw [hre9 .x8 (by decide), hre8 .x8 (by decide), hre7 .x8 (by decide), hre6 .x8 (by decide), hre5 .x8 (by decide), hre4 .x8 (by decide), hx8_e3, show rdW e2 _ = rdW e1 _ by unfold rdW MachineState.getMem; rw [hme2], hld_eq 1]; exact hinv_u1.hsv1
    · rw [hx9_e9, show rdW e8 _ = rdW e1 _ by unfold rdW MachineState.getMem; rw [hme8, hme7, hme6, hme5, hme4, hme3, hme2], hld_eq 2]; exact hinv_u1.hsv2
    · rw [hre9 .x18 (by decide), hre8 .x18 (by decide), hre7 .x18 (by decide), hre6 .x18 (by decide), hre5 .x18 (by decide), hx18_e4, show rdW e3 _ = rdW e1 _ by unfold rdW MachineState.getMem; rw [hme3, hme2], hld_eq 3]; exact hinv_u1.hsv3
    · rw [hre9 .x19 (by decide), hre8 .x19 (by decide), hre7 .x19 (by decide), hre6 .x19 (by decide), hx19_e5, show rdW e4 _ = rdW e1 _ by unfold rdW MachineState.getMem; rw [hme4, hme3, hme2], hld_eq 4]; exact hinv_u1.hsv4
    · rw [hre9 .x20 (by decide), hre8 .x20 (by decide), hre7 .x20 (by decide), hx20_e6, show rdW e5 _ = rdW e1 _ by unfold rdW MachineState.getMem; rw [hme5, hme4, hme3, hme2], hld_eq 5]; exact hinv_u1.hsv5
    · rw [hre9 .x21 (by decide), hre8 .x21 (by decide), hx21_e7, show rdW e6 _ = rdW e1 _ by unfold rdW MachineState.getMem; rw [hme6, hme5, hme4, hme3, hme2], hld_eq 6]; exact hinv_u1.hsv6
    · rw [hre9 .x22 (by decide), hx22_e8, show rdW e7 _ = rdW e1 _ by unfold rdW MachineState.getMem; rw [hme7, hme6, hme5, hme4, hme3, hme2], hld_eq 7]; exact hinv_u1.hsv7
    · exact (hre .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hinv_u1.hhi .x23 ⟨Or.inr (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)
    · exact (hre .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hinv_u1.hhi .x24 ⟨Or.inr (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)
    · exact (hre .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hinv_u1.hhi .x25 ⟨Or.inr (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)
    · exact (hre .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hinv_u1.hhi .x26 ⟨Or.inr (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)
    · exact (hre .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hinv_u1.hhi .x27 ⟨Or.inr (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)

/-- Strictly-upper congruence for `compRoundRowAux`: only requires `uHi₁ r col = uHi₂ r col` for `r < col`. -/
private theorem compRoundRowAux_congr_lt {k L_res w_hi w_lo : Nat}
    {d₁ d₂ : Nat → Int} {uHi₁ uHi₂ uLo₁ uLo₂ : Nat → Nat → Int}
    (hd : ∀ r < k, d₁ r = d₂ r)
    (hhi : ∀ r < k, ∀ col < k, r < col → uHi₁ r col = uHi₂ r col)
    (hlo : ∀ r < k, ∀ col < k, r < col → uLo₁ r col = uLo₂ r col)
    {i s : Nat} (hi : i < k) (hs : s ≤ k) :
    compRoundRowAux L_res w_hi w_lo (d₁ i) (uHi₁ i) uLo₁ i s =
    compRoundRowAux L_res w_hi w_lo (d₂ i) (uHi₂ i) uLo₂ i s := by
  induction s with
  | zero => rfl
  | succ s' ih =>
    dsimp only [compRoundRowAux]; rw [ih (by omega)]
    split_ifs
    · rfl
    · rw [hd i hi]
    · rename_i h1 h2
      rw [hd i hi, hhi i hi s' (by omega) (by omega)]
      have hsum :
          (∑ l ∈ Finset.Ico i s', (compRoundRowAux L_res w_hi w_lo (d₂ i) (uHi₂ i) uLo₂ i s').2 l * uLo₁ l s') =
          ∑ l ∈ Finset.Ico i s', (compRoundRowAux L_res w_hi w_lo (d₂ i) (uHi₂ i) uLo₂ i s').2 l * uLo₂ l s' :=
        Finset.sum_congr rfl fun l hl => by have := Finset.mem_Ico.mp hl; rw [hlo l (by omega) s' (by omega) this.2]
      rw [hsum]

/-- Strictly-upper congruence for `CompRoundFit`. -/
private theorem compRoundFit_congr_lt {c : CompRoundCfg}
    {d₁ d₂ : Nat → Int} {uHi₁ uHi₂ uLo₁ uLo₂ : Nat → Nat → Int}
    (hd : ∀ r < c.k, d₁ r = d₂ r)
    (hhi : ∀ r < c.k, ∀ col < c.k, r < col → uHi₁ r col = uHi₂ r col)
    (hlo : ∀ r < c.k, ∀ col < c.k, r < col → uLo₁ r col = uLo₂ r col)
    (hfit : CompRoundFit c d₂ uHi₂ uLo₂) :
    CompRoundFit c d₁ uHi₁ uLo₁ := by
  refine ⟨fun i hi => by rw [hd i hi]; exact hfit.hdiag_z i hi,
    fun i hi j hj hij => by rw [hd i hi, hhi i hi j hj hij]; exact hfit.hu0 i hi j hj hij,
    fun i hi j hj hij m hm1 hm2 => by
      rw [compRoundRowAux_congr_lt hd hhi hlo hi (by omega)]
      have hsum :
          (∑ l ∈ Finset.Ico i m, (compRoundRowAux c.L_res c.w_hi c.w_lo (d₂ i) (uHi₂ i) uLo₂ i j).2 l * uLo₁ l j) =
          ∑ l ∈ Finset.Ico i m, (compRoundRowAux c.L_res c.w_hi c.w_lo (d₂ i) (uHi₂ i) uLo₂ i j).2 l * uLo₂ l j :=
        Finset.sum_congr rfl fun l hl => by have := (Finset.mem_Ico.mp hl).2; rw [hlo l (by omega) j hj (by omega)]
      rw [hsum]; exact hfit.hacc i hi j hj hij m hm1 hm2,
    fun i hi j hj hij => by
      rw [compRoundRowAux_congr_lt hd hhi hlo hi (by omega)]
      have hsum :
          (∑ l ∈ Finset.Ico i j, (compRoundRowAux c.L_res c.w_hi c.w_lo (d₂ i) (uHi₂ i) uLo₂ i j).2 l * uLo₁ l j) =
          ∑ l ∈ Finset.Ico i j, (compRoundRowAux c.L_res c.w_hi c.w_lo (d₂ i) (uHi₂ i) uLo₂ i j).2 l * uLo₂ l j :=
        Finset.sum_congr rfl fun l hl => by have := Finset.mem_Ico.mp hl; rw [hlo l (by omega) j hj this.2]
      rw [hsum]; exact hfit.hcorr i hi j hj hij,
    fun i hi j hj hij => by
      rw [compRoundRowAux_congr_lt hd hhi hlo hi (by omega), hd i hi, hhi i hi j hj hij]
      have hsum :
          (∑ l ∈ Finset.Ico i j, (compRoundRowAux c.L_res c.w_hi c.w_lo (d₂ i) (uHi₂ i) uLo₂ i j).2 l * uLo₁ l j) =
          ∑ l ∈ Finset.Ico i j, (compRoundRowAux c.L_res c.w_hi c.w_lo (d₂ i) (uHi₂ i) uLo₂ i j).2 l * uLo₂ l j :=
        Finset.sum_congr rfl fun l hl => by have := Finset.mem_Ico.mp hl; rw [hlo l (by omega) j hj this.2]
      rw [hsum]; exact hfit.hucur i hi j hj hij⟩

/-- Reference capped squared diagonal value on suffix `[a + s0_rel, a + k)` for Mode B. -/
def dualBRefDCap (c : DualBCompressCfg) (m : DualBCompressMem) (s0 : State) (s0_rel i : Nat) : Nat :=
  let v := getU s0 (dSubPtr m.D_base c.L_D (c.a + s0_rel) + 8 * (i * c.L_D)) c.L_D
  if c.enable_cap = 0 then v else min v (getU s0 m.tau_sq_ptr c.L_D)

/-- Reference Mode B reversed reciprocal scaled diagonal `d_tilde'[i]`. -/
def dualBRefD (c : DualBCompressCfg) (m : DualBCompressMem) (s0 : State) (s0_rel : Nat)
    (hs0_lt : s0_rel < c.k) (i : Nat) : Int :=
  let k_out := c.k - s0_rel
  let d_min := (Finset.range k_out).inf' (Finset.nonempty_range_iff.mpr (by omega)) (fun j => dualBRefDCap c m s0 s0_rel j)
  ((getU s0 m.H_ptr c.L_Z * Nat.sqrt ((2 ^ (128 * c.w_sqrt) * d_min) / dualBRefDCap c m s0 s0_rel (k_out - 1 - i)) *
    2 ^ (64 * (c.L_res - c.w_sqrt)) : Nat) : Int)

/-- Reference Mode B size-reduced upper triangle `T[i, j]` (`W * T = U`). -/
def dualBRefT (c : DualBCompressCfg) (m : DualBCompressMem) (s0 : State) (s0_rel i j : Nat) : Int :=
  wtuTRef c.w_inv (dualBRefW c m s0 s0_rel) i j

/-- Reference Mode B low-precision upper triangle `U_lo[i, j]` from `T`. -/
def dualBRefULo (c : DualBCompressCfg) (m : DualBCompressMem) (s0 : State) (s0_rel i j : Nat) : Int :=
  let raw := dualBRefT c m s0 s0_rel i j
  if c.enable_ulo = 0 then raw else roundShiftWords raw (c.w_inv - c.w_lo)

/-- **Master Relocatable Single-Call `JALR` Specification for `dualBCompressJalrCode` (`174` instrs,
bundle `1,504` instrs):**
Runs the complete Dual Mode B (Dual-to-Primal) compression pipeline on zero-copy strided window
`[a, a + k)` inside an `n × n` host Cholesky table (ZERO copy RAM on `MU`, on-the-fly `W * T = U`
with compact `int16_t` `U_buf`), returns `a0 = k_out`, `a1 = s0_rel`, preserves
`sp + all 13 IsCalleeSaved`, frames memory via `MemExcept`, preserves `U_buf = wtuURef`, and
formats the exact Yukon `Challenge.lean` input buffer at `m.yukon_in_ptr`! -/
theorem dualBCompressJalr_spec {regions : MemoryRegions} {image : Image} {base : Nat}
    {c : DualBCompressCfg} {m : DualBCompressMem} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base dualBCompressBundleCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + dualBCompressBundleCode.length) < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hDpos_trim : c.enable_trim = 1 → ∀ i < c.k, 0 < getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * c.L_D * i) c.L_D)
    (hW_bnd : ∀ s0_rel < c.k, ∀ r col, r < col → col < c.k - s0_rel →
      -(2 ^ (64 * c.w_inv - 1) : Int) ≤ dualBRefW c m s0 s0_rel r col ∧
      dualBRefW c m s0 s0_rel r col ≤ (2 ^ (64 * c.w_inv - 1) : Int))
    (hH_pos : 0 < getU s0 m.H_ptr c.L_Z) (hH_lt : getU s0 m.H_ptr c.L_Z < 2 ^ (64 * c.L_Z - 1))
    (hDcap_pos : ∀ s0_rel < c.k, ∀ i < c.k - s0_rel, 0 < dualBRefDCap c m s0 s0_rel i)
    (hulo_fit : ∀ s0_rel < c.k, c.enable_ulo = 1 → ∀ i < c.k - s0_rel, ∀ j < c.k - s0_rel, i < j →
      let val := roundShiftWords (dualBRefT c m s0 s0_rel i j) (c.w_inv - c.w_lo);
      -(2 ^ (64 * c.L_mu_lo - 1) : Int) ≤ val ∧ val < (2 ^ (64 * c.L_mu_lo - 1) : Int))
    (hcr_fit : ∀ (s0_rel : Nat) (hs0 : s0_rel < c.k), CompRoundFit (c.crCfg (c.k - s0_rel)).base
      (dualBRefD c m s0 s0_rel hs0) (dualBRefT c m s0 s0_rel) (dualBRefULo c m s0 s0_rel)) :
    let logs : Nat → Nat := fun i => if i < c.k then intLog2BinSqSpec (getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * c.L_D * i) c.L_D) else 0
    ∃ (sf : State) (s0_rel : Nat) (hs0 : s0_rel < c.k),
      let k_out := c.k - s0_rel
      GuardedRunsLe regions image s0 sf (dualBCompressJalrCyc c k_out) (dualBCompressJalrCyc c k_out) ∧
      sf.pc = retPC ∧
      sf.getReg .x10 = BitVec.ofNat 64 k_out ∧ sf.getReg .x11 = BitVec.ofNat 64 s0_rel ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      (c.enable_trim = 0 → s0_rel = 0) ∧
      (c.enable_trim = 1 → ∀ u ∈ Finset.range c.k, suffixScale (logQuantDiag (t := c.k) logs) u ≤ suffixScale (logQuantDiag (t := c.k) logs) s0_rel) ∧
      readUnitUpperH16Mat sf m.U_buf k_out = Matrix.of (fun i j : Fin k_out => wtuURef c.w_inv (dualBRefW c m s0 s0_rel) i.val j.val) ∧
      (∀ i < k_out, ∀ j < k_out,
        getS sf (m.z_buf + 8 * ((i * k_out + j) * c.L_Z)) c.L_Z =
          compRoundZRef (c.crCfg k_out).base (dualBRefD c m s0 s0_rel hs0)
            (dualBRefT c m s0 s0_rel) (dualBRefULo c m s0 s0_rel) i j) ∧
      rdW sf m.yukon_in_ptr = BitVec.ofNat 64 k_out ∧
      (∀ i < k_out, ∀ j < k_out,
        getS sf (yukonOutEntry m.yukon_in_ptr k_out c.L_out i j) c.L_out =
          if i ≤ j then getS sf (yukonZEntry m.z_buf k_out c.L_Z i j) c.L_Z else 0) := by
  dsimp only
  have ctx : DBCtx regions image base c m s0 :=
    ⟨hslice, hc, hm, hdesc, by rw [dualBCompressBundleCode_length] at hbase; exact hbase⟩
  obtain ⟨s1, r0, hp1, hinv1, hs2_1, hs3_1⟩ := db_prologue_spec ctx hpc hx10
  obtain ⟨s2, s0_rel, r1, hp2, hinv2, hs0_lt, htrim0, hs2_2, hs3_2, hs4_2, hs5_2, htrim_opt⟩ :=
    db_stage1_trim_spec ctx hinv1 hp1 hs2_1 hs3_1 hDpos_trim
  obtain ⟨s3, r2, hp3, hinv3, hs2_3, hs3_3, hs4_3, hs5_3, hdcap_3⟩ :=
    db_stage2_cap_spec ctx hinv2 hs0_lt hp2 hs2_2 hs3_2 hs4_2 hs5_2
  obtain ⟨s4, r3, hp4, hinv4, hs2_4, hs3_4, hs4_4, hd4_3, hT_4, hU_4⟩ :=
    db_stage3_rev_wtu_spec ctx hinv3 hs0_lt hp3 hs2_3 hs3_3 hs4_3 hs5_3 (hW_bnd s0_rel hs0_lt)
  have hdcap_eq : ∀ i < c.k - s0_rel, getU s4 ((if c.enable_cap = 0 then dSubPtr m.D_base c.L_D (c.a + s0_rel) else m.d_cap_buf) + 8 * (i * c.L_D)) c.L_D = dualBRefDCap c m s0 s0_rel i :=
    fun i hi => (hd4_3 i hi).trans (hdcap_3 i hi)
  obtain ⟨s5, r4, hp5, hinv5, hs2_5, hs3_5, hd_5, hT_5, hU_5⟩ :=
    db_stage4_ext_scale_spec ctx hinv4 hs0_lt hp4 hs2_4 hs3_4 hs4_4 hH_pos hH_lt (fun i hi => by rw [hdcap_eq i hi]; exact hDcap_pos s0_rel hs0_lt i hi)
  have hinf_eq : (Finset.range (c.k - s0_rel)).inf' (Finset.nonempty_range_iff.mpr (by omega))
        (fun i => getU s4 ((if c.enable_cap = 0 then dSubPtr m.D_base c.L_D (c.a + s0_rel) else m.d_cap_buf) + 8 * (i * c.L_D)) c.L_D) =
      (Finset.range (c.k - s0_rel)).inf' (Finset.nonempty_range_iff.mpr (by omega)) (fun i => dualBRefDCap c m s0 s0_rel i) :=
    le_antisymm
      (Finset.le_inf' _ _ fun i hi => by rw [← hdcap_eq i (Finset.mem_range.mp hi)]; exact Finset.inf'_le _ hi)
      (Finset.le_inf' _ _ fun i hi => by rw [hdcap_eq i (Finset.mem_range.mp hi)]; exact Finset.inf'_le _ hi)
  have hd5_ref : ∀ i < c.k - s0_rel, getS s5 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0 = dualBRefD c m s0 s0_rel hs0_lt i := fun i hi => by
    rw [hd_5 i hi, hdcap_eq (c.k - s0_rel - 1 - i) (by omega), hinf_eq]; rfl
  have hT5_ref : ∀ i j, i ≤ j → j < c.k - s0_rel → getS s5 (m.T_buf + 8 * ((i * (c.k - s0_rel) + j) * c.L_inv)) c.L_inv = dualBRefT c m s0 s0_rel i j :=
    fun i j hij hj => (hT_5 i j hij hj).trans (hT_4 i j hij hj)
  obtain ⟨s6, r5, hp6, hinv6, hs2_6, hs3_6, hd_6, hT_6, hU_6, hulo_6⟩ :=
    db_stage5_ulo_spec ctx hinv5 hs0_lt hp5 hs2_5 hs3_5 (fun hu1 i hi j hj hij => by rw [hT5_ref i j (by omega) hj]; exact hulo_fit s0_rel hs0_lt hu1 i hi j hj hij)
  have hd6_ref : ∀ i < c.k - s0_rel, getS s6 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0 = dualBRefD c m s0 s0_rel hs0_lt i := fun i hi => (hd_6 i hi).trans (hd5_ref i hi)
  have hT6_ref : ∀ i < c.k - s0_rel, ∀ j < c.k - s0_rel, i ≤ j → getS s6 (m.T_buf + 8 * ((i * (c.k - s0_rel) + j) * c.L_inv)) c.L_inv = dualBRefT c m s0 s0_rel i j :=
    fun i _ j hj hij => (hT_6 i j hij hj).trans (hT5_ref i j hij hj)
  have hulo6_ref : ∀ i < c.k - s0_rel, ∀ j < c.k - s0_rel, i < j →
      getS s6 ((if c.enable_ulo = 0 then m.T_buf else m.u_lo_buf) + 8 * ((i * (c.k - s0_rel) + j) * c.L_mu_lo)) c.L_mu_lo =
      dualBRefULo c m s0 s0_rel i j := fun i hi j hj hij => by
    rw [hulo_6 i hi j hj hij, hT5_ref i j (by omega) hj]; rfl
  have hT6_lt : ∀ i < c.k - s0_rel, ∀ j < c.k - s0_rel, i < j → getS s6 (m.T_buf + 8 * ((i * (c.k - s0_rel) + j) * c.L_inv)) c.L_inv = dualBRefT c m s0 s0_rel i j :=
    fun i hi j hj hij => hT6_ref i hi j hj (by omega)
  have hfit_s6 := compRoundFit_congr_lt hd6_ref hT6_lt hulo6_ref (hcr_fit s0_rel hs0_lt)
  obtain ⟨s7, r6, hp7, hinv7, hs2_7, hs3_7, hU_7, hz_7⟩ := db_stage6_compround_spec ctx hinv6 hs0_lt hp6 hs2_6 hs3_6 hfit_s6
  obtain ⟨s8, r7, hp8, hx10_8, hx11_8, hfull_8, hmod_8, hU_8, hz_8, hhdr_8, hmat_8⟩ := db_stage7_yukon_epi_spec ctx hinv7 hs0_lt hp7 hs2_7 hs3_7
  have r_core := ((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7
  obtain ⟨sf, r_tot, hpf, hmf, hrf, hfull_f, hmod_f⟩ :=
    jalrWrap_spec ctx.sl_drv r_core (by rw [dualBCompressCore_length]; exact hp8)
      ((hfull_8 .x1 (Or.inr (Or.inl rfl))).trans hra) halign hfull_8 hmod_8
  have hU_f : readUnitUpperH16Mat sf m.U_buf (c.k - s0_rel) = readUnitUpperH16Mat s8 m.U_buf (c.k - s0_rel) :=
    readUnitUpperH16Mat_eq_of_memExcept ctx.hm.hU (by omega) (MemExcept.of_mem_eq hmf (fun _ => False)) (fun _ _ h => h)
  refine ⟨sf, s0_rel, hs0_lt, r_tot.mono (by unfold dualBCompressJalrCyc; omega) (by unfold dualBCompressJalrCyc; omega),
    hpf, (hrf .x10).trans hx10_8, (hrf .x11).trans hx11_8, hfull_f, hmod_f, htrim0, htrim_opt,
    hU_f.trans (hU_8.trans (hU_7.trans (hU_6.trans (hU_5.trans hU_4)))), ?_,
    (by unfold rdW MachineState.getMem; rw [hmf] : rdW sf _ = rdW s8 _).trans hhdr_8, ?_⟩
  · intro i hi j hj
    rw [show getS sf _ c.L_Z = getS s8 _ c.L_Z from getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf],
        hz_8 i hi j hj, hz_7 i hi j hj]
    unfold compRoundZRef; dsimp only [DualBCompressCfg.crCfg]
    exact congrArg (fun p => p.1 j) (compRoundRowAux_congr_lt (s := c.k - s0_rel) hd6_ref hT6_lt hulo6_ref hi le_rfl)
  · intro i hi j hj
    rw [show getS sf (yukonOutEntry _ _ _ _ _) c.L_out = getS s8 (yukonOutEntry _ _ _ _ _) c.L_out from getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf],
        hmat_8 i hi j hj]
    split_ifs
    · unfold yukonZEntry
      exact (hz_8 i hi j hj).symm.trans (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]).symm
    · rfl

end Compressor.Adapters
