import Submission.Compressor.Adapters.DualAMegaCore
import Submission.Compressor.Adapters.PrimalMega

/-!
# Dual Mode A Single-Call `JALR` Mega-Wrapper & Lift Wrappers (`Compressor.Adapters.DualAMega`)

Completes the relocatable, zero-stack, `IsFullCalleeSaved`-preserving Dual Mode A 2-call
`JALR x0, ra, 0` interface (`#3`) on top of `DualAMegaCore`:
1. **`dualACompressJalrCode` (`152` instrs, inside `dualACompressBundleCode` = `1,173` instrs):**
   - Stages 4–6 (`da_stage4_ulo_spec`, `da_stage5_compround_spec`, `da_stage6_yukon_epi_spec`)
     and master specification `dualACompressJalr_spec` returning `a0 = k_out`, `a1 = s0_rel`,
     preserving `sp + all 13 IsCalleeSaved`, framing memory via `MemExcept`, ZERO matrix inversion,
     ZERO copy RAM on host `n × n` `MU`, and formatting the exact Yukon `Challenge.lean` input.
2. **`dualALiftFromZJalrCode` (`21` instrs):**
   - Direct `JALR` zero-pad `(0_{s0}, y)` preserving `IsFullCalleeSaved` + `MemOnlyIn`
     for arbitrary 4B-aligned `retPC`.
3. **`dualALiftFromVJalrCode` (`32` instrs, inside `dualALiftBundleCode` = `230` instrs):**
   - Single-call `JALR` ambient dual recovery `y_suf = Zᵀ u` (`dualMatVecZTCode`) followed by
     zero-padding `y_pad = (0_{s0}, y_suf)` (`dualZeroPadCode`), preserving `IsFullCalleeSaved`
     and `MemExcept`, zero stack!
4. **`dualAMegaBundleCode` (`1,403` instrs = `1,173` compress + `230` lift):**
   - Unified relocatable Mode A bundle with `DualAMegaSlices.ofBundle`.
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal Compressor.Dual
open Matrix

-- =====================================================================
-- Section 1: Stage 4 (`dualPrepULoStridedCode`, PC `81..100 -> 101`)
-- =====================================================================

private theorem da_bv64_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  omega

private theorem da_stage4_ulo_spec {regions image base c m s0 s4 s0_rel}
    (ctx : DACtx regions image base c m s0) (inv : DAInv c m s0 s4)
    (hs0_lt : s0_rel < c.k) (hpc : s4.pc = pcAt (base + 81))
    (hs2 : s4.getReg .x18 = BitVec.ofNat 64 (c.k - s0_rel))
    (hs3 : s4.getReg .x19 = BitVec.ofNat 64 s0_rel)
    (hs5 : s4.getReg .x21 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_mu_hi c.n (c.a + s0_rel)))
    (hulo_fit : c.enable_ulo = 1 → ∀ i < c.k - s0_rel, ∀ j < c.k - s0_rel, i < j →
      let val := roundShiftWords (getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n (c.a + s0_rel) + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi) (c.w_hi - c.w_lo);
      -(2 ^ (64 * c.L_mu_lo - 1) : Int) ≤ val ∧ val < (2 ^ (64 * c.L_mu_lo - 1) : Int)) :
    let k_out := c.k - s0_rel
    let a_act := c.a + s0_rel
    let ulo_use := if c.enable_ulo = 0 then muSubPtr m.MU_base c.L_mu_hi c.n a_act else m.u_lo_buf
    let stride_lo := if c.enable_ulo = 0 then c.n else k_out
    ∃ s5 : State, GuardedRunsLe regions image s4 s5 (20 + prepULoStridedCyc k_out c.L_mu_lo) (20 + prepULoStridedCyc k_out c.L_mu_lo) ∧
      s5.pc = pcAt (base + 101) ∧ DAInv c m s0 s5 ∧
      s5.getReg .x18 = BitVec.ofNat 64 k_out ∧ s5.getReg .x19 = BitVec.ofNat 64 s0_rel ∧
      s5.getReg .x21 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_mu_hi c.n a_act) ∧
      (∀ i < k_out, getS s5 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0 = getS s4 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0) ∧
      (∀ i < k_out, ∀ j < k_out, i < j →
        getS s5 (ulo_use + 8 * ((i * stride_lo + j) * c.L_mu_lo)) c.L_mu_lo =
          if c.enable_ulo = 0 then getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n a_act + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi
          else roundShiftWords (getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n a_act + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi) (c.w_hi - c.w_lo)) := by
  dsimp only; have hsl := ctx.sl_b4
  set k_out := c.k - s0_rel; set a_act := c.a + s0_rel
  have hk1 : 1 ≤ k_out := by omega
  have hkt : k_out ≤ c.k := by omega
  have hpc0 : s4.pc = pcAt (base + 81 + 0) := hpc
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
      (hr2 .x21).trans ((hr1 .x21 (by decide)).trans hs5),
      fun i _ => getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm2, hm1],
      fun i hi j hj _ => by
        rw [hLeq]; refine getS_congr_ptr fun w hw => ?_
        rw [muSub_entry_eq, show m.MU_base + 8 * (((a_act + i) * c.n + (a_act + j)) * c.L_mu_hi) + 8 * w = m.MU_base + 8 * (((a_act + i) * c.n + (a_act + j)) * c.L_mu_hi + w) by omega]
        have hlt : ((a_act + i) * c.n + (a_act + j)) * c.L_mu_hi + w < c.n * c.n * c.L_mu_hi := by
          have h1 : (a_act + i + 1) * c.n ≤ c.n * c.n := Nat.mul_le_mul_right c.n (by have := ctx.hc.hak_le_n; omega); rw [Nat.succ_mul] at h1
          have h2 : ((a_act + i) * c.n + (a_act + j) + 1) * c.L_mu_hi ≤ c.n * c.n * c.L_mu_hi := Nat.mul_le_mul_right c.L_mu_hi (by have := ctx.hc.hak_le_n; omega)
          rw [Nat.succ_mul] at h2; omega
        exact hinv2.mu_rdW ctx hlt⟩
  · simp only [hu1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    obtain ⟨t2, rt2, hp2, hm2, hr2⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by rw [hx5_v, hu1, getReg_x0]; decide)
    have hinv2 := inv.preserve ctx (MemExcept.of_mem_eq (hm2.trans hm1) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r hr _ _ _ _ _ => (hr2 r).trans (hr1 r (fullCalleeSaved_ne_temp hr).1))
    obtain ⟨t3, rt3, hp3, hw3, hf3, hr3, hinv3⟩ := da_sd_sub ctx hinv2 (dstIdx := 0) (fetch_of_slice hsl (k := 2) (by decide) (by simpa only [Nat.add_assoc] using hp2)) (by simpa only [Nat.add_assoc] using hp2) (by decide)
    obtain ⟨t4, rt4, hp4, hw4, _, hf4, hr4, hinv4⟩ := da_copy_desc_to_sub ctx hinv3 hsl (off := 3) (srcIdx := 10) (dstIdx := 1) (fetch_of_slice hsl (k := 3) (by decide) hp3) (fun u hu => fetch_of_slice hsl (k := 4) (by decide) hu) hp3 (by decide) (by decide)
    obtain ⟨t5, rt5, hp5, hw5, _, hf5, hr5, hinv5⟩ := da_copy_desc_to_sub ctx hinv4 hsl (off := 5) (srcIdx := 12) (dstIdx := 2) (fetch_of_slice hsl (k := 5) (by decide) hp4) (fun u hu => fetch_of_slice hsl (k := 6) (by decide) hu) hp4 (by decide) (by decide)
    obtain ⟨t6a, rt6a, hp6a, hm6a, hx5_6a, hr6a⟩ := step_ld_word (i := 11) (fetch_of_slice hsl (k := 7) (by decide) hp5) hp5 ctx.hm.hdesc (by decide) (by decide) hinv5.hs0 (by decide)
    obtain ⟨t6b, rt6b, hp6b, hm6b, hx6_6b, hr6b⟩ := step_ld_word (i := 13) (fetch_of_slice hsl (k := 8) (by decide) hp6a) hp6a ctx.hm.hdesc (by decide) (by decide) ((hr6a .x8 (by decide)).trans hinv5.hs0) (by decide)
    obtain ⟨t6c, rt6c, hp6c, hm6c, hx5_6c, hr6c⟩ := step_sub_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hp6b) hp6b (by decide)
    have hinv6c := hinv5.preserve ctx (MemExcept.of_mem_eq (hm6c.trans (hm6b.trans hm6a)) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r hr _ _ _ _ _ => (hr6c r (fullCalleeSaved_ne_temp hr).1).trans ((hr6b r (fullCalleeSaved_ne_temp hr).2.1).trans (hr6a r (fullCalleeSaved_ne_temp hr).1)))
    obtain ⟨t6, rt6d, hp6, hw6, hf6, hr6d, hinv6⟩ := da_sd_sub ctx hinv6c (dstIdx := 3) (fetch_of_slice hsl (k := 10) (by decide) (by simpa only [Nat.add_assoc] using hp6c)) (by simpa only [Nat.add_assoc] using hp6c) (by decide)
    obtain ⟨t7, rt7, hp7, hw7, hf7, hr7, hinv7⟩ := da_sd_sub ctx hinv6 (dstIdx := 4) (fetch_of_slice hsl (k := 11) (by decide) hp6) hp6 (by decide)
    obtain ⟨t8, rt8, hp8, hw8, _, hf8, hr8, hinv8⟩ := da_copy_desc_to_sub ctx hinv7 hsl (off := 12) (srcIdx := 22) (dstIdx := 5) (fetch_of_slice hsl (k := 12) (by decide) hp7) (fun u hu => fetch_of_slice hsl (k := 13) (by decide) hu) hp7 (by decide) (by decide)
    obtain ⟨t9a, rt9a, hp9a, hm9a, hx5_9a, hr9a⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 14) (by decide) hp8) hp8 (by decide)
    have hinv9a := hinv8.preserve ctx (MemExcept.of_mem_eq hm9a (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r hr _ _ _ _ _ => hr9a r (fullCalleeSaved_ne_temp hr).1)
    obtain ⟨t9, rt9b, hp9, hw9, hf9, hr9b, hinv9⟩ := da_sd_sub ctx hinv9a (dstIdx := 6) (fetch_of_slice hsl (k := 15) (by decide) (by simpa only [Nat.add_assoc] using hp9a)) (by simpa only [Nat.add_assoc] using hp9a) (by decide)
    obtain ⟨t10, rt10, hp10, hw10, _, hf10, hr10, hinv10⟩ := da_copy_desc_to_sub ctx hinv9 hsl (off := 16) (srcIdx := 0) (dstIdx := 7) (fetch_of_slice hsl (k := 16) (by decide) hp9) (fun u hu => fetch_of_slice hsl (k := 17) (by decide) hu) hp9 (by decide) (by decide)
    obtain ⟨t11, rt11, hp11, hm11, hx10_11, hr11⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hp10) hp10 (by decide)
    obtain ⟨t12, rt12, hp12, hm12, hx1_12, hr12⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 19) (by decide) hp11) hp11 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
    have hinv12 := hinv10.preserve ctx (MemExcept.of_mem_eq (hm12.trans hm11) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r hr h1' _ _ _ _ => (hr12 r h1').trans (hr11 r (fullCalleeSaved_ne_temp hr).2.2.2.1))
    let pd : PrepULoStridedDesc := { desc_ptr := m.subDescPtr, k := k_out, L_hi := c.L_mu_hi, L_lo := c.L_mu_lo, sh := c.w_hi - c.w_lo, u_hi_ptr := muSubPtr m.MU_base c.L_mu_hi c.n a_act, u_lo_ptr := m.u_lo_buf, save_ptr := m.regSavePtr, row_stride_hi := c.n }
    have hpd_ok : pd.Ok regions image := by
      have ⟨hsd, hpsv, _⟩ := ctx.work_sub_ok
      have ⟨_, hsh_fit⟩ := ctx.hc.hulo1_fit hu1
      have hkk_lo : k_out * k_out * c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo := Nat.mul_le_mul_right c.L_mu_lo (Nat.mul_le_mul hkt hkt)
      have hspan_le : (a_act * c.n + a_act) * c.L_mu_hi + stridedSpan k_out c.n * c.L_mu_hi ≤ c.n * c.n * c.L_mu_hi := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right c.L_mu_hi (stridedSpan_window_le hk1 (by have := ctx.hc.hak_le_n; omega))
      refine ⟨by dsimp only [pd]; have := ctx.hc.hak_le_n; omega, by dsimp only [pd]; have := ctx.hc.hn_bound; omega,
        ctx.hc.hLlo_pos, hsh_fit, by dsimp only [pd]; have := ctx.hc.hL_sum; omega,
        hsd.toRead.sub (off := 0) (n := 8) (by decide), muSub_trim_buf ctx.hm.hMU ctx.hc.hak_le_n hs0_lt,
        (ctx.hm.hulo hu1).sub (off := 0) (by dsimp only [pd]; omega), hpsv.sub (off := 0) (n := 7) (by decide), ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [pd]; rcases ctx.hm.hdisj_ulo_w hu1 with h | h <;> [left; right] <;> unfold DualACompressMem.subDescPtr at * <;> (try unfold DualACompressCfg.workWords at h) <;> omega
      · right; dsimp only [pd]; unfold DualACompressMem.subDescPtr DualACompressMem.regSavePtr; omega
      · dsimp only [pd]; by_contra h; push Not at h; unfold muSubPtr at h
        have hpos_ulo : 0 < k_out * k_out * c.L_mu_lo := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) ctx.hc.hLlo_pos
        have hpos_hi : 0 < stridedSpan k_out c.n * c.L_mu_hi := Nat.mul_pos (by have := stridedSpan_entry_le (row_stride := c.n) (show 0 < k_out by omega) (show 0 < k_out by omega); omega) ctx.hc.hLhi_pos
        have h1' : InRange (max m.u_lo_buf (muSubPtr m.MU_base c.L_mu_hi c.n a_act)) m.MU_base (m.MU_base + 8 * (c.n * c.n * c.L_mu_hi)) := by unfold muSubPtr InRange; omega
        exact ctx.hm.hro_MU _ h1' (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu1, by unfold muSubPtr; omega, by unfold muSubPtr; omega⟩))))
      · dsimp only [pd]; by_contra h; push Not at h; unfold muSubPtr at h
        have hpos_hi : 0 < stridedSpan k_out c.n * c.L_mu_hi := Nat.mul_pos (by have := stridedSpan_entry_le (row_stride := c.n) (show 0 < k_out by omega) (show 0 < k_out by omega); omega) ctx.hc.hLhi_pos
        have h1' : InRange (max m.regSavePtr (muSubPtr m.MU_base c.L_mu_hi c.n a_act)) m.MU_base (m.MU_base + 8 * (c.n * c.n * c.L_mu_hi)) := by unfold muSubPtr InRange; omega
        exact ctx.hm.hro_MU _ h1' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold DualACompressMem.regSavePtr at h ⊢; unfold muSubPtr; omega, by unfold DualACompressMem.regSavePtr at h ⊢; unfold muSubPtr DualACompressCfg.workWords; omega⟩))))))
      · dsimp only [pd]; rcases ctx.hm.hdisj_ulo_w hu1 with h | h <;> [left; right] <;> unfold DualACompressMem.regSavePtr at * <;> (try unfold DualACompressCfg.workWords at h) <;> omega
    have hlt64 := ctx.work_sub_ok.1.lt_pow64
    have hpd_desc : pd.Matches t12 := by
      have hmeq : ∀ a, rdW t12 a = rdW t10 a := fun a => by unfold rdW MachineState.getMem; rw [hm12, hm11]
      have hmeq9a : ∀ a, rdW t9a a = rdW t8 a := fun a => by unfold rdW MachineState.getMem; rw [hm9a]
      have hmeq6c : ∀ a, rdW t6c a = rdW t5 a := fun a => by unfold rdW MachineState.getMem; rw [hm6c, hm6b, hm6a]
      have ⟨hwle, _⟩ := ctx.hc.hulo1_fit hu1
      have hwhi_lt : c.w_hi < 2 ^ 64 := by have := ctx.hc.hwhi_le; have := ctx.hc.hL_sum; omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [pd]
      · rw [hmeq, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hmeq9a, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hmeq6c, hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), show m.subDescPtr + 0 = m.subDescPtr + 8 * 0 by omega, hw3, hr2 .x18, hr1 .x18 (by decide), hs2]
      · rw [hmeq, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hmeq9a, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hmeq6c, hf5 _ (by omega) (by omega), show m.subDescPtr + 8 = m.subDescPtr + 8 * 1 by omega, hw4]; exact ctx.hdesc.hLhi
      · rw [hmeq, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hmeq9a, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hmeq6c, show m.subDescPtr + 16 = m.subDescPtr + 8 * 2 by omega, hw5]; exact ctx.hdesc.hLlo
      · rw [hmeq, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hmeq9a, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), show m.subDescPtr + 24 = m.subDescPtr + 8 * 3 by omega, hw6, hx5_6c, hr6b .x5 (by decide), hx5_6a, hinv5.desc_rdW ctx (by decide), ctx.hdesc.hwhi, hx6_6b, show rdW t6a _ = rdW t5 _ by unfold rdW MachineState.getMem; rw [hm6a], hinv5.desc_rdW ctx (by decide), ctx.hdesc.hwlo, da_bv64_sub hwle hwhi_lt]
      · rw [hmeq, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hmeq9a, hf8 _ (by omega) (by omega), show m.subDescPtr + 32 = m.subDescPtr + 8 * 4 by omega, hw7, hr6d .x21, hr6c .x21 (by decide), hr6b .x21 (by decide), hr6a .x21 (by decide), hr5 .x21 (by decide), hr4 .x21 (by decide), hr3 .x21, hr2 .x21, hr1 .x21 (by decide), hs5]
      · rw [hmeq, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hmeq9a, show m.subDescPtr + 40 = m.subDescPtr + 8 * 5 by omega, hw8]; exact ctx.hdesc.hulo_buf
      · rw [hmeq, hf10 _ (by omega) (by omega), show m.subDescPtr + 48 = m.subDescPtr + 8 * 6 by omega, hw9, hx5_9a, hinv8.hs1, da_sext12_192, bv64_add]
      · rw [hmeq, show m.subDescPtr + 56 = m.subDescPtr + 8 * 7 by omega, hw10]; exact ctx.hdesc.hn
    have hmu_t12 : ∀ i < k_out, ∀ j < k_out, getS t12 (pd.u_hi_ptr + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi =
        getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n a_act + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi := fun i hi j hj =>
      getS_congr_ptr fun w hw => by
        dsimp only [pd]; rw [muSub_entry_eq, show m.MU_base + 8 * (((a_act + i) * c.n + (a_act + j)) * c.L_mu_hi) + 8 * w = m.MU_base + 8 * (((a_act + i) * c.n + (a_act + j)) * c.L_mu_hi + w) by omega]
        have hlt : ((a_act + i) * c.n + (a_act + j)) * c.L_mu_hi + w < c.n * c.n * c.L_mu_hi := by
          have h1 : (a_act + i + 1) * c.n ≤ c.n * c.n := Nat.mul_le_mul_right c.n (by have := ctx.hc.hak_le_n; omega); rw [Nat.succ_mul] at h1
          have h2 : ((a_act + i) * c.n + (a_act + j) + 1) * c.L_mu_hi ≤ c.n * c.n * c.L_mu_hi := Nat.mul_le_mul_right c.L_mu_hi (by have := ctx.hc.hak_le_n; omega)
          rw [Nat.succ_mul] at h2; omega
        exact hinv12.mu_rdW ctx hlt
    have hsl_pl := ctx.sl_sub.2.2.2.2.2.1
    obtain ⟨s5, rs5, hps5, hfull5, hmod5, hulo_s5⟩ :=
      dualPrepULoStrided_spec (retPC := pcAt (base + 101)) hsl_pl hpd_ok hpd_desc
        (by rw [dualPrepULoStridedCode_length]; exact da_base_add_lt ctx.hbase (by unfold daOffPrepLo; decide))
        (pcAt_aligned4 _) hp12 (by rw [hx1_12]) (by rw [hr12 .x10 (by decide), hx10_11, hinv10.hs6])
        (fun i hi j hj hij => by dsimp only [pd]; rw [hmu_t12 i hi j hj]; exact hulo_fit hu1 i hi j hj hij)
    have hkk_lo : k_out * k_out * c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo := Nat.mul_le_mul_right c.L_mu_lo (Nat.mul_le_mul hkt hkt)
    have hinv_s5 := hinv12.preserve ctx hmod5
      (fun a ha => by
        unfold PrepULoStridedDesc.ModRange at ha; dsimp only [pd] at ha
        rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu1, h1', by omega⟩)))
        · right; right; right; right; right; right; unfold DualACompressMem.regSavePtr DualACompressCfg.workWords at *; exact ⟨by omega, by omega⟩)
      (fun a ⟨h1', h2'⟩ ha => by
        unfold PrepULoStridedDesc.ModRange at ha; dsimp only [pd] at ha
        rcases ha with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rcases ctx.hm.hdisj_ulo_w hu1 with hd | hd <;> (try unfold DualACompressCfg.workWords at hd) <;> omega
        · unfold DualACompressMem.regSavePtr at h3; omega)
      (fun r hr _ _ _ _ _ => hfull5 r hr)
    have hmem_t12_s4 : MemOnlyIn s4 t12 m.subDescPtr (m.subDescPtr + 64) := fun a ha hdisj => by
      have hnw : ∀ j < 8, a ≠ m.subDescPtr + 8 * j := fun j hj heq => by omega
      rw [show rdW t12 a = rdW t10 a by unfold rdW MachineState.getMem; rw [hm12, hm11],
          hf10 a ha (hnw 7 (by decide)), hf9 a ha (hnw 6 (by decide)), show rdW t9a a = rdW t8 a by unfold rdW MachineState.getMem; rw [hm9a],
          hf8 a ha (hnw 5 (by decide)), hf7 a ha (hnw 4 (by decide)), hf6 a ha (hnw 3 (by decide)),
          show rdW t6c a = rdW t5 a by unfold rdW MachineState.getMem; rw [hm6c, hm6b, hm6a],
          hf5 a ha (hnw 2 (by decide)), hf4 a ha (hnw 1 (by decide)), hf3 a ha (hnw 0 (by decide))]
      unfold rdW MachineState.getMem; rw [hm2, hm1]
    have hpre_a := (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo (((rt6a.thenDo rt6b).thenDo rt6c).thenDo rt6d)).thenDo rt7
    have hpre_b := (((rt8.thenDo (rt9a.thenDo rt9b)).thenDo rt10).thenDo rt11).thenDo rt12
    have hkeep_t12 : ∀ r, r = .x18 ∨ r = .x19 ∨ r = .x21 → t12.getReg r = s4.getReg r := fun r hr => by
      rcases hr with rfl | rfl | rfl <;>
        exact (hr12 _ (by decide)).trans ((hr11 _ (by decide)).trans ((hr10 _ (by decide)).trans ((hr9b _).trans ((hr9a _ (by decide)).trans ((hr8 _ (by decide)).trans ((hr7 _).trans ((hr6d _).trans ((hr6c _ (by decide)).trans ((hr6b _ (by decide)).trans ((hr6a _ (by decide)).trans ((hr5 _ (by decide)).trans ((hr4 _ (by decide)).trans ((hr3 _).trans ((hr2 _).trans (hr1 _ (by decide))))))))))))))))
    refine ⟨s5, ((GuardedRunsLe.of_exact (hpre_a.thenDo hpre_b)).thenDo rs5).mono (by dsimp only [pd]; omega) (by dsimp only [pd]; omega),
      hps5, hinv_s5,
      (hfull5 .x18 (Or.inr (by decide))).trans ((hkeep_t12 .x18 (Or.inl rfl)).trans hs2),
      (hfull5 .x19 (Or.inr (by decide))).trans ((hkeep_t12 .x19 (Or.inr (Or.inl rfl))).trans hs3),
      (hfull5 .x21 (Or.inr (by decide))).trans ((hkeep_t12 .x21 (Or.inr (Or.inr rfl))).trans hs5),
      fun i hi => getS_congr_ptr fun w hw => by
        have hlt_d : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 (by omega); rw [Nat.succ_mul] at hlt_d
        have hlt64_d : m.d_buf + 8 * (i * c.L_u0) + 8 * w < 2 ^ 64 := by have := ctx.hm.hd.lt_pow64; omega
        rw [hmod5.rdW_eq hlt64_d (by
          unfold PrepULoStridedDesc.ModRange; dsimp only [pd]; intro h; rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · rcases ctx.hm.hdisj_ulo_d hu1 with hd | hd <;> omega
          · rcases ctx.hm.hdisj_d_w with hd | hd <;> unfold DualACompressMem.regSavePtr at * <;> (try unfold DualACompressCfg.workWords at hd) <;> omega)]
        exact hmem_t12_s4.rdW_eq hlt64_d (by rcases ctx.hm.hdisj_d_w with hd | hd <;> [left; right] <;> unfold DualACompressMem.subDescPtr at * <;> (try unfold DualACompressCfg.workWords at hd) <;> omega),
      fun i hi j hj hij => by rw [hulo_s5 i hi j hj hij, hmu_t12 i hi j hj]⟩

-- =====================================================================
-- Section 2: Stage 5 (`compRoundTriStridedCode`, PC `101..134 -> 135`)
-- =====================================================================

private theorem da_stage5_ok {regions image base c m s0 s0_rel}
    (ctx : DACtx regions image base c m s0) (hs0_lt : s0_rel < c.k) :
    let k_out := c.k - s0_rel
    let a_act := c.a + s0_rel
    let cr := c.crCfg k_out
    let ulo_use := if c.enable_ulo = 0 then muSubPtr m.MU_base c.L_mu_hi c.n a_act else m.u_lo_buf
    let cm : CompRoundStridedMem := { desc_ptr := m.subDescPtr, d_ptr := m.d_buf, u_hi_ptr := muSubPtr m.MU_base c.L_mu_hi c.n a_act, u_lo_ptr := ulo_use, z_ptr := m.z_buf, scratch_ptr := m.subScrPtr }
    cm.Ok regions image cr := by
  dsimp only
  set k_out := c.k - s0_rel; set a_act := c.a + s0_rel
  have hk1 : 1 ≤ k_out := by omega
  have hkt : k_out ≤ c.k := by omega
  let cr := c.crCfg k_out
  let ulo_use := if c.enable_ulo = 0 then muSubPtr m.MU_base c.L_mu_hi c.n a_act else m.u_lo_buf
  have hscr_le : (c.crCfg k_out).scratchWords ≤ c.subScratchWords :=
    le_trans (DualACompressCfg.crCfg_scratch_le hkt) (le_max_right _ _)
  have hkkZ : k_out * k_out * c.L_Z ≤ c.k * c.k * c.L_Z := Nat.mul_le_mul_right c.L_Z (Nat.mul_le_mul hkt hkt)
  have hkd_le : k_out * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hkt
  have hspan_hi : (a_act * c.n + a_act) * c.L_mu_hi + stridedSpan k_out c.n * c.L_mu_hi ≤ c.n * c.n * c.L_mu_hi := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right c.L_mu_hi (stridedSpan_window_le hk1 (by have := ctx.hc.hak_le_n; omega))
  have ⟨hsd, _, hscr⟩ := ctx.work_sub_ok
  have hulo_buf_ok : BufOk regions image ulo_use (stridedSpan k_out cr.row_stride_lo * c.L_mu_lo) false := by
    rcases ctx.hc.hulo_flag with hu0 | hu1
    · have ⟨hLeq, _⟩ := ctx.hc.hulo0_eq hu0
      dsimp only [ulo_use, cr, DualACompressCfg.crCfg]; simp only [hu0, ↓reduceIte, hLeq]
      exact muSub_trim_buf ctx.hm.hMU ctx.hc.hak_le_n hs0_lt
    · dsimp only [ulo_use, cr, DualACompressCfg.crCfg]; simp only [hu1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      rw [stridedSpan_dense k_out hk1]
      exact (ctx.hm.hulo hu1).toRead.sub (off := 0) (by have := Nat.mul_le_mul_right c.L_mu_lo (Nat.mul_le_mul hkt hkt); omega)
  have hpos_Z : 0 < k_out * k_out * c.L_Z := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) ctx.hc.hLZ_pos
  have hpos_hi : 0 < stridedSpan k_out c.n * c.L_mu_hi := Nat.mul_pos (by have := stridedSpan_entry_le (row_stride := c.n) (show 0 < k_out by omega) (show 0 < k_out by omega); omega) ctx.hc.hLhi_pos
  have hpos_scr : 0 < cr.scratchWords := by unfold CompRoundStridedCfg.scratchWords; omega
  refine ⟨hsd.toRead.sub (off := 0) (n := 15) (by decide),
    ctx.hm.hd.toRead.sub (off := 0) (by dsimp only [DualACompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_u0, CompRoundCfg.L_u0]; unfold DualACompressCfg.L_u0 at hkd_le ⊢; omega),
    muSub_trim_buf ctx.hm.hMU ctx.hc.hak_le_n hs0_lt, hulo_buf_ok,
    ctx.hm.hz.sub (off := 0) (by dsimp only [DualACompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z]; omega),
    hscr.sub (off := 0) (by omega),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [DualACompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z, CompRoundStridedCfg.L_u0, CompRoundCfg.L_u0]
    unfold DualACompressCfg.L_u0 at hkd_le
    rcases ctx.hm.hdisj_z_d with h | h <;> [left; right] <;> (try unfold DualACompressCfg.L_u0 at h) <;> omega
  · dsimp only [DualACompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z, CompRoundStridedCfg.L_mu_hi]
    unfold CompRoundMem.Disj; by_contra h; push Not at h; unfold muSubPtr at h
    have h1' : InRange (max m.z_buf (muSubPtr m.MU_base c.L_mu_hi c.n a_act)) m.MU_base (m.MU_base + 8 * (c.n * c.n * c.L_mu_hi)) := by unfold muSubPtr InRange; omega
    exact ctx.hm.hro_MU _ h1' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold muSubPtr; omega, by unfold muSubPtr; omega⟩)))))
  · rcases ctx.hc.hulo_flag with hu0 | hu1
    · have ⟨hLeq, _⟩ := ctx.hc.hulo0_eq hu0
      dsimp only [ulo_use, cr, DualACompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z, CompRoundStridedCfg.L_mu_lo]; simp only [hu0, ↓reduceIte, hLeq]
      unfold CompRoundMem.Disj; by_contra h; push Not at h; unfold muSubPtr at h
      have h1' : InRange (max m.z_buf (muSubPtr m.MU_base c.L_mu_hi c.n a_act)) m.MU_base (m.MU_base + 8 * (c.n * c.n * c.L_mu_hi)) := by unfold muSubPtr InRange; omega
      exact ctx.hm.hro_MU _ h1' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold muSubPtr; omega, by unfold muSubPtr; omega⟩)))))
    · dsimp only [ulo_use, cr, DualACompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z, CompRoundStridedCfg.L_mu_lo]; simp only [hu1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; rw [stridedSpan_dense k_out hk1]
      have : k_out * k_out * c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo := Nat.mul_le_mul_right c.L_mu_lo (Nat.mul_le_mul hkt hkt)
      rcases ctx.hm.hdisj_z_ulo hu1 with h | h <;> [left; right] <;> omega
  · dsimp only [DualACompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z]
    rcases ctx.hm.hdisj_z_w with h | h <;> [left; right] <;> unfold DualACompressMem.subDescPtr at * <;> (try unfold DualACompressCfg.workWords at h) <;> omega
  · dsimp only [DualACompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z]
    dsimp only [DualACompressCfg.crCfg] at hscr_le
    rcases ctx.hm.hdisj_z_w with h | h <;> [left; right] <;> unfold DualACompressMem.subScrPtr at * <;> (try unfold DualACompressCfg.workWords at h) <;> omega
  · dsimp only [DualACompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_u0, CompRoundCfg.L_u0]
    dsimp only [DualACompressCfg.crCfg] at hscr_le
    unfold DualACompressCfg.L_u0 at hkd_le
    rcases ctx.hm.hdisj_d_w with h | h <;> [right; left] <;> unfold DualACompressMem.subScrPtr at * <;> (try unfold DualACompressCfg.workWords at h) <;> (try unfold DualACompressCfg.L_u0 at h) <;> omega
  · dsimp only [DualACompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_mu_hi]
    dsimp only [cr, DualACompressCfg.crCfg] at hscr_le hpos_scr
    unfold CompRoundMem.Disj; by_contra h; push Not at h; unfold muSubPtr at h
    have h1' : InRange (max m.subScrPtr (muSubPtr m.MU_base c.L_mu_hi c.n a_act)) m.MU_base (m.MU_base + 8 * (c.n * c.n * c.L_mu_hi)) := by unfold muSubPtr InRange; omega
    exact ctx.hm.hro_MU _ h1' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold DualACompressMem.subScrPtr at h ⊢; unfold muSubPtr; omega, by unfold DualACompressMem.subScrPtr at h ⊢; unfold muSubPtr DualACompressCfg.workWords; omega⟩))))))
  · rcases ctx.hc.hulo_flag with hu0 | hu1
    · have ⟨hLeq, _⟩ := ctx.hc.hulo0_eq hu0
      dsimp only [ulo_use, cr, DualACompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_mu_lo] at hscr_le hpos_scr ⊢
      simp only [hu0, ↓reduceIte, hLeq] at hscr_le hpos_scr ⊢
      unfold CompRoundMem.Disj; by_contra h; push Not at h; unfold muSubPtr at h
      have h1' : InRange (max m.subScrPtr (muSubPtr m.MU_base c.L_mu_hi c.n a_act)) m.MU_base (m.MU_base + 8 * (c.n * c.n * c.L_mu_hi)) := by unfold muSubPtr InRange; omega
      exact ctx.hm.hro_MU _ h1' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold DualACompressMem.subScrPtr at h ⊢; unfold muSubPtr; omega, by unfold DualACompressMem.subScrPtr at h ⊢; unfold muSubPtr DualACompressCfg.workWords; omega⟩))))))
    · dsimp only [ulo_use, cr, DualACompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_mu_lo] at hscr_le ⊢
      simp only [hu1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hscr_le ⊢; rw [stridedSpan_dense k_out hk1]
      have : k_out * k_out * c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo := Nat.mul_le_mul_right c.L_mu_lo (Nat.mul_le_mul hkt hkt)
      rcases ctx.hm.hdisj_ulo_w hu1 with h | h <;> [right; left] <;> unfold DualACompressMem.subScrPtr at * <;> (try unfold DualACompressCfg.workWords at h) <;> omega
  · right; dsimp only; unfold DualACompressMem.subDescPtr DualACompressMem.subScrPtr; omega

private theorem da_stage5_build_desc {regions image base c m s0 s5 s0_rel}
    (ctx : DACtx regions image base c m s0) (inv : DAInv c m s0 s5)
    (_hs0_lt : s0_rel < c.k) (hpc : s5.pc = pcAt (base + 101))
    (hs2 : s5.getReg .x18 = BitVec.ofNat 64 (c.k - s0_rel))
    (hs3 : s5.getReg .x19 = BitVec.ofNat 64 s0_rel)
    (hs5 : s5.getReg .x21 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_mu_hi c.n (c.a + s0_rel))) :
    let k_out := c.k - s0_rel
    let a_act := c.a + s0_rel
    let cr := c.crCfg k_out
    let ulo_use := if c.enable_ulo = 0 then muSubPtr m.MU_base c.L_mu_hi c.n a_act else m.u_lo_buf
    let cm : CompRoundStridedMem := { desc_ptr := m.subDescPtr, d_ptr := m.d_buf, u_hi_ptr := muSubPtr m.MU_base c.L_mu_hi c.n a_act, u_lo_ptr := ulo_use, z_ptr := m.z_buf, scratch_ptr := m.subScrPtr }
    ∃ t : State, GuardedRuns regions image s5 t 31 31 ∧
      t.pc = pcAt (base + daOffCR) ∧ t.getReg .x1 = pcAt (base + 135) ∧
      t.getReg .x10 = BitVec.ofNat 64 m.subDescPtr ∧
      t.getReg .x18 = BitVec.ofNat 64 k_out ∧ t.getReg .x19 = BitVec.ofNat 64 s0_rel ∧
      DAInv c m s0 t ∧ cm.DescMatches cr t ∧
      MemOnlyIn s5 t m.subDescPtr (m.subDescPtr + 120) := by
  dsimp only; have hsl := ctx.sl_b5
  set k_out := c.k - s0_rel; set a_act := c.a + s0_rel
  have hpc0 : s5.pc = pcAt (base + 101 + 0) := hpc
  obtain ⟨q0, rq0, hp0, hw0, hf0, hr0, hinv0⟩ := da_sd_sub ctx inv (dstIdx := 0) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨q1, rq1, hp1, hw1, _, hf1, hr1, hinv1⟩ := da_copy_desc_to_sub ctx hinv0 hsl (off := 1) (srcIdx := 7) (dstIdx := 1) (fetch_of_slice hsl (k := 1) (by decide) hp0) (fun u hu => fetch_of_slice hsl (k := 2) (by decide) hu) hp0 (by decide) (by decide)
  obtain ⟨q2, rq2, hp2, hw2, _, hf2, hr2, hinv2⟩ := da_copy_desc_to_sub ctx hinv1 hsl (off := 3) (srcIdx := 8) (dstIdx := 2) (fetch_of_slice hsl (k := 3) (by decide) hp1) (fun u hu => fetch_of_slice hsl (k := 4) (by decide) hu) hp1 (by decide) (by decide)
  obtain ⟨q3, rq3, hp3, hw3, _, hf3, hr3, hinv3⟩ := da_copy_desc_to_sub ctx hinv2 hsl (off := 5) (srcIdx := 10) (dstIdx := 3) (fetch_of_slice hsl (k := 5) (by decide) hp2) (fun u hu => fetch_of_slice hsl (k := 6) (by decide) hu) hp2 (by decide) (by decide)
  obtain ⟨q4, rq4, hp4, hw4, _, hf4, hr4, hinv4⟩ := da_copy_desc_to_sub ctx hinv3 hsl (off := 7) (srcIdx := 11) (dstIdx := 4) (fetch_of_slice hsl (k := 7) (by decide) hp3) (fun u hu => fetch_of_slice hsl (k := 8) (by decide) hu) hp3 (by decide) (by decide)
  obtain ⟨q5, rq5, hp5, hw5, _, hf5, hr5, hinv5⟩ := da_copy_desc_to_sub ctx hinv4 hsl (off := 9) (srcIdx := 12) (dstIdx := 5) (fetch_of_slice hsl (k := 9) (by decide) hp4) (fun u hu => fetch_of_slice hsl (k := 10) (by decide) hu) hp4 (by decide) (by decide)
  obtain ⟨q6, rq6, hp6, hw6, _, hf6, hr6, hinv6⟩ := da_copy_desc_to_sub ctx hinv5 hsl (off := 11) (srcIdx := 13) (dstIdx := 6) (fetch_of_slice hsl (k := 11) (by decide) hp5) (fun u hu => fetch_of_slice hsl (k := 12) (by decide) hu) hp5 (by decide) (by decide)
  obtain ⟨q7, rq7, hp7, hw7, _, hf7, hr7, hinv7⟩ := da_copy_desc_to_sub ctx hinv6 hsl (off := 13) (srcIdx := 14) (dstIdx := 7) (fetch_of_slice hsl (k := 13) (by decide) hp6) (fun u hu => fetch_of_slice hsl (k := 14) (by decide) hu) hp6 (by decide) (by decide)
  obtain ⟨q8, rq8, hp8, hw8, _, hf8, hr8, hinv8⟩ := da_copy_desc_to_sub ctx hinv7 hsl (off := 15) (srcIdx := 21) (dstIdx := 8) (fetch_of_slice hsl (k := 15) (by decide) hp7) (fun u hu => fetch_of_slice hsl (k := 16) (by decide) hu) hp7 (by decide) (by decide)
  obtain ⟨q9, rq9, hp9, hw9, hf9, hr9, hinv9⟩ := da_sd_sub ctx hinv8 (dstIdx := 9) (fetch_of_slice hsl (k := 17) (by decide) hp8) hp8 (by decide)
  obtain ⟨q10, rq10, hp10, hw10, _, hf10, hr10, hinv10⟩ := da_copy_desc_to_sub ctx hinv9 hsl (off := 18) (srcIdx := 23) (dstIdx := 11) (fetch_of_slice hsl (k := 18) (by decide) hp9) (fun u hu => fetch_of_slice hsl (k := 19) (by decide) hu) hp9 (by decide) (by decide)
  obtain ⟨q11a, rq11a, hp11a, hm11a, hx5_11a, hr11a⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 20) (by decide) hp10) hp10 (by decide)
  have hinv11a := hinv10.preserve ctx (MemExcept.of_mem_eq hm11a (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h) (fun r hr _ _ _ _ _ => hr11a r (fullCalleeSaved_ne_temp hr).1)
  obtain ⟨q11, rq11b, hp11, hw11, hf11, hr11b, hinv11⟩ := da_sd_sub ctx hinv11a (dstIdx := 12) (fetch_of_slice hsl (k := 21) (by decide) (by simpa only [Nat.add_assoc] using hp11a)) (by simpa only [Nat.add_assoc] using hp11a) (by decide)
  obtain ⟨q12, rq12, hp12, hw12, hx5_12, hf12, hr12, hinv12⟩ := da_copy_desc_to_sub ctx hinv11 hsl (off := 22) (srcIdx := 0) (dstIdx := 13) (fetch_of_slice hsl (k := 22) (by decide) hp11) (fun u hu => fetch_of_slice hsl (k := 23) (by decide) hu) hp11 (by decide) (by decide)
  obtain ⟨q13, rq13, hp13, hm13, hx6_13, hr13⟩ := step_ld_word (i := 5) (fetch_of_slice hsl (k := 24) (by decide) hp12) hp12 ctx.hm.hdesc (by decide) (by decide) hinv12.hs0 (by decide)
  have hx6_v : q13.getReg .x6 = BitVec.ofNat 64 c.enable_ulo := by rw [hx6_13, hinv12.desc_rdW ctx (by decide)]; exact ctx.hdesc.hulo
  have hkeep12 : ∀ r, r = .x18 ∨ r = .x19 ∨ r = .x21 → q12.getReg r = s5.getReg r := fun r hr => by
    rcases hr with rfl | rfl | rfl <;>
      exact (hr12 _ (by decide)).trans ((hr11b _).trans ((hr11a _ (by decide)).trans ((hr10 _ (by decide)).trans ((hr9 _).trans ((hr8 _ (by decide)).trans ((hr7 _ (by decide)).trans ((hr6 _ (by decide)).trans ((hr5 _ (by decide)).trans ((hr4 _ (by decide)).trans ((hr3 _ (by decide)).trans ((hr2 _ (by decide)).trans ((hr1 _ (by decide)).trans (hr0 _)))))))))))))
  have hpre1 := ((((((rq0.thenDo rq1).thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7
  have hpre2 := ((((rq8.thenDo rq9).thenDo rq10).thenDo (rq11a.thenDo rq11b)).thenDo rq12).thenDo rq13
  have hmem_q13 : MemOnlyIn s5 q13 m.subDescPtr (m.subDescPtr + 120) := fun a ha hd => by
    have hnw : ∀ j < 15, a ≠ m.subDescPtr + 8 * j := fun j hj heq => by omega
    rw [show rdW q13 a = rdW q12 a by unfold rdW MachineState.getMem; rw [hm13],
        hf12 a ha (hnw 13 (by decide)), hf11 a ha (hnw 12 (by decide)), show rdW q11a a = rdW q10 a by unfold rdW MachineState.getMem; rw [hm11a],
        hf10 a ha (hnw 11 (by decide)), hf9 a ha (hnw 9 (by decide)), hf8 a ha (hnw 8 (by decide)),
        hf7 a ha (hnw 7 (by decide)), hf6 a ha (hnw 6 (by decide)), hf5 a ha (hnw 5 (by decide)),
        hf4 a ha (hnw 4 (by decide)), hf3 a ha (hnw 3 (by decide)), hf2 a ha (hnw 2 (by decide)),
        hf1 a ha (hnw 1 (by decide)), hf0 a ha (hnw 0 (by decide))]
  have hlt64 := ctx.work_sub_ok.1.lt_pow64
  have h13_vals :
      rdW q13 (m.subDescPtr + 0) = BitVec.ofNat 64 k_out ∧ rdW q13 (m.subDescPtr + 8) = BitVec.ofNat 64 c.L_Z ∧
      rdW q13 (m.subDescPtr + 16) = BitVec.ofNat 64 c.L_res ∧ rdW q13 (m.subDescPtr + 24) = BitVec.ofNat 64 c.L_mu_hi ∧
      rdW q13 (m.subDescPtr + 32) = BitVec.ofNat 64 c.w_hi ∧ rdW q13 (m.subDescPtr + 40) = BitVec.ofNat 64 c.L_mu_lo ∧
      rdW q13 (m.subDescPtr + 48) = BitVec.ofNat 64 c.w_lo ∧ rdW q13 (m.subDescPtr + 56) = BitVec.ofNat 64 c.L_acc ∧
      rdW q13 (m.subDescPtr + 64) = BitVec.ofNat 64 m.d_buf ∧ rdW q13 (m.subDescPtr + 72) = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_mu_hi c.n a_act) ∧
      rdW q13 (m.subDescPtr + 88) = BitVec.ofNat 64 m.z_buf ∧ rdW q13 (m.subDescPtr + 96) = BitVec.ofNat 64 m.subScrPtr ∧
      rdW q13 (m.subDescPtr + 104) = BitVec.ofNat 64 c.n := by
    have hm13' : ∀ a, rdW q13 a = rdW q12 a := fun a => by unfold rdW MachineState.getMem; rw [hm13]
    have hm11' : ∀ a, rdW q11a a = rdW q10 a := fun a => by unfold rdW MachineState.getMem; rw [hm11a]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm13', hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hm11', hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), hf1 _ (by omega) (by omega), show m.subDescPtr + 0 = m.subDescPtr + 8 * 0 by omega, hw0, hs2]
    · rw [hm13', hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hm11', hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), show m.subDescPtr + 8 = m.subDescPtr + 8 * 1 by omega, hw1]; exact ctx.hdesc.hLZ
    · rw [hm13', hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hm11', hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), show m.subDescPtr + 16 = m.subDescPtr + 8 * 2 by omega, hw2]; exact ctx.hdesc.hLres
    · rw [hm13', hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hm11', hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), show m.subDescPtr + 24 = m.subDescPtr + 8 * 3 by omega, hw3]; exact ctx.hdesc.hLhi
    · rw [hm13', hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hm11', hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), show m.subDescPtr + 32 = m.subDescPtr + 8 * 4 by omega, hw4]; exact ctx.hdesc.hwhi
    · rw [hm13', hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hm11', hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), show m.subDescPtr + 40 = m.subDescPtr + 8 * 5 by omega, hw5]; exact ctx.hdesc.hLlo
    · rw [hm13', hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hm11', hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), show m.subDescPtr + 48 = m.subDescPtr + 8 * 6 by omega, hw6]; exact ctx.hdesc.hwlo
    · rw [hm13', hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hm11', hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), show m.subDescPtr + 56 = m.subDescPtr + 8 * 7 by omega, hw7]; exact ctx.hdesc.hLacc
    · rw [hm13', hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hm11', hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), show m.subDescPtr + 64 = m.subDescPtr + 8 * 8 by omega, hw8]; exact ctx.hdesc.hd_buf
    · rw [hm13', hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hm11', hf10 _ (by omega) (by omega), show m.subDescPtr + 72 = m.subDescPtr + 8 * 9 by omega, hw9, hr8 .x21 (by decide), hr7 .x21 (by decide), hr6 .x21 (by decide), hr5 .x21 (by decide), hr4 .x21 (by decide), hr3 .x21 (by decide), hr2 .x21 (by decide), hr1 .x21 (by decide), hr0 .x21, hs5]
    · rw [hm13', hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hm11', show m.subDescPtr + 88 = m.subDescPtr + 8 * 11 by omega, hw10]; exact ctx.hdesc.hz_buf
    · rw [hm13', hf12 _ (by omega) (by omega), show m.subDescPtr + 96 = m.subDescPtr + 8 * 12 by omega, hw11, hx5_11a, hinv10.hs1, da_sext12_256, bv64_add]
    · rw [hm13', show m.subDescPtr + 104 = m.subDescPtr + 8 * 13 by omega, hw12]; exact ctx.hdesc.hn
  have hinv13 := hinv12.preserve ctx (MemExcept.of_mem_eq hm13 (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h) (fun r hr _ _ _ _ _ => hr13 r (fullCalleeSaved_ne_temp hr).2.1)
  -- Execute the 4-instruction branch (`126..132 -> 133`) then `ADDI x10, x22, 0; JAL x1, daOffCR` (`133..134`)
  have hbranch : ∃ q17 : State, GuardedRuns regions image q13 q17 4 4 ∧
      q17.pc = pcAt (base + 101 + 32) ∧ DAInv c m s0 q17 ∧
      q17.getReg .x18 = BitVec.ofNat 64 k_out ∧ q17.getReg .x19 = BitVec.ofNat 64 s0_rel ∧
      rdW q17 (m.subDescPtr + 80) = BitVec.ofNat 64 (if c.enable_ulo = 0 then muSubPtr m.MU_base c.L_mu_hi c.n a_act else m.u_lo_buf) ∧
      rdW q17 (m.subDescPtr + 112) = BitVec.ofNat 64 (if c.enable_ulo = 0 then c.n else k_out) ∧
      (∀ a, a < 2 ^ 64 → a ≠ m.subDescPtr + 80 → a ≠ m.subDescPtr + 112 → rdW q17 a = rdW q13 a) := by
    rcases ctx.hc.hulo_flag with hu0 | hu1
    · simp only [hu0, ↓reduceIte]
      obtain ⟨b1, rb1, hpb1, hmb1, hrb1⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hsl (k := 25) (by decide) hp13) hp13 (by rw [hx6_v, hu0, getReg_x0])
      have hinvb1 := hinv13.preserve ctx (MemExcept.of_mem_eq hmb1 (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h) (fun r _ _ _ _ _ _ => hrb1 r)
      obtain ⟨b2, rb2, hpb2, hwb2, hfb2, hrb2, hinvb2⟩ := da_sd_sub ctx hinvb1 (dstIdx := 10) (fetch_of_slice hsl (k := 26) (by decide) (by simpa only [Nat.add_assoc] using hpb1)) (by simpa only [Nat.add_assoc] using hpb1) (by decide)
      obtain ⟨b3, rb3, hpb3, hwb3, hfb3, hrb3, hinvb3⟩ := da_sd_sub ctx hinvb2 (dstIdx := 14) (fetch_of_slice hsl (k := 27) (by decide) hpb2) hpb2 (by decide)
      obtain ⟨b4, rb4, hpb4, hmb4, hrb4⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl (k := 28) (by decide) hpb3) hpb3 (pm_pcAt_jl base (by omega) (by decide) (by decide))
      have hinvb4 := hinvb3.preserve ctx (MemExcept.of_mem_eq hmb4 (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h) (fun r _ _ _ _ _ _ => hrb4 r)
      refine ⟨b4, ((rb1.thenDo rb2).thenDo rb3).thenDo rb4, by simpa only [Nat.add_assoc] using hpb4, hinvb4,
        (hrb4 .x18).trans ((hrb3 .x18).trans ((hrb2 .x18).trans ((hrb1 .x18).trans ((hr13 .x18 (by decide)).trans ((hkeep12 .x18 (Or.inl rfl)).trans hs2))))),
        (hrb4 .x19).trans ((hrb3 .x19).trans ((hrb2 .x19).trans ((hrb1 .x19).trans ((hr13 .x19 (by decide)).trans ((hkeep12 .x19 (Or.inr (Or.inl rfl))).trans hs3))))),
        by rw [show rdW b4 _ = rdW b3 _ by unfold rdW MachineState.getMem; rw [hmb4], hfb3 _ (by omega) (by omega), show m.subDescPtr + 80 = m.subDescPtr + 8 * 10 by omega, hwb2, hrb1 .x21, hr13 .x21 (by decide), hkeep12 .x21 (Or.inr (Or.inr rfl)), hs5],
        by rw [show rdW b4 _ = rdW b3 _ by unfold rdW MachineState.getMem; rw [hmb4], show m.subDescPtr + 112 = m.subDescPtr + 8 * 14 by omega, hwb3, hrb2 .x5, hrb1 .x5, hr13 .x5 (by decide), hx5_12]; exact ctx.hdesc.hn,
        fun a ha h80 h112 => by rw [show rdW b4 a = rdW b3 a by unfold rdW MachineState.getMem; rw [hmb4], hfb3 a ha (by omega), hfb2 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hmb1]⟩
    · simp only [hu1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      obtain ⟨b1, rb1, hpb1, hmb1, hrb1⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hsl (k := 25) (by decide) hp13) hp13 (by rw [hx6_v, hu1, getReg_x0]; decide) (pm_pcAt_br base (by omega) (by decide) (by decide))
      have hinvb1 := hinv13.preserve ctx (MemExcept.of_mem_eq hmb1 (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h) (fun r _ _ _ _ _ _ => hrb1 r)
      have hpb1' : b1.pc = pcAt (base + 101 + 29) := by simpa only [Nat.add_assoc] using hpb1
      obtain ⟨b2, rb2, hpb2, hwb2, _, hfb2, hrb2, hinvb2⟩ := da_copy_desc_to_sub ctx hinvb1 hsl (off := 29) (srcIdx := 22) (dstIdx := 10) (fetch_of_slice hsl (k := 29) (by decide) hpb1') (fun u hu => fetch_of_slice hsl (k := 30) (by decide) hu) hpb1' (by decide) (by decide)
      obtain ⟨b3, rb3, hpb3, hwb3, hfb3, hrb3, hinvb3⟩ := da_sd_sub ctx hinvb2 (dstIdx := 14) (fetch_of_slice hsl (k := 31) (by decide) hpb2) hpb2 (by decide)
      refine ⟨b3, (rb1.thenDo rb2).thenDo rb3, by simpa only [Nat.add_assoc] using hpb3, hinvb3,
        (hrb3 .x18).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18).trans ((hr13 .x18 (by decide)).trans ((hkeep12 .x18 (Or.inl rfl)).trans hs2)))),
        (hrb3 .x19).trans ((hrb2 .x19 (by decide)).trans ((hrb1 .x19).trans ((hr13 .x19 (by decide)).trans ((hkeep12 .x19 (Or.inr (Or.inl rfl))).trans hs3)))),
        by rw [hfb3 _ (by omega) (by omega), show m.subDescPtr + 80 = m.subDescPtr + 8 * 10 by omega, hwb2]; exact ctx.hdesc.hulo_buf,
        by rw [show m.subDescPtr + 112 = m.subDescPtr + 8 * 14 by omega, hwb3, hrb2 .x18 (by decide), hrb1 .x18, hr13 .x18 (by decide), hkeep12 .x18 (Or.inl rfl), hs2],
        fun a ha h80 h112 => by rw [hfb3 a ha (by omega), hfb2 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hmb1]⟩
  obtain ⟨q17, rbr, hp17, hinv17, hx18_17, hx19_17, h80_17, h112_17, hfr17⟩ := hbranch
  obtain ⟨q18, rq18, hp18, hm18, hx10_18, hr18⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 32) (by decide) hp17) hp17 (by decide)
  obtain ⟨q19, rq19, hp19, hm19, hx1_19, hr19⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 33) (by decide) hp18) hp18 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hinv19 := hinv17.preserve ctx (MemExcept.of_mem_eq (hm19.trans hm18) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
    (fun r hr h1' _ _ _ _ => (hr19 r h1').trans (hr18 r (fullCalleeSaved_ne_temp hr).2.2.2.1))
  have hm19_17 : ∀ a, rdW q19 a = rdW q17 a := fun a => by unfold rdW MachineState.getMem; rw [hm19, hm18]
  refine ⟨q19, (((hpre1.thenDo hpre2).thenDo rbr).thenDo (rq18.thenDo rq19)), hp19,
    hx1_19, (hr19 .x10 (by decide)).trans (hx10_18.trans hinv17.hs6),
    (hr19 .x18 (by decide)).trans ((hr18 .x18 (by decide)).trans hx18_17),
    (hr19 .x19 (by decide)).trans ((hr18 .x19 (by decide)).trans hx19_17), hinv19,
    by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [DualACompressCfg.crCfg]
      · rw [hm19_17, hfr17 _ (by omega) (by omega) (by omega)]; exact h13_vals.1
      · rw [hm19_17, hfr17 _ (by omega) (by omega) (by omega)]; exact h13_vals.2.1
      · rw [hm19_17, hfr17 _ (by omega) (by omega) (by omega)]; exact h13_vals.2.2.1
      · rw [hm19_17, hfr17 _ (by omega) (by omega) (by omega)]; exact h13_vals.2.2.2.1
      · rw [hm19_17, hfr17 _ (by omega) (by omega) (by omega)]; exact h13_vals.2.2.2.2.1
      · rw [hm19_17, hfr17 _ (by omega) (by omega) (by omega)]; exact h13_vals.2.2.2.2.2.1
      · rw [hm19_17, hfr17 _ (by omega) (by omega) (by omega)]; exact h13_vals.2.2.2.2.2.2.1
      · rw [hm19_17, hfr17 _ (by omega) (by omega) (by omega)]; exact h13_vals.2.2.2.2.2.2.2.1
      · rw [hm19_17, hfr17 _ (by omega) (by omega) (by omega)]; exact h13_vals.2.2.2.2.2.2.2.2.1
      · rw [hm19_17, hfr17 _ (by omega) (by omega) (by omega)]; exact h13_vals.2.2.2.2.2.2.2.2.2.1
      · rw [hm19_17]; exact h80_17
      · rw [hm19_17, hfr17 _ (by omega) (by omega) (by omega)]; exact h13_vals.2.2.2.2.2.2.2.2.2.2.1
      · rw [hm19_17, hfr17 _ (by omega) (by omega) (by omega)]; exact h13_vals.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [hm19_17, hfr17 _ (by omega) (by omega) (by omega)]; exact h13_vals.2.2.2.2.2.2.2.2.2.2.2.2
      · rw [hm19_17]; exact h112_17,
    fun a ha hd => by rw [hm19_17, hfr17 a ha (by omega) (by omega)]; exact hmem_q13 a ha hd⟩

private theorem da_stage5_compround_spec {regions image base c m s0 s5 s0_rel}
    (ctx : DACtx regions image base c m s0) (inv : DAInv c m s0 s5)
    (hs0_lt : s0_rel < c.k) (hpc : s5.pc = pcAt (base + 101))
    (hs2 : s5.getReg .x18 = BitVec.ofNat 64 (c.k - s0_rel))
    (hs3 : s5.getReg .x19 = BitVec.ofNat 64 s0_rel)
    (hs5 : s5.getReg .x21 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_mu_hi c.n (c.a + s0_rel)))
    (hcr_fit : CompRoundFit (c.crCfg (c.k - s0_rel)).base
      (fun i => getS s5 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0)
      (fun i j => getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n (c.a + s0_rel) + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi)
      (fun i j => getS s5 ((if c.enable_ulo = 0 then muSubPtr m.MU_base c.L_mu_hi c.n (c.a + s0_rel) else m.u_lo_buf) +
        8 * ((i * (if c.enable_ulo = 0 then c.n else c.k - s0_rel) + j) * c.L_mu_lo)) c.L_mu_lo)) :
    let k_out := c.k - s0_rel
    let a_act := c.a + s0_rel
    ∃ s6 : State, GuardedRunsLe regions image s5 s6 (31 + crsTotalCyc (c.crCfg k_out)) (31 + crsTotalCyc (c.crCfg k_out)) ∧
      s6.pc = pcAt (base + 135) ∧ DAInv c m s0 s6 ∧
      s6.getReg .x18 = BitVec.ofNat 64 k_out ∧ s6.getReg .x19 = BitVec.ofNat 64 s0_rel ∧
      ∀ i < k_out, ∀ j < k_out,
        getS s6 (m.z_buf + 8 * ((i * k_out + j) * c.L_Z)) c.L_Z =
          compRoundZRef (c.crCfg k_out).base
            (fun r => getS s5 (m.d_buf + 8 * (r * c.L_u0)) c.L_u0)
            (fun r col => getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n a_act + 8 * ((r * c.n + col) * c.L_mu_hi)) c.L_mu_hi)
            (fun r col => getS s5 ((if c.enable_ulo = 0 then muSubPtr m.MU_base c.L_mu_hi c.n a_act else m.u_lo_buf) +
              8 * ((r * (if c.enable_ulo = 0 then c.n else k_out) + col) * c.L_mu_lo)) c.L_mu_lo)
            i j := by
  dsimp only
  set k_out := c.k - s0_rel; set a_act := c.a + s0_rel
  have hk1 : 1 ≤ k_out := by omega
  have hkt : k_out ≤ c.k := by omega
  let cr := c.crCfg k_out
  let ulo_use := if c.enable_ulo = 0 then muSubPtr m.MU_base c.L_mu_hi c.n a_act else m.u_lo_buf
  let cm : CompRoundStridedMem := { desc_ptr := m.subDescPtr, d_ptr := m.d_buf, u_hi_ptr := muSubPtr m.MU_base c.L_mu_hi c.n a_act, u_lo_ptr := ulo_use, z_ptr := m.z_buf, scratch_ptr := m.subScrPtr }
  obtain ⟨t, rt, hpt, hra_t, hx10_t, hx18_t, hx19_t, hinv_t, hcm_desc, hmem_t⟩ := da_stage5_build_desc ctx inv hs0_lt hpc hs2 hs3 hs5
  have hcm_ok : cm.Ok regions image cr := da_stage5_ok ctx hs0_lt
  have hd_t : ∀ i < k_out, getS t (cm.dEntry cr i) cr.L_u0 = getS s5 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0 := fun i hi =>
    getS_congr_ptr fun w hw => hmem_t.rdW_eq (by
      dsimp only [CompRoundStridedMem.dEntry, cm, cr, DualACompressCfg.crCfg, CompRoundStridedCfg.L_u0, CompRoundCfg.L_u0] at hw ⊢
      have := ctx.hm.hd.lt_pow64; have h1 : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 (by omega); rw [Nat.succ_mul] at h1
      unfold DualACompressCfg.L_u0 at h1 this; omega) (by
      dsimp only [CompRoundStridedMem.dEntry, cm, cr, DualACompressCfg.crCfg, CompRoundStridedCfg.L_u0, CompRoundCfg.L_u0] at hw ⊢
      have h1 : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 (by omega); rw [Nat.succ_mul] at h1
      rcases ctx.hm.hdisj_d_w with hd | hd <;> [left; right] <;> unfold DualACompressMem.subDescPtr at * <;> (try unfold DualACompressCfg.workWords at hd) <;> unfold DualACompressCfg.L_u0 at * <;> omega)
  have huhi_t : ∀ i < k_out, ∀ j < k_out, getS t (cm.uHiEntry cr i j) cr.L_mu_hi =
      getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n a_act + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi := fun i hi j hj =>
    getS_congr_ptr fun w hw => by
      dsimp only [CompRoundStridedMem.uHiEntry, cm, cr, DualACompressCfg.crCfg, CompRoundStridedCfg.L_mu_hi] at hw ⊢
      rw [muSub_entry_eq, show m.MU_base + 8 * (((a_act + i) * c.n + (a_act + j)) * c.L_mu_hi) + 8 * w = m.MU_base + 8 * (((a_act + i) * c.n + (a_act + j)) * c.L_mu_hi + w) by omega]
      have hlt : ((a_act + i) * c.n + (a_act + j)) * c.L_mu_hi + w < c.n * c.n * c.L_mu_hi := by
        have h1 : (a_act + i + 1) * c.n ≤ c.n * c.n := Nat.mul_le_mul_right c.n (by have := ctx.hc.hak_le_n; omega); rw [Nat.succ_mul] at h1
        have h2 : ((a_act + i) * c.n + (a_act + j) + 1) * c.L_mu_hi ≤ c.n * c.n * c.L_mu_hi := Nat.mul_le_mul_right c.L_mu_hi (by have := ctx.hc.hak_le_n; omega)
        rw [Nat.succ_mul] at h2; omega
      exact hinv_t.mu_rdW ctx hlt
  have hulo_t : ∀ i < k_out, ∀ j < k_out, i < j → getS t (cm.uLoEntry cr i j) cr.L_mu_lo =
      getS s5 (ulo_use + 8 * ((i * cr.row_stride_lo + j) * c.L_mu_lo)) c.L_mu_lo := fun i hi j hj _ =>
    getS_congr_ptr fun w hw => hmem_t.rdW_eq (by have := (hcm_ok.uLoEntry_buf hi hj).lt_pow64; omega) (by
      dsimp only [CompRoundStridedMem.uLoEntry, cm, cr, ulo_use, DualACompressCfg.crCfg, CompRoundStridedCfg.L_mu_lo] at hw ⊢
      rcases ctx.hc.hulo_flag with hu0 | hu1
      · have ⟨hLeq, _⟩ := ctx.hc.hulo0_eq hu0
        simp only [hu0, ↓reduceIte, hLeq] at hw ⊢
        have hspan_hi : (a_act * c.n + a_act) * c.L_mu_hi + stridedSpan k_out c.n * c.L_mu_hi ≤ c.n * c.n * c.L_mu_hi := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right c.L_mu_hi (stridedSpan_window_le hk1 (by have := ctx.hc.hak_le_n; omega))
        have h1 : (i * c.n + j) * c.L_mu_hi + w < stridedSpan k_out c.n * c.L_mu_hi := by
          have := Nat.mul_le_mul_right c.L_mu_hi (stridedSpan_entry_le (row_stride := c.n) hi hj); rw [Nat.succ_mul] at this; omega
        by_contra h; push Not at h
        have hin : InRange (muSubPtr m.MU_base c.L_mu_hi c.n a_act + 8 * ((i * c.n + j) * c.L_mu_hi) + 8 * w) m.MU_base (m.MU_base + 8 * (c.n * c.n * c.L_mu_hi)) := by
          unfold muSubPtr InRange; omega
        exact ctx.hm.hro_MU _ hin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold DualACompressMem.subDescPtr at h; omega, by unfold DualACompressMem.subDescPtr at h; unfold DualACompressCfg.workWords; omega⟩))))))
      · simp only [hu1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hw ⊢
        have h1 : (i * k_out + j) * c.L_mu_lo + w < c.k * c.k * c.L_mu_lo := by
          have ha : (i + 1) * k_out ≤ k_out * k_out := Nat.mul_le_mul_right k_out hi; rw [Nat.succ_mul] at ha
          have hb : (i * k_out + j + 1) * c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo := Nat.mul_le_mul_right c.L_mu_lo (by have := Nat.mul_le_mul hkt hkt; omega)
          rw [Nat.succ_mul] at hb; omega
        rcases ctx.hm.hdisj_ulo_w hu1 with hd | hd <;> [left; right] <;> unfold DualACompressMem.subDescPtr at * <;> (try unfold DualACompressCfg.workWords at hd) <;> omega)
  have hfit_t := compRoundFit_congr hd_t huhi_t hulo_t hcr_fit
  have hsl_cr := ctx.sl_sub.2.2.2.2.2.2.1
  obtain ⟨s6, rs6, hps6, hfull6, hmod6, hz_out⟩ :=
    compRoundTriStrided_spec (ret := base + 135) hsl_cr (ctx.hc.cr_valid hk1 hkt) hcm_ok hcm_desc
      (by rw [compRoundTriStridedCode_length]; exact da_base_add_lt ctx.hbase (by unfold daOffCR; decide))
      (da_base_lt ctx.hbase (by decide)) hpt hra_t hx10_t hfit_t
  have hscr_le : (c.crCfg k_out).scratchWords ≤ c.subScratchWords := le_trans (DualACompressCfg.crCfg_scratch_le hkt) (le_max_right _ _)
  have hkkZ : k_out * k_out * c.L_Z ≤ c.k * c.k * c.L_Z := Nat.mul_le_mul_right c.L_Z (Nat.mul_le_mul hkt hkt)
  have hinv_s6 := hinv_t.preserve ctx hmod6
    (fun a ha => by
      unfold CompRoundStridedMem.ModRange at ha; dsimp only [cm, cr, DualACompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z] at ha
      rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1', by omega⟩))))
      · right; right; right; right; right; right; dsimp only [DualACompressCfg.crCfg] at hscr_le; unfold DualACompressMem.subScrPtr DualACompressCfg.workWords at *; exact ⟨by omega, by omega⟩)
    (fun a ⟨h1', h2'⟩ ha => by
      unfold CompRoundStridedMem.ModRange at ha; dsimp only [cm, cr, DualACompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z] at ha
      rcases ha with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rcases ctx.hm.hdisj_z_w with hd | hd <;> (try unfold DualACompressCfg.workWords at hd) <;> omega
      · unfold DualACompressMem.subScrPtr at h3; omega)
    (fun r hr _ _ _ _ _ => hfull6 r hr)
  refine ⟨s6, ((GuardedRunsLe.of_exact rt).thenDo rs6).mono (by omega) (by omega), hps6, hinv_s6,
    (hfull6 .x18 (Or.inr (by decide))).trans hx18_t, (hfull6 .x19 (Or.inr (by decide))).trans hx19_t,
    fun i hi j hj => by
      have hz := hz_out i hi j hj
      dsimp only [CompRoundStridedMem.zEntry, cm, cr, DualACompressCfg.crCfg, CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z] at hz
      rw [hz]; unfold compRoundZRef
      exact congrArg (fun p => p.1 j) (compRoundRowAux_congr (s := k_out) hd_t huhi_t hulo_t hi le_rfl)⟩

-- =====================================================================
-- Section 3: Stage 6 (`formatYukonInputCode` + Epilogue) & Master Spec
-- =====================================================================

private theorem da_stage6_yukon_epi_spec {regions image base c m s0 s6 s0_rel}
    (ctx : DACtx regions image base c m s0) (inv : DAInv c m s0 s6)
    (hs0_lt : s0_rel < c.k) (hpc : s6.pc = pcAt (base + 135))
    (hs2 : s6.getReg .x18 = BitVec.ofNat 64 (c.k - s0_rel))
    (hs3 : s6.getReg .x19 = BitVec.ofNat 64 s0_rel) :
    let k_out := c.k - s0_rel
    ∃ s7 : State, GuardedRunsLe regions image s6 s7 (16 + formatYukonInputCyc k_out c.L_Z c.L_out) (16 + formatYukonInputCyc k_out c.L_Z c.L_out) ∧
      s7.pc = pcAt (base + 151) ∧
      s7.getReg .x10 = BitVec.ofNat 64 k_out ∧ s7.getReg .x11 = BitVec.ofNat 64 s0_rel ∧
      (∀ r, IsFullCalleeSaved r → s7.getReg r = s0.getReg r) ∧
      MemExcept s0 s7 (m.ModRange c) ∧
      (∀ i < k_out, ∀ j < k_out, getS s7 (m.z_buf + 8 * ((i * k_out + j) * c.L_Z)) c.L_Z = getS s6 (m.z_buf + 8 * ((i * k_out + j) * c.L_Z)) c.L_Z) ∧
      rdW s7 m.yukon_in_ptr = BitVec.ofNat 64 k_out ∧
      (∀ i < k_out, ∀ j < k_out,
        getS s7 (yukonOutEntry m.yukon_in_ptr k_out c.L_out i j) c.L_out =
          if i ≤ j then getS s6 (yukonZEntry m.z_buf k_out c.L_Z i j) c.L_Z else 0) := by
  dsimp only; have hsl := ctx.sl_b6; set k_out := c.k - s0_rel
  have hkt : k_out ≤ c.k := by omega
  have hpc0 : s6.pc = pcAt (base + 135 + 0) := hpc
  have hw_ge : 8 ≤ c.workWords := by unfold DualACompressCfg.workWords; omega
  obtain ⟨t1, rt1, hp1, hm1, hx10_1, hr1⟩ := step_ld_word (i := 24) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hdesc (by decide) (by decide) inv.hs0 (by decide)
  obtain ⟨t2, rt2, hp2, hm2, hx11_2, hr2⟩ := step_ld_word (i := 23) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 ctx.hm.hdesc (by decide) (by decide) ((hr1 .x8 (by decide)).trans inv.hs0) (by decide)
  obtain ⟨t3, rt3, hp3, hm3, hx12_3, hr3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 (by decide)
  obtain ⟨t4, rt4, hp4, hm4, hx13_4, hr4⟩ := step_ld_word (i := 7) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 ctx.hm.hdesc (by decide) (by decide) ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0))) (by decide)
  obtain ⟨t5, rt5, hp5, hm5, hx14_5, hr5⟩ := step_ld_word (i := 15) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 ctx.hm.hdesc (by decide) (by decide) ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0)))) (by decide)
  obtain ⟨t6, rt6, hp6, hm6, hx1_6, hr6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm6_6 : t6.mem = s6.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  have hkkO : 1 + k_out * k_out * c.L_out ≤ 1 + c.k * c.k * c.L_out := Nat.add_le_add_left (Nat.mul_le_mul_right c.L_out (Nat.mul_le_mul hkt hkt)) 1
  have hkkZ : k_out * k_out * c.L_Z ≤ c.k * c.k * c.L_Z := Nat.mul_le_mul_right c.L_Z (Nat.mul_le_mul hkt hkt)
  have hsl_yk := ctx.sl_sub.2.2.2.2.2.2.2
  obtain ⟨u1, ru1, hpu1, _, hfull_u1, hmem_u1, hhdr_u1, hmat_u1⟩ :=
    formatYukonInput_spec (retPC := pcAt (base + 141)) hsl_yk
      (by simpa only [Nat.mul_zero, Nat.add_zero] using ctx.hm.hyukon.sub (off := 0) (by omega))
      (by simpa only [Nat.mul_zero, Nat.add_zero] using ctx.hm.hz.toRead.sub (off := 0) (by omega))
      (by rcases ctx.hm.hdisj_yk_z with h | h <;> [left; right] <;> omega)
      (by have := ctx.hc.hak_le_n; have := ctx.hc.hn_bound; omega)
      ctx.hc.hLZ_pos ctx.hc.hLout_ge (by have := ctx.hc.hLout_bound; omega)
      hp6 (by rw [hx1_6]) (pcAt_aligned4 _)
      ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans (hx10_1.trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hyukon)))))))
      ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans (hx11_2.trans ((by unfold rdW MachineState.getMem; rw [hm1] : rdW t1 _ = rdW s6 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hz_buf)))))))
      ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans ((hr4 .x12 (by decide)).trans (hx12_3.trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hs2))))))
      ((hr6 .x13 (by decide)).trans ((hr5 .x13 (by decide)).trans (hx13_4.trans ((by unfold rdW MachineState.getMem; rw [hm3, hm2, hm1] : rdW t3 _ = rdW s6 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hLZ)))))
      ((hr6 .x14 (by decide)).trans (hx14_5.trans ((by unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1] : rdW t4 _ = rdW s6 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hLout))))
  have hinv_u1 := inv.preserve ctx
    ((MemExcept.of_mem_eq hm6_6 _).trans (MemExcept.of_memOnlyIn (P := fun a => InRange a m.yukon_in_ptr (m.yukon_in_ptr + 8 * (1 + k_out * k_out * c.L_out))) hmem_u1 (fun _ h1' h2' => ⟨h1', h2'⟩)))
    (fun a ⟨h1', h2'⟩ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1', by omega⟩))))))
    (fun a ⟨h1', h2'⟩ ⟨h3, h4⟩ => by rcases ctx.hm.hdisj_yk_w with hd | hd <;> (try unfold DualACompressCfg.workWords at hd) <;> omega)
    (fun r hr h1' _ _ _ _ => (hfull_u1 r hr).trans ((hr6 r h1').trans ((hr5 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.2.2).trans ((hr4 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.2.1).trans ((hr3 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.1).trans ((hr2 r (fullCalleeSaved_ne_temp hr).2.2.2.2.1).trans (hr1 r (fullCalleeSaved_ne_temp hr).2.2.2.1)))))))
  have hx18_u1 : u1.getReg .x18 = BitVec.ofNat 64 k_out := (hfull_u1 .x18 (Or.inr (by decide))).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hs2))))))
  have hx19_u1 : u1.getReg .x19 = BitVec.ofNat 64 s0_rel := (hfull_u1 .x19 (Or.inr (by decide))).trans ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19 (by decide)).trans ((hr1 .x19 (by decide)).trans hs3))))))
  have hpu1' : u1.pc = pcAt (base + 135 + 6) := hpu1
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
    fun i hi j hj => getS_congr_ptr fun w hw => by
      have hidx : (i * k_out + j) * c.L_Z + w < k_out * k_out * c.L_Z := by
        have h1 : (i + 1) * k_out ≤ k_out * k_out := Nat.mul_le_mul_right k_out hi; rw [Nat.succ_mul] at h1
        have h2 : (i * k_out + j + 1) * c.L_Z ≤ k_out * k_out * c.L_Z := Nat.mul_le_mul_right c.L_Z (by omega); rw [Nat.succ_mul] at h2; omega
      rw [show rdW e9 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hme9_u1],
          hmem_u1.rdW_eq (by have := ctx.hm.hz.lt_pow64; omega) (by rcases ctx.hm.hdisj_yk_z with hd | hd <;> [right; left] <;> omega)]
      unfold rdW MachineState.getMem; rw [hm6_6],
    (by unfold rdW MachineState.getMem; rw [hme9_u1] : rdW e9 _ = rdW u1 _).trans hhdr_u1,
    fun i hi j hj => by
      rw [show getS e9 (yukonOutEntry _ _ _ _ _) c.L_out = getS u1 (yukonOutEntry _ _ _ _ _) c.L_out from getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hme9_u1], hmat_u1 i hi j hj]
      split_ifs
      · exact getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm6_6]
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

/-- Reference capped squared diagonal value on suffix `[a + s0_rel, a + k)`. -/
def dualARefDCap (c : DualACompressCfg) (m : DualACompressMem) (s0 : State) (s0_rel i : Nat) : Nat :=
  let v := getU s0 (dSubPtr m.D_base c.L_D (c.a + s0_rel) + 8 * (i * c.L_D)) c.L_D
  if c.enable_cap = 0 then v else min v (getU s0 m.tau_sq_ptr c.L_D)

/-- Reference Mode A scaled fixed-point diagonal `d_tilde[i]`. -/
def dualARefD (c : DualACompressCfg) (m : DualACompressMem) (s0 : State) (s0_rel i : Nat) : Int :=
  let k_out := c.k - s0_rel
  let d_max := (Finset.range k_out).sup (fun j => dualARefDCap c m s0 s0_rel j)
  ((getU s0 m.H_ptr c.L_Z * Nat.sqrt ((2 ^ (128 * c.w_sqrt) * dualARefDCap c m s0 s0_rel i) / d_max) *
    2 ^ (64 * (c.L_res - c.w_sqrt)) : Nat) : Int)

/-- Reference Mode A low-precision upper triangle `U_lo[i, j]`. -/
def dualARefULo (c : DualACompressCfg) (m : DualACompressMem) (s0 : State) (s0_rel i j : Nat) : Int :=
  let raw := getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n (c.a + s0_rel) + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi
  if c.enable_ulo = 0 then raw else roundShiftWords raw (c.w_hi - c.w_lo)

/-- **Master Relocatable Single-Call `JALR` Specification for `dualACompressJalrCode` (`152` instrs,
bundle `1,173` instrs):**
Runs the complete Dual Mode A compression pipeline on zero-copy strided window `[a, a + k)` inside
an `n × n` host Cholesky table (ZERO matrix inversion, ZERO copy RAM on `MU`), returns
`a0 = k_out`, `a1 = s0_rel`, preserves `sp + all 13 IsCalleeSaved`, frames memory via `MemExcept`,
and formats the exact Yukon `Challenge.lean` input buffer at `m.yukon_in_ptr`! -/
theorem dualACompressJalr_spec {regions : MemoryRegions} {image : Image} {base : Nat}
    {c : DualACompressCfg} {m : DualACompressMem} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base dualACompressBundleCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + dualACompressBundleCode.length) < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hDpos_trim : c.enable_trim = 1 → ∀ i < c.k, 0 < getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * c.L_D * i) c.L_D)
    (hH_pos : 0 < getU s0 m.H_ptr c.L_Z) (hH_lt : getU s0 m.H_ptr c.L_Z < 2 ^ (64 * c.L_Z - 1))
    (hDcap_pos : ∀ s0_rel < c.k, ∀ i < c.k - s0_rel, 0 < dualARefDCap c m s0 s0_rel i)
    (hulo_fit : ∀ s0_rel < c.k, c.enable_ulo = 1 → ∀ i < c.k - s0_rel, ∀ j < c.k - s0_rel, i < j →
      let val := roundShiftWords (getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n (c.a + s0_rel) + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi) (c.w_hi - c.w_lo);
      -(2 ^ (64 * c.L_mu_lo - 1) : Int) ≤ val ∧ val < (2 ^ (64 * c.L_mu_lo - 1) : Int))
    (hcr_fit : ∀ s0_rel < c.k, CompRoundFit (c.crCfg (c.k - s0_rel)).base
      (dualARefD c m s0 s0_rel)
      (fun i j => getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n (c.a + s0_rel) + 8 * ((i * c.n + j) * c.L_mu_hi)) c.L_mu_hi)
      (dualARefULo c m s0 s0_rel)) :
    let logs : Nat → Nat := fun i => if i < c.k then intLog2BinSqSpec (getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * c.L_D * i) c.L_D) else 0
    ∃ (sf : State) (s0_rel : Nat),
      let k_out := c.k - s0_rel
      let a_act := c.a + s0_rel
      GuardedRunsLe regions image s0 sf (dualACompressJalrCyc c k_out) (dualACompressJalrCyc c k_out) ∧
      sf.pc = retPC ∧
      sf.getReg .x10 = BitVec.ofNat 64 k_out ∧ sf.getReg .x11 = BitVec.ofNat 64 s0_rel ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      s0_rel < c.k ∧ (c.enable_trim = 0 → s0_rel = 0) ∧
      (c.enable_trim = 1 → ∀ u ∈ Finset.range c.k, suffixScale (logQuantDiag (t := c.k) logs) u ≤ suffixScale (logQuantDiag (t := c.k) logs) s0_rel) ∧
      (∀ i < k_out, ∀ j < k_out,
        getS sf (m.z_buf + 8 * ((i * k_out + j) * c.L_Z)) c.L_Z =
          compRoundZRef (c.crCfg k_out).base (dualARefD c m s0 s0_rel)
            (fun r col => getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n a_act + 8 * ((r * c.n + col) * c.L_mu_hi)) c.L_mu_hi)
            (dualARefULo c m s0 s0_rel) i j) ∧
      rdW sf m.yukon_in_ptr = BitVec.ofNat 64 k_out ∧
      (∀ i < k_out, ∀ j < k_out,
        getS sf (yukonOutEntry m.yukon_in_ptr k_out c.L_out i j) c.L_out =
          if i ≤ j then getS sf (yukonZEntry m.z_buf k_out c.L_Z i j) c.L_Z else 0) := by
  dsimp only
  have ctx : DACtx regions image base c m s0 :=
    ⟨hslice, hc, hm, hdesc, by rw [dualACompressBundleCode_length] at hbase; exact hbase⟩
  obtain ⟨s1, r0, hp1, hinv1, hs2_1, hs3_1⟩ := da_prologue_spec ctx hpc hx10
  obtain ⟨s2, s0_rel, r1, hp2, hinv2, hs0_lt, htrim0, hs2_2, hs3_2, hs4_2, hs5_2, htrim_opt⟩ :=
    da_stage1_trim_spec ctx hinv1 hp1 hs2_1 hs3_1 hDpos_trim
  obtain ⟨s3, r2, hp3, hinv3, hs2_3, hs3_3, hs4_3, hs5_3, hdcap_3⟩ :=
    da_stage2_cap_spec ctx hinv2 hs0_lt hp2 hs2_2 hs3_2 hs4_2 hs5_2
  have hdcap_eq : ∀ i < c.k - s0_rel, getU s3 ((if c.enable_cap = 0 then dSubPtr m.D_base c.L_D (c.a + s0_rel) else m.d_cap_buf) + 8 * (i * c.L_D)) c.L_D = dualARefDCap c m s0 s0_rel i :=
    fun i hi => hdcap_3 i hi
  obtain ⟨s4, r3, hp4, hinv4, hs2_4, hs3_4, hs5_4, hd_4⟩ :=
    da_stage3_ext_scale_spec ctx hinv3 hs0_lt hp3 hs2_3 hs3_3 hs4_3 hs5_3 hH_pos hH_lt (fun i hi => by rw [hdcap_eq i hi]; exact hDcap_pos s0_rel hs0_lt i hi)
  have hsup_eq : (Finset.range (c.k - s0_rel)).sup (fun i => getU s3 ((if c.enable_cap = 0 then dSubPtr m.D_base c.L_D (c.a + s0_rel) else m.d_cap_buf) + 8 * (i * c.L_D)) c.L_D) =
      (Finset.range (c.k - s0_rel)).sup (fun i => dualARefDCap c m s0 s0_rel i) :=
    Finset.sup_congr rfl fun i hi => hdcap_eq i (Finset.mem_range.mp hi)
  have hd4_ref : ∀ i < c.k - s0_rel, getS s4 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0 = dualARefD c m s0 s0_rel i := fun i hi => by
    rw [hd_4 i hi, hdcap_eq i hi, hsup_eq]; rfl
  obtain ⟨s5, r4, hp5, hinv5, hs2_5, hs3_5, hs5_5, hd_5, hulo_5⟩ :=
    da_stage4_ulo_spec ctx hinv4 hs0_lt hp4 hs2_4 hs3_4 hs5_4 (hulo_fit s0_rel hs0_lt)
  have hd5_ref : ∀ i < c.k - s0_rel, getS s5 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0 = dualARefD c m s0 s0_rel i := fun i hi => (hd_5 i hi).trans (hd4_ref i hi)
  have hulo5_ref : ∀ i < c.k - s0_rel, ∀ j < c.k - s0_rel, i < j →
      getS s5 ((if c.enable_ulo = 0 then muSubPtr m.MU_base c.L_mu_hi c.n (c.a + s0_rel) else m.u_lo_buf) +
        8 * ((i * (if c.enable_ulo = 0 then c.n else c.k - s0_rel) + j) * c.L_mu_lo)) c.L_mu_lo =
      dualARefULo c m s0 s0_rel i j := fun i hi j hj hij => hulo_5 i hi j hj hij
  have hfit_s5 := compRoundFit_congr hd5_ref (fun _ _ _ _ => rfl) hulo5_ref (hcr_fit s0_rel hs0_lt)
  obtain ⟨s6, r5, hp6, hinv6, hs2_6, hs3_6, hz_6⟩ := da_stage5_compround_spec ctx hinv5 hs0_lt hp5 hs2_5 hs3_5 hs5_5 hfit_s5
  obtain ⟨s7, r6, hp7, hx10_7, hx11_7, hfull_7, hmod_7, hz_7, hhdr_7, hmat_7⟩ := da_stage6_yukon_epi_spec ctx hinv6 hs0_lt hp6 hs2_6 hs3_6
  have r_core := (((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
  obtain ⟨sf, r_tot, hpf, hmf, hrf, hfull_f, hmod_f⟩ :=
    jalrWrap_spec ctx.sl_drv r_core (by rw [dualACompressCore_length]; exact hp7)
      ((hfull_7 .x1 (Or.inr (Or.inl rfl))).trans hra) halign hfull_7 hmod_7
  refine ⟨sf, s0_rel, r_tot.mono (by unfold dualACompressJalrCyc; omega) (by unfold dualACompressJalrCyc; omega),
    hpf, (hrf .x10).trans hx10_7, (hrf .x11).trans hx11_7, hfull_f, hmod_f, hs0_lt, htrim0, htrim_opt, ?_,
    (by unfold rdW MachineState.getMem; rw [hmf] : rdW sf _ = rdW s7 _).trans hhdr_7, ?_⟩
  · intro i hi j hj
    rw [show getS sf _ c.L_Z = getS s7 _ c.L_Z from getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf],
        hz_7 i hi j hj, hz_6 i hi j hj]
    unfold compRoundZRef
    exact congrArg (fun p => p.1 j)
      (compRoundRowAux_congr (s := c.k - s0_rel)
        (uHi₁ := fun r col => getS s0 (muSubPtr m.MU_base c.L_mu_hi c.n (c.a + s0_rel) + 8 * ((r * c.n + col) * c.L_mu_hi)) c.L_mu_hi)
        hd5_ref (fun _ _ _ _ => rfl) hulo5_ref hi le_rfl)
  · intro i hi j hj
    rw [show getS sf (yukonOutEntry _ _ _ _ _) c.L_out = getS s7 (yukonOutEntry _ _ _ _ _) c.L_out from getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf],
        hmat_7 i hi j hj]
    split_ifs
    · unfold yukonZEntry
      exact (hz_7 i hi j hj).symm.trans (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]).symm
    · rfl

-- =====================================================================
-- Section 4: Dual Mode A Lift `JALR` Wrappers (`FromZ` & `FromV`)
-- =====================================================================

/-- Relocatable `JALR x0, ra, 0` Mode A direct-vector lift (`21` instrs): zero-pads `y`
into `(0_{s0}, y)` with zero stack and full `IsFullCalleeSaved` preservation. -/
def dualALiftFromZJalrCode : List Instruction := dualZeroPadCode

theorem dualALiftFromZJalrCode_length : dualALiftFromZJalrCode.length = 21 := rfl
theorem dualALiftFromZJalrCode_encodable : dualALiftFromZJalrCode.all isEncodable = true := dualZeroPadCode_encodable
theorem dualALiftFromZJalrCode_preservesSp : codePreservesSp dualALiftFromZJalrCode = true := dualZeroPadCode_preservesSp

/-- Master relocatable `JALR` spec for `dualALiftFromZJalrCode` (`21` instrs) with arbitrary
4B-aligned `retPC : BitVec 64` and `IsFullCalleeSaved` (`sp + ra, s0..s11`). -/
theorem dualALiftFromZJalr_spec {regions : MemoryRegions} {image : Image}
    {base dst src s₀ t L : Nat} {s : State} {retPC : BitVec 64}
    (hslice : SliceAt image base dualALiftFromZJalrCode) (hs₀ : s₀ ≤ t)
    (hdst : BufOk regions image dst (t * L) true)
    (hsrc : BufOk regions image src ((t - s₀) * L) false)
    (hdisj : dst + 8 * (t * L) ≤ src ∨ src + 8 * ((t - s₀) * L) ≤ dst)
    (hLpos : 0 < L) (htL : t * L < 2 ^ 61)
    (hret : 0x1000 ≤ retPC.toNat ∧ retPC.toNat % 4 = 0)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 s₀)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (t - s₀))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 L) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' (9 + 6 * (s₀ * L) + 8 * ((t - s₀) * L))
        (11 + 6 * (s₀ * L) + 8 * ((t - s₀) * L)) ∧
      s'.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * (t * L)) ∧
      readVecS s' dst L t = padSuffixInt s₀ hs₀ (readVecS s src L (t - s₀)) := by
  obtain ⟨ret, hret_lt, hret_eq⟩ := pcAt_of_validRetPC hret.1 hret.2
  rw [← hret_eq] at hra ⊢
  obtain ⟨s', r_m, hpc', hcs', hmem', hvec⟩ :=
    dualZeroPad_spec (sliceAt_maskImage hslice) hs₀ hdst hsrc hdisj hLpos htL hret_lt hpc hra hx10 hx11 hx12 hx13 hx14
  obtain ⟨r', hfull'⟩ := guardedRunsLe_maskImage_fullCalleeSaved hslice dualZeroPadCode_preservesSp r_m hcs'
  exact ⟨s', r', hpc', hfull', hmem', hvec⟩

/-- Configuration for `dualALiftFromVJalrCode` (`y_suf = Zᵀ u` then `y_pad = (0_{s0_pad}, y_suf)`). -/
structure DualALiftFromVCfg where
  s0_pad : Nat
  k_out  : Nat
  L_Z    : Nat
  deriving DecidableEq, Repr

namespace DualALiftFromVCfg

abbrev t_tot (c : DualALiftFromVCfg) : Nat := c.s0_pad + c.k_out
abbrev workWords (c : DualALiftFromVCfg) : Nat := 13 + 2 * c.L_Z

structure Valid (c : DualALiftFromVCfg) : Prop where
  hk_pos : 1 ≤ c.k_out
  hLZ_pos : 1 ≤ c.L_Z
  hkkL : c.k_out * c.k_out * c.L_Z < 2 ^ 59
  ht2L : c.t_tot * (2 * c.L_Z) < 2 ^ 61

end DualALiftFromVCfg

/-- `8`-dword descriptor memory map for `dualALiftFromVJalrCode`.
`work_ptr` (`13 + 2 * L_Z` dwords): `[0..2]` saved `ra, s0, s1`; `[3..12]` 10-dword `regSave`;
`[13..13+2*L_Z-1]` `prod_ptr`. -/
structure DualALiftFromVMem where
  desc_ptr  : Nat
  z_mat_ptr : Nat
  u_ptr     : Nat
  y_suf_buf : Nat
  y_pad_ptr : Nat
  work_ptr  : Nat
  deriving DecidableEq, Repr

namespace DualALiftFromVMem

abbrev regSavePtr (m : DualALiftFromVMem) : Nat := m.work_ptr + 24
abbrev prodPtr    (m : DualALiftFromVMem) : Nat := m.work_ptr + 104

def ModRange (c : DualALiftFromVCfg) (m : DualALiftFromVMem) (a : Nat) : Prop :=
  InRange a m.y_suf_buf (m.y_suf_buf + 8 * (c.k_out * (2 * c.L_Z))) ∨
  InRange a m.y_pad_ptr (m.y_pad_ptr + 8 * (c.t_tot * (2 * c.L_Z))) ∨
  InRange a m.work_ptr (m.work_ptr + 8 * c.workWords)

structure DescMatches (c : DualALiftFromVCfg) (m : DualALiftFromVMem) (s : State) : Prop where
  hs0    : rdW s (m.desc_ptr + 0)  = BitVec.ofNat 64 c.s0_pad
  hk     : rdW s (m.desc_ptr + 8)  = BitVec.ofNat 64 c.k_out
  hLZ    : rdW s (m.desc_ptr + 16) = BitVec.ofNat 64 c.L_Z
  hzmat  : rdW s (m.desc_ptr + 24) = BitVec.ofNat 64 m.z_mat_ptr
  hu     : rdW s (m.desc_ptr + 32) = BitVec.ofNat 64 m.u_ptr
  hysuf  : rdW s (m.desc_ptr + 40) = BitVec.ofNat 64 m.y_suf_buf
  hypad  : rdW s (m.desc_ptr + 48) = BitVec.ofNat 64 m.y_pad_ptr
  hwork  : rdW s (m.desc_ptr + 56) = BitVec.ofNat 64 m.work_ptr

structure Ok (regions : MemoryRegions) (image : Image) (c : DualALiftFromVCfg) (m : DualALiftFromVMem) : Prop where
  hdesc       : BufOk regions image m.desc_ptr 8 false
  hZ          : BufOk regions image m.z_mat_ptr (c.k_out * c.k_out * c.L_Z) false
  hu          : BufOk regions image m.u_ptr (c.k_out * c.L_Z) false
  hysuf       : BufOk regions image m.y_suf_buf (c.k_out * (2 * c.L_Z)) true
  hypad       : BufOk regions image m.y_pad_ptr (c.t_tot * (2 * c.L_Z)) true
  hwork       : BufOk regions image m.work_ptr c.workWords true
  hro_desc    : ∀ a, InRange a m.desc_ptr (m.desc_ptr + 64) → ¬m.ModRange c a
  hro_Z       : ∀ a, InRange a m.z_mat_ptr (m.z_mat_ptr + 8 * (c.k_out * c.k_out * c.L_Z)) → ¬m.ModRange c a
  hro_u       : ∀ a, InRange a m.u_ptr (m.u_ptr + 8 * (c.k_out * c.L_Z)) → ¬m.ModRange c a
  hdisj_ys_w  : CompRoundMem.Disj m.y_suf_buf (8 * (c.k_out * (2 * c.L_Z))) m.work_ptr (8 * c.workWords)
  hdisj_yp_ys : CompRoundMem.Disj m.y_pad_ptr (8 * (c.t_tot * (2 * c.L_Z))) m.y_suf_buf (8 * (c.k_out * (2 * c.L_Z)))
  hdisj_yp_w  : CompRoundMem.Disj m.y_pad_ptr (8 * (c.t_tot * (2 * c.L_Z))) m.work_ptr (8 * c.workWords)

end DualALiftFromVMem

def daLiftOffMatVec : Nat := 25
def daLiftOffPad    : Nat := 202

/-- Driver core for `dualALiftFromVJalrCode` (`24` instrs): saves `ra, s0, s1`, invokes
`dualMatVecZTCode` (`y_suf = Zᵀ u`), invokes `dualZeroPadCode` (`y_pad = (0_{s0}, y_suf)`),
and restores `ra, s0, s1`. -/
def dualALiftFromVCore : List Instruction :=
  [ .base (.LD   .x5  .x10 (56  : BitVec 12))          -- 0:  work_ptr
  , .base (.SD   .x5  .x1  (0   : BitVec 12))          -- 1:  save ra
  , .base (.SD   .x5  .x8  (8   : BitVec 12))          -- 2:  save s0
  , .base (.SD   .x5  .x9  (16  : BitVec 12))          -- 3:  save s1
  , .base (.ADDI .x8  .x10 (0   : BitVec 12))          -- 4:  s0 = desc_ptr
  , .base (.ADDI .x9  .x5  (0   : BitVec 12))          -- 5:  s1 = work_ptr
  , .base (.LD   .x10 .x8  (40  : BitVec 12))          -- 6:  y_suf_buf
  , .base (.LD   .x11 .x8  (24  : BitVec 12))          -- 7:  z_mat_ptr
  , .base (.LD   .x12 .x8  (32  : BitVec 12))          -- 8:  u_ptr
  , .base (.LD   .x13 .x8  (8   : BitVec 12))          -- 9:  k_out
  , .base (.LD   .x14 .x8  (16  : BitVec 12))          -- 10: L_Z
  , .base (.ADDI .x15 .x9  (104 : BitVec 12))          -- 11: prod_ptr = work_ptr + 104
  , .base (.ADDI .x16 .x9  (24  : BitVec 12))          -- 12: regSave = work_ptr + 24
  , .base (.JAL  .x1  (relJalOff 13 daLiftOffMatVec))  -- 13: call dualMatVecZT
  , .base (.LD   .x10 .x8  (48  : BitVec 12))          -- 14: y_pad_ptr
  , .base (.LD   .x11 .x8  (40  : BitVec 12))          -- 15: y_suf_buf
  , .base (.LD   .x12 .x8  (0   : BitVec 12))          -- 16: s0_pad
  , .base (.LD   .x13 .x8  (8   : BitVec 12))          -- 17: k_out
  , .base (.LD   .x14 .x8  (16  : BitVec 12))          -- 18: L_Z
  , .base (.SLLI .x14 .x14 (1#6))                      -- 19: 2 * L_Z
  , .base (.JAL  .x1  (relJalOff 20 daLiftOffPad))     -- 20: call dualZeroPad
  , .base (.LD   .x1  .x9  (0   : BitVec 12))          -- 21: restore ra
  , .base (.LD   .x8  .x9  (8   : BitVec 12))          -- 22: restore s0
  , .base (.LD   .x9  .x9  (16  : BitVec 12))          -- 23: restore s1 LAST
  ]

def dualALiftFromVJalrCode : List Instruction := jalrWrapCode dualALiftFromVCore

/-- Self-contained relocatable Mode A lift bundle (`223` instrs = `25` driver + `177` `dualMatVecZT` + `21` `dualZeroPad`).
Note `dualALiftFromZJalrCode` is embedded directly at offset `daLiftOffPad = 202` inside this bundle! -/
def dualALiftBundleCode : List Instruction :=
  dualALiftFromVJalrCode ++ dualMatVecZTCode ++ dualZeroPadCode

/-- Unified relocatable Dual Mode A mega-bundle (`1,396` instrs = `1,173` compress + `223` lift). -/
def dualAMegaBundleCode : List Instruction :=
  dualACompressBundleCode ++ dualALiftBundleCode

theorem dualALiftFromVCore_length : dualALiftFromVCore.length = 24 := rfl
theorem dualALiftFromVJalrCode_length : dualALiftFromVJalrCode.length = 25 := rfl
theorem dualALiftFromVCore_encodable : dualALiftFromVCore.all isEncodable = true := by decide
theorem dualALiftFromVJalrCode_preservesSp : codePreservesSp dualALiftFromVJalrCode = true :=
  jalrWrapCode_preservesSp (by decide)

theorem dualALiftBundleCode_length : dualALiftBundleCode.length = 223 := by
  unfold dualALiftBundleCode
  simp only [List.length_append, dualALiftFromVJalrCode_length, dualMatVecZTCode_length, dualZeroPadCode_length]

theorem dualALiftBundleCode_encodable : dualALiftBundleCode.all isEncodable = true := by
  unfold dualALiftBundleCode; simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨jalrWrapCode_encodable dualALiftFromVCore_encodable, dualMatVecZTCode_encodable⟩, dualZeroPadCode_encodable⟩

theorem dualAMegaBundleCode_length : dualAMegaBundleCode.length = 1396 := by
  unfold dualAMegaBundleCode
  rw [List.length_append, dualACompressBundleCode_length, dualALiftBundleCode_length]

theorem dualAMegaBundleCode_encodable : dualAMegaBundleCode.all isEncodable = true := by
  unfold dualAMegaBundleCode; simp only [List.all_append, Bool.and_eq_true]
  exact ⟨dualACompressBundleCode_encodable, dualALiftBundleCode_encodable⟩

/-- Exact proven RV64IM cycle bound for `dualALiftFromVJalrCode`. -/
def dualALiftFromVJalrCyc (c : DualALiftFromVCfg) : Nat :=
  25 +
  (30 + c.k_out * (14 + 12 * c.L_Z) + upperTriCount c.k_out * (58 + 72 * c.L_Z + c.L_Z * (13 + 21 * c.L_Z))) +
  (11 + 6 * (c.s0_pad * (2 * c.L_Z)) + 8 * (c.k_out * (2 * c.L_Z)))

private theorem da_sext12_24 : signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 24 := by decide
private theorem da_sext12_104 : signExtend12 (104 : BitVec 12) = BitVec.ofNat 64 104 := by decide

private theorem da_slli1 {x : Nat} (hx : x < 2 ^ 63) :
    BitVec.ofNat 64 x <<< (1#6).toNat = BitVec.ofNat 64 (2 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  have h1 : (1#6).toNat = 1 := by decide
  rw [h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring

private theorem dal_sub_slices {image base} (h : SliceAt image base dualALiftBundleCode) :
    SliceAt image base dualALiftFromVJalrCode ∧
    SliceAt image (base + daLiftOffMatVec) dualMatVecZTCode ∧
    SliceAt image (base + daLiftOffPad) dualZeroPadCode := by
  have h1 : SliceAt image base (dualALiftFromVJalrCode ++ (dualMatVecZTCode ++ dualZeroPadCode)) := by
    unfold dualALiftBundleCode at h; simp only [List.append_assoc] at h; exact h
  have r1 := h1.right; rw [dualALiftFromVJalrCode_length] at r1
  have r2 := r1.right; rw [dualMatVecZTCode_length, Nat.add_assoc] at r2
  exact ⟨h1.left, r1.left, r2⟩

/-- **Master Relocatable `JALR` Spec for `dualALiftFromVJalrCode` (`25` instrs, bundle `223` instrs):**
Computes exact Mode A ambient dual recovery `y_suf = Zᵀ u` followed by zero-padding
`y_pad = (0_{s0_pad}, Zᵀ u)` in a SINGLE `JALR x0, ra, 0` call, preserving `sp + all 13 IsCalleeSaved`
and framing memory via `MemExcept s0 sf (m.ModRange c)`! -/
theorem dualALiftFromVJalr_spec {regions : MemoryRegions} {image : Image} {base : Nat}
    {c : DualALiftFromVCfg} {m : DualALiftFromVMem} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base dualALiftBundleCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + dualALiftBundleCode.length) < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hZ_tri : (readRowMajorIntMat s0 m.z_mat_ptr c.L_Z c.k_out).IsUpperTriangular)
    (hno_ovf : ∀ j : Fin c.k_out,
      -(2 ^ (64 * (2 * c.L_Z) - 1) : Int) ≤ ((readRowMajorIntMat s0 m.z_mat_ptr c.L_Z c.k_out)ᵀ *ᵥ readVecS s0 m.u_ptr c.L_Z c.k_out) j ∧
      ((readRowMajorIntMat s0 m.z_mat_ptr c.L_Z c.k_out)ᵀ *ᵥ readVecS s0 m.u_ptr c.L_Z c.k_out) j < (2 ^ (64 * (2 * c.L_Z) - 1) : Int)) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (dualALiftFromVJalrCyc c) (dualALiftFromVJalrCyc c) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      readVecS sf m.y_suf_buf (2 * c.L_Z) c.k_out =
        (readRowMajorIntMat s0 m.z_mat_ptr c.L_Z c.k_out)ᵀ *ᵥ readVecS s0 m.u_ptr c.L_Z c.k_out ∧
      readVecS sf m.y_pad_ptr (2 * c.L_Z) c.t_tot =
        padSuffixInt c.s0_pad (show c.s0_pad ≤ c.t_tot by unfold DualALiftFromVCfg.t_tot; omega)
          (show Fin (c.t_tot - c.s0_pad) → Int from fun i =>
            ((readRowMajorIntMat s0 m.z_mat_ptr c.L_Z c.k_out)ᵀ *ᵥ readVecS s0 m.u_ptr c.L_Z c.k_out) ⟨i.val, by have hi := i.isLt; unfold DualALiftFromVCfg.t_tot at hi; omega⟩) := by
  have ⟨hsl_drv, hsl_mv, hsl_pad⟩ := dal_sub_slices hslice
  have hsl_core := jalrWrap_body hsl_drv
  have hb223 : 0x1000 + 4 * (base + 223) < 2 ^ 64 := by rw [dualALiftBundleCode_length] at hbase; exact hbase
  have hpc0 : s0.pc = pcAt (base + 0) := by rwa [Nat.add_zero]
  have hwork_ge : 3 ≤ c.workWords := by unfold DualALiftFromVCfg.workWords; omega
  -- Prologue (0..5) + MatVec arg setup (6..13)
  obtain ⟨t1, r1, hp1, hm1, hx5_1, hr1⟩ := step_ld_word (i := 7) (fetch_of_slice hsl_core (k := 0) (by decide) hpc0) hpc0 hm.hdesc (by decide) (by decide) hx10 (by decide)
  rw [hdesc.hwork] at hx5_1
  obtain ⟨t2, r2, hp2, hw0, hf0, hr2⟩ := step_sd_word (i := 0) (fetch_of_slice hsl_core (k := 1) (by decide) hp1) hp1 hm.hwork (by omega) (by decide) hx5_1
  obtain ⟨t3, r3, hp3, hw1, hf1, hr3⟩ := step_sd_word (i := 1) (fetch_of_slice hsl_core (k := 2) (by decide) hp2) hp2 hm.hwork (by omega) (by decide) ((hr2 .x5).trans hx5_1)
  obtain ⟨t4, r4, hp4, hw2, hf2, hr4⟩ := step_sd_word (i := 2) (fetch_of_slice hsl_core (k := 3) (by decide) hp3) hp3 hm.hwork (by omega) (by decide) ((hr3 .x5).trans ((hr2 .x5).trans hx5_1))
  obtain ⟨t5, r5, hp5, hm5, hx8_5, hr5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl_core (k := 4) (by decide) hp4) hp4 (by decide)
  obtain ⟨t6, r6, hp6, hm6, hx9_6, hr6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl_core (k := 5) (by decide) hp5) hp5 (by decide)
  have hx8_6 : t6.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr6 .x8 (by decide)).trans (hx8_5.trans ((hr4 .x10).trans ((hr3 .x10).trans ((hr2 .x10).trans ((hr1 .x10 (by decide)).trans hx10)))))
  have hx9_6' : t6.getReg .x9 = BitVec.ofNat 64 m.work_ptr := hx9_6.trans ((hr5 .x5 (by decide)).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1))))
  have hmem6 : MemExcept s0 t6 (m.ModRange c) := fun a ha hnot => by
    have hnw : ∀ j < 3, a ≠ m.work_ptr + 8 * j := fun j hj heq => hnot (Or.inr (Or.inr ⟨by omega, by omega⟩))
    rw [show rdW t6 a = rdW t4 a by unfold rdW MachineState.getMem; rw [hm6, hm5],
        hf2 a ha (hnw 2 (by decide)), hf1 a ha (hnw 1 (by decide)), hf0 a ha (hnw 0 (by decide))]
    unfold rdW MachineState.getMem; rw [hm1]
  have hdesc6 : ∀ idx < 8, rdW t6 (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) := fun idx hi =>
    hmem6.rdW_eq (by have := hm.hdesc.lt_pow64; omega) (hm.hro_desc _ ⟨by omega, by omega⟩)
  obtain ⟨t7, r7, hp7, hm7, hx10_7, hr7⟩ := step_ld_word (i := 5) (fetch_of_slice hsl_core (k := 6) (by decide) hp6) hp6 hm.hdesc (by decide) (by decide) hx8_6 (by decide)
  obtain ⟨t8, r8, hp8, hm8, hx11_8, hr8⟩ := step_ld_word (i := 3) (fetch_of_slice hsl_core (k := 7) (by decide) hp7) hp7 hm.hdesc (by decide) (by decide) ((hr7 .x8 (by decide)).trans hx8_6) (by decide)
  obtain ⟨t9, r9, hp9, hm9, hx12_9, hr9⟩ := step_ld_word (i := 4) (fetch_of_slice hsl_core (k := 8) (by decide) hp8) hp8 hm.hdesc (by decide) (by decide) ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans hx8_6)) (by decide)
  obtain ⟨t10, r10, hp10, hm10, hx13_10, hr10⟩ := step_ld_word (i := 1) (fetch_of_slice hsl_core (k := 9) (by decide) hp9) hp9 hm.hdesc (by decide) (by decide) ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans hx8_6))) (by decide)
  obtain ⟨t11, r11, hp11, hm11, hx14_11, hr11⟩ := step_ld_word (i := 2) (fetch_of_slice hsl_core (k := 10) (by decide) hp10) hp10 hm.hdesc (by decide) (by decide) ((hr10 .x8 (by decide)).trans ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans hx8_6)))) (by decide)
  obtain ⟨t12, r12, hp12, hm12, hx15_12, hr12⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl_core (k := 11) (by decide) hp11) hp11 (by decide)
  obtain ⟨t13, r13, hp13, hm13, hx16_13, hr13⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl_core (k := 12) (by decide) hp12) hp12 (by decide)
  obtain ⟨t14, r14, hp14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl_core (k := 13) (by decide) hp13) hp13 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm14_6 : t14.mem = t6.mem := hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7))))))
  have hmem14 : MemExcept s0 t14 (m.ModRange c) := hmem6.trans (MemExcept.of_mem_eq hm14_6 _)
  have hZ14 : readRowMajorIntMat t14 m.z_mat_ptr c.L_Z c.k_out = readRowMajorIntMat s0 m.z_mat_ptr c.L_Z c.k_out := by
    ext i j; unfold readRowMajorIntMat; simp only [Matrix.of_apply]
    refine getS_congr_ptr fun w hw => hmem14.rdW_eq (by have := hm.hZ.lt_pow64; have h1 : (i.val + 1) * c.k_out ≤ c.k_out * c.k_out := Nat.mul_le_mul_right c.k_out i.isLt; rw [Nat.succ_mul] at h1; have h2 : (i.val * c.k_out + j.val + 1) * c.L_Z ≤ c.k_out * c.k_out * c.L_Z := Nat.mul_le_mul_right c.L_Z (by omega); rw [Nat.succ_mul] at h2; omega) (hm.hro_Z _ ⟨by omega, by have h1 : (i.val + 1) * c.k_out ≤ c.k_out * c.k_out := Nat.mul_le_mul_right c.k_out i.isLt; rw [Nat.succ_mul] at h1; have h2 : (i.val * c.k_out + j.val + 1) * c.L_Z ≤ c.k_out * c.k_out * c.L_Z := Nat.mul_le_mul_right c.L_Z (by omega); rw [Nat.succ_mul] at h2; omega⟩)
  have hu14 : readVecS t14 m.u_ptr c.L_Z c.k_out = readVecS s0 m.u_ptr c.L_Z c.k_out := by
    funext i; unfold readVecS; rw [show 8 * c.L_Z * i.val = 8 * (i.val * c.L_Z) by ring]
    refine getS_congr_ptr fun w hw => hmem14.rdW_eq (by have := hm.hu.lt_pow64; have h1 : (i.val + 1) * c.L_Z ≤ c.k_out * c.L_Z := Nat.mul_le_mul_right c.L_Z i.isLt; rw [Nat.succ_mul] at h1; omega) (hm.hro_u _ ⟨by omega, by have h1 : (i.val + 1) * c.L_Z ≤ c.k_out * c.L_Z := Nat.mul_le_mul_right c.L_Z i.isLt; rw [Nat.succ_mul] at h1; omega⟩)
  -- Call `dualMatVecZTCode`
  have hpos_Z : 0 < c.k_out * c.k_out * c.L_Z := Nat.mul_pos (Nat.mul_pos hc.hk_pos hc.hk_pos) hc.hLZ_pos
  have hpos_u : 0 < c.k_out * c.L_Z := Nat.mul_pos hc.hk_pos hc.hLZ_pos
  have hpos_ys : 0 < c.k_out * (2 * c.L_Z) := Nat.mul_pos hc.hk_pos (by have := hc.hLZ_pos; omega)
  have hdisj_yZ : m.y_suf_buf + 8 * (c.k_out * (2 * c.L_Z)) ≤ m.z_mat_ptr ∨ m.z_mat_ptr + 8 * (c.k_out * c.k_out * c.L_Z) ≤ m.y_suf_buf := by
    by_contra h; push Not at h; exact hm.hro_Z (max m.y_suf_buf m.z_mat_ptr) ⟨by omega, by omega⟩ (Or.inl ⟨by omega, by omega⟩)
  have hdisj_yu : m.y_suf_buf + 8 * (c.k_out * (2 * c.L_Z)) ≤ m.u_ptr ∨ m.u_ptr + 8 * (c.k_out * c.L_Z) ≤ m.y_suf_buf := by
    by_contra h; push Not at h; exact hm.hro_u (max m.y_suf_buf m.u_ptr) ⟨by omega, by omega⟩ (Or.inl ⟨by omega, by omega⟩)
  have hdisj_yp : m.y_suf_buf + 8 * (c.k_out * (2 * c.L_Z)) ≤ m.prodPtr ∨ m.prodPtr + 16 * c.L_Z ≤ m.y_suf_buf := by
    rcases hm.hdisj_ys_w with h | h <;> [left; right] <;> unfold DualALiftFromVMem.prodPtr DualALiftFromVCfg.workWords at * <;> omega
  have hdisj_yS : m.y_suf_buf + 8 * (c.k_out * (2 * c.L_Z)) ≤ m.regSavePtr ∨ m.regSavePtr + 80 ≤ m.y_suf_buf := by
    rcases hm.hdisj_ys_w with h | h <;> [left; right] <;> unfold DualALiftFromVMem.regSavePtr DualALiftFromVCfg.workWords at * <;> omega
  have hdisj_pZ : m.prodPtr + 16 * c.L_Z ≤ m.z_mat_ptr ∨ m.z_mat_ptr + 8 * (c.k_out * c.k_out * c.L_Z) ≤ m.prodPtr := by
    by_contra h; push Not at h; have := hc.hLZ_pos; exact hm.hro_Z (max m.prodPtr m.z_mat_ptr) ⟨by omega, by omega⟩ (Or.inr (Or.inr ⟨by unfold DualALiftFromVMem.prodPtr at h ⊢; omega, by unfold DualALiftFromVMem.prodPtr at h ⊢; unfold DualALiftFromVCfg.workWords; omega⟩))
  have hdisj_pu : m.prodPtr + 16 * c.L_Z ≤ m.u_ptr ∨ m.u_ptr + 8 * (c.k_out * c.L_Z) ≤ m.prodPtr := by
    by_contra h; push Not at h; have := hc.hLZ_pos; exact hm.hro_u (max m.prodPtr m.u_ptr) ⟨by omega, by omega⟩ (Or.inr (Or.inr ⟨by unfold DualALiftFromVMem.prodPtr at h ⊢; omega, by unfold DualALiftFromVMem.prodPtr at h ⊢; unfold DualALiftFromVCfg.workWords; omega⟩))
  have hdisj_pS : m.prodPtr + 16 * c.L_Z ≤ m.regSavePtr ∨ m.regSavePtr + 80 ≤ m.prodPtr := by right; unfold DualALiftFromVMem.regSavePtr DualALiftFromVMem.prodPtr; omega
  have hdisj_ZS : m.z_mat_ptr + 8 * (c.k_out * c.k_out * c.L_Z) ≤ m.regSavePtr ∨ m.regSavePtr + 80 ≤ m.z_mat_ptr := by
    by_contra h; push Not at h; exact hm.hro_Z (max m.regSavePtr m.z_mat_ptr) ⟨by omega, by omega⟩ (Or.inr (Or.inr ⟨by unfold DualALiftFromVMem.regSavePtr at h ⊢; omega, by unfold DualALiftFromVMem.regSavePtr at h ⊢; unfold DualALiftFromVCfg.workWords; omega⟩))
  have hdisj_uS : m.u_ptr + 8 * (c.k_out * c.L_Z) ≤ m.regSavePtr ∨ m.regSavePtr + 80 ≤ m.u_ptr := by
    by_contra h; push Not at h; exact hm.hro_u (max m.regSavePtr m.u_ptr) ⟨by omega, by omega⟩ (Or.inr (Or.inr ⟨by unfold DualALiftFromVMem.regSavePtr at h ⊢; omega, by unfold DualALiftFromVMem.regSavePtr at h ⊢; unfold DualALiftFromVCfg.workWords; omega⟩))
  have hprod_ok : BufOk regions (maskImage image (base + daLiftOffMatVec) dualMatVecZTCode.length) m.prodPtr (2 * c.L_Z) true := hm.hwork.sub (off := 13) (by unfold DualALiftFromVCfg.workWords; omega)
  have hsave_ok : BufOk regions (maskImage image (base + daLiftOffMatVec) dualMatVecZTCode.length) m.regSavePtr 10 true := hm.hwork.sub (off := 3) (by unfold DualALiftFromVCfg.workWords; omega)
  obtain ⟨u1, ru1_m, hpu1, hcs_u1, hmod_u1, hyv_u1⟩ :=
    dualMatVecZT_spec (ret := base + 14) (sliceAt_maskImage hsl_mv) hm.hysuf hm.hZ hm.hu hprod_ok hsave_ok
      hdisj_yZ hdisj_yu hdisj_yp hdisj_yS hdisj_pZ hdisj_pu hdisj_pS hdisj_ZS hdisj_uS
      hc.hk_pos hc.hLZ_pos hc.hkkL
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_left (by decide) base)) _) hb223)
      (by unfold daLiftOffMatVec; rw [Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_left (by decide) base)) _) hb223)
      (by rw [hZ14]; exact hZ_tri) (by rw [hZ14, hu14]; exact hno_ovf) hp14 (by rw [hx1_14])
      ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans (hx10_7.trans ((hdesc6 5 (by decide)).trans hdesc.hysuf)))))))))
      ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans (hx11_8.trans ((by unfold rdW MachineState.getMem; rw [hm7] : rdW t7 _ = rdW t6 _).trans ((hdesc6 3 (by decide)).trans hdesc.hzmat)))))))))
      ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans ((hr11 .x12 (by decide)).trans ((hr10 .x12 (by decide)).trans (hx12_9.trans ((by unfold rdW MachineState.getMem; rw [hm8, hm7] : rdW t8 _ = rdW t6 _).trans ((hdesc6 4 (by decide)).trans hdesc.hu))))))))
      ((hr14 .x13 (by decide)).trans ((hr13 .x13 (by decide)).trans ((hr12 .x13 (by decide)).trans ((hr11 .x13 (by decide)).trans (hx13_10.trans ((by unfold rdW MachineState.getMem; rw [hm9, hm8, hm7] : rdW t9 _ = rdW t6 _).trans ((hdesc6 1 (by decide)).trans hdesc.hk)))))))
      ((hr14 .x14 (by decide)).trans ((hr13 .x14 (by decide)).trans ((hr12 .x14 (by decide)).trans (hx14_11.trans ((by unfold rdW MachineState.getMem; rw [hm10, hm9, hm8, hm7] : rdW t10 _ = rdW t6 _).trans ((hdesc6 2 (by decide)).trans hdesc.hLZ))))))
      (by rw [hr14 .x15 (by decide), hr13 .x15 (by decide), hx15_12, hr11 .x9 (by decide), hr10 .x9 (by decide), hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide), hx9_6', da_sext12_104, bv64_add])
      (by rw [hr14 .x16 (by decide), hx16_13, hr12 .x9 (by decide), hr11 .x9 (by decide), hr10 .x9 (by decide), hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide), hx9_6', da_sext12_24, bv64_add])
  obtain ⟨ru1, hfull_u1⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_mv dualMatVecZTCode_preservesSp ru1_m hcs_u1
  have hmem_u1 : MemExcept s0 u1 (m.ModRange c) := hmem14.trans (hmod_u1.mono fun a ha => by
    rcases ha with h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inl h
    · right; right; unfold DualALiftFromVMem.prodPtr at h1' h2'; unfold DualALiftFromVCfg.workWords; exact ⟨by omega, by omega⟩
    · right; right; unfold DualALiftFromVMem.regSavePtr at h1' h2'; unfold DualALiftFromVCfg.workWords; exact ⟨by omega, by omega⟩)
  have hdesc_u1 : ∀ idx < 8, rdW u1 (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) := fun idx hi =>
    hmem_u1.rdW_eq (by have := hm.hdesc.lt_pow64; omega) (hm.hro_desc _ ⟨by omega, by omega⟩)
  have hx8_u1 : u1.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hfull_u1 .x8 (Or.inr (by decide))).trans ((hr14 .x8 (by decide)).trans ((hr13 .x8 (by decide)).trans ((hr12 .x8 (by decide)).trans ((hr11 .x8 (by decide)).trans ((hr10 .x8 (by decide)).trans ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans hx8_6))))))))
  have hx9_u1 : u1.getReg .x9 = BitVec.ofNat 64 m.work_ptr := (hfull_u1 .x9 (Or.inr (by decide))).trans ((hr14 .x9 (by decide)).trans ((hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans hx9_6'))))))))
  -- Call `dualZeroPadCode` (14..20)
  obtain ⟨q1, rq1, hpq1, hmq1, hx10_q1, hrq1⟩ := step_ld_word (i := 6) (fetch_of_slice hsl_core (k := 14) (by decide) hpu1) hpu1 hm.hdesc (by decide) (by decide) hx8_u1 (by decide)
  obtain ⟨q2, rq2, hpq2, hmq2, hx11_q2, hrq2⟩ := step_ld_word (i := 5) (fetch_of_slice hsl_core (k := 15) (by decide) hpq1) hpq1 hm.hdesc (by decide) (by decide) ((hrq1 .x8 (by decide)).trans hx8_u1) (by decide)
  obtain ⟨q3, rq3, hpq3, hmq3, hx12_q3, hrq3⟩ := step_ld_word (i := 0) (fetch_of_slice hsl_core (k := 16) (by decide) hpq2) hpq2 hm.hdesc (by decide) (by decide) ((hrq2 .x8 (by decide)).trans ((hrq1 .x8 (by decide)).trans hx8_u1)) (by decide)
  obtain ⟨q4, rq4, hpq4, hmq4, hx13_q4, hrq4⟩ := step_ld_word (i := 1) (fetch_of_slice hsl_core (k := 17) (by decide) hpq3) hpq3 hm.hdesc (by decide) (by decide) ((hrq3 .x8 (by decide)).trans ((hrq2 .x8 (by decide)).trans ((hrq1 .x8 (by decide)).trans hx8_u1))) (by decide)
  obtain ⟨q5, rq5, hpq5, hmq5, hx14_q5, hrq5⟩ := step_ld_word (i := 2) (fetch_of_slice hsl_core (k := 18) (by decide) hpq4) hpq4 hm.hdesc (by decide) (by decide) ((hrq4 .x8 (by decide)).trans ((hrq3 .x8 (by decide)).trans ((hrq2 .x8 (by decide)).trans ((hrq1 .x8 (by decide)).trans hx8_u1)))) (by decide)
  obtain ⟨q6, rq6, hpq6, hmq6, hx14_q6, hrq6⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl_core (k := 19) (by decide) hpq5) hpq5 (by decide)
  obtain ⟨q7, rq7, hpq7, hmq7, hx1_q7, hrq7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl_core (k := 20) (by decide) hpq6) hpq6 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmq7_u1 : q7.mem = u1.mem := hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1)))))
  have hLZ_lt63 : c.L_Z < 2 ^ 63 := by have := hc.hkkL; have := hc.hk_pos; have h1 : 1 * 1 * c.L_Z ≤ c.k_out * c.k_out * c.L_Z := Nat.mul_le_mul_right c.L_Z (Nat.mul_pos hc.hk_pos hc.hk_pos); omega
  have hsub_eq : c.t_tot - c.s0_pad = c.k_out := by unfold DualALiftFromVCfg.t_tot; omega
  obtain ⟨u2, ru2_m, hpu2, hcs_u2, hmem_u2, hpad_u2⟩ :=
    dualZeroPad_spec (ret := base + 21) (sliceAt_maskImage hsl_pad) (show c.s0_pad ≤ c.t_tot by unfold DualALiftFromVCfg.t_tot; omega) hm.hypad
      (by rw [hsub_eq]; exact hm.hysuf.toRead) (by rw [hsub_eq]; exact hm.hdisj_yp_ys) (by have := hc.hLZ_pos; omega) hc.ht2L (by omega)
      hpq7 (by rw [hx1_q7])
      ((hrq7 .x10 (by decide)).trans ((hrq6 .x10 (by decide)).trans ((hrq5 .x10 (by decide)).trans ((hrq4 .x10 (by decide)).trans ((hrq3 .x10 (by decide)).trans ((hrq2 .x10 (by decide)).trans (hx10_q1.trans ((hdesc_u1 6 (by decide)).trans hdesc.hypad))))))))
      ((hrq7 .x11 (by decide)).trans ((hrq6 .x11 (by decide)).trans ((hrq5 .x11 (by decide)).trans ((hrq4 .x11 (by decide)).trans ((hrq3 .x11 (by decide)).trans (hx11_q2.trans ((by unfold rdW MachineState.getMem; rw [hmq1] : rdW q1 _ = rdW u1 _).trans ((hdesc_u1 5 (by decide)).trans hdesc.hysuf))))))))
      ((hrq7 .x12 (by decide)).trans ((hrq6 .x12 (by decide)).trans ((hrq5 .x12 (by decide)).trans ((hrq4 .x12 (by decide)).trans (hx12_q3.trans ((by unfold rdW MachineState.getMem; rw [hmq2, hmq1] : rdW q2 _ = rdW u1 _).trans ((hdesc_u1 0 (by decide)).trans hdesc.hs0)))))))
      (by rw [hsub_eq]; exact (hrq7 .x13 (by decide)).trans ((hrq6 .x13 (by decide)).trans ((hrq5 .x13 (by decide)).trans (hx13_q4.trans ((by unfold rdW MachineState.getMem; rw [hmq3, hmq2, hmq1] : rdW q3 _ = rdW u1 _).trans ((hdesc_u1 1 (by decide)).trans hdesc.hk))))))
      (by rw [hrq7 .x14 (by decide), hx14_q6, hx14_q5, show rdW q4 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hmq4, hmq3, hmq2, hmq1], hdesc_u1 2 (by decide), hdesc.hLZ, da_slli1 hLZ_lt63])
  obtain ⟨ru2, hfull_u2⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_pad dualZeroPadCode_preservesSp ru2_m hcs_u2
  -- Epilogue (21..23) + `JALR x0, ra, 0` (24)
  have hx9_u2 : u2.getReg .x9 = BitVec.ofNat 64 m.work_ptr :=
    (hfull_u2 .x9 (Or.inr (by decide))).trans ((hrq7 .x9 (by decide)).trans ((hrq6 .x9 (by decide)).trans ((hrq5 .x9 (by decide)).trans ((hrq4 .x9 (by decide)).trans ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9 (by decide)).trans hx9_u1)))))))
  obtain ⟨e1, re1, hpe1, hme1, hx1_e1, hre1⟩ := step_ld_word (i := 0) (fetch_of_slice hsl_core (k := 21) (by decide) hpu2) hpu2 hm.hwork.toRead (by omega) (by decide) hx9_u2 (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx8_e2, hre2⟩ := step_ld_word (i := 1) (fetch_of_slice hsl_core (k := 22) (by decide) hpe1) hpe1 hm.hwork.toRead (by omega) (by decide) ((hre1 .x9 (by decide)).trans hx9_u2) (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hx9_e3, hre3⟩ := step_ld_word (i := 2) (fetch_of_slice hsl_core (k := 23) (by decide) hpe2) hpe2 hm.hwork.toRead (by omega) (by decide) ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans hx9_u2)) (by decide)
  have hme3_u2 : e3.mem = u2.mem := hme3.trans (hme2.trans hme1)
  have hmem_e3 : MemExcept s0 e3 (m.ModRange c) :=
    ((hmem_u1.trans (MemExcept.of_mem_eq hmq7_u1 _)).trans
      ((MemExcept.of_memOnlyIn (P := fun a => InRange a m.y_pad_ptr (m.y_pad_ptr + 8 * (c.t_tot * (2 * c.L_Z)))) hmem_u2 (fun _ h1' h2' => ⟨h1', h2'⟩)).mono (fun _ h => Or.inr (Or.inl h)))).trans
      (MemExcept.of_mem_eq hme3_u2 _)
  have hsv_u2 : ∀ j < 3, rdW u2 (m.work_ptr + 8 * j) = rdW t4 (m.work_ptr + 8 * j) := fun j hj => by
    have hlt64 : m.work_ptr + 8 * j < 2 ^ 64 := by have := hm.hwork.lt_pow64; omega
    rw [hmem_u2.rdW_eq hlt64 (by rcases hm.hdisj_yp_w with hd | hd <;> [right; left] <;> unfold DualALiftFromVCfg.workWords at * <;> omega),
        show rdW q7 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hmq7_u1],
        hmod_u1.rdW_eq hlt64 (by
          rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩)
          · rcases hm.hdisj_ys_w with hd | hd <;> unfold DualALiftFromVCfg.workWords at * <;> omega
          · unfold DualALiftFromVMem.prodPtr at h1'; omega
          · unfold DualALiftFromVMem.regSavePtr at h1'; omega)]
    unfold rdW MachineState.getMem; rw [hm14_6, hm6, hm5]
  have hlt64_w := hm.hwork.lt_pow64
  have hfull_e3 : ∀ r, IsFullCalleeSaved r → e3.getReg r = s0.getReg r := fun r hr => by
    by_cases h1' : r = .x1
    · subst h1'; rw [hre3 .x1 (by decide), hre2 .x1 (by decide), hx1_e1, hsv_u2 0 (by decide), hf2 _ (by omega) (by omega), hf1 _ (by omega) (by omega), hw0, hr1 .x1 (by decide)]
    · by_cases h8 : r = .x8
      · subst h8; rw [hre3 .x8 (by decide), hx8_e2, show rdW e1 _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [hme1], hsv_u2 1 (by decide), hf2 _ (by omega) (by omega), hw1, hr2 .x8, hr1 .x8 (by decide)]
      · by_cases h9 : r = .x9
        · subst h9; rw [hx9_e3, show rdW e2 _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [hme2, hme1], hsv_u2 2 (by decide), hw2, hr3 .x9, hr2 .x9, hr1 .x9 (by decide)]
        · have hne := fullCalleeSaved_ne_temp hr
          have hr_ne16 : r ≠ .x16 := by rcases hr with rfl | hcs <;> [decide; rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide]
          have hr_ne15 : r ≠ .x15 := by rcases hr with rfl | hcs <;> [decide; rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide]
          have hr_q7 : q7.getReg r = u1.getReg r := (hrq7 r h1').trans ((hrq6 r hne.2.2.2.2.2.2.2).trans ((hrq5 r hne.2.2.2.2.2.2.2).trans ((hrq4 r hne.2.2.2.2.2.2.1).trans ((hrq3 r hne.2.2.2.2.2.1).trans ((hrq2 r hne.2.2.2.2.1).trans (hrq1 r hne.2.2.2.1))))))
          have hr_t14 : t14.getReg r = s0.getReg r := (hr14 r h1').trans ((hr13 r hr_ne16).trans ((hr12 r hr_ne15).trans ((hr11 r hne.2.2.2.2.2.2.2).trans ((hr10 r hne.2.2.2.2.2.2.1).trans ((hr9 r hne.2.2.2.2.2.1).trans ((hr8 r hne.2.2.2.2.1).trans ((hr7 r hne.2.2.2.1).trans ((hr6 r h9).trans ((hr5 r h8).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r hne.1)))))))))))))
          exact (hre3 r h9).trans ((hre2 r h8).trans ((hre1 r h1').trans ((hfull_u2 r hr).trans (hr_q7.trans ((hfull_u1 r hr).trans hr_t14)))))
  have r_pre := ((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14
  have r_mid := (((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7
  have r_core := ((((GuardedRunsLe.of_exact r_pre).thenDo ru1).thenDo (GuardedRunsLe.of_exact r_mid)).thenDo ru2).thenDo (GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo re3))
  obtain ⟨sf, r_tot, hpf, hmf, _, hfull_f, hmod_f⟩ :=
    jalrWrap_spec hsl_drv r_core (by rw [dualALiftFromVCore_length]; simpa only [Nat.add_assoc] using hpe3)
      ((hfull_e3 .x1 (Or.inr (Or.inl rfl))).trans hra) halign hfull_e3 hmem_e3
  have hysuf_sf : readVecS sf m.y_suf_buf (2 * c.L_Z) c.k_out = readVecS u1 m.y_suf_buf (2 * c.L_Z) c.k_out := by
    funext i; unfold readVecS; rw [show 8 * (2 * c.L_Z) * i.val = 8 * (i.val * (2 * c.L_Z)) by ring]
    refine getS_congr_ptr fun w hw => ?_
    have h1' : (i.val + 1) * (2 * c.L_Z) ≤ c.k_out * (2 * c.L_Z) := Nat.mul_le_mul_right (2 * c.L_Z) i.isLt; rw [Nat.succ_mul] at h1'
    rw [show rdW sf _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [hmf, hme3_u2],
        hmem_u2.rdW_eq (by have := hm.hysuf.lt_pow64; omega) (by rcases hm.hdisj_yp_ys with hd | hd <;> [right; left] <;> omega)]
    unfold rdW MachineState.getMem; rw [hmq7_u1]
  refine ⟨sf, r_tot.mono (by
      unfold dualALiftFromVJalrCyc; rw [hsub_eq]
      have h1 := Nat.mul_le_mul_left c.k_out (show 13 + 12 * c.L_Z ≤ 14 + 12 * c.L_Z by omega)
      have h2 := Nat.mul_le_mul_left (upperTriCount c.k_out) (Nat.add_le_add (show 54 + 72 * c.L_Z ≤ 58 + 72 * c.L_Z by omega) (Nat.mul_le_mul_left c.L_Z (show 13 + 19 * c.L_Z ≤ 13 + 21 * c.L_Z by omega)))
      omega) (by unfold dualALiftFromVJalrCyc; rw [hsub_eq]; omega),
    hpf, hfull_f, hmod_f, by rw [hysuf_sf, hyv_u1, hZ14, hu14], ?_⟩
  rw [show readVecS sf m.y_pad_ptr (2 * c.L_Z) c.t_tot = readVecS u2 m.y_pad_ptr (2 * c.L_Z) c.t_tot by
      funext i; unfold readVecS getS getU rdW MachineState.getMem; rw [hmf, hme3_u2], hpad_u2]
  congr 1; funext i
  have hq7_u1 : readVecS q7 m.y_suf_buf (2 * c.L_Z) (c.t_tot - c.s0_pad) i = readVecS u1 m.y_suf_buf (2 * c.L_Z) c.k_out ⟨i.val, by have hi := i.isLt; unfold DualALiftFromVCfg.t_tot at hi; omega⟩ := by
    unfold readVecS getS getU rdW MachineState.getMem; rw [hmq7_u1]
  rw [hq7_u1, hyv_u1, hZ14, hu14]

/-- Relocatable Dual Mode A mega-bundle slice container (`dualAMegaBundleCode`, `1,396` instrs). -/
structure DualAMegaSlices (image : Image) (base : Nat) : Prop where
  slCompress : SliceAt image base dualACompressBundleCode
  slLiftV    : SliceAt image (base + 1173) dualALiftBundleCode
  slLiftZ    : SliceAt image (base + 1375) dualALiftFromZJalrCode

theorem DualAMegaSlices.ofBundle {image : Image} {base : Nat}
    (h : SliceAt image base dualAMegaBundleCode) : DualAMegaSlices image base := by
  have h1 : SliceAt image base dualACompressBundleCode := h.left
  have h2 : SliceAt image (base + 1173) dualALiftBundleCode := by
    have hr := h.right; rw [dualACompressBundleCode_length] at hr; exact hr
  have h3 : SliceAt image (base + 1375) dualALiftFromZJalrCode := by
    have hl := (dal_sub_slices h2).2.2; unfold daLiftOffPad at hl; rw [Nat.add_assoc] at hl; exact hl
  exact ⟨h1, h2, h3⟩

end Compressor.Adapters
