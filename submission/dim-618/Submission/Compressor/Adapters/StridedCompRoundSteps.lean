import Submission.Compressor.Adapters.StridedCompRoundCore

/-!
# Zero-Copy Strided `comp_round_tri` — Modular Step Proofs

Chunked, hygiene-compliant (each theorem ≤ 180 lines) proofs for every phase of
`compRoundTriStridedCode`:
1. `crs_zero_lower` (59..70 → 71): zero lower triangle `Z[i, 0..i-1]`.
2. `crs_diag_step` (71..88 → 89): diagonal `Z[i, i]` and `e_neg[i]`.
3. `crs_u0_sext` (91..108 → 109) & `crs_u0_hi` (91..117 → 118): strided high-precision `u0`.
4. `crs_mac_sext_mul` (122..139 → 140), `crs_inner_mac_step` (122..150 → 122),
   & `crs_inner_mac` (118..150 → 151): strided low-precision inner MAC loop.
5. `crs_corr_sub` (151..159 → 160) & `crs_combine_split` (151..176 → 90):
   `corr`, `u_cur = u0 - corr`, `Z[i, j]`, `e_neg[j]`, `j++`.
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal

private theorem crs_ne_loop {r : Reg} (hr : CRReg r) : r ≠ .x24 ∧ r ≠ .x25 ∧ r ≠ .x26 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem crs_ret_ok {regions image base c m s0} (ctx : CRSCtx regions image base c m s0)
    {k : Nat} (hk : k ≤ 369) : 0x1000 + 4 * (base + k) < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hk base)) 0x1000) ctx.hbase

/-- Lower-triangle zeroing loop `j = 0 .. i-1` (indices `59..70 → 71`). -/
theorem crs_zero_lower {regions image base c m s0 st i}
    (ctx : CRSCtx regions image base c m s0) (inv : CRSInv c m s0 st)
    (hi : i < c.k) (hpc : st.pc = pcAt (base + 59))
    (hsi : st.getReg .x24 = BitVec.ofNat 64 i) :
    ∃ st' : State, GuardedRunsLe regions image st st' (2 + i * (16 + 6 * c.L_Z)) (2 + i * (16 + 6 * c.L_Z)) ∧
      st'.pc = pcAt (base + 71) ∧ CRSInv c m s0 st' ∧
      st'.getReg .x24 = BitVec.ofNat 64 i ∧
      MemOnlyIn st st' (m.zEntry c i 0) (m.zEntry c i i) ∧
      (∀ j < i, getS st' (m.zEntry c i j) c.L_Z = 0) := by
  have hk := ctx.hc.hk_bound; have hLb := ctx.hc.hL_bound; have hLZ := ctx.hc.hLZ_pos
  obtain ⟨s1, r1, hp1, hm1, hx25_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_sub ctx.sl_row (k := 2) (by decide) rfl (by omega) hpc) hpc (by decide)
  rw [sext12_zero] at hx25_1
  let Inv : Nat → State → Prop := fun j u =>
    u.pc = pcAt (base + 60) ∧ CRSInv c m s0 u ∧
    u.getReg .x24 = BitVec.ofNat 64 i ∧ u.getReg .x25 = BitVec.ofNat 64 j ∧
    (∀ j' < j, getS u (m.zEntry c i j') c.L_Z = 0)
  have hinit : Inv 0 s1 := ⟨hp1, inv.preserve_mem_eq hm1 (fun r hr => hr1 r (crs_ne_loop hr).2.1),
    (hr1 .x24 (by decide)).trans hsi, hx25_1, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hstep : ∀ j u, j < i → Inv j u →
      ∃ u', GuardedRunsLe regions image u u' (16 + 6 * c.L_Z) (16 + 6 * c.L_Z) ∧
        MemOnlyIn u u' (m.zEntry c i 0) (m.zEntry c i i) ∧ Inv (j + 1) u' := by
    intro j u hj ⟨hpc_j, hinv_j, hsi_j, hsj_j, hzero_j⟩
    have hlt : (u.getReg .x25).toNat < (u.getReg .x24).toNat := by
      rw [hsj_j, hsi_j, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
    obtain ⟨t1, rt1, hpt1, hmt1, hrt1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_row (k := 3) (by decide) rfl (by omega) hpc_j) hpc_j hlt
    obtain ⟨t2, rt2, hpt2, hmt2, hx5_2, hrt2⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_row (k := 4) (by decide) rfl (by omega) hpt1) hpt1 (by decide)
    obtain ⟨t3, rt3, hpt3, hmt3, hx5_3, hrt3⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_row (k := 5) (by decide) rfl (by omega) hpt2) hpt2 (by decide)
    obtain ⟨t4, rt4, hpt4, hmt4, hx5_4, hrt4⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_row (k := 6) (by decide) rfl (by omega) hpt3) hpt3 (by decide)
    obtain ⟨t5, rt5, hpt5, hmt5, hx5_5, hrt5⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_row (k := 7) (by decide) rfl (by omega) hpt4) hpt4 (by decide)
    have hidx_lt : (i * c.k + j) * c.L_Z < 2 ^ 56 := by
      have h1 : i * c.k + j < 2 ^ 33 := by have := Nat.mul_le_mul (show i ≤ 2 ^ 16 by omega) hk; omega
      have := Nat.mul_le_mul h1.le (show c.L_Z ≤ 2 ^ 20 by omega); omega
    have ht5_5 : t5.getReg .x5 = BitVec.ofNat 64 (8 * ((i * c.k + j) * c.L_Z)) := by
      rw [hx5_5, hx5_4, hx5_3, hx5_2, hrt1 .x24, hsi_j, hrt1 .x18, hinv_j.hs2,
          hrt2 .x25 (by decide), hrt1 .x25, hsj_j, hrt3 .x19 (by decide), hrt2 .x19 (by decide),
          hrt1 .x19, hinv_j.hs3, bv64_mul_nat, bv64_add, bv64_mul_nat, slli3_eq_mul8' (by omega)]
    have ht5_8 : t5.getReg .x8 = BitVec.ofNat 64 m.desc_ptr :=
      (hrt5 .x8 (by decide)).trans ((hrt4 .x8 (by decide)).trans ((hrt3 .x8 (by decide)).trans ((hrt2 .x8 (by decide)).trans ((hrt1 .x8).trans hinv_j.hs0))))
    obtain ⟨t6, rt6, hpt6, hmt6, hx6_6, hrt6⟩ := step_ld_off (i := 11) (fetch_sub ctx.sl_row (k := 8) (by decide) rfl (by omega) hpt5) hpt5 ctx.hm.hdesc (by decide) ht5_8 (by decide) (by decide)
    have ht6_m : t6.mem = u.mem := hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))
    have ht6_6 : t6.getReg .x6 = BitVec.ofNat 64 m.z_ptr := by
      rw [hx6_6]; unfold rdW MachineState.getMem; rw [hmt5, hmt4, hmt3, hmt2, hmt1]
      exact (hinv_j.desc_rdW ctx (by decide)).trans ctx.hdesc.hz_ptr
    obtain ⟨t7, rt7, hpt7, hmt7, hx10_7, hrt7⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_row (k := 9) (by decide) rfl (by omega) hpt6) hpt6 (by decide)
    obtain ⟨t8, rt8, hpt8, hmt8, hx11_8, hrt8⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_row (k := 10) (by decide) rfl (by omega) hpt7) hpt7 (by decide)
    obtain ⟨t9, rt9, hpt9, hmt9, hx1_9, hrt9⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_row (k := 11) (by decide) rfl (by omega) hpt8) hpt8 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
    have ht9_m : t9.mem = u.mem := hmt9.trans (hmt8.trans (hmt7.trans ht6_m))
    have ht9_10 : t9.getReg .x10 = BitVec.ofNat 64 (m.zEntry c i j) := by
      rw [hrt9 .x10 (by decide), hrt8 .x10 (by decide), hx10_7, ht6_6, hrt6 .x5 (by decide), ht5_5, bv64_add]
    have ht9_11 : t9.getReg .x11 = BitVec.ofNat 64 c.L_Z := by
      rw [hrt9 .x11 (by decide), hx11_8, hrt7 .x19 (by decide), hrt6 .x19 (by decide), hrt5 .x19 (by decide),
          hrt4 .x19 (by decide), hrt3 .x19 (by decide), hrt2 .x19 (by decide), hrt1 .x19, hinv_j.hs3]
    obtain ⟨t10, rt10, hpt10, hrt10, hmt10, hgu10⟩ :=
      biZero_spec ctx.sl_zero (ctx.hm.zEntry_buf hi (by omega)) (by omega)
        (crs_ret_ok ctx (k := 69) (by decide)) hpt9 hx1_9 ht9_10 ht9_11
    have ht10_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → t10.getReg r = u.getReg r := fun r hcs hr1 => by
      have hne : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by
        rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hrt10 r hne.1).trans ((hrt9 r hr1).trans ((hrt8 r hne.2.2).trans ((hrt7 r hne.2.1).trans
        ((hrt6 r hne.1.2.1).trans ((hrt5 r hne.1.1).trans ((hrt4 r hne.1.1).trans ((hrt3 r hne.1.1).trans ((hrt2 r hne.1.1).trans (hrt1 r)))))))))
    obtain ⟨t11, rt11, hpt11, hmt11, hx25_11, hrt11⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_row (k := 12) (by decide) rfl (by omega) hpt10) hpt10
        (by decide) ((ht10_cs .x25 (by decide) (by decide)).trans hsj_j) (by decide)
    obtain ⟨t12, rt12, hpt12, hmt12, hrt12⟩ :=
      step_j_ex (regions := regions) (fetch_sub ctx.sl_row (k := 13) (by decide) rfl (by omega) hpt11) hpt11 (pcAt_jl base (by omega) (by decide) (by decide))
    have hmem_z : MemOnlyIn u t12 (m.zEntry c i j) (m.zEntry c i j + 8 * c.L_Z) :=
      ((MemOnlyIn.of_mem_eq ht9_m _ _).trans hmt10).trans (MemOnlyIn.of_mem_eq (hmt12.trans hmt11) _ _)
    have hmem_row : MemOnlyIn u t12 (m.zEntry c i 0) (m.zEntry c i i) := fun a ha hdisj =>
      hmem_z.rdW_eq ha (by
        unfold CompRoundStridedMem.zEntry at hdisj ⊢
        have h1 : (i * c.k + 0) * c.L_Z ≤ (i * c.k + j) * c.L_Z := Nat.mul_le_mul_right c.L_Z (by omega)
        have h2 : (i * c.k + j) * c.L_Z + c.L_Z ≤ (i * c.k + i) * c.L_Z := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_Z (by omega)
        omega)
    have hrun := ((GuardedRunsLe.of_exact ((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo
      rt6).thenDo rt7).thenDo rt8).thenDo rt9)).thenDo rt10).thenDo (GuardedRunsLe.of_exact (rt11.thenDo rt12))
    refine ⟨t12, hrun.mono (by omega) (by omega), hmem_row, hpt12,
      hinv_j.preserve ctx hmem_z (fun _ ha1 ha2 => crs_zEntry_in_mod hi (by omega) ha1 ha2)
        (crs_zEntry_nohdr ctx.hm hi (by omega))
        (fun r hr => (hrt12 r).trans ((hrt11 r (crs_ne_loop hr).2.1).trans (ht10_cs r hr.toCalleeSaved.1 hr.toCalleeSaved.2))),
      (hrt12 .x24).trans ((hrt11 .x24 (by decide)).trans ((ht10_cs .x24 (by decide) (by decide)).trans hsi_j)),
      (hrt12 .x25).trans hx25_11, fun j' hj' => ?_⟩
    by_cases hjeq : j' = j
    · subst hjeq
      have hgu : getU t12 (m.zEntry c i j') c.L_Z = 0 :=
        (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmt12, hmt11]).trans hgu10
      exact getS_eq_val_of_getU hLZ (neg_nonpos.mpr (by positivity)) (by positivity) (by rw [hgu]; rfl)
    · have hgu : getS t12 (m.zEntry c i j') c.L_Z = getS u (m.zEntry c i j') c.L_Z :=
        getS_congr_ptr fun w hw => hmem_z.rdW_eq (by have := (ctx.hm.zEntry_buf hi (show j' < c.k by omega)).lt_pow64; omega) (by
          unfold CompRoundStridedMem.zEntry
          have : (i * c.k + j' + 1) * c.L_Z ≤ (i * c.k + j) * c.L_Z := Nat.mul_le_mul_right c.L_Z (by omega)
          rw [Nat.succ_mul] at this; omega)
      rw [hgu]; exact hzero_j j' (by omega)
  obtain ⟨s2, rloop, hmloop, hp2, hinv2, hsi2, hsj2, hzero2⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b (m.zEntry c i 0) (m.zEntry c i i))
      (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) i hstep hinit
  have hge : (s2.getReg .x24).toNat ≤ (s2.getReg .x25).toNat := by
    rw [hsj2, hsi2, bv64_toNat_eq (by omega)]
  obtain ⟨sf, rf, hpf, hmf, hrf⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_row (k := 3) (by decide) rfl (by omega) hp2) hp2 hge
      (pcAt_br base (by omega) (by decide) (by decide))
  exact ⟨sf, (((GuardedRunsLe.of_exact r1).thenDo rloop).thenDo (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
    hpf, hinv2.preserve_mem_eq hmf (fun r _ => hrf r), (hrf .x24).trans hsi2,
    ((MemOnlyIn.of_mem_eq hm1 _ _).trans hmloop).trans (MemOnlyIn.of_mem_eq hmf _ _),
    fun j hj => (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]).trans (hzero2 j hj)⟩

/-- Diagonal step `j = i`: computes `Z[i, i]` and `e_neg[i]` (indices `71..88 → 89`). -/
theorem crs_diag_step {regions image base c m s0 st i}
    (ctx : CRSCtx regions image base c m s0) (inv : CRSInv c m s0 st)
    (hi : i < c.k) (hpc : st.pc = pcAt (base + 71))
    (hsi : st.getReg .x24 = BitVec.ofNat 64 i)
    (hfit_diag : -(2 ^ (64 * c.L_Z - 1) : Int) ≤ roundShiftWords (getS s0 (m.dEntry c i) c.L_u0) c.L_res ∧
                 roundShiftWords (getS s0 (m.dEntry c i) c.L_u0) c.L_res < (2 ^ (64 * c.L_Z - 1) : Int)) :
    ∃ st' : State,
      GuardedRunsLe regions image st st'
        (35 + 10 * c.L_Z + 8 * c.L_res + 6 * (c.L_mul_lo - c.L_res))
        (39 + 10 * c.L_Z + 8 * c.L_res + 6 * (c.L_mul_lo - c.L_res)) ∧
      st'.pc = pcAt (base + 89) ∧ CRSInv c m s0 st' ∧
      st'.getReg .x24 = BitVec.ofNat 64 i ∧
      MemExcept st st' (fun a => InRange a (m.zEntry c i i) (m.zEntry c i i + 8 * c.L_Z) ∨
                                 InRange a (m.eNegEntry c i) (m.eNegEntry c i + 8 * c.L_mul_lo)) ∧
      getS st' (m.zEntry c i i) c.L_Z = roundShiftWords (getS s0 (m.dEntry c i) c.L_u0) c.L_res ∧
      getS st' (m.eNegEntry c i) c.L_mul_lo = roundSplitENeg (getS s0 (m.dEntry c i) c.L_u0) c.L_res := by
  have hk := ctx.hc.hk_bound; have hLb := ctx.hc.hL_bound
  have hLZ := ctx.hc.hLZ_pos; have hLres := ctx.hc.hLres_pos; have hllo := ctx.hc.L_mul_lo_lt
  have hLu0_eq := c.L_u0_eq; have hLmlo_eq := c.L_mul_lo_eq
  have hret_ok : ∀ k < 194, 0x1000 + 4 * (base + k) < 2 ^ 64 := fun k hk' => by
    have := ctx.hbase; omega
  obtain ⟨t1, r1, hp1, hm1, hx5_1, hr1⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_row (k := 14) (by decide) rfl (by omega) hpc) hpc (by decide)
  obtain ⟨t2, r2, hp2, hm2, hx5_2, hr2⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_row (k := 15) (by decide) rfl (by omega) hp1) hp1 (by decide)
  obtain ⟨t3, r3, hp3, hm3, hx6_3, hr3⟩ := step_ld_off (i := 8) (fetch_sub ctx.sl_row (k := 16) (by decide) rfl (by omega) hp2) hp2 ctx.hm.hdesc (by decide) ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0)) (by decide) (by decide)
  obtain ⟨t4, r4, hp4, hm4, hx11_4, hr4⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_row (k := 17) (by decide) rfl (by omega) hp3) hp3 (by decide)
  have ht4_11 : t4.getReg .x11 = BitVec.ofNat 64 (m.dEntry c i) := by
    have hil : i * c.L_u0 < 2 ^ 40 := by
      have := Nat.mul_le_mul (show i ≤ 2 ^ 16 by omega) (show c.L_u0 ≤ 2 ^ 20 by omega); omega
    rw [hx11_4, hx6_3, show rdW t2 (m.desc_ptr + 8 * 8) = rdW st (m.desc_ptr + 8 * 8) by unfold rdW MachineState.getMem; rw [hm2, hm1],
        (inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hd_ptr,
        hr3 .x5 (by decide), hx5_2, hx5_1, hsi, inv.hs5, bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]
  obtain ⟨t5, r5, hp5, hm5, hx5_5, hr5⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_row (k := 18) (by decide) rfl (by omega) hp4) hp4 (by decide)
  obtain ⟨t6, r6, hp6, hm6, hx5_6, hr6⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_row (k := 19) (by decide) rfl (by omega) hp5) hp5 (by decide)
  obtain ⟨t7, r7, hp7, hm7, hx5_7, hr7⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_row (k := 20) (by decide) rfl (by omega) hp6) hp6 (by decide)
  obtain ⟨t8, r8, hp8, hm8, hx5_8, hr8⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_row (k := 21) (by decide) rfl (by omega) hp7) hp7 (by decide)
  have ht8_cs : ∀ r, IsCalleeSaved r → t8.getReg r = st.getReg r := fun r hcs => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x11 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hr8 r hne.1).trans ((hr7 r hne.1).trans ((hr6 r hne.1).trans ((hr5 r hne.1).trans
      ((hr4 r hne.2.2).trans ((hr3 r hne.2.1).trans ((hr2 r hne.1).trans (hr1 r hne.1)))))))
  obtain ⟨t9, r9, hp9, hm9, hx6_9, hr9⟩ := step_ld_off (i := 11) (fetch_sub ctx.sl_row (k := 22) (by decide) rfl (by omega) hp8) hp8 ctx.hm.hdesc (by decide) ((ht8_cs .x8 (by decide)).trans inv.hs0) (by decide) (by decide)
  obtain ⟨t10, r10, hp10, hm10, hx10_10, hr10⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_row (k := 23) (by decide) rfl (by omega) hp9) hp9 (by decide)
  obtain ⟨t11, r11, hp11, hm11, hx12_11, hr11⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_row (k := 24) (by decide) rfl (by omega) hp10) hp10 (by decide)
  obtain ⟨t12, r12, hp12, hm12, hx13_12, hr12⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_row (k := 25) (by decide) rfl (by omega) hp11) hp11 (by decide)
  obtain ⟨t13, r13, hp13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_row (k := 26) (by decide) rfl (by omega) hp12) hp12 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm13_st : t13.mem = st.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))))
  have ht13_10 : t13.getReg .x10 = BitVec.ofNat 64 (m.zEntry c i i) := by
    have hil : (i * c.k + i) * c.L_Z < 2 ^ 56 := by
      have h1 : i * c.k + i < 2 ^ 33 := by have := Nat.mul_le_mul (show i ≤ 2 ^ 16 by omega) hk; omega
      have := Nat.mul_le_mul h1.le (show c.L_Z ≤ 2 ^ 20 by omega); omega
    rw [hr13 .x10 (by decide), hr12 .x10 (by decide), hr11 .x10 (by decide), hx10_10, hx6_9,
        show rdW t8 (m.desc_ptr + 8 * 11) = rdW st (m.desc_ptr + 8 * 11) by unfold rdW MachineState.getMem; rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
        (inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hz_ptr,
        hr9 .x5 (by decide), hx5_8, hx5_7, hx5_6, hx5_5,
        hr4 .x24 (by decide), hr3 .x24 (by decide), hr2 .x24 (by decide), hr1 .x24 (by decide), hsi,
        hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), inv.hs2,
        hr5 .x24 (by decide), hr4 .x24 (by decide), hr3 .x24 (by decide), hr2 .x24 (by decide), hr1 .x24 (by decide), hsi,
        hr6 .x19 (by decide), hr5 .x19 (by decide), hr4 .x19 (by decide), hr3 .x19 (by decide), hr2 .x19 (by decide), hr1 .x19 (by decide), inv.hs3,
        bv64_mul_nat, bv64_add, bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]
  have ht13_11 : t13.getReg .x11 = BitVec.ofNat 64 (m.dEntry c i) :=
    (hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans
      ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ht4_11))))))))
  have ht13_12 : t13.getReg .x12 = BitVec.ofNat 64 c.L_res :=
    (hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans (hx12_11.trans ((hr10 .x20 (by decide)).trans ((hr9 .x20 (by decide)).trans ((ht8_cs .x20 (by decide)).trans inv.hs4)))))
  have ht13_13 : t13.getReg .x13 = BitVec.ofNat 64 c.L_Z :=
    (hr13 .x13 (by decide)).trans (hx13_12.trans ((hr11 .x19 (by decide)).trans ((hr10 .x19 (by decide)).trans ((hr9 .x19 (by decide)).trans ((ht8_cs .x19 (by decide)).trans inv.hs3)))))
  have hd_t13 : getS t13 (m.dEntry c i) c.L_u0 = getS s0 (m.dEntry c i) c.L_u0 :=
    (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm13_st]).trans (inv.d_getS ctx hi)
  have hdisj_zd : m.zEntry c i i + 8 * c.L_Z ≤ m.dEntry c i ∨ m.dEntry c i + 8 * c.L_u0 ≤ m.zEntry c i i := by
    have hz1 : (i * c.k + i + 1) * c.L_Z ≤ c.k * c.k * c.L_Z := by
      have : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi; rw [Nat.succ_mul] at this
      exact Nat.mul_le_mul_right c.L_Z (by omega)
    rw [Nat.succ_mul] at hz1
    have hd1 : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hi; rw [Nat.succ_mul] at hd1
    rcases ctx.hm.hdisj_zd with h | h <;> [left; right] <;> unfold CompRoundStridedMem.zEntry CompRoundStridedMem.dEntry <;> omega
  obtain ⟨u1, ru1, hpu1, hru1, hmu1, hZ_u1⟩ :=
    biRoundShiftWords_spec ctx.sl_rsh (ctx.hm.zEntry_buf hi hi) (ctx.hm.dEntry_buf hi) hdisj_zd hLZ
      (by omega) (by omega)
      (by rw [hd_t13]; exact hfit_diag.1) (by rw [hd_t13]; exact hfit_diag.2)
      (hret_ok 84 (by decide)) hp13 hx1_13 ht13_10 ht13_11 ht13_12 ht13_13
  rw [hd_t13] at hZ_u1
  have hu1_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u1.getReg r = st.getReg r := fun r hcs hne1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru1 r hnt.1).trans ((hr13 r hne1).trans ((hr12 r hnt.2.2.2).trans ((hr11 r hnt.2.2.1).trans
      ((hr10 r hnt.2.1).trans ((hr9 r hnt.1.2.1).trans (ht8_cs r hcs))))))
  obtain ⟨v1, rv1, hpv1, hmv1, hx5_v1, hrv1⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_row (k := 27) (by decide) rfl (by omega) hpu1) hpu1 (by decide)
  obtain ⟨v2, rv2, hpv2, hmv2, hx5_v2, hrv2⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_row (k := 28) (by decide) rfl (by omega) hpv1) hpv1 (by decide)
  obtain ⟨v3, rv3, hpv3, hmv3, hx10_v3, hrv3⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_row (k := 29) (by decide) rfl (by omega) hpv2) hpv2 (by decide)
  obtain ⟨v4, rv4, hpv4, hmv4, hx13_v4, hrv4⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_row (k := 30) (by decide) rfl (by omega) hpv3) hpv3 (by decide)
  obtain ⟨v5, rv5, hpv5, hmv5, hx1_v5, hrv5⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_row (k := 31) (by decide) rfl (by omega) hpv4) hpv4 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmv5_u1 : v5.mem = u1.mem := hmv5.trans (hmv4.trans (hmv3.trans (hmv2.trans hmv1)))
  have hv5_10 : v5.getReg .x10 = BitVec.ofNat 64 (m.eNegEntry c i) := by
    have hil : i * c.L_mul_lo < 2 ^ 40 := by have := Nat.mul_le_mul (show i ≤ 2 ^ 16 by omega) hllo.le; omega
    rw [hrv5 .x10 (by decide), hrv4 .x10 (by decide), hx10_v3, hrv2 .x27 (by decide), hrv1 .x27 (by decide),
        hu1_cs .x27 (by decide) (by decide), inv.hs11, hx5_v2, hx5_v1, hu1_cs .x24 (by decide) (by decide), hsi,
        hu1_cs .x23 (by decide) (by decide), inv.hs7, bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]
    congr 1; unfold CompRoundStridedMem.eNegEntry; omega
  have hv5_11 : v5.getReg .x11 = BitVec.ofNat 64 (m.dEntry c i) :=
    (hrv5 .x11 (by decide)).trans ((hrv4 .x11 (by decide)).trans ((hrv3 .x11 (by decide)).trans ((hrv2 .x11 (by decide)).trans ((hrv1 .x11 (by decide)).trans ((hru1 .x11 (by decide)).trans ht13_11)))))
  have hv5_12 : v5.getReg .x12 = BitVec.ofNat 64 c.L_res :=
    (hrv5 .x12 (by decide)).trans ((hrv4 .x12 (by decide)).trans ((hrv3 .x12 (by decide)).trans ((hrv2 .x12 (by decide)).trans ((hrv1 .x12 (by decide)).trans ((hru1 .x12 (by decide)).trans ht13_12)))))
  have hv5_13 : v5.getReg .x13 = BitVec.ofNat 64 c.L_mul_lo :=
    (hrv5 .x13 (by decide)).trans (hx13_v4.trans ((hrv3 .x23 (by decide)).trans ((hrv2 .x23 (by decide)).trans ((hrv1 .x23 (by decide)).trans ((hu1_cs .x23 (by decide) (by decide)).trans inv.hs7)))))
  have hdisj_ed : m.eNegEntry c i = m.dEntry c i ∨ m.eNegEntry c i + 8 * c.L_mul_lo ≤ m.dEntry c i ∨ m.dEntry c i + 8 * c.L_res ≤ m.eNegEntry c i := by
    have he1 : c.offENeg + i * c.L_mul_lo + c.L_mul_lo ≤ c.scratchWords := by
      have : (i + 1) * c.L_mul_lo ≤ c.k * c.L_mul_lo := Nat.mul_le_mul_right c.L_mul_lo hi
      rw [Nat.succ_mul] at this; unfold CompRoundStridedCfg.offENeg CompRoundStridedCfg.scratchWords; omega
    have hd1 : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hi; rw [Nat.succ_mul] at hd1
    rcases ctx.hm.hdisj_scrd with h | h <;> [right; right] <;> [left; right] <;>
      unfold CompRoundStridedMem.eNegEntry CompRoundStridedMem.dEntry at * <;> omega
  obtain ⟨sf, rsf, hpf, hrf, hmf, hENeg_sf⟩ :=
    biSignExt_spec ctx.sl_sext (ctx.hm.eNegEntry_buf hi) (BufOk.prefix (ctx.hm.dEntry_buf hi) (by omega))
      hdisj_ed hLres (by omega) (by omega)
      (hret_ok 89 (by decide)) hpv5 hx1_v5 hv5_10 hv5_11 hv5_12 hv5_13
  have hmem_z : MemOnlyIn st u1 (m.zEntry c i i) (m.zEntry c i i + 8 * c.L_Z) := (MemOnlyIn.of_mem_eq hm13_st _ _).trans hmu1
  have hmem_e : MemOnlyIn u1 sf (m.eNegEntry c i) (m.eNegEntry c i + 8 * c.L_mul_lo) := (MemOnlyIn.of_mem_eq hmv5_u1 _ _).trans hmf
  have hinv_u1 : CRSInv c m s0 u1 := inv.preserve ctx hmem_z (fun _ h1 h2 => crs_zEntry_in_mod hi hi h1 h2) (crs_zEntry_nohdr ctx.hm hi hi) (fun r hr => hu1_cs r hr.toCalleeSaved.1 hr.toCalleeSaved.2)
  have hsf_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = u1.getReg r := fun r hcs hne1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x13 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrf r hnt.1).trans ((hrv5 r hne1).trans ((hrv4 r hnt.2.2).trans ((hrv3 r hnt.2.1).trans ((hrv2 r hnt.1.1).trans (hrv1 r hnt.1.1)))))
  have hinv_sf : CRSInv c m s0 sf := hinv_u1.preserve ctx hmem_e
    (fun _ h1 h2 => crs_scr_sub_in_mod (off := c.offENeg + i * c.L_mul_lo) (len := c.L_mul_lo)
      (by have : (i + 1) * c.L_mul_lo ≤ c.k * c.L_mul_lo := Nat.mul_le_mul_right c.L_mul_lo hi
          rw [Nat.succ_mul] at this; unfold CompRoundStridedCfg.offENeg CompRoundStridedCfg.scratchWords; omega) h1 h2)
    (by right; unfold CompRoundStridedMem.eNegEntry CompRoundStridedCfg.offENeg; omega) (fun r hr => hsf_cs r hr.toCalleeSaved.1 hr.toCalleeSaved.2)
  have hZ_sf : getS sf (m.zEntry c i i) c.L_Z = roundShiftWords (getS s0 (m.dEntry c i) c.L_u0) c.L_res := by
    have hz_eq : getS sf (m.zEntry c i i) c.L_Z = getS u1 (m.zEntry c i i) c.L_Z :=
      getS_congr_ptr fun w hw => hmem_e.rdW_eq (by have := (ctx.hm.zEntry_buf hi hi).lt_pow64; omega) (by
        have he1 : c.offENeg + i * c.L_mul_lo + c.L_mul_lo ≤ c.scratchWords := by
          have : (i + 1) * c.L_mul_lo ≤ c.k * c.L_mul_lo := Nat.mul_le_mul_right c.L_mul_lo hi
          rw [Nat.succ_mul] at this; unfold CompRoundStridedCfg.offENeg CompRoundStridedCfg.scratchWords; omega
        have hz1 : (i * c.k + i + 1) * c.L_Z ≤ c.k * c.k * c.L_Z := by
          have : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi; rw [Nat.succ_mul] at this
          exact Nat.mul_le_mul_right c.L_Z (by omega)
        rw [Nat.succ_mul] at hz1
        rcases ctx.hm.hdisj_zscr with h | h <;> unfold CompRoundStridedMem.zEntry CompRoundStridedMem.eNegEntry at * <;> omega)
    exact hz_eq.trans hZ_u1
  have hENeg_eq : getS sf (m.eNegEntry c i) c.L_mul_lo = roundSplitENeg (getS s0 (m.dEntry c i) c.L_u0) c.L_res := by
    rw [hENeg_sf, getS_low_eq_roundSplitENeg hLZ hLres]
    have : getS v5 (m.dEntry c i) c.L_u0 = getS s0 (m.dEntry c i) c.L_u0 :=
      (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmv5_u1]).trans (hinv_u1.d_getS ctx hi)
    rw [show c.L_Z + c.L_res = c.L_u0 from rfl, this]
  have hrun := (((GuardedRunsLe.of_exact ((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo
    r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13)).thenDo ru1).thenDo
    (GuardedRunsLe.of_exact ((((rv1.thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5))).thenDo rsf
  exact ⟨sf, hrun.mono (by omega) (by omega), hpf, hinv_sf,
    (hsf_cs .x24 (by decide) (by decide)).trans ((hu1_cs .x24 (by decide) (by decide)).trans hsi),
    (MemExcept.of_memOnlyIn hmem_z (fun _ h1 h2 => Or.inl ⟨h1, h2⟩)).trans
      (MemExcept.of_memOnlyIn hmem_e (fun _ h1 h2 => Or.inr ⟨h1, h2⟩)),
    hZ_sf, hENeg_eq⟩

/-- Part 1 of strided high-precision `u0`: sign-extend `d[i]` → `tmpA` and strided `U_hi[i,j]` → `tmpB` (`91..108 → 109`). -/
private theorem crs_u0_sext {regions image base c m s0 st i j}
    (ctx : CRSCtx regions image base c m s0) (inv : CRSInv c m s0 st)
    (hi : i < c.k) (hj : j < c.k) (hpc : st.pc = pcAt (base + 91))
    (hsi : st.getReg .x24 = BitVec.ofNat 64 i) (hsj : st.getReg .x25 = BitVec.ofNat 64 j) :
    ∃ u2 : State,
      GuardedRunsLe regions image st u2
        ((5 + 8 * c.L_u0 + 6 * (c.L_mul_hi - c.L_u0)) +
         (5 + 8 * c.L_mu_hi + 6 * (c.L_mul_hi - c.L_mu_hi)) + 21)
        ((5 + 8 * c.L_u0 + 6 * (c.L_mul_hi - c.L_u0)) +
         (5 + 8 * c.L_mu_hi + 6 * (c.L_mul_hi - c.L_mu_hi)) + 21) ∧
      u2.pc = pcAt (base + 109) ∧ CRSInv c m s0 u2 ∧
      u2.getReg .x24 = BitVec.ofNat 64 i ∧ u2.getReg .x25 = BitVec.ofNat 64 j ∧
      u2.getReg .x13 = BitVec.ofNat 64 c.L_mul_hi ∧
      MemOnlyIn st u2 (m.tmpAPtr c) (m.tmpBPtr c + 8 * c.L_mul_hi) ∧
      getS u2 (m.tmpAPtr c) c.L_mul_hi = getS s0 (m.dEntry c i) c.L_u0 ∧
      getS u2 (m.tmpBPtr c) c.L_mul_hi = getS s0 (m.uHiEntry c i j) c.L_mu_hi := by
  have hk := ctx.hc.hk_bound; have hLb := ctx.hc.hL_bound
  have hLu0 := ctx.hc.L_u0_pos; have hLhi := ctx.hc.hLhi_pos; have hlhi := ctx.hc.L_mul_hi_lt
  have hLu0_eq := c.L_u0_eq
  have hLu0_le : c.L_u0 ≤ c.L_mul_hi := by rw [c.L_mul_hi_eq]; exact le_max_left _ _
  have hLhi_le : c.L_mu_hi ≤ c.L_mul_hi := by rw [c.L_mul_hi_eq]; exact le_max_right _ _
  have hsw : 22 ≤ c.scratchWords := by unfold CompRoundStridedCfg.scratchWords; omega
  have hret_ok : ∀ k < 194, 0x1000 + 4 * (base + k) < 2 ^ 64 := fun k hk' => by
    have := ctx.hbase; omega
  obtain ⟨a1, ra1, hpa1, hma1, hx10_a1, hra1⟩ := step_ld_off (i := 14) (fetch_sub ctx.sl_u0 (k := 0) (by decide) rfl (by omega) hpc) hpc ctx.hm.hscr.toRead (by omega) inv.hs1 (by decide) (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx5_a2, hra2⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_u0 (k := 1) (by decide) rfl (by omega) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx5_a3, hra3⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_u0 (k := 2) (by decide) rfl (by omega) hpa2) hpa2 (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx6_a4, hra4⟩ := step_ld_off (i := 8) (fetch_sub ctx.sl_u0 (k := 3) (by decide) rfl (by omega) hpa3) hpa3 ctx.hm.hdesc (by decide) ((hra3 .x8 (by decide)).trans ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans inv.hs0))) (by decide) (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx11_a5, hra5⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_u0 (k := 4) (by decide) rfl (by omega) hpa4) hpa4 (by decide)
  obtain ⟨a6, ra6, hpa6, hma6, hx12_a6, hra6⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_u0 (k := 5) (by decide) rfl (by omega) hpa5) hpa5 (by decide)
  obtain ⟨a7, ra7, hpa7, hma7, hx13_a7, hra7⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_u0 (k := 6) (by decide) rfl (by omega) hpa6) hpa6 (by decide)
  obtain ⟨a8, ra8, hpa8, hma8, hx1_a8, hra8⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_u0 (k := 7) (by decide) rfl (by omega) hpa7) hpa7 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hma8 : a8.mem = st.mem := hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1))))))
  have ha8_10 : a8.getReg .x10 = BitVec.ofNat 64 (m.tmpAPtr c) :=
    (hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans
      ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans (hx10_a1.trans inv.hptr_tmpA)))))))
  have ha8_11 : a8.getReg .x11 = BitVec.ofNat 64 (m.dEntry c i) := by
    have hil : i * c.L_u0 < 2 ^ 40 := by have := Nat.mul_le_mul (show i ≤ 2 ^ 16 by omega) (show c.L_u0 ≤ 2 ^ 20 by omega); omega
    rw [hra8 .x11 (by decide), hra7 .x11 (by decide), hra6 .x11 (by decide), hx11_a5, hx6_a4,
        show rdW a3 (m.desc_ptr + 8 * 8) = rdW st (m.desc_ptr + 8 * 8) by unfold rdW MachineState.getMem; rw [hma3, hma2, hma1],
        (inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hd_ptr,
        hra4 .x5 (by decide), hx5_a3, hx5_a2, hra1 .x24 (by decide), hsi, hra1 .x21 (by decide), inv.hs5,
        bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]
  have ha8_12 : a8.getReg .x12 = BitVec.ofNat 64 c.L_u0 :=
    (hra8 .x12 (by decide)).trans ((hra7 .x12 (by decide)).trans (hx12_a6.trans ((hra5 .x21 (by decide)).trans ((hra4 .x21 (by decide)).trans ((hra3 .x21 (by decide)).trans ((hra2 .x21 (by decide)).trans ((hra1 .x21 (by decide)).trans inv.hs5)))))))
  have ha8_13 : a8.getReg .x13 = BitVec.ofNat 64 c.L_mul_hi :=
    (hra8 .x13 (by decide)).trans (hx13_a7.trans ((hra6 .x22 (by decide)).trans ((hra5 .x22 (by decide)).trans ((hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans inv.hs6)))))))
  have hdisj_ad : m.tmpAPtr c = m.dEntry c i ∨ m.tmpAPtr c + 8 * c.L_mul_hi ≤ m.dEntry c i ∨ m.dEntry c i + 8 * c.L_u0 ≤ m.tmpAPtr c := by
    have hd1 : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hi; rw [Nat.succ_mul] at hd1
    rcases ctx.hm.hdisj_scrd with h | h <;> [right; right] <;> [left; right] <;>
      unfold CompRoundStridedMem.tmpAPtr CompRoundStridedMem.dEntry CompRoundStridedCfg.offTmpA CompRoundStridedCfg.scratchWords at * <;> omega
  obtain ⟨u1, ru1, hpu1, hru1, hmu1, htmpA⟩ :=
    biSignExt_spec ctx.sl_sext ctx.hm.tmpA_buf (ctx.hm.dEntry_buf hi) hdisj_ad hLu0
      (by omega) (by omega) (hret_ok 99 (by decide)) hpa8 hx1_a8 ha8_10 ha8_11 ha8_12 ha8_13
  have hu1_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u1.getReg r = st.getReg r := fun r hcs hne1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru1 r hnt.1).trans ((hra8 r hne1).trans ((hra7 r hnt.2.2.2.2).trans ((hra6 r hnt.2.2.2.1).trans
      ((hra5 r hnt.2.2.1).trans ((hra4 r hnt.1.2.1).trans ((hra3 r hnt.1.1).trans ((hra2 r hnt.1.1).trans (hra1 r hnt.2.1))))))))
  have hmem_u1 : MemOnlyIn st u1 (m.tmpAPtr c) (m.tmpAPtr c + 8 * c.L_mul_hi) := (MemOnlyIn.of_mem_eq hma8 _ _).trans hmu1
  have hinv_u1 : CRSInv c m s0 u1 := inv.preserve ctx hmem_u1
    (fun _ h1 h2 => crs_scr_sub_in_mod (by unfold CompRoundStridedCfg.offTmpA CompRoundStridedCfg.scratchWords; omega) h1 h2)
    (by right; unfold CompRoundStridedMem.tmpAPtr CompRoundStridedCfg.offTmpA; omega) (fun r hr => hu1_cs r hr.toCalleeSaved.1 hr.toCalleeSaved.2)
  rw [(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hma8]).trans (inv.d_getS ctx hi)] at htmpA
  obtain ⟨b1, rb1, hpb1, hmb1, hx10_b1, hrb1⟩ := step_ld_off (i := 15) (fetch_sub ctx.sl_u0 (k := 8) (by decide) rfl (by omega) hpu1) hpu1 ctx.hm.hscr.toRead (by omega) hinv_u1.hs1 (by decide) (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, hx6_b2, hrb2⟩ := step_ld_off (i := 13) (fetch_sub ctx.sl_u0 (k := 9) (by decide) rfl (by omega) hpb1) hpb1 ctx.hm.hdesc (by decide) ((hrb1 .x8 (by decide)).trans hinv_u1.hs0) (by decide) (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx5_b3, hrb3⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_u0 (k := 10) (by decide) rfl (by omega) hpb2) hpb2 (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx5_b4, hrb4⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_u0 (k := 11) (by decide) rfl (by omega) hpb3) hpb3 (by decide)
  obtain ⟨b5, rb5, hpb5, hmb5, hx12_b5, hrb5⟩ := step_ld_off (i := 3) (fetch_sub ctx.sl_u0 (k := 12) (by decide) rfl (by omega) hpb4) hpb4 ctx.hm.hdesc (by decide) ((hrb4 .x8 (by decide)).trans ((hrb3 .x8 (by decide)).trans ((hrb2 .x8 (by decide)).trans ((hrb1 .x8 (by decide)).trans hinv_u1.hs0)))) (by decide) (by decide)
  obtain ⟨b6, rb6, hpb6, hmb6, hx5_b6, hrb6⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_u0 (k := 13) (by decide) rfl (by omega) hpb5) hpb5 (by decide)
  obtain ⟨b7, rb7, hpb7, hmb7, hx5_b7, hrb7⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_u0 (k := 14) (by decide) rfl (by omega) hpb6) hpb6 (by decide)
  obtain ⟨b8, rb8, hpb8, hmb8, hx6_b8, hrb8⟩ := step_ld_off (i := 9) (fetch_sub ctx.sl_u0 (k := 15) (by decide) rfl (by omega) hpb7) hpb7 ctx.hm.hdesc (by decide) ((hrb7 .x8 (by decide)).trans ((hrb6 .x8 (by decide)).trans ((hrb5 .x8 (by decide)).trans ((hrb4 .x8 (by decide)).trans ((hrb3 .x8 (by decide)).trans ((hrb2 .x8 (by decide)).trans ((hrb1 .x8 (by decide)).trans hinv_u1.hs0))))))) (by decide) (by decide)
  obtain ⟨b9, rb9, hpb9, hmb9, hx11_b9, hrb9⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_u0 (k := 16) (by decide) rfl (by omega) hpb8) hpb8 (by decide)
  obtain ⟨b10, rb10, hpb10, hmb10, hx1_b10, hrb10⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_u0 (k := 17) (by decide) rfl (by omega) hpb9) hpb9 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmb10 : b10.mem = u1.mem := hmb10.trans (hmb9.trans (hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))))))))
  have hb10_12 : b10.getReg .x12 = BitVec.ofNat 64 c.L_mu_hi := by
    rw [hrb10 .x12 (by decide), hrb9 .x12 (by decide), hrb8 .x12 (by decide), hrb7 .x12 (by decide), hrb6 .x12 (by decide), hx12_b5]
    unfold rdW MachineState.getMem; rw [hmb4, hmb3, hmb2, hmb1]; exact (hinv_u1.desc_rdW ctx (by decide)).trans ctx.hdesc.hLhi
  have hb10_10 : b10.getReg .x10 = BitVec.ofNat 64 (m.tmpBPtr c) :=
    (hrb10 .x10 (by decide)).trans ((hrb9 .x10 (by decide)).trans ((hrb8 .x10 (by decide)).trans ((hrb7 .x10 (by decide)).trans
      ((hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans (hx10_b1.trans hinv_u1.hptr_tmpB)))))))))
  have hb10_11 : b10.getReg .x11 = BitVec.ofNat 64 (m.uHiEntry c i j) := by
    have hil : (i * c.row_stride_hi + j) * c.L_mu_hi < 2 ^ 56 := by
      have h1 := Nat.mul_le_mul_right c.L_mu_hi (stridedSpan_entry_le (row_stride := c.row_stride_hi) hi hj)
      have h2 := ctx.hc.span_hi_lt
      rw [Nat.succ_mul] at h1; omega
    rw [hrb10 .x11 (by decide), hx11_b9, hx6_b8,
        show rdW b7 (m.desc_ptr + 8 * 9) = rdW u1 (m.desc_ptr + 8 * 9) by unfold rdW MachineState.getMem; rw [hmb7, hmb6, hmb5, hmb4, hmb3, hmb2, hmb1],
        (hinv_u1.desc_rdW ctx (by decide)).trans ctx.hdesc.huhi_ptr,
        hrb8 .x5 (by decide), hx5_b7, hx5_b6, hrb5 .x5 (by decide), hx5_b4, hx5_b3,
        hrb2 .x24 (by decide), hrb1 .x24 (by decide), hu1_cs .x24 (by decide) (by decide), hsi,
        hx6_b2, show rdW b1 (m.desc_ptr + 8 * 13) = rdW u1 (m.desc_ptr + 8 * 13) by unfold rdW MachineState.getMem; rw [hmb1],
        (hinv_u1.desc_rdW ctx (by decide)).trans ctx.hdesc.hstride_hi,
        hrb3 .x25 (by decide), hrb2 .x25 (by decide), hrb1 .x25 (by decide), hu1_cs .x25 (by decide) (by decide), hsj,
        hx12_b5, show rdW b4 (m.desc_ptr + 8 * 3) = rdW u1 (m.desc_ptr + 8 * 3) by unfold rdW MachineState.getMem; rw [hmb4, hmb3, hmb2, hmb1],
        (hinv_u1.desc_rdW ctx (by decide)).trans ctx.hdesc.hLhi,
        bv64_mul_nat, bv64_add, bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]
  have hb10_13 : b10.getReg .x13 = BitVec.ofNat 64 c.L_mul_hi :=
    (hrb10 .x13 (by decide)).trans ((hrb9 .x13 (by decide)).trans ((hrb8 .x13 (by decide)).trans ((hrb7 .x13 (by decide)).trans
      ((hrb6 .x13 (by decide)).trans ((hrb5 .x13 (by decide)).trans ((hrb4 .x13 (by decide)).trans ((hrb3 .x13 (by decide)).trans
        ((hrb2 .x13 (by decide)).trans ((hrb1 .x13 (by decide)).trans ((hru1 .x13 (by decide)).trans ha8_13))))))))))
  have hdisj_bu : m.tmpBPtr c = m.uHiEntry c i j ∨ m.tmpBPtr c + 8 * c.L_mul_hi ≤ m.uHiEntry c i j ∨ m.uHiEntry c i j + 8 * c.L_mu_hi ≤ m.tmpBPtr c := by
    have hu : (i * c.row_stride_hi + j + 1) * c.L_mu_hi ≤ stridedSpan c.k c.row_stride_hi * c.L_mu_hi :=
      Nat.mul_le_mul_right c.L_mu_hi (stridedSpan_entry_le hi hj)
    rw [Nat.succ_mul] at hu
    rcases ctx.hm.hdisj_scrhi with h | h <;> [right; right] <;> [left; right] <;>
      unfold CompRoundStridedMem.tmpBPtr CompRoundStridedMem.uHiEntry CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA CompRoundStridedCfg.scratchWords at * <;> omega
  obtain ⟨u2, ru2, hpu2, hru2, hmu2, htmpB⟩ :=
    biSignExt_spec ctx.sl_sext (BufOk.prefix ctx.hm.tmpB_buf (by omega)) (ctx.hm.uHiEntry_buf hi hj) hdisj_bu hLhi
      (by omega) (by omega) (hret_ok 109 (by decide)) hpb10 hx1_b10 hb10_10 hb10_11 hb10_12 hb10_13
  have hu2_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hcs hne1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru2 r hnt.1).trans ((hrb10 r hne1).trans ((hrb9 r hnt.2.2.1).trans ((hrb8 r hnt.1.2.1).trans
      ((hrb7 r hnt.1.1).trans ((hrb6 r hnt.1.1).trans ((hrb5 r hnt.2.2.2).trans ((hrb4 r hnt.1.1).trans ((hrb3 r hnt.1.1).trans ((hrb2 r hnt.1.2.1).trans (hrb1 r hnt.2.1))))))))))
  have hmem_u2 : MemOnlyIn u1 u2 (m.tmpBPtr c) (m.tmpBPtr c + 8 * c.L_mul_hi) := (MemOnlyIn.of_mem_eq hmb10 _ _).trans hmu2
  have hinv_u2 : CRSInv c m s0 u2 := hinv_u1.preserve ctx hmem_u2
    (fun _ h1 h2 => crs_scr_sub_in_mod (by unfold CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA CompRoundStridedCfg.scratchWords; omega) h1 h2)
    (by right; unfold CompRoundStridedMem.tmpBPtr CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA; omega) (fun r hr => hu2_cs r hr.toCalleeSaved.1 hr.toCalleeSaved.2)
  rw [(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb10]).trans (hinv_u1.uhi_getS ctx hi hj)] at htmpB
  have htmpA_u2 : getS u2 (m.tmpAPtr c) c.L_mul_hi = getS s0 (m.dEntry c i) c.L_u0 :=
    (getS_congr_ptr fun w hw => hmem_u2.rdW_eq (by have := ctx.hm.tmpA_buf.lt_pow64; omega) (by unfold CompRoundStridedMem.tmpBPtr CompRoundStridedMem.tmpAPtr CompRoundStridedCfg.offTmpB; omega)).trans htmpA
  have hrun := (((GuardedRunsLe.of_exact (((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8)).thenDo ru1).thenDo
    (GuardedRunsLe.of_exact (((((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rb9).thenDo rb10))).thenDo ru2
  exact ⟨u2, hrun.mono (by omega) (by omega), hpu2, hinv_u2,
    (hu2_cs .x24 (by decide) (by decide)).trans ((hu1_cs .x24 (by decide) (by decide)).trans hsi),
    (hu2_cs .x25 (by decide) (by decide)).trans ((hu1_cs .x25 (by decide) (by decide)).trans hsj),
    (hru2 .x13 (by decide)).trans hb10_13,
    (hmem_u1.mono le_rfl (by unfold CompRoundStridedMem.tmpAPtr CompRoundStridedMem.tmpBPtr CompRoundStridedCfg.offTmpB; omega)).trans
      (hmem_u2.mono (by unfold CompRoundStridedMem.tmpAPtr CompRoundStridedMem.tmpBPtr CompRoundStridedCfg.offTmpB; omega) le_rfl),
    htmpA_u2, htmpB⟩

/-- Full strided high-precision initial term `u0 = roundShiftWords(d[i] * U_hi[i,j], w_hi)` (`91..117 → 118`). -/
theorem crs_u0_hi {regions image base c m s0 st i j}
    (ctx : CRSCtx regions image base c m s0) (inv : CRSInv c m s0 st)
    (hi : i < c.k) (hj : j < c.k) (hpc : st.pc = pcAt (base + 91))
    (hsi : st.getReg .x24 = BitVec.ofNat 64 i) (hsj : st.getReg .x25 = BitVec.ofNat 64 j)
    (hfit_u0 : -(2 ^ (64 * c.L_u0 - 1) : Int) ≤ roundShiftWords (getS s0 (m.dEntry c i) c.L_u0 * getS s0 (m.uHiEntry c i j) c.L_mu_hi) c.w_hi ∧
               roundShiftWords (getS s0 (m.dEntry c i) c.L_u0 * getS s0 (m.uHiEntry c i j) c.L_mu_hi) c.w_hi < (2 ^ (64 * c.L_u0 - 1) : Int)) :
    ∃ st' : State,
      GuardedRunsLe regions image st st'
        ((5 + 8 * c.L_u0 + 6 * (c.L_mul_hi - c.L_u0)) +
         (5 + 8 * c.L_mu_hi + 6 * (c.L_mul_hi - c.L_mu_hi)) +
         (28 + 42 * c.L_mul_hi + c.L_mul_hi * (13 + 21 * c.L_mul_hi)) +
         (12 + 10 * c.L_u0) + 30)
        ((5 + 8 * c.L_u0 + 6 * (c.L_mul_hi - c.L_u0)) +
         (5 + 8 * c.L_mu_hi + 6 * (c.L_mul_hi - c.L_mu_hi)) +
         (28 + 42 * c.L_mul_hi + c.L_mul_hi * (13 + 21 * c.L_mul_hi)) +
         (12 + 10 * c.L_u0) + 30) ∧
      st'.pc = pcAt (base + 118) ∧ CRSInv c m s0 st' ∧
      st'.getReg .x24 = BitVec.ofNat 64 i ∧ st'.getReg .x25 = BitVec.ofNat 64 j ∧
      MemOnlyIn st st' (m.tmpAPtr c) (m.u0Ptr c + 8 * c.L_u0) ∧
      getS st' (m.u0Ptr c) c.L_u0 =
        roundShiftWords (getS s0 (m.dEntry c i) c.L_u0 * getS s0 (m.uHiEntry c i j) c.L_mu_hi) c.w_hi := by
  have hLb := ctx.hc.hL_bound; have hLu0 := ctx.hc.L_u0_pos
  have hlhi := ctx.hc.L_mul_hi_lt; have hmlhi := ctx.hc.L_mul_hi_pos
  have hsw : 22 ≤ c.scratchWords := by unfold CompRoundStridedCfg.scratchWords; omega
  have hret_ok : ∀ k < 194, 0x1000 + 4 * (base + k) < 2 ^ 64 := fun k hk' => by
    have := ctx.hbase; omega
  obtain ⟨u2, ru2, hpu2, hinv_u2, hsi2, hsj2, hx13_u2, hmem_12, htmpA_u2, htmpB⟩ :=
    crs_u0_sext ctx inv hi hj hpc hsi hsj
  obtain ⟨c1, rc1, hpc1, hmc1, hx10_c1, hrc1⟩ := step_ld_off (i := 16) (fetch_sub ctx.sl_u0 (k := 18) (by decide) rfl (by omega) hpu2) hpu2 ctx.hm.hscr.toRead (by omega) hinv_u2.hs1 (by decide) (by decide)
  obtain ⟨c2, rc2, hpc2, hmc2, hx11_c2, hrc2⟩ := step_ld_off (i := 14) (fetch_sub ctx.sl_u0 (k := 19) (by decide) rfl (by omega) hpc1) hpc1 ctx.hm.hscr.toRead (by omega) ((hrc1 .x9 (by decide)).trans hinv_u2.hs1) (by decide) (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx12_c3, hrc3⟩ := step_ld_off (i := 15) (fetch_sub ctx.sl_u0 (k := 20) (by decide) rfl (by omega) hpc2) hpc2 ctx.hm.hscr.toRead (by omega) ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans hinv_u2.hs1)) (by decide) (by decide)
  obtain ⟨c4, rc4, hpc4, hmc4, hx1_c4, hrc4⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_u0 (k := 21) (by decide) rfl (by omega) hpc3) hpc3 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmc4 : c4.mem = u2.mem := hmc4.trans (hmc3.trans (hmc2.trans hmc1))
  have hc4_10 : c4.getReg .x10 = BitVec.ofNat 64 (m.prodHiPtr c) := (hrc4 .x10 (by decide)).trans ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans (hx10_c1.trans hinv_u2.hptr_prodHi)))
  have hc4_11 : c4.getReg .x11 = BitVec.ofNat 64 (m.tmpAPtr c) := by rw [hrc4 .x11 (by decide), hrc3 .x11 (by decide), hx11_c2]; unfold rdW MachineState.getMem; rw [hmc1]; exact hinv_u2.hptr_tmpA
  have hc4_12 : c4.getReg .x12 = BitVec.ofNat 64 (m.tmpBPtr c) := by rw [hrc4 .x12 (by decide), hx12_c3]; unfold rdW MachineState.getMem; rw [hmc2, hmc1]; exact hinv_u2.hptr_tmpB
  have hc4_13 : c4.getReg .x13 = BitVec.ofNat 64 c.L_mul_hi := (hrc4 .x13 (by decide)).trans ((hrc3 .x13 (by decide)).trans ((hrc2 .x13 (by decide)).trans ((hrc1 .x13 (by decide)).trans hx13_u2)))
  obtain ⟨u3, ru3, hpu3, hru3, hmu3, hprodHi⟩ :=
    biMulS_spec ctx.sl_muls ctx.hm.prodHi_buf ctx.hm.tmpA_buf.toRead (BufOk.prefix ctx.hm.tmpB_buf.toRead (by omega))
      (by right; unfold CompRoundStridedMem.prodHiPtr CompRoundStridedMem.tmpAPtr CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB; omega)
      (by right; unfold CompRoundStridedMem.prodHiPtr CompRoundStridedMem.tmpBPtr CompRoundStridedCfg.offProdHi; omega)
      hmlhi (by omega) (hret_ok 113 (by decide)) hpc4 hx1_c4 hc4_10 hc4_11 hc4_12 hc4_13
  rw [(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc4]).trans htmpA_u2,
      (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc4]).trans htmpB] at hprodHi
  have hu3_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u3.getReg r = u2.getReg r := fun r hcs hne1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru3 r (Or.inl hcs)).trans ((hrc4 r hne1).trans ((hrc3 r hne.2.2).trans ((hrc2 r hne.2.1).trans (hrc1 r hne.1))))
  have hmem_u3 : MemOnlyIn u2 u3 (m.prodHiPtr c) (m.prodHiPtr c + 16 * c.L_mul_hi) := (MemOnlyIn.of_mem_eq hmc4 _ _).trans hmu3
  have hinv_u3 : CRSInv c m s0 u3 := hinv_u2.preserve ctx hmem_u3
    (fun _ h1 h2 => crs_scr_sub_in_mod (len := 2 * c.L_mul_hi) (by unfold CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA CompRoundStridedCfg.scratchWords; omega) h1 (by unfold CompRoundStridedMem.prodHiPtr at h2; omega))
    (by right; unfold CompRoundStridedMem.prodHiPtr CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA; omega) (fun r hr => hu3_cs r hr.toCalleeSaved.1 hr.toCalleeSaved.2)
  obtain ⟨d1, rd1, hpd1, hmd1, hx10_d1, hrd1⟩ := step_ld_off (i := 17) (fetch_sub ctx.sl_u0 (k := 22) (by decide) rfl (by omega) hpu3) hpu3 ctx.hm.hscr.toRead (by omega) hinv_u3.hs1 (by decide) (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, hx11_d2, hrd2⟩ := step_ld_off (i := 16) (fetch_sub ctx.sl_u0 (k := 23) (by decide) rfl (by omega) hpd1) hpd1 ctx.hm.hscr.toRead (by omega) ((hrd1 .x9 (by decide)).trans hinv_u3.hs1) (by decide) (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, hx12_d3, hrd3⟩ := step_ld_off (i := 4) (fetch_sub ctx.sl_u0 (k := 24) (by decide) rfl (by omega) hpd2) hpd2 ctx.hm.hdesc (by decide) ((hrd2 .x8 (by decide)).trans ((hrd1 .x8 (by decide)).trans hinv_u3.hs0)) (by decide) (by decide)
  obtain ⟨d4, rd4, hpd4, hmd4, hx13_d4, hrd4⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_u0 (k := 25) (by decide) rfl (by omega) hpd3) hpd3 (by decide)
  obtain ⟨d5, rd5, hpd5, hmd5, hx1_d5, hrd5⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_u0 (k := 26) (by decide) rfl (by omega) hpd4) hpd4 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmd5 : d5.mem = u3.mem := hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1)))
  have hd5_10 : d5.getReg .x10 = BitVec.ofNat 64 (m.u0Ptr c) := (hrd5 .x10 (by decide)).trans ((hrd4 .x10 (by decide)).trans ((hrd3 .x10 (by decide)).trans ((hrd2 .x10 (by decide)).trans (hx10_d1.trans hinv_u3.hptr_u0))))
  have hd5_11 : d5.getReg .x11 = BitVec.ofNat 64 (m.prodHiPtr c) := by rw [hrd5 .x11 (by decide), hrd4 .x11 (by decide), hrd3 .x11 (by decide), hx11_d2]; unfold rdW MachineState.getMem; rw [hmd1]; exact hinv_u3.hptr_prodHi
  have hd5_12 : d5.getReg .x12 = BitVec.ofNat 64 c.w_hi := by rw [hrd5 .x12 (by decide), hrd4 .x12 (by decide), hx12_d3]; unfold rdW MachineState.getMem; rw [hmd2, hmd1]; exact (hinv_u3.desc_rdW ctx (by decide)).trans ctx.hdesc.hwhi
  have hd5_13 : d5.getReg .x13 = BitVec.ofNat 64 c.L_u0 := (hrd5 .x13 (by decide)).trans (hx13_d4.trans ((hrd3 .x21 (by decide)).trans ((hrd2 .x21 (by decide)).trans ((hrd1 .x21 (by decide)).trans hinv_u3.hs5))))
  have hph_d5 : getS d5 (m.prodHiPtr c) (2 * c.L_mul_hi) = getS s0 (m.dEntry c i) c.L_u0 * getS s0 (m.uHiEntry c i j) c.L_mu_hi :=
    (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd5]).trans hprodHi
  obtain ⟨sf, rsf, hpf, hrf, hmf, hu0_sf⟩ :=
    biRoundShiftWords_spec ctx.sl_rsh ctx.hm.u0_buf ctx.hm.prodHi_buf.toRead
      (by right; unfold CompRoundStridedMem.u0Ptr CompRoundStridedMem.prodHiPtr CompRoundStridedCfg.offU0; omega)
      hLu0 ctx.hc.hwhi_fit (by omega) (by rw [hph_d5]; exact hfit_u0.1) (by rw [hph_d5]; exact hfit_u0.2)
      (hret_ok 118 (by decide)) hpd5 hx1_d5 hd5_10 hd5_11 hd5_12 hd5_13
  rw [hph_d5] at hu0_sf
  have hsf_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = u3.getReg r := fun r hcs hne1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrf r hnt.1).trans ((hrd5 r hne1).trans ((hrd4 r hnt.2.2.2.2).trans ((hrd3 r hnt.2.2.2.1).trans ((hrd2 r hnt.2.2.1).trans (hrd1 r hnt.2.1)))))
  have hmem_sf : MemOnlyIn u3 sf (m.u0Ptr c) (m.u0Ptr c + 8 * c.L_u0) := (MemOnlyIn.of_mem_eq hmd5 _ _).trans hmf
  have hinv_sf : CRSInv c m s0 sf := hinv_u3.preserve ctx hmem_sf
    (fun _ h1 h2 => crs_scr_sub_in_mod (by unfold CompRoundStridedCfg.offU0 CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA CompRoundStridedCfg.scratchWords; omega) h1 h2)
    (by right; unfold CompRoundStridedMem.u0Ptr CompRoundStridedCfg.offU0 CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA; omega) (fun r hr => hsf_cs r hr.toCalleeSaved.1 hr.toCalleeSaved.2)
  have hmem_all : MemOnlyIn st sf (m.tmpAPtr c) (m.u0Ptr c + 8 * c.L_u0) :=
    ((hmem_12.mono le_rfl (by unfold CompRoundStridedMem.tmpBPtr CompRoundStridedMem.u0Ptr CompRoundStridedCfg.offU0 CompRoundStridedCfg.offProdHi; omega)).trans
      (hmem_u3.mono (by unfold CompRoundStridedMem.tmpAPtr CompRoundStridedMem.prodHiPtr CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB; omega) (by unfold CompRoundStridedMem.prodHiPtr CompRoundStridedMem.u0Ptr CompRoundStridedCfg.offU0; omega))).trans
      (hmem_sf.mono (by unfold CompRoundStridedMem.tmpAPtr CompRoundStridedMem.u0Ptr CompRoundStridedCfg.offU0 CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB; omega) le_rfl)
  have hrun := (((ru2.thenDo (GuardedRunsLe.of_exact (((rc1.thenDo rc2).thenDo rc3).thenDo rc4))).thenDo ru3).thenDo
    (GuardedRunsLe.of_exact ((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5))).thenDo rsf
  have hmul_le : c.L_mul_hi * (13 + 19 * c.L_mul_hi) ≤ c.L_mul_hi * (13 + 21 * c.L_mul_hi) := Nat.mul_le_mul_left _ (by omega)
  exact ⟨sf, hrun.mono (by omega) (by omega), hpf, hinv_sf,
    (hsf_cs .x24 (by decide) (by decide)).trans ((hu3_cs .x24 (by decide) (by decide)).trans hsi2),
    (hsf_cs .x25 (by decide) (by decide)).trans ((hu3_cs .x25 (by decide) (by decide)).trans hsj2),
    hmem_all, hu0_sf⟩

/-- Part 1 of strided inner MAC step: sign-extend strided `U_lo[l,j]` and compute `prod_lo = e_neg[l] * U_lo[l,j]` (`122..139 → 140`). -/
private theorem crs_mac_sext_mul {regions image base c m s0 st i j l}
    (ctx : CRSCtx regions image base c m s0) (inv : CRSInv c m s0 st)
    (_hi : i < c.k) (hj : j < c.k) (hlj : l < j)
    (hpc : st.pc = pcAt (base + 122))
    (hsi : st.getReg .x24 = BitVec.ofNat 64 i)
    (hsj : st.getReg .x25 = BitVec.ofNat 64 j)
    (hsl : st.getReg .x26 = BitVec.ofNat 64 l) :
    ∃ u2 : State,
      GuardedRunsLe regions image st u2
        ((5 + 8 * c.L_mu_lo + 6 * (c.L_mul_lo - c.L_mu_lo)) +
         (28 + 42 * c.L_mul_lo + c.L_mul_lo * (13 + 21 * c.L_mul_lo)) + 21)
        ((5 + 8 * c.L_mu_lo + 6 * (c.L_mul_lo - c.L_mu_lo)) +
         (28 + 42 * c.L_mul_lo + c.L_mul_lo * (13 + 21 * c.L_mul_lo)) + 21) ∧
      u2.pc = pcAt (base + 140) ∧ CRSInv c m s0 u2 ∧
      u2.getReg .x24 = BitVec.ofNat 64 i ∧ u2.getReg .x25 = BitVec.ofNat 64 j ∧
      u2.getReg .x26 = BitVec.ofNat 64 l ∧
      MemExcept st u2 (fun a =>
        InRange a (m.tmpBPtr c) (m.tmpBPtr c + 8 * c.L_mul_lo) ∨
        InRange a (m.prodLoPtr c) (m.prodLoPtr c + 8 * c.L_acc)) ∧
      getS u2 (m.prodLoPtr c) (2 * c.L_mul_lo) =
        getS st (m.eNegEntry c l) c.L_mul_lo * getS s0 (m.uLoEntry c l j) c.L_mu_lo := by
  have hk := ctx.hc.hk_bound; have hLb := ctx.hc.hL_bound
  have hLlo := ctx.hc.hLlo_pos; have hmlo := ctx.hc.L_mul_lo_pos
  have hllo := ctx.hc.L_mul_lo_lt; have hLge := ctx.hc.hLacc_ge
  have hLlo_le : c.L_mu_lo ≤ c.L_mul_lo := by rw [c.L_mul_lo_eq]; exact le_max_right _ _
  have hsw : 22 ≤ c.scratchWords := by unfold CompRoundStridedCfg.scratchWords; omega
  have hlk : l < c.k := by omega
  have hret_ok : ∀ k < 194, 0x1000 + 4 * (base + k) < 2 ^ 64 := fun k hk' => by
    have := ctx.hbase; omega
  have hlt_lj : (st.getReg .x26).toNat < (st.getReg .x25).toNat := by
    rw [hsl, hsj, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hlj
  obtain ⟨a0, ra0, hpa0, hma0, hra0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 4) (by decide) rfl (by omega) hpc) hpc hlt_lj
  obtain ⟨a1, ra1, hpa1, hma1, hx10_a1, hra1⟩ := step_ld_off (i := 15) (fetch_sub ctx.sl_mac (k := 5) (by decide) rfl (by omega) hpa0) hpa0 ctx.hm.hscr.toRead (by omega) ((hra0 .x9).trans inv.hs1) (by decide) (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx6_a2, hra2⟩ := step_ld_off (i := 14) (fetch_sub ctx.sl_mac (k := 6) (by decide) rfl (by omega) hpa1) hpa1 ctx.hm.hdesc (by decide) ((hra1 .x8 (by decide)).trans ((hra0 .x8).trans inv.hs0)) (by decide) (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx5_a3, hra3⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 7) (by decide) rfl (by omega) hpa2) hpa2 (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx5_a4, hra4⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 8) (by decide) rfl (by omega) hpa3) hpa3 (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx12_a5, hra5⟩ := step_ld_off (i := 5) (fetch_sub ctx.sl_mac (k := 9) (by decide) rfl (by omega) hpa4) hpa4 ctx.hm.hdesc (by decide) ((hra4 .x8 (by decide)).trans ((hra3 .x8 (by decide)).trans ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans ((hra0 .x8).trans inv.hs0))))) (by decide) (by decide)
  obtain ⟨a6, ra6, hpa6, hma6, hx5_a6, hra6⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 10) (by decide) rfl (by omega) hpa5) hpa5 (by decide)
  obtain ⟨a7, ra7, hpa7, hma7, hx5_a7, hra7⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 11) (by decide) rfl (by omega) hpa6) hpa6 (by decide)
  obtain ⟨a8, ra8, hpa8, hma8, hx6_a8, hra8⟩ := step_ld_off (i := 10) (fetch_sub ctx.sl_mac (k := 12) (by decide) rfl (by omega) hpa7) hpa7 ctx.hm.hdesc (by decide) ((hra7 .x8 (by decide)).trans ((hra6 .x8 (by decide)).trans ((hra5 .x8 (by decide)).trans ((hra4 .x8 (by decide)).trans ((hra3 .x8 (by decide)).trans ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans ((hra0 .x8).trans inv.hs0)))))))) (by decide) (by decide)
  obtain ⟨a9, ra9, hpa9, hma9, hx11_a9, hra9⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 13) (by decide) rfl (by omega) hpa8) hpa8 (by decide)
  obtain ⟨a10, ra10, hpa10, hma10, hx13_a10, hra10⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 14) (by decide) rfl (by omega) hpa9) hpa9 (by decide)
  obtain ⟨a11, ra11, hpa11, hma11, hx1_a11, hra11⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 15) (by decide) rfl (by omega) hpa10) hpa10 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hma11 : a11.mem = st.mem := hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0))))))))))
  have ha11_10 : a11.getReg .x10 = BitVec.ofNat 64 (m.tmpBPtr c) := by
    rw [hra11 .x10 (by decide), hra10 .x10 (by decide), hra9 .x10 (by decide), hra8 .x10 (by decide), hra7 .x10 (by decide),
        hra6 .x10 (by decide), hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_a1]
    unfold rdW MachineState.getMem; rw [hma0]; exact inv.hptr_tmpB
  have ha11_12 : a11.getReg .x12 = BitVec.ofNat 64 c.L_mu_lo := by
    rw [hra11 .x12 (by decide), hra10 .x12 (by decide), hra9 .x12 (by decide), hra8 .x12 (by decide), hra7 .x12 (by decide), hra6 .x12 (by decide), hx12_a5]
    unfold rdW MachineState.getMem; rw [hma4, hma3, hma2, hma1, hma0]; exact (inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hLlo
  have ha11_11 : a11.getReg .x11 = BitVec.ofNat 64 (m.uLoEntry c l j) := by
    have hil : (l * c.row_stride_lo + j) * c.L_mu_lo < 2 ^ 56 := by
      have h1 := Nat.mul_le_mul_right c.L_mu_lo (stridedSpan_entry_le (row_stride := c.row_stride_lo) hlk hj)
      have h2 := ctx.hc.span_lo_lt
      rw [Nat.succ_mul] at h1; omega
    rw [hra11 .x11 (by decide), hra10 .x11 (by decide), hx11_a9, hx6_a8,
        show rdW a7 (m.desc_ptr + 8 * 10) = rdW st (m.desc_ptr + 8 * 10) by unfold rdW MachineState.getMem; rw [hma7, hma6, hma5, hma4, hma3, hma2, hma1, hma0],
        (inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hulo_ptr,
        hra8 .x5 (by decide), hx5_a7, hx5_a6, hra5 .x5 (by decide), hx5_a4, hx5_a3,
        hra2 .x26 (by decide), hra1 .x26 (by decide), hra0 .x26, hsl,
        hx6_a2, show rdW a1 (m.desc_ptr + 8 * 14) = rdW st (m.desc_ptr + 8 * 14) by unfold rdW MachineState.getMem; rw [hma1, hma0],
        (inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hstride_lo,
        hra3 .x25 (by decide), hra2 .x25 (by decide), hra1 .x25 (by decide), hra0 .x25, hsj,
        hx12_a5, show rdW a4 (m.desc_ptr + 8 * 5) = rdW st (m.desc_ptr + 8 * 5) by unfold rdW MachineState.getMem; rw [hma4, hma3, hma2, hma1, hma0],
        (inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hLlo,
        bv64_mul_nat, bv64_add, bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]
  have ha11_13 : a11.getReg .x13 = BitVec.ofNat 64 c.L_mul_lo :=
    (hra11 .x13 (by decide)).trans (hx13_a10.trans ((hra9 .x23 (by decide)).trans ((hra8 .x23 (by decide)).trans ((hra7 .x23 (by decide)).trans
      ((hra6 .x23 (by decide)).trans ((hra5 .x23 (by decide)).trans ((hra4 .x23 (by decide)).trans ((hra3 .x23 (by decide)).trans ((hra2 .x23 (by decide)).trans ((hra1 .x23 (by decide)).trans ((hra0 .x23).trans inv.hs7)))))))))))
  have hdisj_blo : m.tmpBPtr c = m.uLoEntry c l j ∨ m.tmpBPtr c + 8 * c.L_mul_lo ≤ m.uLoEntry c l j ∨ m.uLoEntry c l j + 8 * c.L_mu_lo ≤ m.tmpBPtr c := by
    have hu : (l * c.row_stride_lo + j + 1) * c.L_mu_lo ≤ stridedSpan c.k c.row_stride_lo * c.L_mu_lo :=
      Nat.mul_le_mul_right c.L_mu_lo (stridedSpan_entry_le hlk hj)
    rw [Nat.succ_mul] at hu
    rcases ctx.hm.hdisj_scrlo with h | h <;> [right; right] <;> [left; right] <;>
      unfold CompRoundStridedMem.tmpBPtr CompRoundStridedMem.uLoEntry CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA CompRoundStridedCfg.scratchWords at * <;> omega
  obtain ⟨u1, ru1, hpu1, hru1, hmu1, htmpB⟩ :=
    biSignExt_spec ctx.sl_sext (BufOk.prefix ctx.hm.tmpB_buf (by omega)) (ctx.hm.uLoEntry_buf hlk hj) hdisj_blo hLlo
      (by omega) (by omega) (hret_ok 134 (by decide)) hpa11 hx1_a11 ha11_10 ha11_11 ha11_12 ha11_13
  rw [(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hma11]).trans (inv.ulo_getS ctx hlk hj)] at htmpB
  have hu1_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u1.getReg r = st.getReg r := fun r hcs hne1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru1 r hnt.1).trans ((hra11 r hne1).trans ((hra10 r hnt.2.2.2.2).trans ((hra9 r hnt.2.2.1).trans
      ((hra8 r hnt.1.2.1).trans ((hra7 r hnt.1.1).trans ((hra6 r hnt.1.1).trans ((hra5 r hnt.2.2.2.1).trans
        ((hra4 r hnt.1.1).trans ((hra3 r hnt.1.1).trans ((hra2 r hnt.1.2.1).trans ((hra1 r hnt.2.1).trans (hra0 r))))))))))))
  have hmem_u1 : MemOnlyIn st u1 (m.tmpBPtr c) (m.tmpBPtr c + 8 * c.L_mul_lo) := (MemOnlyIn.of_mem_eq hma11 _ _).trans hmu1
  have hinv_u1 : CRSInv c m s0 u1 := inv.preserve ctx hmem_u1
    (fun _ h1 h2 => crs_scr_sub_in_mod (by unfold CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA CompRoundStridedCfg.scratchWords; omega) h1 h2)
    (by right; unfold CompRoundStridedMem.tmpBPtr CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA; omega) (fun r hr => hu1_cs r hr.toCalleeSaved.1 hr.toCalleeSaved.2)
  obtain ⟨b1, rb1, hpb1, hmb1, hx10_b1, hrb1⟩ := step_ld_off (i := 19) (fetch_sub ctx.sl_mac (k := 16) (by decide) rfl (by omega) hpu1) hpu1 ctx.hm.hscr.toRead (by omega) hinv_u1.hs1 (by decide) (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, hx5_b2, hrb2⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 17) (by decide) rfl (by omega) hpb1) hpb1 (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx5_b3, hrb3⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 18) (by decide) rfl (by omega) hpb2) hpb2 (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx11_b4, hrb4⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 19) (by decide) rfl (by omega) hpb3) hpb3 (by decide)
  obtain ⟨b5, rb5, hpb5, hmb5, hx12_b5, hrb5⟩ := step_ld_off (i := 15) (fetch_sub ctx.sl_mac (k := 20) (by decide) rfl (by omega) hpb4) hpb4 ctx.hm.hscr.toRead (by omega) ((hrb4 .x9 (by decide)).trans ((hrb3 .x9 (by decide)).trans ((hrb2 .x9 (by decide)).trans ((hrb1 .x9 (by decide)).trans hinv_u1.hs1)))) (by decide) (by decide)
  obtain ⟨b6, rb6, hpb6, hmb6, hx1_b6, hrb6⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 21) (by decide) rfl (by omega) hpb5) hpb5 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmb6 : b6.mem = u1.mem := hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))))
  have hb6_10 : b6.getReg .x10 = BitVec.ofNat 64 (m.prodLoPtr c) := (hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans (hx10_b1.trans hinv_u1.hptr_prodLo)))))
  have hb6_11 : b6.getReg .x11 = BitVec.ofNat 64 (m.eNegEntry c l) := by
    have hil : l * c.L_mul_lo < 2 ^ 40 := by have := Nat.mul_le_mul (show l ≤ 2 ^ 16 by omega) hllo.le; omega
    rw [hrb6 .x11 (by decide), hrb5 .x11 (by decide), hx11_b4, hrb3 .x27 (by decide), hrb2 .x27 (by decide),
        hrb1 .x27 (by decide), hinv_u1.hs11, hx5_b3, hx5_b2, hrb1 .x26 (by decide), hu1_cs .x26 (by decide) (by decide), hsl,
        hrb1 .x23 (by decide), hinv_u1.hs7, bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]
    congr 1; unfold CompRoundStridedMem.eNegEntry; omega
  have hb6_12 : b6.getReg .x12 = BitVec.ofNat 64 (m.tmpBPtr c) := by rw [hrb6 .x12 (by decide), hx12_b5]; unfold rdW MachineState.getMem; rw [hmb4, hmb3, hmb2, hmb1]; exact hinv_u1.hptr_tmpB
  have hb6_13 : b6.getReg .x13 = BitVec.ofNat 64 c.L_mul_lo := (hrb6 .x13 (by decide)).trans ((hrb5 .x13 (by decide)).trans ((hrb4 .x13 (by decide)).trans ((hrb3 .x13 (by decide)).trans ((hrb2 .x13 (by decide)).trans ((hrb1 .x13 (by decide)).trans ((hru1 .x13 (by decide)).trans ha11_13))))))
  have he_lt_tmpA : c.offENeg + l * c.L_mul_lo + c.L_mul_lo ≤ c.offTmpA := by
    have : (l + 1) * c.L_mul_lo ≤ c.k * c.L_mul_lo := Nat.mul_le_mul_right c.L_mul_lo hlk
    rw [Nat.succ_mul] at this; unfold CompRoundStridedCfg.offENeg CompRoundStridedCfg.offTmpA; omega
  obtain ⟨u2, ru2, hpu2, hru2, hmu2, hprodLo⟩ :=
    biMulS_spec ctx.sl_muls (BufOk.prefix ctx.hm.prodLo_buf (by omega)) (ctx.hm.eNegEntry_buf hlk).toRead
      (BufOk.prefix ctx.hm.tmpB_buf.toRead (by omega))
      (by right; unfold CompRoundStridedMem.prodLoPtr CompRoundStridedMem.eNegEntry CompRoundStridedCfg.offProdLo CompRoundStridedCfg.offAcc CompRoundStridedCfg.offU0 CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB; omega)
      (by right; unfold CompRoundStridedMem.prodLoPtr CompRoundStridedMem.tmpBPtr CompRoundStridedCfg.offProdLo CompRoundStridedCfg.offAcc CompRoundStridedCfg.offU0 CompRoundStridedCfg.offProdHi; omega)
      hmlo (by omega) (hret_ok 140 (by decide)) hpb6 hx1_b6 hb6_10 hb6_11 hb6_12 hb6_13
  have he_b6 : getS b6 (m.eNegEntry c l) c.L_mul_lo = getS st (m.eNegEntry c l) c.L_mul_lo :=
    (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb6]).trans
      (getS_congr_ptr fun w hw => hmem_u1.rdW_eq (by have := (ctx.hm.eNegEntry_buf hlk).lt_pow64; omega) (by unfold CompRoundStridedMem.tmpBPtr CompRoundStridedMem.eNegEntry CompRoundStridedCfg.offTmpB; omega))
  have htmpB_b6 : getS b6 (m.tmpBPtr c) c.L_mul_lo = getS s0 (m.uLoEntry c l j) c.L_mu_lo :=
    (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb6]).trans htmpB
  rw [he_b6, htmpB_b6] at hprodLo
  have hu2_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hcs hne1 => by
    have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru2 r (Or.inl hcs)).trans ((hrb6 r hne1).trans ((hrb5 r hne.2.2.2).trans ((hrb4 r hne.2.2.1).trans ((hrb3 r hne.1).trans ((hrb2 r hne.1).trans (hrb1 r hne.2.1))))))
  have hmem_u2 : MemOnlyIn u1 u2 (m.prodLoPtr c) (m.prodLoPtr c + 8 * c.L_acc) :=
    ((MemOnlyIn.of_mem_eq hmb6 _ _).trans hmu2).mono le_rfl (by omega)
  have hinv_u2 : CRSInv c m s0 u2 := hinv_u1.preserve ctx hmem_u2
    (fun _ h1 h2 => crs_scr_sub_in_mod (by unfold CompRoundStridedCfg.offProdLo CompRoundStridedCfg.offAcc CompRoundStridedCfg.offU0 CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA CompRoundStridedCfg.scratchWords; omega) h1 h2)
    (by right; unfold CompRoundStridedMem.prodLoPtr CompRoundStridedCfg.offProdLo CompRoundStridedCfg.offAcc CompRoundStridedCfg.offU0 CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA; omega) (fun r hr => hu2_cs r hr.toCalleeSaved.1 hr.toCalleeSaved.2)
  have hrun := (((GuardedRunsLe.of_exact (((((((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11)).thenDo ru1).thenDo
    (GuardedRunsLe.of_exact (((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6))).thenDo ru2
  have hmul_le : c.L_mul_lo * (13 + 19 * c.L_mul_lo) ≤ c.L_mul_lo * (13 + 21 * c.L_mul_lo) := Nat.mul_le_mul_left _ (by omega)
  exact ⟨u2, hrun.mono (by omega) (by omega), hpu2, hinv_u2,
    (hu2_cs .x24 (by decide) (by decide)).trans ((hu1_cs .x24 (by decide) (by decide)).trans hsi),
    (hu2_cs .x25 (by decide) (by decide)).trans ((hu1_cs .x25 (by decide) (by decide)).trans hsj),
    (hu2_cs .x26 (by decide) (by decide)).trans ((hu1_cs .x26 (by decide) (by decide)).trans hsl),
    (MemExcept.of_memOnlyIn hmem_u1 (fun _ h1 h2 => Or.inl ⟨h1, h2⟩)).trans
      (MemExcept.of_memOnlyIn hmem_u2 (fun _ h1 h2 => Or.inr ⟨h1, h2⟩)),
    hprodLo⟩

/-- One iteration of the strided inner MAC loop `acc += e_neg[l] * U_lo[l, j]` (`122..150 → 122`). -/
theorem crs_inner_mac_step {regions image base c m s0 st i j l}
    (ctx : CRSCtx regions image base c m s0) (inv : CRSInv c m s0 st)
    (hi : i < c.k) (hj : j < c.k) (hlj : l < j)
    (hpc : st.pc = pcAt (base + 122))
    (hsi : st.getReg .x24 = BitVec.ofNat 64 i)
    (hsj : st.getReg .x25 = BitVec.ofNat 64 j)
    (hsl : st.getReg .x26 = BitVec.ofNat 64 l)
    (hacc_fit : -(2 ^ (64 * c.L_acc - 1) : Int) ≤
                  getS st (m.accPtr c) c.L_acc + getS st (m.eNegEntry c l) c.L_mul_lo * getS s0 (m.uLoEntry c l j) c.L_mu_lo ∧
                getS st (m.accPtr c) c.L_acc + getS st (m.eNegEntry c l) c.L_mul_lo * getS s0 (m.uLoEntry c l j) c.L_mu_lo <
                  (2 ^ (64 * c.L_acc - 1) : Int)) :
    ∃ st' : State, GuardedRunsLe regions image st st' (crsAccStepCyc c) (crsAccStepCyc c) ∧
      st'.pc = pcAt (base + 122) ∧ CRSInv c m s0 st' ∧
      st'.getReg .x24 = BitVec.ofNat 64 i ∧ st'.getReg .x25 = BitVec.ofNat 64 j ∧
      st'.getReg .x26 = BitVec.ofNat 64 (l + 1) ∧
      MemExcept st st' (fun a =>
        InRange a (m.tmpBPtr c) (m.tmpBPtr c + 8 * c.L_mul_lo) ∨
        InRange a (m.accPtr c) (m.accPtr c + 8 * c.L_acc) ∨
        InRange a (m.prodLoPtr c) (m.prodLoPtr c + 8 * c.L_acc)) ∧
      getS st' (m.accPtr c) c.L_acc =
        getS st (m.accPtr c) c.L_acc + getS st (m.eNegEntry c l) c.L_mul_lo * getS s0 (m.uLoEntry c l j) c.L_mu_lo := by
  have hLb := ctx.hc.hL_bound; have hmlo := ctx.hc.L_mul_lo_pos
  have hllo := ctx.hc.L_mul_lo_lt; have hLacc := ctx.hc.L_acc_pos; have hLge := ctx.hc.hLacc_ge
  have hsw : 22 ≤ c.scratchWords := by unfold CompRoundStridedCfg.scratchWords; omega
  have hret_ok : ∀ k < 194, 0x1000 + 4 * (base + k) < 2 ^ 64 := fun k hk' => by
    have := ctx.hbase; omega
  obtain ⟨u2, ru2, hpu2, hinv_u2, hsi2, hsj2, hsl2, hmem_12, hprodLo⟩ :=
    crs_mac_sext_mul ctx inv hi hj hlj hpc hsi hsj hsl
  obtain ⟨c1, rc1, hpc1, hmc1, hx10_c1, hrc1⟩ := step_ld_off (i := 19) (fetch_sub ctx.sl_mac (k := 22) (by decide) rfl (by omega) hpu2) hpu2 ctx.hm.hscr.toRead (by omega) hinv_u2.hs1 (by decide) (by decide)
  obtain ⟨c2, rc2, hpc2, hmc2, hx11_c2, hrc2⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 23) (by decide) rfl (by omega) hpc1) hpc1 (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx12_c3, hrc3⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 24) (by decide) rfl (by omega) hpc2) hpc2 (by decide)
  obtain ⟨c4, rc4, hpc4, hmc4, hx13_c4, hrc4⟩ := step_ld_off (i := 7) (fetch_sub ctx.sl_mac (k := 25) (by decide) rfl (by omega) hpc3) hpc3 ctx.hm.hdesc (by decide) ((hrc3 .x8 (by decide)).trans ((hrc2 .x8 (by decide)).trans ((hrc1 .x8 (by decide)).trans hinv_u2.hs0))) (by decide) (by decide)
  obtain ⟨c5, rc5, hpc5, hmc5, hx1_c5, hrc5⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 26) (by decide) rfl (by omega) hpc4) hpc4 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmc5 : c5.mem = u2.mem := hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1)))
  have hc5_10 : c5.getReg .x10 = BitVec.ofNat 64 (m.prodLoPtr c) := (hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans (hx10_c1.trans hinv_u2.hptr_prodLo))))
  have hc5_11 : c5.getReg .x11 = BitVec.ofNat 64 (m.prodLoPtr c) := (hrc5 .x11 (by decide)).trans ((hrc4 .x11 (by decide)).trans ((hrc3 .x11 (by decide)).trans (hx11_c2.trans (hx10_c1.trans hinv_u2.hptr_prodLo))))
  have hc5_12 : c5.getReg .x12 = BitVec.ofNat 64 (2 * c.L_mul_lo) := by rw [hrc5 .x12 (by decide), hrc4 .x12 (by decide), hx12_c3, hrc2 .x23 (by decide), hrc1 .x23 (by decide), hinv_u2.hs7, slli1_eq_mul2' (by omega)]
  have hc5_13 : c5.getReg .x13 = BitVec.ofNat 64 c.L_acc := by rw [hrc5 .x13 (by decide), hx13_c4]; unfold rdW MachineState.getMem; rw [hmc3, hmc2, hmc1]; exact (hinv_u2.desc_rdW ctx (by decide)).trans ctx.hdesc.hLacc
  obtain ⟨u3, ru3, hpu3, hru3, hmu3, hprodExt⟩ :=
    biSignExt_spec ctx.sl_sext ctx.hm.prodLo_buf (BufOk.prefix ctx.hm.prodLo_buf.toRead (by omega)) (Or.inl rfl)
      (by omega) hLge (by omega) (hret_ok 145 (by decide)) hpc5 hx1_c5 hc5_10 hc5_11 hc5_12 hc5_13
  rw [(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc5]).trans hprodLo] at hprodExt
  have hu3_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u3.getReg r = u2.getReg r := fun r hcs hne1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru3 r hnt.1).trans ((hrc5 r hne1).trans ((hrc4 r hnt.2.2.2.2).trans ((hrc3 r hnt.2.2.2.1).trans ((hrc2 r hnt.2.2.1).trans (hrc1 r hnt.2.1)))))
  have hmem_u3 : MemOnlyIn u2 u3 (m.prodLoPtr c) (m.prodLoPtr c + 8 * c.L_acc) := (MemOnlyIn.of_mem_eq hmc5 _ _).trans hmu3
  have hinv_u3 : CRSInv c m s0 u3 := hinv_u2.preserve ctx hmem_u3
    (fun _ h1 h2 => crs_scr_sub_in_mod (by unfold CompRoundStridedCfg.offProdLo CompRoundStridedCfg.offAcc CompRoundStridedCfg.offU0 CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA CompRoundStridedCfg.scratchWords; omega) h1 h2)
    (by right; unfold CompRoundStridedMem.prodLoPtr CompRoundStridedCfg.offProdLo CompRoundStridedCfg.offAcc CompRoundStridedCfg.offU0 CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA; omega) (fun r hr => hu3_cs r hr.toCalleeSaved.1 hr.toCalleeSaved.2)
  obtain ⟨d1, rd1, hpd1, hmd1, hx10_d1, hrd1⟩ := step_ld_off (i := 18) (fetch_sub ctx.sl_mac (k := 27) (by decide) rfl (by omega) hpu3) hpu3 ctx.hm.hscr.toRead (by omega) hinv_u3.hs1 (by decide) (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, hx11_d2, hrd2⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 28) (by decide) rfl (by omega) hpd1) hpd1 (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, hx12_d3, hrd3⟩ := step_ld_off (i := 19) (fetch_sub ctx.sl_mac (k := 29) (by decide) rfl (by omega) hpd2) hpd2 ctx.hm.hscr.toRead (by omega) ((hrd2 .x9 (by decide)).trans ((hrd1 .x9 (by decide)).trans hinv_u3.hs1)) (by decide) (by decide)
  obtain ⟨d4, rd4, hpd4, hmd4, hx1_d4, hrd4⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 30) (by decide) rfl (by omega) hpd3) hpd3 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmd4 : d4.mem = u3.mem := hmd4.trans (hmd3.trans (hmd2.trans hmd1))
  have hd4_10 : d4.getReg .x10 = BitVec.ofNat 64 (m.accPtr c) := (hrd4 .x10 (by decide)).trans ((hrd3 .x10 (by decide)).trans ((hrd2 .x10 (by decide)).trans (hx10_d1.trans hinv_u3.hptr_acc)))
  have hd4_11 : d4.getReg .x11 = BitVec.ofNat 64 (m.accPtr c) := (hrd4 .x11 (by decide)).trans ((hrd3 .x11 (by decide)).trans (hx11_d2.trans (hx10_d1.trans hinv_u3.hptr_acc)))
  have hd4_12 : d4.getReg .x12 = BitVec.ofNat 64 (m.prodLoPtr c) := by rw [hrd4 .x12 (by decide), hx12_d3]; unfold rdW MachineState.getMem; rw [hmd2, hmd1]; exact hinv_u3.hptr_prodLo
  have hd4_13 : d4.getReg .x13 = BitVec.ofNat 64 c.L_acc := (hrd4 .x13 (by decide)).trans ((hrd3 .x13 (by decide)).trans ((hrd2 .x13 (by decide)).trans ((hrd1 .x13 (by decide)).trans ((hru3 .x13 (by decide)).trans hc5_13))))
  obtain ⟨u4, ru4, hpu4, hru4, hmu4, _, hadd_u4⟩ :=
    biAdd_spec ctx.sl_add ctx.hm.acc_buf ctx.hm.acc_buf.toRead ctx.hm.prodLo_buf.toRead (Or.inl rfl)
      (by right; left; unfold CompRoundStridedMem.accPtr CompRoundStridedMem.prodLoPtr CompRoundStridedCfg.offProdLo; omega)
      (by omega) (hret_ok 149 (by decide)) hpd4 hx1_d4 hd4_10 hd4_11 hd4_12 hd4_13
  have hacc_d4 : getS d4 (m.accPtr c) c.L_acc = getS st (m.accPtr c) c.L_acc := by
    refine getS_congr_ptr fun w hw => ?_
    have hlt64 : m.accPtr c + 8 * w < 2 ^ 64 := by have := ctx.hm.acc_buf.lt_pow64; omega
    rw [show rdW d4 (m.accPtr c + 8 * w) = rdW u3 (m.accPtr c + 8 * w) by unfold rdW MachineState.getMem; rw [hmd4],
        hmem_u3.rdW_eq hlt64 (by unfold CompRoundStridedMem.accPtr CompRoundStridedMem.prodLoPtr CompRoundStridedCfg.offProdLo; omega)]
    exact hmem_12.rdW_eq hlt64 (by
      intro h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
        dsimp only [CompRoundStridedMem.accPtr, CompRoundStridedMem.tmpBPtr, CompRoundStridedMem.prodLoPtr, CompRoundStridedCfg.offProdLo, CompRoundStridedCfg.offAcc, CompRoundStridedCfg.offU0, CompRoundStridedCfg.offProdHi] at * <;> omega)
  have hprod_d4 : getS d4 (m.prodLoPtr c) c.L_acc = getS st (m.eNegEntry c l) c.L_mul_lo * getS s0 (m.uLoEntry c l j) c.L_mu_lo :=
    (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd4]).trans hprodExt
  have hacc_u4 : getS u4 (m.accPtr c) c.L_acc =
      getS st (m.accPtr c) c.L_acc + getS st (m.eNegEntry c l) c.L_mul_lo * getS s0 (m.uLoEntry c l j) c.L_mu_lo := by
    have hs := biAdd_signed_of_unsigned hLacc hadd_u4 (by rw [hacc_d4, hprod_d4]; exact hacc_fit.1) (by rw [hacc_d4, hprod_d4]; exact hacc_fit.2)
    rw [hacc_d4, hprod_d4] at hs; exact hs
  have hu4_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u4.getReg r = u3.getReg r := fun r hcs hne1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru4 r hcs).trans ((hrd4 r hne1).trans ((hrd3 r hne.2.2).trans ((hrd2 r hne.2.1).trans (hrd1 r hne.1))))
  obtain ⟨e1, re1, hpe1, hme1, hx26_e1, hre1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 31) (by decide) rfl (by omega) hpu4) hpu4 (by decide)
      ((hu4_cs .x26 (by decide) (by decide)).trans ((hu3_cs .x26 (by decide) (by decide)).trans hsl2)) (by decide)
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ :=
    step_j_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 32) (by decide) rfl (by omega) hpe1) hpe1 (pcAt_jl base (by omega) (by decide) (by decide))
  have hmem_u4 : MemOnlyIn u3 sf (m.accPtr c) (m.accPtr c + 8 * c.L_acc) :=
    ((MemOnlyIn.of_mem_eq hmd4 _ _).trans hmu4).trans (MemOnlyIn.of_mem_eq (hmf.trans hme1) _ _)
  have hinv_sf : CRSInv c m s0 sf := hinv_u3.preserve ctx hmem_u4
    (fun _ h1 h2 => crs_scr_sub_in_mod (by unfold CompRoundStridedCfg.offAcc CompRoundStridedCfg.offU0 CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA CompRoundStridedCfg.scratchWords; omega) h1 h2)
    (by right; unfold CompRoundStridedMem.accPtr CompRoundStridedCfg.offAcc CompRoundStridedCfg.offU0 CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA; omega)
    (fun r hr => (hrf r).trans ((hre1 r (crs_ne_loop hr).2.2).trans (hu4_cs r hr.toCalleeSaved.1 hr.toCalleeSaved.2)))
  have hrun := ((((ru2.thenDo (GuardedRunsLe.of_exact ((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5))).thenDo ru3).thenDo
    (GuardedRunsLe.of_exact (((rd1.thenDo rd2).thenDo rd3).thenDo rd4))).thenDo ru4).thenDo (GuardedRunsLe.of_exact (re1.thenDo rsf))
  exact ⟨sf, hrun.mono (by unfold crsAccStepCyc; omega) (by unfold crsAccStepCyc; omega),
    hpf, hinv_sf,
    (hrf .x24).trans ((hre1 .x24 (by decide)).trans ((hu4_cs .x24 (by decide) (by decide)).trans ((hu3_cs .x24 (by decide) (by decide)).trans hsi2))),
    (hrf .x25).trans ((hre1 .x25 (by decide)).trans ((hu4_cs .x25 (by decide) (by decide)).trans ((hu3_cs .x25 (by decide) (by decide)).trans hsj2))),
    (hrf .x26).trans hx26_e1,
    ((hmem_12.mono fun _ h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inr h)).trans
      (MemExcept.of_memOnlyIn hmem_u3 (fun _ h1 h2 => Or.inr (Or.inr ⟨h1, h2⟩)))).trans
      (MemExcept.of_memOnlyIn hmem_u4 (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩))),
    (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hme1]).trans hacc_u4⟩

/-- Strided inner MAC loop `acc = ∑_{l=i}^{j-1} e_neg[l] * U_lo[l, j]` (`118..150 → 151`). -/
theorem crs_inner_mac {regions image base c m s0 st i j}
    (ctx : CRSCtx regions image base c m s0) (inv : CRSInv c m s0 st)
    (hi : i < c.k) (hj : j < c.k) (hij : i < j)
    (hpc : st.pc = pcAt (base + 118))
    (hsi : st.getReg .x24 = BitVec.ofNat 64 i)
    (hsj : st.getReg .x25 = BitVec.ofNat 64 j)
    (e_fn : Nat → Int)
    (he_mem : ∀ l, i ≤ l → l < j → getS st (m.eNegEntry c l) c.L_mul_lo = e_fn l)
    (hacc_fit : ∀ n, i ≤ n → n ≤ j →
      -(2 ^ (64 * c.L_acc - 1) : Int) ≤ (∑ l ∈ Finset.Ico i n, e_fn l * getS s0 (m.uLoEntry c l j) c.L_mu_lo) ∧
      (∑ l ∈ Finset.Ico i n, e_fn l * getS s0 (m.uLoEntry c l j) c.L_mu_lo) < (2 ^ (64 * c.L_acc - 1) : Int)) :
    ∃ st' : State,
      GuardedRunsLe regions image st st'
        (8 + 6 * c.L_acc + (j - i) * crsAccStepCyc c)
        (8 + 6 * c.L_acc + (j - i) * crsAccStepCyc c) ∧
      st'.pc = pcAt (base + 151) ∧ CRSInv c m s0 st' ∧
      st'.getReg .x24 = BitVec.ofNat 64 i ∧ st'.getReg .x25 = BitVec.ofNat 64 j ∧
      MemExcept st st' (fun a =>
        InRange a (m.tmpBPtr c) (m.tmpBPtr c + 8 * c.L_mul_lo) ∨
        InRange a (m.accPtr c) (m.accPtr c + 8 * c.L_acc) ∨
        InRange a (m.prodLoPtr c) (m.prodLoPtr c + 8 * c.L_acc)) ∧
      getS st' (m.accPtr c) c.L_acc =
        ∑ l ∈ Finset.Ico i j, e_fn l * getS s0 (m.uLoEntry c l j) c.L_mu_lo := by
  have hk := ctx.hc.hk_bound; have hLb := ctx.hc.hL_bound; have hLacc := ctx.hc.L_acc_pos
  have hsw : 22 ≤ c.scratchWords := by unfold CompRoundStridedCfg.scratchWords; omega
  have hret_ok : 0x1000 + 4 * (base + 121) < 2 ^ 64 := crs_ret_ok ctx (k := 121) (by decide)
  let ModL : Nat → Prop := fun a =>
    InRange a (m.tmpBPtr c) (m.tmpBPtr c + 8 * c.L_mul_lo) ∨
    InRange a (m.accPtr c) (m.accPtr c + 8 * c.L_acc) ∨
    InRange a (m.prodLoPtr c) (m.prodLoPtr c + 8 * c.L_acc)
  obtain ⟨z1, rz1, hpz1, hmz1, hx10_z1, hrz1⟩ := step_ld_off (i := 18) (fetch_sub ctx.sl_mac (k := 0) (by decide) rfl (by omega) hpc) hpc ctx.hm.hscr.toRead (by omega) inv.hs1 (by decide) (by decide)
  obtain ⟨z2, rz2, hpz2, hmz2, hx11_z2, hrz2⟩ := step_ld_off (i := 7) (fetch_sub ctx.sl_mac (k := 1) (by decide) rfl (by omega) hpz1) hpz1 ctx.hm.hdesc (by decide) ((hrz1 .x8 (by decide)).trans inv.hs0) (by decide) (by decide)
  obtain ⟨z3, rz3, hpz3, hmz3, hx1_z3, hrz3⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 2) (by decide) rfl (by omega) hpz2) hpz2 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmz3 : z3.mem = st.mem := hmz3.trans (hmz2.trans hmz1)
  have hz3_10 : z3.getReg .x10 = BitVec.ofNat 64 (m.accPtr c) := (hrz3 .x10 (by decide)).trans ((hrz2 .x10 (by decide)).trans (hx10_z1.trans inv.hptr_acc))
  have hz3_11 : z3.getReg .x11 = BitVec.ofNat 64 c.L_acc := by rw [hrz3 .x11 (by decide), hx11_z2]; unfold rdW MachineState.getMem; rw [hmz1]; exact (inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hLacc
  obtain ⟨u0, ru0, hpu0, hru0, hmu0, hgu0⟩ :=
    biZero_spec ctx.sl_zero ctx.hm.acc_buf (by omega) hret_ok hpz3 hx1_z3 hz3_10 hz3_11
  have hu0_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u0.getReg r = st.getReg r := fun r hcs hne1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru0 r hnt.1).trans ((hrz3 r hne1).trans ((hrz2 r hnt.2.2).trans (hrz1 r hnt.2.1)))
  have hmem_u0 : MemOnlyIn st u0 (m.accPtr c) (m.accPtr c + 8 * c.L_acc) := (MemOnlyIn.of_mem_eq hmz3 _ _).trans hmu0
  have hinv_u0 : CRSInv c m s0 u0 := inv.preserve ctx hmem_u0
    (fun _ h1 h2 => crs_scr_sub_in_mod (by unfold CompRoundStridedCfg.offAcc CompRoundStridedCfg.offU0 CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA CompRoundStridedCfg.scratchWords; omega) h1 h2)
    (by right; unfold CompRoundStridedMem.accPtr CompRoundStridedCfg.offAcc CompRoundStridedCfg.offU0 CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA; omega) (fun r hr => hu0_cs r hr.toCalleeSaved.1 hr.toCalleeSaved.2)
  obtain ⟨u1, ru1, hpu1, hmu1, hx26_u1, hru1⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 3) (by decide) rfl (by omega) hpu0) hpu0 (by decide)
  have hinv_u1 : CRSInv c m s0 u1 := hinv_u0.preserve_mem_eq hmu1 (fun r hr => hru1 r (crs_ne_loop hr).2.2)
  have hmem_init : MemExcept st u1 ModL :=
    (MemExcept.of_memOnlyIn hmem_u0 (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩))).trans (MemExcept.of_mem_eq hmu1 ModL)
  let Inv : Nat → State → Prop := fun d u =>
    u.pc = pcAt (base + 122) ∧ CRSInv c m s0 u ∧
    u.getReg .x24 = BitVec.ofNat 64 i ∧ u.getReg .x25 = BitVec.ofNat 64 j ∧
    u.getReg .x26 = BitVec.ofNat 64 (i + d) ∧
    (∀ l, i ≤ l → l < j → getS u (m.eNegEntry c l) c.L_mul_lo = e_fn l) ∧
    getS u (m.accPtr c) c.L_acc = ∑ l ∈ Finset.Ico i (i + d), e_fn l * getS s0 (m.uLoEntry c l j) c.L_mu_lo
  have hinit : Inv 0 u1 := ⟨hpu1, hinv_u1,
    (hru1 .x24 (by decide)).trans ((hu0_cs .x24 (by decide) (by decide)).trans hsi),
    (hru1 .x25 (by decide)).trans ((hu0_cs .x25 (by decide) (by decide)).trans hsj),
    by rw [Nat.add_zero, hx26_u1, hu0_cs .x24 (by decide) (by decide), hsi],
    fun l hl1 hl2 => by
      have hlk : l < c.k := by omega
      have he_le : c.offENeg + l * c.L_mul_lo + c.L_mul_lo ≤ c.offTmpA := by
        have : (l + 1) * c.L_mul_lo ≤ c.k * c.L_mul_lo := Nat.mul_le_mul_right c.L_mul_lo hlk
        rw [Nat.succ_mul] at this; unfold CompRoundStridedCfg.offENeg CompRoundStridedCfg.offTmpA; omega
      exact (getS_congr_ptr fun w hw => hmem_init.rdW_eq (by have := (ctx.hm.eNegEntry_buf hlk).lt_pow64; omega) (by
        intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          dsimp only [CompRoundStridedMem.eNegEntry, CompRoundStridedMem.tmpBPtr, CompRoundStridedMem.accPtr, CompRoundStridedMem.prodLoPtr, CompRoundStridedCfg.offProdLo, CompRoundStridedCfg.offAcc, CompRoundStridedCfg.offU0, CompRoundStridedCfg.offProdHi, CompRoundStridedCfg.offTmpB] at * <;> omega)).trans (he_mem l hl1 hl2),
    by rw [Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
       have hgu : getU u1 (m.accPtr c) c.L_acc = 0 := (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmu1]).trans hgu0
       exact getS_eq_val_of_getU hLacc (neg_nonpos.mpr (by positivity)) (by positivity) (by rw [hgu]; rfl)⟩
  have hstep : ∀ d u, d < j - i → Inv d u →
      ∃ u', GuardedRunsLe regions image u u' (crsAccStepCyc c) (crsAccStepCyc c) ∧
        MemExcept u u' ModL ∧ Inv (d + 1) u' := by
    intro d u hd ⟨hpc_d, hinv_d, hsi_d, hsj_d, hsl_d, he_d, hacc_d⟩
    have hsum_step : (∑ l ∈ Finset.Ico i (i + d), e_fn l * getS s0 (m.uLoEntry c l j) c.L_mu_lo) +
        e_fn (i + d) * getS s0 (m.uLoEntry c (i + d) j) c.L_mu_lo =
        ∑ l ∈ Finset.Ico i (i + d + 1), e_fn l * getS s0 (m.uLoEntry c l j) c.L_mu_lo :=
      (Finset.sum_Ico_succ_top (by omega) _).symm
    obtain ⟨u', ru', hpc', hinv', hsi', hsj', hsl', hmem', hacc'⟩ :=
      crs_inner_mac_step ctx hinv_d hi hj (by omega) hpc_d hsi_d hsj_d hsl_d
        (by rw [hacc_d, he_d (i + d) (by omega) (by omega), hsum_step]; exact hacc_fit (i + d + 1) (by omega) (by omega))
    refine ⟨u', ru', hmem', hpc', hinv', hsi', hsj', by rw [hsl', Nat.add_assoc], fun l hl1 hl2 => ?_, ?_⟩
    · have hlk : l < c.k := by omega
      have he_le : c.offENeg + l * c.L_mul_lo + c.L_mul_lo ≤ c.offTmpA := by
        have : (l + 1) * c.L_mul_lo ≤ c.k * c.L_mul_lo := Nat.mul_le_mul_right c.L_mul_lo hlk
        rw [Nat.succ_mul] at this; unfold CompRoundStridedCfg.offENeg CompRoundStridedCfg.offTmpA; omega
      exact (getS_congr_ptr fun w hw => hmem'.rdW_eq (by have := (ctx.hm.eNegEntry_buf hlk).lt_pow64; omega) (by
        intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          dsimp only [CompRoundStridedMem.eNegEntry, CompRoundStridedMem.tmpBPtr, CompRoundStridedMem.accPtr, CompRoundStridedMem.prodLoPtr, CompRoundStridedCfg.offProdLo, CompRoundStridedCfg.offAcc, CompRoundStridedCfg.offU0, CompRoundStridedCfg.offProdHi, CompRoundStridedCfg.offTmpB] at * <;> omega)).trans (he_d l hl1 hl2)
    · rw [hacc', hacc_d, he_d (i + d) (by omega) (by omega), hsum_step, Nat.add_assoc]
  obtain ⟨u2, rloop, hmloop, hpc2, hinv2, hsi2, hsj2, hsl2, _, hacc2⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemExcept a b ModL) (fun u => MemExcept.refl u ModL)
      (fun _ _ _ => MemExcept.trans) (j - i) hstep hinit
  have hge : (u2.getReg .x25).toNat ≤ (u2.getReg .x26).toNat := by
    rw [hsl2, hsj2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_mac (k := 4) (by decide) rfl (by omega) hpc2) hpc2 hge
      (pcAt_br base (by omega) (by decide) (by decide))
  have hrun := ((((GuardedRunsLe.of_exact ((rz1.thenDo rz2).thenDo rz3)).thenDo ru0).thenDo
    (GuardedRunsLe.of_exact ru1)).thenDo rloop).thenDo (GuardedRunsLe.of_exact rsf)
  exact ⟨sf, hrun.mono (by omega) (by omega), hpf, hinv2.preserve_mem_eq hmf (fun r _ => hrf r),
    (hrf .x24).trans hsi2, (hrf .x25).trans hsj2,
    (hmem_init.trans hmloop).trans (MemExcept.of_mem_eq hmf ModL),
    by rw [(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]).trans hacc2,
           show i + (j - i) = j by omega]⟩

/-- Part 1 of combine/split: `corr = roundShift(acc, w_lo, L_u0)` and `u_cur = u0 - corr` (`151..159 → 160`). -/
private theorem crs_corr_sub {regions image base c m s0 st i j}
    (ctx : CRSCtx regions image base c m s0) (inv : CRSInv c m s0 st)
    (hpc : st.pc = pcAt (base + 151))
    (hsi : st.getReg .x24 = BitVec.ofNat 64 i) (hsj : st.getReg .x25 = BitVec.ofNat 64 j)
    (u0_val acc_val : Int)
    (hu0_mem : getS st (m.u0Ptr c) c.L_u0 = u0_val)
    (hacc_mem : getS st (m.accPtr c) c.L_acc = acc_val)
    (hfit_corr : -(2 ^ (64 * c.L_u0 - 1) : Int) ≤ roundShiftWords acc_val c.w_lo ∧
                 roundShiftWords acc_val c.w_lo < (2 ^ (64 * c.L_u0 - 1) : Int))
    (hfit_ucur : -(2 ^ (64 * c.L_u0 - 1) : Int) ≤ u0_val - roundShiftWords acc_val c.w_lo ∧
                 u0_val - roundShiftWords acc_val c.w_lo < (2 ^ (64 * c.L_u0 - 1) : Int)) :
    ∃ u2 : State,
      GuardedRunsLe regions image st u2 ((12 + 10 * c.L_u0) + (5 + 15 * c.L_u0) + 10)
        ((12 + 10 * c.L_u0) + (5 + 15 * c.L_u0) + 10) ∧
      u2.pc = pcAt (base + 160) ∧ CRSInv c m s0 u2 ∧
      u2.getReg .x24 = BitVec.ofNat 64 i ∧ u2.getReg .x25 = BitVec.ofNat 64 j ∧
      MemOnlyIn st u2 (m.corrPtr c) (m.uCurPtr c + 8 * c.L_u0) ∧
      getS u2 (m.uCurPtr c) c.L_u0 = u0_val - roundShiftWords acc_val c.w_lo := by
  have hLb := ctx.hc.hL_bound; have hLu0 := ctx.hc.L_u0_pos; have hLu0_eq := c.L_u0_eq
  have hsw : 22 ≤ c.scratchWords := by unfold CompRoundStridedCfg.scratchWords; omega
  have hret_ok : ∀ k < 194, 0x1000 + 4 * (base + k) < 2 ^ 64 := fun k hk' => by
    have := ctx.hbase; omega
  obtain ⟨a1, ra1, hpa1, hma1, hx10_a1, hra1⟩ := step_ld_off (i := 20) (fetch_sub ctx.sl_comb (k := 0) (by decide) rfl (by omega) hpc) hpc ctx.hm.hscr.toRead (by omega) inv.hs1 (by decide) (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx11_a2, hra2⟩ := step_ld_off (i := 18) (fetch_sub ctx.sl_comb (k := 1) (by decide) rfl (by omega) hpa1) hpa1 ctx.hm.hscr.toRead (by omega) ((hra1 .x9 (by decide)).trans inv.hs1) (by decide) (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx12_a3, hra3⟩ := step_ld_off (i := 6) (fetch_sub ctx.sl_comb (k := 2) (by decide) rfl (by omega) hpa2) hpa2 ctx.hm.hdesc (by decide) ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans inv.hs0)) (by decide) (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx13_a4, hra4⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 3) (by decide) rfl (by omega) hpa3) hpa3 (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx1_a5, hra5⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 4) (by decide) rfl (by omega) hpa4) hpa4 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hma5 : a5.mem = st.mem := hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))
  have ha5_10 : a5.getReg .x10 = BitVec.ofNat 64 (m.corrPtr c) := (hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans (hx10_a1.trans inv.hptr_corr))))
  have ha5_11 : a5.getReg .x11 = BitVec.ofNat 64 (m.accPtr c) := by rw [hra5 .x11 (by decide), hra4 .x11 (by decide), hra3 .x11 (by decide), hx11_a2]; unfold rdW MachineState.getMem; rw [hma1]; exact inv.hptr_acc
  have ha5_12 : a5.getReg .x12 = BitVec.ofNat 64 c.w_lo := by rw [hra5 .x12 (by decide), hra4 .x12 (by decide), hx12_a3]; unfold rdW MachineState.getMem; rw [hma2, hma1]; exact (inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hwlo
  have ha5_13 : a5.getReg .x13 = BitVec.ofNat 64 c.L_u0 := (hra5 .x13 (by decide)).trans (hx13_a4.trans ((hra3 .x21 (by decide)).trans ((hra2 .x21 (by decide)).trans ((hra1 .x21 (by decide)).trans inv.hs5))))
  have hacc_a5 : getS a5 (m.accPtr c) c.L_acc = acc_val := (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hma5]).trans hacc_mem
  obtain ⟨u1, ru1, hpu1, hru1, hmu1, hcorr_u1⟩ :=
    biRoundShiftWords_spec ctx.sl_rsh ctx.hm.corr_buf ctx.hm.acc_buf.toRead
      (by right; unfold CompRoundStridedMem.corrPtr CompRoundStridedMem.accPtr CompRoundStridedCfg.offCorr CompRoundStridedCfg.offProdLo; omega)
      hLu0 ctx.hc.hwlo_fit (by omega) (by rw [hacc_a5]; exact hfit_corr.1) (by rw [hacc_a5]; exact hfit_corr.2)
      (hret_ok 156 (by decide)) hpa5 hx1_a5 ha5_10 ha5_11 ha5_12 ha5_13
  rw [hacc_a5] at hcorr_u1
  have hu1_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u1.getReg r = st.getReg r := fun r hcs hne1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru1 r hnt.1).trans ((hra5 r hne1).trans ((hra4 r hnt.2.2.2.2).trans ((hra3 r hnt.2.2.2.1).trans ((hra2 r hnt.2.2.1).trans (hra1 r hnt.2.1)))))
  have hmem_u1 : MemOnlyIn st u1 (m.corrPtr c) (m.corrPtr c + 8 * c.L_u0) := (MemOnlyIn.of_mem_eq hma5 _ _).trans hmu1
  have hinv_u1 : CRSInv c m s0 u1 := inv.preserve ctx hmem_u1
    (fun _ h1 h2 => crs_scr_sub_in_mod (by unfold CompRoundStridedCfg.offCorr CompRoundStridedCfg.offProdLo CompRoundStridedCfg.offAcc CompRoundStridedCfg.offU0 CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA CompRoundStridedCfg.scratchWords; omega) h1 h2)
    (by right; unfold CompRoundStridedMem.corrPtr CompRoundStridedCfg.offCorr CompRoundStridedCfg.offProdLo CompRoundStridedCfg.offAcc CompRoundStridedCfg.offU0 CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA; omega) (fun r hr => hu1_cs r hr.toCalleeSaved.1 hr.toCalleeSaved.2)
  obtain ⟨b1, rb1, hpb1, hmb1, hx10_b1, hrb1⟩ := step_ld_off (i := 21) (fetch_sub ctx.sl_comb (k := 5) (by decide) rfl (by omega) hpu1) hpu1 ctx.hm.hscr.toRead (by omega) hinv_u1.hs1 (by decide) (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, hx11_b2, hrb2⟩ := step_ld_off (i := 17) (fetch_sub ctx.sl_comb (k := 6) (by decide) rfl (by omega) hpb1) hpb1 ctx.hm.hscr.toRead (by omega) ((hrb1 .x9 (by decide)).trans hinv_u1.hs1) (by decide) (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx12_b3, hrb3⟩ := step_ld_off (i := 20) (fetch_sub ctx.sl_comb (k := 7) (by decide) rfl (by omega) hpb2) hpb2 ctx.hm.hscr.toRead (by omega) ((hrb2 .x9 (by decide)).trans ((hrb1 .x9 (by decide)).trans hinv_u1.hs1)) (by decide) (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx1_b4, hrb4⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 8) (by decide) rfl (by omega) hpb3) hpb3 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmb4 : b4.mem = u1.mem := hmb4.trans (hmb3.trans (hmb2.trans hmb1))
  have hb4_10 : b4.getReg .x10 = BitVec.ofNat 64 (m.uCurPtr c) := (hrb4 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans (hx10_b1.trans hinv_u1.hptr_uCur)))
  have hb4_11 : b4.getReg .x11 = BitVec.ofNat 64 (m.u0Ptr c) := by rw [hrb4 .x11 (by decide), hrb3 .x11 (by decide), hx11_b2]; unfold rdW MachineState.getMem; rw [hmb1]; exact hinv_u1.hptr_u0
  have hb4_12 : b4.getReg .x12 = BitVec.ofNat 64 (m.corrPtr c) := by rw [hrb4 .x12 (by decide), hx12_b3]; unfold rdW MachineState.getMem; rw [hmb2, hmb1]; exact hinv_u1.hptr_corr
  have hb4_13 : b4.getReg .x13 = BitVec.ofNat 64 c.L_u0 := (hrb4 .x13 (by decide)).trans ((hrb3 .x13 (by decide)).trans ((hrb2 .x13 (by decide)).trans ((hrb1 .x13 (by decide)).trans ((hru1 .x13 (by decide)).trans ha5_13))))
  obtain ⟨u2, ru2, hpu2, hru2, hmu2, _, hsub_u2⟩ :=
    biSub_spec ctx.sl_sub ctx.hm.uCur_buf ctx.hm.u0_buf.toRead ctx.hm.corr_buf.toRead
      (by right; right; unfold CompRoundStridedMem.uCurPtr CompRoundStridedMem.u0Ptr CompRoundStridedCfg.offUCur CompRoundStridedCfg.offCorr CompRoundStridedCfg.offProdLo CompRoundStridedCfg.offAcc; omega)
      (by right; right; unfold CompRoundStridedMem.uCurPtr CompRoundStridedMem.corrPtr CompRoundStridedCfg.offUCur; omega)
      (by omega) (hret_ok 160 (by decide)) hpb4 hx1_b4 hb4_10 hb4_11 hb4_12 hb4_13
  have hu0_b4 : getS b4 (m.u0Ptr c) c.L_u0 = u0_val :=
    ((getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb4]).trans
      (getS_congr_ptr fun w hw => hmem_u1.rdW_eq (by have := ctx.hm.u0_buf.lt_pow64; omega) (by unfold CompRoundStridedMem.u0Ptr CompRoundStridedMem.corrPtr CompRoundStridedCfg.offCorr CompRoundStridedCfg.offProdLo CompRoundStridedCfg.offAcc; omega))).trans hu0_mem
  have hcorr_b4 : getS b4 (m.corrPtr c) c.L_u0 = roundShiftWords acc_val c.w_lo :=
    (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb4]).trans hcorr_u1
  have hucur_u2 : getS u2 (m.uCurPtr c) c.L_u0 = u0_val - roundShiftWords acc_val c.w_lo := by
    have hs := biSub_signed_of_unsigned hLu0 hsub_u2 (by rw [hu0_b4, hcorr_b4]; exact hfit_ucur.1) (by rw [hu0_b4, hcorr_b4]; exact hfit_ucur.2)
    rw [hu0_b4, hcorr_b4] at hs; exact hs
  have hu2_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hcs hne1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru2 r hcs).trans ((hrb4 r hne1).trans ((hrb3 r hne.2.2).trans ((hrb2 r hne.2.1).trans (hrb1 r hne.1))))
  have hmem_u2 : MemOnlyIn u1 u2 (m.uCurPtr c) (m.uCurPtr c + 8 * c.L_u0) := (MemOnlyIn.of_mem_eq hmb4 _ _).trans hmu2
  have hinv_u2 : CRSInv c m s0 u2 := hinv_u1.preserve ctx hmem_u2
    (fun _ h1 h2 => crs_scr_sub_in_mod (by rw [c.offUCur_add_eq]) h1 h2)
    (by right; unfold CompRoundStridedMem.uCurPtr CompRoundStridedCfg.offUCur CompRoundStridedCfg.offCorr CompRoundStridedCfg.offProdLo CompRoundStridedCfg.offAcc CompRoundStridedCfg.offU0 CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA; omega) (fun r hr => hu2_cs r hr.toCalleeSaved.1 hr.toCalleeSaved.2)
  have hrun := (((GuardedRunsLe.of_exact ((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5)).thenDo ru1).thenDo
    (GuardedRunsLe.of_exact (((rb1.thenDo rb2).thenDo rb3).thenDo rb4))).thenDo ru2
  exact ⟨u2, hrun.mono (by omega) (by omega), hpu2, hinv_u2,
    (hu2_cs .x24 (by decide) (by decide)).trans ((hu1_cs .x24 (by decide) (by decide)).trans hsi),
    (hu2_cs .x25 (by decide) (by decide)).trans ((hu1_cs .x25 (by decide) (by decide)).trans hsj),
    (hmem_u1.mono le_rfl (by unfold CompRoundStridedMem.corrPtr CompRoundStridedMem.uCurPtr CompRoundStridedCfg.offUCur; omega)).trans
      (hmem_u2.mono (by unfold CompRoundStridedMem.corrPtr CompRoundStridedMem.uCurPtr CompRoundStridedCfg.offUCur; omega) le_rfl),
    hucur_u2⟩

/-- Combine & round-split `corr`, `u_cur = u0 - corr`, `Z[i,j]`, `e_neg[j]`, `j++`, goto 90 (`151..176 → 90`). -/
theorem crs_combine_split {regions image base c m s0 st i j}
    (ctx : CRSCtx regions image base c m s0) (inv : CRSInv c m s0 st)
    (hi : i < c.k) (hj : j < c.k) (hpc : st.pc = pcAt (base + 151))
    (hsi : st.getReg .x24 = BitVec.ofNat 64 i) (hsj : st.getReg .x25 = BitVec.ofNat 64 j)
    (u0_val acc_val : Int)
    (hu0_mem : getS st (m.u0Ptr c) c.L_u0 = u0_val)
    (hacc_mem : getS st (m.accPtr c) c.L_acc = acc_val)
    (hfit_corr : -(2 ^ (64 * c.L_u0 - 1) : Int) ≤ roundShiftWords acc_val c.w_lo ∧
                 roundShiftWords acc_val c.w_lo < (2 ^ (64 * c.L_u0 - 1) : Int))
    (hfit_u : -(2 ^ (64 * c.L_u0 - 1) : Int) ≤ u0_val - roundShiftWords acc_val c.w_lo ∧
              u0_val - roundShiftWords acc_val c.w_lo < (2 ^ (64 * c.L_u0 - 1) : Int) ∧
              -(2 ^ (64 * c.L_Z - 1) : Int) ≤ roundShiftWords (u0_val - roundShiftWords acc_val c.w_lo) c.L_res ∧
              roundShiftWords (u0_val - roundShiftWords acc_val c.w_lo) c.L_res < (2 ^ (64 * c.L_Z - 1) : Int)) :
    let u_ij := u0_val - roundShiftWords acc_val c.w_lo
    ∃ sf : State,
      GuardedRunsLe regions image st sf
        ((12 + 10 * c.L_u0) + (5 + 15 * c.L_u0) + (12 + 10 * c.L_Z) +
         (5 + 8 * c.L_res + 6 * (c.L_mul_lo - c.L_res)) + 30)
        ((12 + 10 * c.L_u0) + (5 + 15 * c.L_u0) + (12 + 10 * c.L_Z) +
         (5 + 8 * c.L_res + 6 * (c.L_mul_lo - c.L_res)) + 33) ∧
      sf.pc = pcAt (base + 90) ∧ CRSInv c m s0 sf ∧
      sf.getReg .x24 = BitVec.ofNat 64 i ∧ sf.getReg .x25 = BitVec.ofNat 64 (j + 1) ∧
      MemExcept st sf (fun a =>
        InRange a (m.corrPtr c) (m.uCurPtr c + 8 * c.L_u0) ∨
        InRange a (m.zEntry c i j) (m.zEntry c i j + 8 * c.L_Z) ∨
        InRange a (m.eNegEntry c j) (m.eNegEntry c j + 8 * c.L_mul_lo)) ∧
      getS sf (m.zEntry c i j) c.L_Z = roundShiftWords u_ij c.L_res ∧
      getS sf (m.eNegEntry c j) c.L_mul_lo = roundSplitENeg u_ij c.L_res := by
  dsimp only
  set u_ij := u0_val - roundShiftWords acc_val c.w_lo
  have hk := ctx.hc.hk_bound; have hLb := ctx.hc.hL_bound
  have hLZ := ctx.hc.hLZ_pos; have hLres := ctx.hc.hLres_pos; have hllo := ctx.hc.L_mul_lo_lt
  have hLu0_eq := c.L_u0_eq; have hLmlo_eq := c.L_mul_lo_eq
  have hsw : 22 ≤ c.scratchWords := by unfold CompRoundStridedCfg.scratchWords; omega
  have hret_ok : ∀ k < 194, 0x1000 + 4 * (base + k) < 2 ^ 64 := fun k hk' => by
    have := ctx.hbase; omega
  obtain ⟨u2, ru2, hpu2, hinv_u2, hsi2, hsj2, hmem_12, hucur_u2⟩ :=
    crs_corr_sub ctx inv hpc hsi hsj u0_val acc_val hu0_mem hacc_mem hfit_corr ⟨hfit_u.1, hfit_u.2.1⟩
  obtain ⟨c1, rc1, hpc1, hmc1, hx5_c1, hrc1⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 9) (by decide) rfl (by omega) hpu2) hpu2 (by decide)
  obtain ⟨c2, rc2, hpc2, hmc2, hx5_c2, hrc2⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 10) (by decide) rfl (by omega) hpc1) hpc1 (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx5_c3, hrc3⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 11) (by decide) rfl (by omega) hpc2) hpc2 (by decide)
  obtain ⟨c4, rc4, hpc4, hmc4, hx5_c4, hrc4⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 12) (by decide) rfl (by omega) hpc3) hpc3 (by decide)
  have hc4_cs : ∀ r, IsCalleeSaved r → c4.getReg r = u2.getReg r := fun r hcs => by
    have hne : r ≠ .x5 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrc4 r hne).trans ((hrc3 r hne).trans ((hrc2 r hne).trans (hrc1 r hne)))
  obtain ⟨c5, rc5, hpc5, hmc5, hx6_c5, hrc5⟩ := step_ld_off (i := 11) (fetch_sub ctx.sl_comb (k := 13) (by decide) rfl (by omega) hpc4) hpc4 ctx.hm.hdesc (by decide) ((hc4_cs .x8 (by decide)).trans hinv_u2.hs0) (by decide) (by decide)
  obtain ⟨c6, rc6, hpc6, hmc6, hx10_c6, hrc6⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 14) (by decide) rfl (by omega) hpc5) hpc5 (by decide)
  obtain ⟨c7, rc7, hpc7, hmc7, hx11_c7, hrc7⟩ := step_ld_off (i := 21) (fetch_sub ctx.sl_comb (k := 15) (by decide) rfl (by omega) hpc6) hpc6 ctx.hm.hscr.toRead (by omega) ((hrc6 .x9 (by decide)).trans ((hrc5 .x9 (by decide)).trans ((hc4_cs .x9 (by decide)).trans hinv_u2.hs1))) (by decide) (by decide)
  obtain ⟨c8, rc8, hpc8, hmc8, hx12_c8, hrc8⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 16) (by decide) rfl (by omega) hpc7) hpc7 (by decide)
  obtain ⟨c9, rc9, hpc9, hmc9, hx13_c9, hrc9⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 17) (by decide) rfl (by omega) hpc8) hpc8 (by decide)
  obtain ⟨c10, rc10, hpc10, hmc10, hx1_c10, hrc10⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 18) (by decide) rfl (by omega) hpc9) hpc9 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmc10 : c10.mem = u2.mem := hmc10.trans (hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))))))
  have hc10_10 : c10.getReg .x10 = BitVec.ofNat 64 (m.zEntry c i j) := by
    have hil : (i * c.k + j) * c.L_Z < 2 ^ 56 := by
      have h1 : i * c.k + j < 2 ^ 33 := by have := Nat.mul_le_mul (show i ≤ 2 ^ 16 by omega) hk; omega
      have := Nat.mul_le_mul h1.le (show c.L_Z ≤ 2 ^ 20 by omega); omega
    rw [hrc10 .x10 (by decide), hrc9 .x10 (by decide), hrc8 .x10 (by decide), hrc7 .x10 (by decide), hx10_c6, hx6_c5,
        show rdW c4 (m.desc_ptr + 8 * 11) = rdW u2 (m.desc_ptr + 8 * 11) by unfold rdW MachineState.getMem; rw [hmc4, hmc3, hmc2, hmc1],
        (hinv_u2.desc_rdW ctx (by decide)).trans ctx.hdesc.hz_ptr,
        hrc5 .x5 (by decide), hx5_c4, hx5_c3, hx5_c2, hx5_c1, hsi2, hinv_u2.hs2,
        hrc1 .x25 (by decide), hsj2, hrc2 .x19 (by decide), hrc1 .x19 (by decide), hinv_u2.hs3,
        bv64_mul_nat, bv64_add, bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]
  have hc10_11 : c10.getReg .x11 = BitVec.ofNat 64 (m.uCurPtr c) := by
    rw [hrc10 .x11 (by decide), hrc9 .x11 (by decide), hrc8 .x11 (by decide), hx11_c7]
    unfold rdW MachineState.getMem; rw [hmc6, hmc5, hmc4, hmc3, hmc2, hmc1]; exact hinv_u2.hptr_uCur
  have hc10_12 : c10.getReg .x12 = BitVec.ofNat 64 c.L_res :=
    (hrc10 .x12 (by decide)).trans ((hrc9 .x12 (by decide)).trans (hx12_c8.trans ((hrc7 .x20 (by decide)).trans ((hrc6 .x20 (by decide)).trans ((hrc5 .x20 (by decide)).trans ((hc4_cs .x20 (by decide)).trans hinv_u2.hs4))))))
  have hc10_13 : c10.getReg .x13 = BitVec.ofNat 64 c.L_Z :=
    (hrc10 .x13 (by decide)).trans (hx13_c9.trans ((hrc8 .x19 (by decide)).trans ((hrc7 .x19 (by decide)).trans ((hrc6 .x19 (by decide)).trans ((hrc5 .x19 (by decide)).trans ((hc4_cs .x19 (by decide)).trans hinv_u2.hs3))))))
  have huc_c10 : getS c10 (m.uCurPtr c) c.L_u0 = u_ij := (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc10]).trans hucur_u2
  have hdisj_zuc : m.zEntry c i j + 8 * c.L_Z ≤ m.uCurPtr c ∨ m.uCurPtr c + 8 * c.L_u0 ≤ m.zEntry c i j := by
    have hz1 : (i * c.k + j + 1) * c.L_Z ≤ c.k * c.k * c.L_Z := by
      have : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi; rw [Nat.succ_mul] at this
      exact Nat.mul_le_mul_right c.L_Z (by omega)
    rw [Nat.succ_mul] at hz1; have huc := c.offUCur_add_eq
    rcases ctx.hm.hdisj_zscr with h | h <;> [left; right] <;> unfold CompRoundStridedMem.zEntry CompRoundStridedMem.uCurPtr at * <;> omega
  obtain ⟨u3, ru3, hpu3, hru3, hmu3, hZ_u3⟩ :=
    biRoundShiftWords_spec ctx.sl_rsh (ctx.hm.zEntry_buf hi hj) ctx.hm.uCur_buf.toRead hdisj_zuc hLZ
      (by omega) (by omega)
      (by rw [huc_c10]; exact hfit_u.2.2.1) (by rw [huc_c10]; exact hfit_u.2.2.2)
      (hret_ok 170 (by decide)) hpc10 hx1_c10 hc10_10 hc10_11 hc10_12 hc10_13
  rw [huc_c10] at hZ_u3
  have hu3_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u3.getReg r = u2.getReg r := fun r hcs hne1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru3 r hnt.1).trans ((hrc10 r hne1).trans ((hrc9 r hnt.2.2.2.2).trans ((hrc8 r hnt.2.2.2.1).trans
      ((hrc7 r hnt.2.2.1).trans ((hrc6 r hnt.2.1).trans ((hrc5 r hnt.1.2.1).trans (hc4_cs r hcs)))))))
  have hmem_u3 : MemOnlyIn u2 u3 (m.zEntry c i j) (m.zEntry c i j + 8 * c.L_Z) := (MemOnlyIn.of_mem_eq hmc10 _ _).trans hmu3
  have hinv_u3 : CRSInv c m s0 u3 := hinv_u2.preserve ctx hmem_u3 (fun _ h1 h2 => crs_zEntry_in_mod hi hj h1 h2) (crs_zEntry_nohdr ctx.hm hi hj) (fun r hr => hu3_cs r hr.toCalleeSaved.1 hr.toCalleeSaved.2)
  obtain ⟨d1, rd1, hpd1, hmd1, hx5_d1, hrd1⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 19) (by decide) rfl (by omega) hpu3) hpu3 (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, hx5_d2, hrd2⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 20) (by decide) rfl (by omega) hpd1) hpd1 (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, hx10_d3, hrd3⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 21) (by decide) rfl (by omega) hpd2) hpd2 (by decide)
  obtain ⟨d4, rd4, hpd4, hmd4, hx13_d4, hrd4⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 22) (by decide) rfl (by omega) hpd3) hpd3 (by decide)
  obtain ⟨d5, rd5, hpd5, hmd5, hx1_d5, hrd5⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 23) (by decide) rfl (by omega) hpd4) hpd4 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmd5 : d5.mem = u3.mem := hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1)))
  have hd5_10 : d5.getReg .x10 = BitVec.ofNat 64 (m.eNegEntry c j) := by
    have hil : j * c.L_mul_lo < 2 ^ 40 := by have := Nat.mul_le_mul (show j ≤ 2 ^ 16 by omega) hllo.le; omega
    rw [hrd5 .x10 (by decide), hrd4 .x10 (by decide), hx10_d3, hrd2 .x27 (by decide), hrd1 .x27 (by decide), hinv_u3.hs11,
        hx5_d2, hx5_d1, hu3_cs .x25 (by decide) (by decide), hsj2, hinv_u3.hs7, bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]
    congr 1; unfold CompRoundStridedMem.eNegEntry; omega
  have hd5_11 : d5.getReg .x11 = BitVec.ofNat 64 (m.uCurPtr c) := (hrd5 .x11 (by decide)).trans ((hrd4 .x11 (by decide)).trans ((hrd3 .x11 (by decide)).trans ((hrd2 .x11 (by decide)).trans ((hrd1 .x11 (by decide)).trans ((hru3 .x11 (by decide)).trans hc10_11)))))
  have hd5_12 : d5.getReg .x12 = BitVec.ofNat 64 c.L_res := (hrd5 .x12 (by decide)).trans ((hrd4 .x12 (by decide)).trans ((hrd3 .x12 (by decide)).trans ((hrd2 .x12 (by decide)).trans ((hrd1 .x12 (by decide)).trans ((hru3 .x12 (by decide)).trans hc10_12)))))
  have hd5_13 : d5.getReg .x13 = BitVec.ofNat 64 c.L_mul_lo := (hrd5 .x13 (by decide)).trans (hx13_d4.trans ((hrd3 .x23 (by decide)).trans ((hrd2 .x23 (by decide)).trans ((hrd1 .x23 (by decide)).trans hinv_u3.hs7))))
  have he_lt_ucur : m.eNegEntry c j + 8 * c.L_mul_lo ≤ m.uCurPtr c := by
    have : (j + 1) * c.L_mul_lo ≤ c.k * c.L_mul_lo := Nat.mul_le_mul_right c.L_mul_lo hj; rw [Nat.succ_mul] at this
    unfold CompRoundStridedMem.eNegEntry CompRoundStridedMem.uCurPtr CompRoundStridedCfg.offENeg CompRoundStridedCfg.offUCur CompRoundStridedCfg.offCorr CompRoundStridedCfg.offProdLo CompRoundStridedCfg.offAcc CompRoundStridedCfg.offU0 CompRoundStridedCfg.offProdHi CompRoundStridedCfg.offTmpB CompRoundStridedCfg.offTmpA; omega
  obtain ⟨u4, ru4, hpu4, hru4, hmu4, hENeg_u4⟩ :=
    biSignExt_spec ctx.sl_sext (ctx.hm.eNegEntry_buf hj) (BufOk.prefix ctx.hm.uCur_buf.toRead (by omega))
      (Or.inr (Or.inl he_lt_ucur)) hLres (by omega) (by omega)
      (hret_ok 175 (by decide)) hpd5 hx1_d5 hd5_10 hd5_11 hd5_12 hd5_13
  have hu4_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u4.getReg r = u3.getReg r := fun r hcs hne1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x13 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru4 r hnt.1).trans ((hrd5 r hne1).trans ((hrd4 r hnt.2.2).trans ((hrd3 r hnt.2.1).trans ((hrd2 r hnt.1.1).trans (hrd1 r hnt.1.1)))))
  have hmem_u4 : MemOnlyIn u3 u4 (m.eNegEntry c j) (m.eNegEntry c j + 8 * c.L_mul_lo) := (MemOnlyIn.of_mem_eq hmd5 _ _).trans hmu4
  have hinv_u4 : CRSInv c m s0 u4 := hinv_u3.preserve ctx hmem_u4
    (fun _ h1 h2 => crs_scr_sub_in_mod (off := c.offENeg + j * c.L_mul_lo) (len := c.L_mul_lo)
      (by have : (j + 1) * c.L_mul_lo ≤ c.k * c.L_mul_lo := Nat.mul_le_mul_right c.L_mul_lo hj
          rw [Nat.succ_mul] at this; unfold CompRoundStridedCfg.offENeg CompRoundStridedCfg.scratchWords; omega) h1 h2)
    (by right; unfold CompRoundStridedMem.eNegEntry CompRoundStridedCfg.offENeg; omega) (fun r hr => hu4_cs r hr.toCalleeSaved.1 hr.toCalleeSaved.2)
  have huc_d5 : getS d5 (m.uCurPtr c) c.L_u0 = u_ij :=
    ((getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd5]).trans
      (getS_congr_ptr fun w hw => hmem_u3.rdW_eq (by have := ctx.hm.uCur_buf.lt_pow64; omega) (by rcases hdisj_zuc with h | h <;> omega))).trans hucur_u2
  rw [getS_low_eq_roundSplitENeg hLZ hLres, show c.L_Z + c.L_res = c.L_u0 from rfl, huc_d5] at hENeg_u4
  obtain ⟨e1, re1, hpe1, hme1, hx25_e1, hre1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 24) (by decide) rfl (by omega) hpu4) hpu4 (by decide)
      ((hu4_cs .x25 (by decide) (by decide)).trans ((hu3_cs .x25 (by decide) (by decide)).trans hsj2)) (by decide)
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ :=
    step_j_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 25) (by decide) rfl (by omega) hpe1) hpe1 (pcAt_jl base (by omega) (by decide) (by decide))
  have hm_ef : sf.mem = u4.mem := hmf.trans hme1
  have hinv_sf : CRSInv c m s0 sf := hinv_u4.preserve_mem_eq hm_ef (fun r hr => (hrf r).trans (hre1 r (crs_ne_loop hr).2.1))
  have hZ_sf : getS sf (m.zEntry c i j) c.L_Z = roundShiftWords u_ij c.L_res := by
    have hdisj_ze : m.zEntry c i j + 8 * c.L_Z ≤ m.eNegEntry c j ∨ m.eNegEntry c j + 8 * c.L_mul_lo ≤ m.zEntry c i j := by
      have hz1 : (i * c.k + j + 1) * c.L_Z ≤ c.k * c.k * c.L_Z := by
        have : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi; rw [Nat.succ_mul] at this
        exact Nat.mul_le_mul_right c.L_Z (by omega)
      rw [Nat.succ_mul] at hz1
      have he1 : c.offENeg + j * c.L_mul_lo + c.L_mul_lo ≤ c.scratchWords := by
        have : (j + 1) * c.L_mul_lo ≤ c.k * c.L_mul_lo := Nat.mul_le_mul_right c.L_mul_lo hj
        rw [Nat.succ_mul] at this; unfold CompRoundStridedCfg.offENeg CompRoundStridedCfg.scratchWords; omega
      rcases ctx.hm.hdisj_zscr with h | h <;> [left; right] <;> unfold CompRoundStridedMem.zEntry CompRoundStridedMem.eNegEntry at * <;> omega
    exact ((getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_ef]).trans
      (getS_congr_ptr fun w hw => hmem_u4.rdW_eq (by have := (ctx.hm.zEntry_buf hi hj).lt_pow64; omega) (by rcases hdisj_ze with h | h <;> omega))).trans hZ_u3
  have hrun := ((((ru2.thenDo (GuardedRunsLe.of_exact (((((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8).thenDo rc9).thenDo rc10))).thenDo ru3).thenDo
    (GuardedRunsLe.of_exact ((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5))).thenDo ru4).thenDo (GuardedRunsLe.of_exact (re1.thenDo rsf))
  exact ⟨sf, hrun.mono (by omega) (by omega), hpf, hinv_sf,
    (hrf .x24).trans ((hre1 .x24 (by decide)).trans ((hu4_cs .x24 (by decide) (by decide)).trans ((hu3_cs .x24 (by decide) (by decide)).trans hsi2))),
    (hrf .x25).trans hx25_e1,
    (((MemExcept.of_memOnlyIn hmem_12 (fun _ h1 h2 => Or.inl ⟨h1, h2⟩)).trans
      (MemExcept.of_memOnlyIn hmem_u3 (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩)))).trans
      (MemExcept.of_memOnlyIn hmem_u4 (fun _ h1 h2 => Or.inr (Or.inr ⟨h1, h2⟩)))).trans (MemExcept.of_mem_eq hm_ef _),
    hZ_sf, (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_ef]).trans hENeg_u4⟩

end Compressor.Adapters
