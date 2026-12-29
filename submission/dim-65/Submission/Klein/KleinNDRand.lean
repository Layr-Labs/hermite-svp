import Submission.Klein.KleinNDCode

/-!
# `dim-65` Relocatable N-Dimensional GPV Klein Sampler — Master `RandCps` Proof (`KleinNDRand`)

Composes `kleinNDPrologue_spec`, `kleinNDMacLoop_spec`, `kleinNDExtract_spec`, `klein1D_randCps`,
`kleinNDCoordFooter`, `kleinNDShift_spec`, and `kleinNDEpilogue_spec` into the master relocatable
randomized execution theorem `kleinND_randCps` for `kleinNDCode` (`329` RV64IM instructions):
- Exact `RandCps` + `ProbEq` agreement with `kleinNDModel m M params shift q`,
- Strict `MemExcept` framing (`KleinNDWritten sb outZPtr m`),
- Preserves `IsCalleeSaved` (and `x0, x2, x3, x4`),
- Updates `qcnt256` at `sb + 0x464850` to final `q'`,
- On `a0 = 1#64`: `outZPtr[j]` holds `z_j * 2^shift` with `-(2^{56+shift}) ≤ w_j < 2^{56+shift}`,
- Strict worst-case cycle bound `cy ≤ kleinNDFixedCyc m + 28 * (q - q') ≤ (28 * kleinTriWords m + 12 * m + 1200) + 28 * (q - q')`.

Zero `sorry`, zero `native_decide`, zero `RiscvArtifact` imports.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Submission.Klein

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Rand
open OracleComp

-- =====================================================================
-- Section 5: Deterministic Post-Loop Shift & Epilogue Specs
-- =====================================================================

/-- Post-loop shift specification (`≤ 5 * m + 2` steps & cycles): multiplies `outZPtr[0..m-1]`
in place by `2^shift` (`0 ≤ shift ≤ 3`), modifying ONLY `outZPtr[0..m-1]` and temps `x5, x6`. -/
theorem kleinNDShift_spec {regions : MemoryRegions} {image : Image} {base outZPtr m shift : Nat}
    {s : State} {zs : List Int}
    (hslice : SliceAt image base kleinNDCode)
    (hObuf : BufOk regions image outZPtr m true)
    (hm1 : 1 ≤ m) (hsh : shift ≤ 3)
    (hzs_len : zs.length = m)
    (hzs_mem : ∀ j, j < m → (rdW s (outZPtr + 8 * j)).toInt = zs.getD j 0)
    (hzs_bd : ∀ j, j < m → -(2 ^ 56 : Int) ≤ zs.getD j 0 ∧ zs.getD j 0 < 2 ^ 56)
    (hpc : s.pc = pcAt (base + KND_SHIFT_IDX))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 outZPtr)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (outZPtr + 8 * m))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 shift) :
    ∃ s' : State, GuardedRunsLe regions image s s' (5 * m + 2) (5 * m + 2) ∧
      s'.pc = pcAt (base + KND_EPILOGUE_IDX) ∧
      MemOnlyIn s s' outZPtr (outZPtr + 8 * m) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → s'.getReg r = s.getReg r) ∧
      (∀ j, j < m →
        (rdW s' (outZPtr + 8 * j)).toInt = zs.getD j 0 * (2 ^ shift : Int) ∧
        -(2 ^ (56 + shift) : Int) ≤ (rdW s' (outZPtr + 8 * j)).toInt ∧
        (rdW s' (outZPtr + 8 * j)).toInt < (2 ^ (56 + shift) : Int)) := by
  have hOlt := hObuf.lt_pow64
  have hshSlice := slice_knd_shift hslice
  have hpc0 : s.pc = pcAt (base + KND_SHIFT_IDX + 0) := hpc
  by_cases hsh0 : shift = 0
  · subst hsh0
    have h25 : s.getReg .x25 = s.getReg .x0 := by rw [hx25, getReg_x0]
    obtain ⟨s1, r1, hpc1, hm1', hr1⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hshSlice (k := 0) (by decide) hpc0) hpc
        h25 (pcAt_add_signExtend13_rel (by decide) (by decide))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      MemOnlyIn.of_mem_eq hm1' _ _, fun r _ _ => hr1 r, fun j hj => ?_⟩
    have hrd : rdW s1 (outZPtr + 8 * j) = rdW s (outZPtr + 8 * j) := by
      unfold rdW MachineState.getMem; rw [hm1']
    rw [hrd, hzs_mem j hj, pow_zero, mul_one, Nat.add_zero]
    exact ⟨rfl, hzs_bd j hj⟩
  · have h25ne : s.getReg .x25 ≠ s.getReg .x0 := by
      rw [hx25, getReg_x0]; intro h
      have hnat := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at hnat; omega
    obtain ⟨s1, r1, hpc1, hm1', hr1⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hshSlice (k := 0) (by decide) hpc0) hpc h25ne
    have hpc1' : s1.pc = pcAt (base + KND_SHIFT_IDX + 1) := by rw [hpc1]; try congr 1
    obtain ⟨s2, r2, hpc2, hm2, hv2, hr2⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hshSlice (k := 1) (by decide) hpc1') hpc1' (by decide)
    have hpc2' : s2.pc = pcAt (base + KND_SHIFTLOOP_IDX) := by rw [hpc2]; try congr 1
    have h2_mem : s2.mem = s.mem := hm2.trans hm1'
    have h2_5 : s2.getReg .x5 = BitVec.ofNat 64 (outZPtr + 8 * 0) := by
      rw [hv2, hr1, hx18, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]
    have h2_oth : ∀ r, r ≠ .x5 → s2.getReg r = s.getReg r := fun r h5 => (hr2 r h5).trans (hr1 r)
    -- Induction on shifted prefix `k ≤ m`
    have hloop : ∀ k, k ≤ m →
        ∃ sk : State, GuardedRuns regions image s2 sk (5 * k) (5 * k) ∧
          sk.pc = pcAt (base + if k < m then KND_SHIFTLOOP_IDX else KND_EPILOGUE_IDX) ∧
          MemOnlyIn s sk outZPtr (outZPtr + 8 * k) ∧
          sk.getReg .x5 = BitVec.ofNat 64 (outZPtr + 8 * k) ∧
          (∀ r, r ≠ .x5 → r ≠ .x6 → sk.getReg r = s.getReg r) ∧
          (∀ j, j < k →
            (rdW sk (outZPtr + 8 * j)).toInt = zs.getD j 0 * (2 ^ shift : Int) ∧
            -(2 ^ (56 + shift) : Int) ≤ (rdW sk (outZPtr + 8 * j)).toInt ∧
            (rdW sk (outZPtr + 8 * j)).toInt < (2 ^ (56 + shift) : Int)) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨s2, GuardedRuns.zero regions image s2, by rw [if_pos (by omega)]; exact hpc2',
          MemOnlyIn.of_mem_eq h2_mem _ _, h2_5, fun r h5 _ => h2_oth r h5,
          fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
      | succ k ih =>
        intro hk
        obtain ⟨sk, rk, hpck, hmok, hk5, hkoth, hkj⟩ := ih (by omega)
        rw [if_pos (by omega : k < m)] at hpck
        have hpck' : sk.pc = pcAt (base + KND_SHIFT_IDX + 2) := by rw [hpck]; try congr 1
        obtain ⟨t1, rt1, hpct1, hmt1, hvt1, hrt1⟩ :=
          step_ld_buf_ex (regions := regions) (fetch_of_slice hshSlice (k := 2) (by decide) hpck') hpck'
            hObuf.toRead (i := k) (by omega) (by rw [hk5, sext12_zero, BitVec.add_zero]) (by decide)
        obtain ⟨t2, rt2, hpct2, hmt2, hvt2, hrt2⟩ :=
          step_sll_ex (regions := regions) (fetch_of_slice hshSlice (k := 3) (by decide) hpct1) hpct1 (by decide)
        obtain ⟨t3, rt3, hpct3, hwt3, hnet3, hrt3⟩ :=
          step_sd_buf_ex (regions := regions) (fetch_of_slice hshSlice (k := 4) (by decide) hpct2) hpct2
            hObuf (i := k) (by omega)
            (by rw [hrt2 .x5 (by decide), hrt1 .x5 (by decide), hk5, sext12_zero, BitVec.add_zero])
        obtain ⟨t4, rt4, hpct4, hmt4, hvt4, hrt4⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice hshSlice (k := 5) (by decide) hpct3) hpct3 (by decide)
        have hpct4' : t4.pc = pcAt (base + KND_SHIFT_IDX + 6) := by rw [hpct4]; try congr 1
        have hpct4'' : t4.pc = pcAt (base + 308) := by rw [hpct4']; congr 1
        have ht4_5 : t4.getReg .x5 = BitVec.ofNat 64 (outZPtr + 8 * (k + 1)) := by
          rw [hvt4, hrt3, hrt2 .x5 (by decide), hrt1 .x5 (by decide), hk5,
              show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat]
          congr 1
        have ht4_19 : t4.getReg .x19 = BitVec.ofNat 64 (outZPtr + 8 * m) := by
          rw [hrt4 .x19 (by decide), hrt3, hrt2 .x19 (by decide), hrt1 .x19 (by decide),
              hkoth .x19 (by decide) (by decide), hx19]
        have hwk_orig : rdW sk (outZPtr + 8 * k) = rdW s (outZPtr + 8 * k) :=
          hmok.rdW_eq (by omega) (by omega)
        have ht2_6 : t2.getReg .x6 = rdW s (outZPtr + 8 * k) <<< shift := by
          rw [hvt2, hvt1, hwk_orig, hrt1 .x25 (by decide), hkoth .x25 (by decide) (by decide), hx25,
              bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega)]
        have hsh_res := bv64_shl_toInt_of_range56 (rdW s (outZPtr + 8 * k)) hsh
          (by rw [hzs_mem k (by omega)]; exact (hzs_bd k (by omega)).1)
          (by rw [hzs_mem k (by omega)]; exact (hzs_bd k (by omega)).2)
        rw [hzs_mem k (by omega)] at hsh_res
        have hmo4 : MemOnlyIn s t4 outZPtr (outZPtr + 8 * (k + 1)) := by
          intro a ha hdisj
          have h43 : rdW t4 a = rdW t3 a := by unfold rdW MachineState.getMem; rw [hmt4]
          have h2k : rdW t2 a = rdW sk a := by unfold rdW MachineState.getMem; rw [hmt2, hmt1]
          rw [h43, hnet3 a ha (by omega), h2k]
          exact hmok a ha (by omega)
        have hkj4 : ∀ j, j < k + 1 →
            (rdW t4 (outZPtr + 8 * j)).toInt = zs.getD j 0 * (2 ^ shift : Int) ∧
            -(2 ^ (56 + shift) : Int) ≤ (rdW t4 (outZPtr + 8 * j)).toInt ∧
            (rdW t4 (outZPtr + 8 * j)).toInt < (2 ^ (56 + shift) : Int) := by
          intro j hj
          have h43 : rdW t4 (outZPtr + 8 * j) = rdW t3 (outZPtr + 8 * j) := by
            unfold rdW MachineState.getMem; rw [hmt4]
          rw [h43]
          by_cases hjk : j = k
          · subst hjk; rw [hwt3, ht2_6]; exact hsh_res
          · rw [hnet3 _ (by omega) (by omega),
                show rdW t2 _ = rdW sk _ from by unfold rdW MachineState.getMem; rw [hmt2, hmt1]]
            exact hkj j (by omega)
        have hoth4 : ∀ r, r ≠ .x5 → r ≠ .x6 → t4.getReg r = s.getReg r := fun r h5 h6 =>
          (hrt4 r h5).trans ((hrt3 r).trans ((hrt2 r h6).trans ((hrt1 r h6).trans (hkoth r h5 h6))))
        have hr4 : GuardedRuns regions image s2 t4 (5 * k + 4) (5 * k + 4) :=
          (((rk.thenDo rt1).thenDo rt2).thenDo rt3).thenDo rt4
        by_cases hnext : k + 1 < m
        · have hne : t4.getReg .x5 ≠ t4.getReg .x19 := by
            rw [ht4_5, ht4_19]; intro heq
            have hnat := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
            by_cases hwrap : outZPtr + 8 * m = 2 ^ 64
            · rw [hwrap, Nat.mod_self] at hnat; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hnat; omega
          obtain ⟨t5, rt5, hpct5, hmt5, hrt5⟩ :=
            step_bne_taken_ex (regions := regions) (fetch_of_slice hshSlice (k := 6) (by decide) hpct4') hpct4''
              hne (pcAt_add_signExtend13_rel (by decide) (by decide))
          have hr5 : GuardedRuns regions image s2 t5 (5 * (k + 1)) (5 * (k + 1)) := by
            have := hr4.thenDo rt5; rwa [show 5 * k + 4 + 1 = 5 * (k + 1) by omega] at this
          exact ⟨t5, hr5, by rw [if_pos hnext]; exact hpct5, hmo4.trans (MemOnlyIn.of_mem_eq hmt5 _ _),
            by rw [hrt5, ht4_5], fun r h5 h6 => (hrt5 r).trans (hoth4 r h5 h6),
            fun j hj => by
              have : rdW t5 (outZPtr + 8 * j) = rdW t4 (outZPtr + 8 * j) := by
                unfold rdW MachineState.getMem; rw [hmt5]
              rw [this]; exact hkj4 j hj⟩
        · have heq : t4.getReg .x5 = t4.getReg .x19 := by
            rw [ht4_5, ht4_19]; congr 1; omega
          obtain ⟨t5, rt5, hpct5, hmt5, hrt5⟩ :=
            step_bne_nt_ex (regions := regions) (fetch_of_slice hshSlice (k := 6) (by decide) hpct4') hpct4'' heq
          have hr5 : GuardedRuns regions image s2 t5 (5 * (k + 1)) (5 * (k + 1)) := by
            have := hr4.thenDo rt5; rwa [show 5 * k + 4 + 1 = 5 * (k + 1) by omega] at this
          exact ⟨t5, hr5, by rw [if_neg hnext, hpct5]; congr 1, hmo4.trans (MemOnlyIn.of_mem_eq hmt5 _ _),
            by rw [hrt5, ht4_5], fun r h5 h6 => (hrt5 r).trans (hoth4 r h5 h6),
            fun j hj => by
              have : rdW t5 (outZPtr + 8 * j) = rdW t4 (outZPtr + 8 * j) := by
                unfold rdW MachineState.getMem; rw [hmt5]
              rw [this]; exact hkj4 j hj⟩
    obtain ⟨sf, rf, hpcf, hmof, _, hfoth, hfj⟩ := hloop m le_rfl
    rw [if_neg (Nat.lt_irrefl _)] at hpcf
    have hrun := (r1.thenDo r2).thenDo rf
    exact ⟨sf, (GuardedRunsLe.of_exact hrun).mono (by omega) (by omega), hpcf, hmof, hfoth, hfj⟩

/-- Complete 20-step, 20-cycle epilogue specification: writes `qcnt256` to `sb + 0x464850`,
restores `s0..s11` from `saveArea` (`x26` last), preserves `x0..x4, x10`, returns to `pcAt retIdx`. -/
theorem kleinNDEpilogue_spec {regions : MemoryRegions} {image : Image} {base sb retIdx : Nat}
    {s s0 : State}
    (hslice : SliceAt image base kleinNDCode)
    (hSbuf : BufOk regions image (sb + KLEIN_OFF_SAVE) 15 false)
    (hQbuf : BufOk regions image (sb + KLEIN_OFF_QCNT) 4 true)
    (hsave : KleinNDSaveValid s s0 sb)
    (hpc : s.pc = pcAt (base + KND_EPILOGUE_IDX))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (sb + KLEIN_OFF_SAVE))
    (hra : s.getReg .x1 = pcAt retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hpres0 : ∀ r, r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 → s.getReg r = s0.getReg r) :
    ∃ s' : State, GuardedRuns regions image s s' 20 20 ∧
      s'.pc = pcAt retIdx ∧
      MemOnlyIn s s' (sb + KLEIN_OFF_QCNT) (sb + KLEIN_OFF_QCNT + 32) ∧
      s'.getReg .x10 = s.getReg .x10 ∧
      (∀ r, KleinNDPreserved r → s'.getReg r = s0.getReg r) ∧
      rdW s' (sb + KLEIN_OFF_QCNT + 0)  = s.getReg .x20 ∧
      rdW s' (sb + KLEIN_OFF_QCNT + 8)  = s.getReg .x21 ∧
      rdW s' (sb + KLEIN_OFF_QCNT + 16) = s.getReg .x22 ∧
      rdW s' (sb + KLEIN_OFF_QCNT + 24) = s.getReg .x23 := by
  have he := slice_knd_epilogue hslice
  have hQlt := hQbuf.lt_pow64
  have hSlt := hSbuf.lt_pow64
  have hpc0 : s.pc = pcAt (base + KND_EPILOGUE_IDX + 0) := hpc
  -- Part A: store qcnt256 [0..6] (7 steps)
  obtain ⟨s1, r1, hpc1, hm1, hv1, hr1⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice he (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hv2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice he (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hv3, hr3⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice he (k := 2) (by decide) hpc2) hpc2 (by decide)
  have h3_5 : s3.getReg .x5 = BitVec.ofNat 64 (sb + KLEIN_OFF_QCNT) := by
    rw [hv3, hv2, hr1 .x26 (by decide), hx26, hv1, lui_8, bv64_qcnt_addr]
  have h3_oth : ∀ r, r ≠ .x5 → s3.getReg r = s.getReg r := fun r h5 => (hr3 r h5).trans ((hr2 r h5).trans (hr1 r h5))
  obtain ⟨s4, r4, hpc4, hw4, hne4, hr4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice he (k := 3) (by decide) hpc3) hpc3 hQbuf (i := 0) (by decide)
      (by rw [h3_5, sext12_zero, BitVec.add_zero]; rfl)
  obtain ⟨s5, r5, hpc5, hw5, hne5, hr5⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice he (k := 4) (by decide) hpc4) hpc4 hQbuf (i := 1) (by decide)
      (by rw [hr4, h3_5, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat])
  obtain ⟨s6, r6, hpc6, hw6, hne6, hr6⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice he (k := 5) (by decide) hpc5) hpc5 hQbuf (i := 2) (by decide)
      (by rw [hr5, hr4, h3_5, show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat])
  obtain ⟨s7, r7, hpc7, hw7, hne7, hr7⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice he (k := 6) (by decide) hpc6) hpc6 hQbuf (i := 3) (by decide)
      (by rw [hr6, hr5, hr4, h3_5, show signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 24 from rfl, bv64_add_ofNat])
  have h7_oth : ∀ r, r ≠ .x5 → s7.getReg r = s.getReg r := fun r h5 => by
    rw [hr7, hr6, hr5, hr4, h3_oth r h5]
  have hmo7 : MemOnlyIn s s7 (sb + KLEIN_OFF_QCNT) (sb + KLEIN_OFF_QCNT + 32) := by
    intro a ha hdisj
    rw [hne7 a ha (by omega), hne6 a ha (by omega), hne5 a ha (by omega), hne4 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]
  have hsave7 : KleinNDSaveValid s7 s0 sb :=
    hsave.of_memOnlyIn hSlt (Or.inr (by unfold KLEIN_OFF_SAVE KLEIN_OFF_QCNT; omega)) hmo7
  have h7_26 : s7.getReg .x26 = BitVec.ofNat 64 (sb + KLEIN_OFF_SAVE) := (h7_oth .x26 (by decide)).trans hx26
  have haddr : ∀ k, k < 12 → s7.getReg .x26 + signExtend12 (BitVec.ofNat 12 (8 * k)) =
      BitVec.ofNat 64 (sb + KLEIN_OFF_SAVE + 8 * k) := fun k hk => by
    rw [h7_26, bv64_add_sext12_nat _ _ (by omega)]
  -- Part B: restore s0..s11 (`x27` at k=17, `x26` last at k=18) + RET at k=19 (13 steps)
  obtain ⟨s8, r8, hpc8, hm8, hv8, hr8⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice he (k := 7) (by decide) hpc7) hpc7 hSbuf (i := 0) (by decide) (haddr 0 (by decide)) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hv9, hr9⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice he (k := 8) (by decide) hpc8) hpc8 hSbuf (i := 1) (by decide)
      (by rw [hr8 .x26 (by decide)]; exact haddr 1 (by decide)) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hv10, hr10⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice he (k := 9) (by decide) hpc9) hpc9 hSbuf (i := 2) (by decide)
      (by rw [hr9 .x26 (by decide), hr8 .x26 (by decide)]; exact haddr 2 (by decide)) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hv11, hr11⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice he (k := 10) (by decide) hpc10) hpc10 hSbuf (i := 3) (by decide)
      (by rw [hr10 .x26 (by decide), hr9 .x26 (by decide), hr8 .x26 (by decide)]; exact haddr 3 (by decide)) (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hv12, hr12⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice he (k := 11) (by decide) hpc11) hpc11 hSbuf (i := 4) (by decide)
      (by rw [hr11 .x26 (by decide), hr10 .x26 (by decide), hr9 .x26 (by decide), hr8 .x26 (by decide)]; exact haddr 4 (by decide)) (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hv13, hr13⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice he (k := 12) (by decide) hpc12) hpc12 hSbuf (i := 5) (by decide)
      (by rw [hr12 .x26 (by decide), hr11 .x26 (by decide), hr10 .x26 (by decide), hr9 .x26 (by decide), hr8 .x26 (by decide)]; exact haddr 5 (by decide)) (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hv14, hr14⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice he (k := 13) (by decide) hpc13) hpc13 hSbuf (i := 6) (by decide)
      (by rw [hr13 .x26 (by decide), hr12 .x26 (by decide), hr11 .x26 (by decide), hr10 .x26 (by decide), hr9 .x26 (by decide), hr8 .x26 (by decide)]; exact haddr 6 (by decide)) (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hv15, hr15⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice he (k := 14) (by decide) hpc14) hpc14 hSbuf (i := 7) (by decide)
      (by rw [hr14 .x26 (by decide), hr13 .x26 (by decide), hr12 .x26 (by decide), hr11 .x26 (by decide), hr10 .x26 (by decide), hr9 .x26 (by decide), hr8 .x26 (by decide)]; exact haddr 7 (by decide)) (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hv16, hr16⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice he (k := 15) (by decide) hpc15) hpc15 hSbuf (i := 8) (by decide)
      (by rw [hr15 .x26 (by decide), hr14 .x26 (by decide), hr13 .x26 (by decide), hr12 .x26 (by decide), hr11 .x26 (by decide), hr10 .x26 (by decide), hr9 .x26 (by decide), hr8 .x26 (by decide)]; exact haddr 8 (by decide)) (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hv17, hr17⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice he (k := 16) (by decide) hpc16) hpc16 hSbuf (i := 9) (by decide)
      (by rw [hr16 .x26 (by decide), hr15 .x26 (by decide), hr14 .x26 (by decide), hr13 .x26 (by decide), hr12 .x26 (by decide), hr11 .x26 (by decide), hr10 .x26 (by decide), hr9 .x26 (by decide), hr8 .x26 (by decide)]; exact haddr 9 (by decide)) (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hv18, hr18⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice he (k := 17) (by decide) hpc17) hpc17 hSbuf (i := 11) (by decide)
      (by rw [hr17 .x26 (by decide), hr16 .x26 (by decide), hr15 .x26 (by decide), hr14 .x26 (by decide), hr13 .x26 (by decide), hr12 .x26 (by decide), hr11 .x26 (by decide), hr10 .x26 (by decide), hr9 .x26 (by decide), hr8 .x26 (by decide)]; exact haddr 11 (by decide)) (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hv19, hr19⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice he (k := 18) (by decide) hpc18) hpc18 hSbuf (i := 10) (by decide)
      (by rw [hr18 .x26 (by decide), hr17 .x26 (by decide), hr16 .x26 (by decide), hr15 .x26 (by decide), hr14 .x26 (by decide), hr13 .x26 (by decide), hr12 .x26 (by decide), hr11 .x26 (by decide), hr10 .x26 (by decide), hr9 .x26 (by decide), hr8 .x26 (by decide)]; exact haddr 10 (by decide)) (by decide)
  have h19_mem : s19.mem = s7.mem := by
    rw [hm19, hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8]
  have h19_nt : ∀ r, r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x10 → s19.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hr19 _ (by decide)).trans ((hr18 _ (by decide)).trans ((hr17 _ (by decide)).trans
        ((hr16 _ (by decide)).trans ((hr15 _ (by decide)).trans ((hr14 _ (by decide)).trans
          ((hr13 _ (by decide)).trans ((hr12 _ (by decide)).trans ((hr11 _ (by decide)).trans
            ((hr10 _ (by decide)).trans ((hr9 _ (by decide)).trans ((hr8 _ (by decide)).trans
              (h7_oth _ (by decide)))))))))))))
  obtain ⟨s20, r20, hpc20, hm20, hr20⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice he (k := 19) (by decide) hpc19) hpc19
      ((h19_nt .x1 (by decide)).trans hra) hret
  have h20_mem : s20.mem = s7.mem := hm20.trans h19_mem
  have hrd20 : ∀ a, rdW s20 a = rdW s7 a := fun a => by unfold rdW MachineState.getMem; rw [h20_mem]
  have hrun : GuardedRuns regions image s s20 20 20 :=
    ((((((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo
      r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo
      r15).thenDo r16).thenDo r17).thenDo r18).thenDo r19).thenDo r20
  refine ⟨s20, hrun, hpc20, hmo7.trans (MemOnlyIn.of_mem_eq h20_mem _ _),
    (hr20 .x10).trans (h19_nt .x10 (by decide)), ?_, ?_, ?_, ?_, ?_⟩
  · intro r hp
    rw [hr20 r]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h19_nt .x0 (by decide)).trans (hpres0 .x0 (by decide))
    · exact (h19_nt .x1 (by decide)).trans (hpres0 .x1 (by decide))
    · exact (h19_nt .x2 (by decide)).trans (hpres0 .x2 (by decide))
    · exact (h19_nt .x3 (by decide)).trans (hpres0 .x3 (by decide))
    · exact (h19_nt .x4 (by decide)).trans (hpres0 .x4 (by decide))
    · rw [hr19 .x8 (by decide), hr18 .x8 (by decide), hr17 .x8 (by decide), hr16 .x8 (by decide),
          hr15 .x8 (by decide), hr14 .x8 (by decide), hr13 .x8 (by decide), hr12 .x8 (by decide),
          hr11 .x8 (by decide), hr10 .x8 (by decide), hr9 .x8 (by decide), hv8]; exact hsave7.1
    · rw [hr19 .x9 (by decide), hr18 .x9 (by decide), hr17 .x9 (by decide), hr16 .x9 (by decide),
          hr15 .x9 (by decide), hr14 .x9 (by decide), hr13 .x9 (by decide), hr12 .x9 (by decide),
          hr11 .x9 (by decide), hr10 .x9 (by decide), hv9]; unfold rdW MachineState.getMem; rw [hm8]; exact hsave7.2.1
    · rw [hr19 .x18 (by decide), hr18 .x18 (by decide), hr17 .x18 (by decide), hr16 .x18 (by decide),
          hr15 .x18 (by decide), hr14 .x18 (by decide), hr13 .x18 (by decide), hr12 .x18 (by decide),
          hr11 .x18 (by decide), hv10]; unfold rdW MachineState.getMem; rw [hm9, hm8]; exact hsave7.2.2.1
    · rw [hr19 .x19 (by decide), hr18 .x19 (by decide), hr17 .x19 (by decide), hr16 .x19 (by decide),
          hr15 .x19 (by decide), hr14 .x19 (by decide), hr13 .x19 (by decide), hr12 .x19 (by decide),
          hv11]; unfold rdW MachineState.getMem; rw [hm10, hm9, hm8]; exact hsave7.2.2.2.1
    · rw [hr19 .x20 (by decide), hr18 .x20 (by decide), hr17 .x20 (by decide), hr16 .x20 (by decide),
          hr15 .x20 (by decide), hr14 .x20 (by decide), hr13 .x20 (by decide),
          hv12]; unfold rdW MachineState.getMem; rw [hm11, hm10, hm9, hm8]; exact hsave7.2.2.2.2.1
    · rw [hr19 .x21 (by decide), hr18 .x21 (by decide), hr17 .x21 (by decide), hr16 .x21 (by decide),
          hr15 .x21 (by decide), hr14 .x21 (by decide),
          hv13]; unfold rdW MachineState.getMem; rw [hm12, hm11, hm10, hm9, hm8]; exact hsave7.2.2.2.2.2.1
    · rw [hr19 .x22 (by decide), hr18 .x22 (by decide), hr17 .x22 (by decide), hr16 .x22 (by decide),
          hr15 .x22 (by decide),
          hv14]; unfold rdW MachineState.getMem; rw [hm13, hm12, hm11, hm10, hm9, hm8]; exact hsave7.2.2.2.2.2.2.1
    · rw [hr19 .x23 (by decide), hr18 .x23 (by decide), hr17 .x23 (by decide), hr16 .x23 (by decide),
          hv15]; unfold rdW MachineState.getMem; rw [hm14, hm13, hm12, hm11, hm10, hm9, hm8]; exact hsave7.2.2.2.2.2.2.2.1
    · rw [hr19 .x24 (by decide), hr18 .x24 (by decide), hr17 .x24 (by decide),
          hv16]; unfold rdW MachineState.getMem; rw [hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8]; exact hsave7.2.2.2.2.2.2.2.2.1
    · rw [hr19 .x25 (by decide), hr18 .x25 (by decide),
          hv17]; unfold rdW MachineState.getMem; rw [hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8]; exact hsave7.2.2.2.2.2.2.2.2.2.1
    · rw [hv19]; unfold rdW MachineState.getMem
      rw [hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8]; exact hsave7.2.2.2.2.2.2.2.2.2.2.1
    · rw [hr19 .x27 (by decide), hv18]; unfold rdW MachineState.getMem
      rw [hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8]; exact hsave7.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hrd20, hne7 _ (by omega) (by omega), hne6 _ (by omega) (by omega), hne5 _ (by omega) (by omega),
        hw4, h3_oth .x20 (by decide)]
  · rw [hrd20, hne7 _ (by omega) (by omega), hne6 _ (by omega) (by omega),
        hw5, hr4, h3_oth .x21 (by decide)]
  · rw [hrd20, hne7 _ (by omega) (by omega), hw6, hr5, hr4, h3_oth .x22 (by decide)]
  · rw [hrd20, hw7, hr6, hr5, hr4, h3_oth .x23 (by decide)]


-- =====================================================================
-- Section 1: State Projections & Remaining-MAC Counting Helper
-- =====================================================================

/-- Extract `(Option (List Int), q')` at the end of the coordinate loop (`KND_SHIFT_IDX` / `KND_EPILOGUE_IDX`)
from registers `x10, x20..x23` and `outZPtr[0..m-1]`. -/
def kleinNDLoopExtract (outZPtr m : Nat) (s : State) : Option (List Int) × Nat :=
  let q' := qcnt256Val (s.getReg .x20) (s.getReg .x21) (s.getReg .x22) (s.getReg .x23)
  (if s.getReg .x10 = 1#64 then
     some ((List.range m).map (fun j => (rdW s (outZPtr + 8 * j)).toInt))
   else none, q')

/-- Extract `(Option (List Int), q')` at final return (`pc = pcAt retIdx`) from `x10`, `outZPtr[0..m-1]`,
and `qcnt256` stored at `sb + KLEIN_OFF_QCNT`. -/
def kleinNDExtract (outZPtr m sb : Nat) (s : State) : Option (List Int) × Nat :=
  let q' := qcnt256Val (rdW s (sb + KLEIN_OFF_QCNT + 0)) (rdW s (sb + KLEIN_OFF_QCNT + 8))
                       (rdW s (sb + KLEIN_OFF_QCNT + 16)) (rdW s (sb + KLEIN_OFF_QCNT + 24))
  (if s.getReg .x10 = 1#64 then
     some ((List.range m).map (fun j => (rdW s (outZPtr + 8 * j)).toInt))
   else none, q')

/-- Number of MAC operations performed across coordinates `k, k-1, ..., 0` (`k < m`). -/
def triRem (m k : Nat) : Nat :=
  kleinTriWords m - (m - 1 - k) * (m - 2 - k) / 2

private theorem triRem_top {m : Nat} (hm : 1 ≤ m) : triRem m (m - 1) = kleinTriWords m := by
  unfold triRem
  have hz : (m - 1 - (m - 1)) * (m - 2 - (m - 1)) / 2 = 0 := by simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_div]
  rw [hz, Nat.sub_zero]

private theorem triRem_zero {m : Nat} (hm : 1 ≤ m) : triRem m 0 = m - 1 := by
  unfold triRem kleinTriWords
  have h1 := kleinTriWords_mul2 m
  have h2 := kleinTriWords_mul2 (m - 1)
  unfold kleinTriWords at h1 h2
  have heq1 : m - 1 - 0 = m - 1 := Nat.sub_zero _
  have heq2 : m - 2 - 0 = m - 1 - 1 := by omega
  rw [heq1, heq2]
  have hmul : m * (m - 1) = (m - 1) * (m - 1 - 1) + 2 * (m - 1) := by
    cases m with
    | zero => omega
    | succ n =>
      cases n with
      | zero => decide
      | succ r =>
        simp only [Nat.add_sub_cancel]
        ring
  omega

private theorem triRem_succ {m k : Nat} (hk : k + 1 < m) :
    (m - 1 - (k + 1)) + triRem m k = triRem m (k + 1) := by
  unfold triRem kleinTriWords
  set r := m - 1 - (k + 1)
  have hrow : (r + 1) * r / 2 = r * (r - 1) / 2 + r := kleinMIndex_row_start_succ
  have heq1 : m - 2 - (k + 1) = r - 1 := by omega
  have heq2 : m - 1 - k = r + 1 := by omega
  have heq3 : m - 2 - k = r := by omega
  have hle : (r + 1) * r / 2 ≤ m * (m - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  rw [heq1, heq2, heq3]; omega

private theorem triRem_ge_cur {m k : Nat} (hk : k < m) : m - 1 - k ≤ triRem m k := by
  induction k with
  | zero => rw [triRem_zero (by omega)]; omega
  | succ k ih =>
    have h1 := triRem_succ hk
    omega

private theorem list_range_map_eq_of_getD {m : Nat} {f : Nat → Int} {l : List Int}
    (hlen : l.length = m) (hget : ∀ j, j < m → f j = l.getD j 0) :
    (List.range m).map f = l := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, hlen]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range]
    have hi : i < m := by rw [List.length_map, List.length_range] at h1; exact h1
    rw [hget i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl

-- =====================================================================
-- Section 2: Randomized Coordinate Loop (`kleinNDCoordLoop_randCps`)
-- =====================================================================

/-- Helper: step through the accept footer `[296..301]` (`BEQ nt`, `SD z_k`, `BEQ` to shift or loop back). -/
private theorem footerAccept_spec {regions : MemoryRegions} {image : Image} {base outZPtr sb m k : Nat}
    {s : State}
    (hslice : SliceAt image base kleinNDCode)
    (hObuf : BufOk regions image outZPtr m true)
    (hk : k < m)
    (hpc : s.pc = pcAt (base + KND_FOOTER_IDX))
    (hx10 : s.getReg .x10 = 1#64)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 outZPtr)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (outZPtr + 8 * k))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 (sb + KLEIN_OFF_PARAMS + 32 * k)) :
    ∃ s' : State,
      GuardedRuns regions image s s' (if k = 0 then 3 else 6) (if k = 0 then 3 else 6) ∧
      s'.pc = pcAt (base + if k = 0 then KND_SHIFT_IDX else KND_COORD_IDX) ∧
      rdW s' (outZPtr + 8 * k) = s.getReg .x11 ∧
      (∀ a, a < 2 ^ 64 → a ≠ outZPtr + 8 * k → rdW s' a = rdW s a) ∧
      (k ≠ 0 →
        s'.getReg .x24 = BitVec.ofNat 64 (outZPtr + 8 * (k - 1)) ∧
        s'.getReg .x9  = BitVec.ofNat 64 (sb + KLEIN_OFF_PARAMS + 32 * (k - 1))) ∧
      (∀ r, r ≠ .x9 → r ≠ .x24 → s'.getReg r = s.getReg r) := by
  have hft := slice_knd_footer hslice
  have hOlt := hObuf.lt_pow64
  have hpc0 : s.pc = pcAt (base + KND_FOOTER_IDX + 0) := hpc
  have h10ne : s.getReg .x10 ≠ s.getReg .x0 := by rw [hx10, getReg_x0]; decide
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
    step_beq_nt_ex (regions := regions) (fetch_of_slice hft (k := 0) (by decide) hpc0) hpc0 h10ne
  obtain ⟨s2, r2, hpc2, hw2, hne2, hr2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hft (k := 1) (by decide) hpc1) hpc1
      hObuf (i := k) hk (by rw [hr1, hx24, sext12_zero, BitVec.add_zero])
  have hpc2' : s2.pc = pcAt (base + KND_FOOTER_IDX + 2) := by rw [hpc2]; try congr 1
  have hpc2'' : s2.pc = pcAt (base + 298) := by rw [hpc2']; congr 1
  have h2_r : ∀ r, s2.getReg r = s.getReg r := fun r => (hr2 r).trans (hr1 r)
  have h2_mem_ne : ∀ a, a < 2 ^ 64 → a ≠ outZPtr + 8 * k → rdW s2 a = rdW s a := fun a ha hne => by
    rw [hne2 a ha hne]; unfold rdW MachineState.getMem; rw [hm1]
  by_cases hk0 : k = 0
  · subst hk0
    have heq24 : s2.getReg .x24 = s2.getReg .x18 := by
      rw [h2_r .x24, h2_r .x18, hx24, hx18, Nat.mul_zero, Nat.add_zero]
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hft (k := 2) (by decide) hpc2') hpc2''
        heq24 (pcAt_add_signExtend13_rel (by decide) (by decide))
    refine ⟨s3, (r1.thenDo r2).thenDo r3, hpc3, ?_, ?_, fun h => absurd rfl h,
      fun r _ _ => (hr3 r).trans (h2_r r)⟩
    · unfold rdW MachineState.getMem; rw [hm3]; exact hw2.trans (hr1 .x11)
    · intro a ha hne
      have : rdW s3 a = rdW s2 a := by unfold rdW MachineState.getMem; rw [hm3]
      rw [this]; exact h2_mem_ne a ha hne
  · have hne24 : s2.getReg .x24 ≠ s2.getReg .x18 := by
      rw [h2_r .x24, h2_r .x18, hx24, hx18]; intro heq
      have hnat := congrArg BitVec.toNat heq
      rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at hnat; omega
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hft (k := 2) (by decide) hpc2') hpc2' hne24
    obtain ⟨s4, r4, hpc4, hm4, hv4, hr4⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hft (k := 3) (by decide) hpc3) hpc3 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hv5, hr5⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hft (k := 4) (by decide) hpc4) hpc4 (by decide)
    have hpc5' : s5.pc = pcAt (base + KND_FOOTER_IDX + 5) := by rw [hpc5]; try congr 1
    have hpc5'' : s5.pc = pcAt (base + 301) := by rw [hpc5']; congr 1
    obtain ⟨s6, r6, hpc6, hm6, hr6⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hft (k := 5) (by decide) hpc5') hpc5''
        (pcAt_add_signExtend21_rel (by decide) (by decide))
    have h6_mem : s6.mem = s2.mem := by rw [hm6, hm5, hm4, hm3]
    have h6_24 : s6.getReg .x24 = BitVec.ofNat 64 (outZPtr + 8 * (k - 1)) := by
      rw [hr6, hr5 .x24 (by decide), hv4, hr3, h2_r .x24, hx24,
          show BitVec.ofInt 12 (-8) = BitVec.ofInt 12 (-((8 : Nat) : Int)) from rfl,
          bv64_sub_sext12_nat (by omega) (by decide)]
      congr 1; omega
    have h6_9 : s6.getReg .x9 = BitVec.ofNat 64 (sb + KLEIN_OFF_PARAMS + 32 * (k - 1)) := by
      rw [hr6, hv5, hr4 .x9 (by decide), hr3, h2_r .x9, hx9,
          show BitVec.ofInt 12 (-32) = BitVec.ofInt 12 (-((32 : Nat) : Int)) from rfl,
          bv64_sub_sext12_nat (by omega) (by decide)]
      congr 1; omega
    have hrun : GuardedRuns regions image s s6 6 6 :=
      ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
    refine ⟨s6, by rw [if_neg hk0]; exact hrun, by rw [if_neg hk0]; exact hpc6, ?_, ?_,
      fun _ => ⟨h6_24, h6_9⟩,
      fun r h9 h24 => (hr6 r).trans ((hr5 r h9).trans ((hr4 r h24).trans ((hr3 r).trans (h2_r r))))⟩
    · unfold rdW MachineState.getMem; rw [h6_mem]; exact hw2.trans (hr1 .x11)
    · intro a ha hne
      have : rdW s6 a = rdW s2 a := by unfold rdW MachineState.getMem; rw [h6_mem]
      rw [this]; exact h2_mem_ne a ha hne

/-- Inductive `RandCps` + `ProbEq` specification for the backward coordinate loop starting at
coordinate `k` (`k < m`, i.e., `rem = k + 1` coordinates remaining: `k, k-1, ..., 0`). -/
theorem kleinNDCoordLoop_randCps {regions : MemoryRegions} {image : Image} {base sb outZPtr m shift : Nat}
    {s0 : State} {M : Nat → Nat → Int} {params : Nat → KleinCoordParam}
    (hslice : SliceAt image base kleinNDCode) :
    ∀ (k : Nat), k < m → ∀ (zSuff : List Int) (q : Nat) (s : State),
      KleinNDMemValid regions image s sb outZPtr m M params →
      KleinNDSaveValid s s0 sb →
      zSuff.length = m - 1 - k →
      (∀ t, t < m - 1 - k → (rdW s (outZPtr + 8 * (k + 1 + t))).toInt = zSuff.getD t 0) →
      (∀ t, t < m - 1 - k → -(2 ^ 56 : Int) ≤ zSuff.getD t 0 ∧ zSuff.getD t 0 < 2 ^ 56) →
      s.pc = pcAt (base + KND_COORD_IDX) →
      s.getReg .x8  = BitVec.ofNat 64 (sb + KLEIN_OFF_M + 16 * ((m - 1 - k) * (m - 2 - k) / 2)) →
      s.getReg .x9  = BitVec.ofNat 64 (sb + KLEIN_OFF_PARAMS + 32 * k) →
      s.getReg .x18 = BitVec.ofNat 64 outZPtr →
      s.getReg .x19 = BitVec.ofNat 64 (outZPtr + 8 * m) →
      qcnt256Val (s.getReg .x20) (s.getReg .x21) (s.getReg .x22) (s.getReg .x23) = q →
      s.getReg .x24 = BitVec.ofNat 64 (outZPtr + 8 * k) →
      s.getReg .x25 = BitVec.ofNat 64 shift →
      s.getReg .x26 = BitVec.ofNat 64 (sb + KLEIN_OFF_SAVE) →
      (∀ r, r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 → s.getReg r = s0.getReg r) →
      ∃ comp : ProbComp (State × Nat × Nat),
        RandCps image (some regions) s comp
          (28 * triRem m k + 16 * (k + 1) + 5 + 28 * q)
          (28 * triRem m k + 16 * (k + 1) + 5 + 28 * q) ∧
        (∀ res ∈ support comp,
          MemOnlyIn s res.1 outZPtr (outZPtr + 8 * (k + 1)) ∧
          res.1.getReg .x18 = BitVec.ofNat 64 outZPtr ∧
          res.1.getReg .x19 = BitVec.ofNat 64 (outZPtr + 8 * m) ∧
          res.1.getReg .x25 = BitVec.ofNat 64 shift ∧
          res.1.getReg .x26 = BitVec.ofNat 64 (sb + KLEIN_OFF_SAVE) ∧
          (∀ r, r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 → res.1.getReg r = s0.getReg r) ∧
          let q' := qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23)
          q' ≤ q ∧ res.2.1 ≤ res.2.2 ∧
          (res.1.getReg .x10 = 1#64 ∨ res.1.getReg .x10 = 0#64) ∧
          (res.1.getReg .x10 = 1#64 →
            res.1.pc = pcAt (base + KND_SHIFT_IDX) ∧
            res.2.2 ≤ 28 * triRem m k + 16 * (k + 1) - 3 + 28 * (q - q') ∧
            (∀ j, j < m → -(2 ^ 56 : Int) ≤ (rdW res.1 (outZPtr + 8 * j)).toInt ∧
                          (rdW res.1 (outZPtr + 8 * j)).toInt < 2 ^ 56)) ∧
          (res.1.getReg .x10 = 0#64 →
            res.1.pc = pcAt (base + KND_EPILOGUE_IDX) ∧
            res.2.2 ≤ 28 * triRem m k + 16 * (k + 1) + 5 + 28 * (q - q'))) ∧
        ProbEq ((fun r : State × Nat × Nat => kleinNDLoopExtract outZPtr m r.1) <$> comp)
               (kleinNDCoordLoop m M params (k + 1) zSuff q) := by
  intro k
  induction k with
  | zero =>
    intro hm0 zSuff q s hmem hsave hlen hsuff_mem hsuff_bd hpc hx8 hx9 hx18 hx19 hq hx24 hx25 hx26 hpres0
    have ⟨hm1, hm65, _, _, hSbuf, _, hObuf, hdisj, hMval, _⟩ := hmem
    have hOlt := hObuf.lt_pow64
    -- 1. MAC loop (`5 + 24*(m-1)` steps, `5 + 28*(m-1)` cyc)
    obtain ⟨s1, r1, hpc1, hm1', h1_8, h1_acc, hr1⟩ :=
      kleinNDMacLoop_spec (regions := regions) hslice hmem hm0 hlen hsuff_mem hsuff_bd hpc hx8 hx19 hx24
    set acc : Int := ∑ t ∈ Finset.range (m - 1 - 0), M (0 + 1 + t) 0 * zSuff.getD t 0
    have hacc_bd : -(64 * (2 ^ 182 : Int)) ≤ acc ∧ acc ≤ 64 * (2 ^ 182 : Int) := by
      have hbd : ∀ n, n ≤ m - 1 - 0 →
          -(n * (2 ^ 182 : Int)) ≤ ∑ t ∈ Finset.range n, M (0 + 1 + t) 0 * zSuff.getD t 0 ∧
          ∑ t ∈ Finset.range n, M (0 + 1 + t) 0 * zSuff.getD t 0 ≤ n * (2 ^ 182 : Int) := by
        intro n
        induction n with
        | zero => intro _; simp only [Nat.cast_zero, zero_mul, neg_zero, Finset.sum_range_zero, le_refl, and_self]
        | succ n ihn =>
          intro hn
          obtain ⟨hlo_n, hhi_n⟩ := ihn (by omega)
          rw [Finset.sum_range_succ]
          have ⟨_, hMlo, hMhi⟩ := hMval 0 (0 + 1 + n) (by omega) (by omega)
          have ⟨hzlo, hzhi⟩ := hsuff_bd n (by omega)
          have h1 : -(2 ^ 182 : Int) ≤ M (0 + 1 + n) 0 * zSuff.getD n 0 := by nlinarith
          have h2 : M (0 + 1 + n) 0 * zSuff.getD n 0 ≤ (2 ^ 182 : Int) := by nlinarith
          push_cast; constructor <;> linarith
      obtain ⟨a, b⟩ := hbd (m - 1 - 0) le_rfl
      have hm64 : ((m - 1 - 0 : Nat) : Int) ≤ 64 := by omega
      exact ⟨by nlinarith, by nlinarith⟩
    have hzb_lo : -(2 ^ 62 : Int) ≤ acc / (2 ^ 126 : Int) := by
      have : -(2 ^ 62 : Int) * (2 ^ 126 : Int) ≤ acc := by nlinarith
      exact (Int.le_ediv_iff_mul_le (by positivity)).mpr this
    have hzb_hi : acc / (2 ^ 126 : Int) ≤ (2 ^ 62 : Int) := by
      have : acc < ((2 ^ 62 : Int) + 1) * (2 ^ 126 : Int) := by nlinarith
      have hlt : acc / (2 ^ 126 : Int) < (2 ^ 62 : Int) + 1 :=
        (Int.ediv_lt_iff_lt_mul (by positivity)).mpr this
      omega
    -- 2. Extract z_base and c_fp (5 steps/cyc)
    obtain ⟨s2, r2, hpc2, hm2, h2_16, h2_27, hcfp, hr2⟩ :=
      kleinNDExtract_spec (regions := regions) hslice hpc1 h1_acc (by omega) (by omega)
    have h2_mem : s2.mem = s.mem := hm2.trans hm1'
    have h2_pres : ∀ r, MacLoopPreserved r → s2.getReg r = s.getReg r := fun r hp => by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (hr2 _ (by decide) (by decide) (by decide) (by decide)).trans (hr1 _ (by decide))
    -- 3. Inlined `klein1D_randCps`!
    have h1d_mem := (hmem.of_memExcept (MemExcept.of_mem_eq h2_mem _)).toKlein1DMemValid
      (hsave.of_memOnlyIn hSbuf.lt_pow64 (Or.inl (by omega)) (MemOnlyIn.of_mem_eq h2_mem 0 0)) hm0
    obtain ⟨comp1, hrc1, hsupp1, hpeq1⟩ :=
      klein1D_randCps (regions := regions) (slice_knd_klein1D hslice) hcfp hzb_lo hzb_hi q s2
        h1d_mem hpc2 ((h2_pres .x9 (by decide)).trans hx9) ((h2_pres .x26 (by decide)).trans hx26)
        h2_27 h2_16
        (by rw [h2_pres .x20 (by decide), h2_pres .x21 (by decide), h2_pres .x22 (by decide), h2_pres .x23 (by decide), hq])
    -- 4. Footer continuation for each `r1' ∈ support comp1`
    have hft := slice_knd_footer hslice
    let capF0 : State → Nat := fun st => if st.getReg .x10 = 1#64 then 3 else 1
    have hcont : ∀ r1' ∈ support comp1,
        ∃ compF : ProbComp (State × Nat × Nat),
          RandCps image (some regions) r1'.1 compF (capF0 r1'.1) (capF0 r1'.1) ∧
          (∀ res ∈ support compF,
            MemOnlyIn s res.1 outZPtr (outZPtr + 8 * 1) ∧
            res.1.getReg .x18 = BitVec.ofNat 64 outZPtr ∧
            res.1.getReg .x19 = BitVec.ofNat 64 (outZPtr + 8 * m) ∧
            res.1.getReg .x25 = BitVec.ofNat 64 shift ∧
            res.1.getReg .x26 = BitVec.ofNat 64 (sb + KLEIN_OFF_SAVE) ∧
            (∀ r, r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 → res.1.getReg r = s0.getReg r) ∧
            res.1.getReg .x10 = r1'.1.getReg .x10 ∧
            qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23) =
              qcnt256Val (r1'.1.getReg .x20) (r1'.1.getReg .x21) (r1'.1.getReg .x22) (r1'.1.getReg .x23) ∧
            res.2.1 ≤ res.2.2 ∧
            (res.1.getReg .x10 = 1#64 →
              res.1.pc = pcAt (base + KND_SHIFT_IDX) ∧ res.2.2 = 3 ∧
              (∀ j, j < m → -(2 ^ 56 : Int) ≤ (rdW res.1 (outZPtr + 8 * j)).toInt ∧
                            (rdW res.1 (outZPtr + 8 * j)).toInt < 2 ^ 56)) ∧
            (res.1.getReg .x10 = 0#64 →
              res.1.pc = pcAt (base + KND_EPILOGUE_IDX) ∧ res.2.2 = 1)) ∧
          ProbEq ((fun r : State × Nat × Nat => kleinNDLoopExtract outZPtr m r.1) <$> compF)
            (match (klein1DExtract r1').1 with
             | none => pure (none, (klein1DExtract r1').2)
             | some z0 => kleinNDCoordLoop m M params 0 (z0 :: zSuff) (klein1DExtract r1').2) := by
      intro r1' hr1'
      obtain ⟨hpce, hme, hpre, hq1_le, hle1, h10e, hok1, hab1⟩ := hsupp1 r1' hr1'
      have hpc_ft : r1'.1.pc = pcAt (base + KND_FOOTER_IDX) := by rw [hpce]; try congr 1
      have hme' : r1'.1.mem = s.mem := hme.trans h2_mem
      have hpre' : ∀ r, r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨
          r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 → r1'.1.getReg r = s.getReg r := by
        intro r hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact (hpre _ (by decide)).trans (h2_pres _ (by decide))
      rcases h10e with h1 | h0
      · -- Accept: run footerAccept_spec (k = 0 -> 3 steps/cyc -> KND_SHIFT_IDX)!
        obtain ⟨sf, rf, hpcf, hwf, hnef, _, hrf⟩ :=
          footerAccept_spec (regions := regions) hslice hObuf hm0 hpc_ft h1
            ((hpre' .x18 (by decide)).trans hx18) ((hpre' .x24 (by decide)).trans hx24)
            ((hpre' .x9 (by decide)).trans hx9)
        simp only [↓reduceIte] at rf hpcf
        have ⟨hzlo, hzhi, _, _⟩ := hok1 h1
        have hmo_f : MemOnlyIn s sf outZPtr (outZPtr + 8 * 1) := by
          intro a ha hdisj
          rw [hnef a ha (by omega)]
          unfold rdW MachineState.getMem; rw [hme']
        have hbd_f : ∀ j, j < m → -(2 ^ 56 : Int) ≤ (rdW sf (outZPtr + 8 * j)).toInt ∧
            (rdW sf (outZPtr + 8 * j)).toInt < 2 ^ 56 := by
          intro j hj
          by_cases hj0 : j = 0
          · subst hj0; rw [hwf]; exact ⟨hzlo, hzhi⟩
          · rw [hnef _ (by omega) (by omega),
                show rdW r1'.1 _ = rdW s _ from by unfold rdW MachineState.getMem; rw [hme']]
            have hget := hsuff_mem (j - 1) (by omega)
            rw [show 0 + 1 + (j - 1) = j by omega] at hget
            rw [hget]; exact hsuff_bd (j - 1) (by omega)
        have hcap1 : capF0 r1'.1 = 3 := by dsimp only [capF0]; rw [if_pos h1]
        refine ⟨pure (sf, 3, 3), (RandCps.of_guardedRuns rf).mono (by rw [hcap1]) (by rw [hcap1]), ?_, ?_⟩
        · intro res hres
          simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
          exact ⟨hmo_f,
            (hrf .x18 (by decide) (by decide)).trans ((hpre' .x18 (by decide)).trans hx18),
            (hrf .x19 (by decide) (by decide)).trans ((hpre' .x19 (by decide)).trans hx19),
            (hrf .x25 (by decide) (by decide)).trans ((hpre' .x25 (by decide)).trans hx25),
            (hrf .x26 (by decide) (by decide)).trans ((hpre' .x26 (by decide)).trans hx26),
            fun r hr => (hrf r (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)
              (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)).trans
              ((hpre' r (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hpres0 r hr)),
            hrf .x10 (by decide) (by decide),
            by rw [hrf .x20 (by decide) (by decide), hrf .x21 (by decide) (by decide),
                   hrf .x22 (by decide) (by decide), hrf .x23 (by decide) (by decide)],
            le_rfl, fun _ => ⟨hpcf, rfl, hbd_f⟩,
            fun h => by rw [hrf .x10 (by decide) (by decide), h1] at h; cases h⟩
        · apply ProbEq.of_eq
          simp only [map_pure, klein1DExtract, h1, ↓reduceIte, kleinNDCoordLoop, kleinNDLoopExtract,
            hrf .x10 (by decide) (by decide), hrf .x20 (by decide) (by decide), hrf .x21 (by decide) (by decide),
            hrf .x22 (by decide) (by decide), hrf .x23 (by decide) (by decide)]
          congr 3
          apply list_range_map_eq_of_getD (by simp only [List.length_cons]; omega)
          intro j hj
          by_cases hj0 : j = 0
          · subst hj0; rw [hwf]; rfl
          · rw [hnef _ (by omega) (by omega),
                show rdW r1'.1 _ = rdW s _ from by unfold rdW MachineState.getMem; rw [hme']]
            have hget := hsuff_mem (j - 1) (by omega)
            rw [show 0 + 1 + (j - 1) = j by omega] at hget
            rw [hget]
            cases j with
            | zero => omega
            | succ j' => rfl
      · -- Abort: BEQ taken at 296 -> 309 (1 step/cyc)!
        have hpc_ft0 : r1'.1.pc = pcAt (base + KND_FOOTER_IDX + 0) := hpc_ft
        have h10z : r1'.1.getReg .x10 = r1'.1.getReg .x0 := by rw [h0, getReg_x0]
        obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
          step_beq_taken_ex (regions := regions) (fetch_of_slice hft (k := 0) (by decide) hpc_ft0) hpc_ft
            h10z (pcAt_add_signExtend13_rel (by decide) (by decide))
        have hcap0 : capF0 r1'.1 = 1 := by
          dsimp only [capF0]; rw [h0, if_neg (by decide)]
        refine ⟨pure (sf, 1, 1), (RandCps.of_guardedRuns rf).mono (by rw [hcap0]) (by rw [hcap0]), ?_, ?_⟩
        · intro res hres
          simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
          exact ⟨MemOnlyIn.of_mem_eq (hmf.trans hme') _ _,
            (hrf .x18).trans ((hpre' .x18 (by decide)).trans hx18),
            (hrf .x19).trans ((hpre' .x19 (by decide)).trans hx19),
            (hrf .x25).trans ((hpre' .x25 (by decide)).trans hx25),
            (hrf .x26).trans ((hpre' .x26 (by decide)).trans hx26),
            fun r hr => (hrf r).trans ((hpre' r (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hpres0 r hr)),
            hrf .x10, by rw [hrf .x20, hrf .x21, hrf .x22, hrf .x23], le_rfl,
            (fun h => by rw [hrf .x10, h0] at h; cases h), fun _ => ⟨hpcf, rfl⟩⟩
        · apply ProbEq.of_eq
          simp only [map_pure, klein1DExtract, h0, show (0#64 = 1#64) ↔ False by decide, ↓reduceIte,
            kleinNDLoopExtract, hrf .x10, hrf .x20, hrf .x21, hrf .x22, hrf .x23]
    classical
    let compF : State → ProbComp (State × Nat × Nat) := fun st =>
      if h : ∃ r' ∈ support comp1, r'.1 = st then (hcont h.choose h.choose_spec.1).choose
      else pure (st, 0, 0)
    have hbind := randCps_bind_tight
      (stTot := 28 * q + 11) (cyTot := 28 * q + 11)
      (st2 := capF0) (cy2 := capF0) (comp2 := compF) hrc1 (by omega)
      (fun r1' hr1' => by
        have hex : ∃ r' ∈ support comp1, r'.1 = r1'.1 := ⟨r1', hr1', rfl⟩
        dsimp only [compF]; rw [dif_pos hex]
        exact RandCps.cast_state (stF := capF0) (cyF := capF0) hex.choose_spec.2
          (hcont hex.choose hex.choose_spec.1).choose_spec.1)
      (fun r1' hr1' => by
        have h1s := hsupp1 r1' hr1'
        have hq1_le := h1s.2.2.2.1
        have hle1 := h1s.2.2.2.2.1
        dsimp only [capF0]
        rcases h1s.2.2.2.2.2.1 with h1 | h0
        · rw [if_pos h1]
          have ⟨_, _, _, hcy1⟩ := h1s.2.2.2.2.2.2.1 h1
          exact ⟨by omega, by omega⟩
        · rw [h0, if_neg (by decide)]
          have hcy1 := h1s.2.2.2.2.2.2.2 h0
          exact ⟨by omega, by omega⟩)
    obtain ⟨comp, hrc, hsupp, hmap⟩ := randCps_pre_exact (r1.thenDo r2) hbind
    have htri0 := triRem_zero hm1
    refine ⟨comp, hrc.mono (by omega) (by omega), ?_, ?_⟩
    · intro res hres
      obtain ⟨rA, hrA, hrA_eq, hst_eq, hcy_eq⟩ := hsupp res hres
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hrA
      rcases hrA with ⟨r1', hr1', r2', hr2', rfl⟩
      dsimp only at hrA_eq hst_eq hcy_eq
      have hex : ∃ r' ∈ support comp1, r'.1 = r1'.1 := ⟨r1', hr1', rfl⟩
      dsimp only [compF] at hr2'; rw [dif_pos hex] at hr2'
      have h1s := hsupp1 r1' hr1'
      have hfs := (hcont hex.choose hex.choose_spec.1).choose_spec.2.1 r2' hr2'
      have hst' : hex.choose.1 = r1'.1 := hex.choose_spec.2
      obtain ⟨hmof, h18f, h19f, h25f, h26f, hpr0f, h10f, hqf, hlef, hokf, habf⟩ := hfs
      rw [hst'] at h10f hqf
      refine ⟨hrA_eq ▸ hmof, hrA_eq ▸ h18f, hrA_eq ▸ h19f, hrA_eq ▸ h25f, hrA_eq ▸ h26f,
        fun r hr => hrA_eq ▸ hpr0f r hr, by rw [hrA_eq, hqf]; exact h1s.2.2.2.1,
        by have := h1s.2.2.2.2.1; omega, by rw [hrA_eq, h10f]; exact h1s.2.2.2.2.2.1, ?_, ?_⟩
      · intro h1
        have h1' : r2'.1.getReg .x10 = 1#64 := hrA_eq ▸ h1
        have ⟨hpcf, h3c, hbd⟩ := hokf h1'
        have ⟨_, _, _, hcy1⟩ := h1s.2.2.2.2.2.2.1 (h10f ▸ h1')
        refine ⟨hrA_eq ▸ hpcf, ?_, fun j hj => hrA_eq ▸ hbd j hj⟩
        rw [hrA_eq, hqf, hcy_eq, h3c, htri0]; omega
      · intro h0
        have h0' : r2'.1.getReg .x10 = 0#64 := hrA_eq ▸ h0
        have ⟨hpcf, h1c⟩ := habf h0'
        have hcy1 := h1s.2.2.2.2.2.2.2 (h10f ▸ h0')
        refine ⟨hrA_eq ▸ hpcf, ?_⟩
        rw [hrA_eq, hqf, hcy_eq, h1c, htri0]; omega
    · rw [hmap, map_fst_randCps_bind]
      unfold kleinNDCoordLoop
      have hstep : ProbEq
          (do let r1' ← comp1
              (fun r2' : State × Nat × Nat => kleinNDLoopExtract outZPtr m r2'.1) <$> compF r1'.1)
          (do let r1' ← comp1
              match (klein1DExtract r1').1 with
              | none => pure (none, (klein1DExtract r1').2)
              | some z0 => kleinNDCoordLoop m M params 0 (z0 :: zSuff) (klein1DExtract r1').2) := by
        refine ProbEq.bind_congr_right comp1 _ _ fun r1' hr1' => ?_
        have hex : ∃ r' ∈ support comp1, r'.1 = r1'.1 := ⟨r1', hr1', rfl⟩
        dsimp only [compF]; rw [dif_pos hex]
        have hst' : hex.choose.1 = r1'.1 := hex.choose_spec.2
        have heq_ext : klein1DExtract hex.choose = klein1DExtract r1' := by
          unfold klein1DExtract; rw [hst']
        rw [← heq_ext]; exact (hcont hex.choose hex.choose_spec.1).choose_spec.2.2
      refine hstep.trans ?_
      have hbm :
          (do let r1' ← comp1
              match (klein1DExtract r1').1 with
              | none => pure (none, (klein1DExtract r1').2)
              | some z0 => kleinNDCoordLoop m M params 0 (z0 :: zSuff) (klein1DExtract r1').2) =
          (do let res ← klein1DExtract <$> comp1
              match res.1 with
              | none => pure (none, res.2)
              | some z0 => kleinNDCoordLoop m M params 0 (z0 :: zSuff) res.2) := by
        simp only [bind_map_left]
      rw [hbm]
      exact ProbEq.bind_congr_left hpeq1 _
  | succ k ih =>
    intro hkm zSuff q s hmem hsave hlen hsuff_mem hsuff_bd hpc hx8 hx9 hx18 hx19 hq hx24 hx25 hx26 hpres0
    have ⟨hm1, hm65, _, _, hSbuf, _, hObuf, hdisj, hMval, _⟩ := hmem
    have hOlt := hObuf.lt_pow64
    -- 1. MAC loop (`5 + 24*(m-1-(k+1))` steps, `5 + 28*(m-1-(k+1))` cyc)
    obtain ⟨s1, r1, hpc1, hm1', h1_8, h1_acc, hr1⟩ :=
      kleinNDMacLoop_spec (regions := regions) hslice hmem hkm hlen hsuff_mem hsuff_bd hpc hx8 hx19 hx24
    set acc : Int := ∑ t ∈ Finset.range (m - 1 - (k + 1)), M (k + 1 + 1 + t) (k + 1) * zSuff.getD t 0
    have hacc_bd : -(64 * (2 ^ 182 : Int)) ≤ acc ∧ acc ≤ 64 * (2 ^ 182 : Int) := by
      have hbd : ∀ n, n ≤ m - 1 - (k + 1) →
          -(n * (2 ^ 182 : Int)) ≤ ∑ t ∈ Finset.range n, M (k + 1 + 1 + t) (k + 1) * zSuff.getD t 0 ∧
          ∑ t ∈ Finset.range n, M (k + 1 + 1 + t) (k + 1) * zSuff.getD t 0 ≤ n * (2 ^ 182 : Int) := by
        intro n
        induction n with
        | zero => intro _; simp only [Nat.cast_zero, zero_mul, neg_zero, Finset.sum_range_zero, le_refl, and_self]
        | succ n ihn =>
          intro hn
          obtain ⟨hlo_n, hhi_n⟩ := ihn (by omega)
          rw [Finset.sum_range_succ]
          have ⟨_, hMlo, hMhi⟩ := hMval (k + 1) (k + 1 + 1 + n) (by omega) (by omega)
          have ⟨hzlo, hzhi⟩ := hsuff_bd n (by omega)
          have h1 : -(2 ^ 182 : Int) ≤ M (k + 1 + 1 + n) (k + 1) * zSuff.getD n 0 := by nlinarith
          have h2 : M (k + 1 + 1 + n) (k + 1) * zSuff.getD n 0 ≤ (2 ^ 182 : Int) := by nlinarith
          push_cast; constructor <;> linarith
      obtain ⟨a, b⟩ := hbd (m - 1 - (k + 1)) le_rfl
      have hm64 : ((m - 1 - (k + 1) : Nat) : Int) ≤ 64 := by omega
      exact ⟨by nlinarith, by nlinarith⟩
    have hzb_lo : -(2 ^ 62 : Int) ≤ acc / (2 ^ 126 : Int) :=
      (Int.le_ediv_iff_mul_le (by positivity)).mpr (by nlinarith)
    have hzb_hi : acc / (2 ^ 126 : Int) ≤ (2 ^ 62 : Int) := by
      have hlt : acc / (2 ^ 126 : Int) < (2 ^ 62 : Int) + 1 :=
        (Int.ediv_lt_iff_lt_mul (by positivity)).mpr (by nlinarith)
      omega
    -- 2. Extract z_base and c_fp (5 steps/cyc)
    obtain ⟨s2, r2, hpc2, hm2, h2_16, h2_27, hcfp, hr2⟩ :=
      kleinNDExtract_spec (regions := regions) hslice hpc1 h1_acc (by omega) (by omega)
    have h2_mem : s2.mem = s.mem := hm2.trans hm1'
    have h2_pres : ∀ r, MacLoopPreserved r → s2.getReg r = s.getReg r := fun r hp => by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (hr2 _ (by decide) (by decide) (by decide) (by decide)).trans (hr1 _ (by decide))
    have h2_8 : s2.getReg .x8 = BitVec.ofNat 64 (sb + KLEIN_OFF_M + 16 * ((m - (k + 1)) * (m - 1 - (k + 1)) / 2)) :=
      (hr2 .x8 (by decide) (by decide) (by decide) (by decide)).trans h1_8
    -- 3. Inlined `klein1D_randCps`!
    have h1d_mem := (hmem.of_memExcept (MemExcept.of_mem_eq h2_mem _)).toKlein1DMemValid
      (hsave.of_memOnlyIn hSbuf.lt_pow64 (Or.inl (by omega)) (MemOnlyIn.of_mem_eq h2_mem 0 0)) hkm
    obtain ⟨comp1, hrc1, hsupp1, hpeq1⟩ :=
      klein1D_randCps (regions := regions) (slice_knd_klein1D hslice) hcfp hzb_lo hzb_hi q s2
        h1d_mem hpc2 ((h2_pres .x9 (by decide)).trans hx9) ((h2_pres .x26 (by decide)).trans hx26)
        h2_27 h2_16
        (by rw [h2_pres .x20 (by decide), h2_pres .x21 (by decide), h2_pres .x22 (by decide), h2_pres .x23 (by decide), hq])
    -- 4. Footer + recursive `ih` for each `r1' ∈ support comp1`
    have hft := slice_knd_footer hslice
    let capFS : State → Nat := fun st =>
      let q1 := qcnt256Val (st.getReg .x20) (st.getReg .x21) (st.getReg .x22) (st.getReg .x23)
      if st.getReg .x10 = 1#64 then 6 + (28 * triRem m k + 16 * (k + 1) + 5 + 28 * q1) else 1
    have hcont : ∀ r1' ∈ support comp1,
        let q1 := qcnt256Val (r1'.1.getReg .x20) (r1'.1.getReg .x21) (r1'.1.getReg .x22) (r1'.1.getReg .x23)
        ∃ compF : ProbComp (State × Nat × Nat),
          RandCps image (some regions) r1'.1 compF (capFS r1'.1) (capFS r1'.1) ∧
          (∀ res ∈ support compF,
            MemOnlyIn s res.1 outZPtr (outZPtr + 8 * (k + 2)) ∧
            res.1.getReg .x18 = BitVec.ofNat 64 outZPtr ∧
            res.1.getReg .x19 = BitVec.ofNat 64 (outZPtr + 8 * m) ∧
            res.1.getReg .x25 = BitVec.ofNat 64 shift ∧
            res.1.getReg .x26 = BitVec.ofNat 64 (sb + KLEIN_OFF_SAVE) ∧
            (∀ r, r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 → res.1.getReg r = s0.getReg r) ∧
            let q' := qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23)
            q' ≤ q1 ∧ res.2.1 ≤ res.2.2 ∧
            (res.1.getReg .x10 = 1#64 ∨ res.1.getReg .x10 = 0#64) ∧
            (r1'.1.getReg .x10 = 0#64 → res.1.getReg .x10 = 0#64 ∧ res.1.pc = pcAt (base + KND_EPILOGUE_IDX) ∧ q' = q1 ∧ res.2.2 = 1) ∧
            (r1'.1.getReg .x10 = 1#64 →
              (res.1.getReg .x10 = 1#64 →
                res.1.pc = pcAt (base + KND_SHIFT_IDX) ∧
                res.2.2 ≤ 6 + (28 * triRem m k + 16 * (k + 1) - 3 + 28 * (q1 - q')) ∧
                (∀ j, j < m → -(2 ^ 56 : Int) ≤ (rdW res.1 (outZPtr + 8 * j)).toInt ∧
                              (rdW res.1 (outZPtr + 8 * j)).toInt < 2 ^ 56)) ∧
              (res.1.getReg .x10 = 0#64 →
                res.1.pc = pcAt (base + KND_EPILOGUE_IDX) ∧
                res.2.2 ≤ 6 + (28 * triRem m k + 16 * (k + 1) + 5 + 28 * (q1 - q'))))) ∧
          ProbEq ((fun r : State × Nat × Nat => kleinNDLoopExtract outZPtr m r.1) <$> compF)
            (match (klein1DExtract r1').1 with
             | none => pure (none, (klein1DExtract r1').2)
             | some zk => kleinNDCoordLoop m M params (k + 1) (zk :: zSuff) (klein1DExtract r1').2) := by
      intro r1' hr1'
      dsimp only
      obtain ⟨hpce, hme, hpre, hq1_le, hle1, h10e, hok1, hab1⟩ := hsupp1 r1' hr1'
      set q1 := qcnt256Val (r1'.1.getReg .x20) (r1'.1.getReg .x21) (r1'.1.getReg .x22) (r1'.1.getReg .x23)
      have hpc_ft : r1'.1.pc = pcAt (base + KND_FOOTER_IDX) := by rw [hpce]; try congr 1
      have hme' : r1'.1.mem = s.mem := hme.trans h2_mem
      have hpre' : ∀ r, r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨
          r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 → r1'.1.getReg r = s.getReg r := by
        intro r hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact (hpre _ (by decide)).trans (h2_pres _ (by decide))
      rcases h10e with h1 | h0
      · -- Accept: run footerAccept_spec (k+1 ≠ 0 -> 6 steps/cyc -> KND_COORD_IDX), then invoke `ih`!
        obtain ⟨s3, r3, hpc3, hw3, hne3, h3_ptrs, hr3⟩ :=
          footerAccept_spec (regions := regions) hslice hObuf hkm hpc_ft h1
            ((hpre' .x18 (by decide)).trans hx18) ((hpre' .x24 (by decide)).trans hx24)
            ((hpre' .x9 (by decide)).trans hx9)
        have hkne : k + 1 ≠ 0 := by omega
        simp only [hkne, ↓reduceIte] at r3 hpc3
        have ⟨h3_24, h3_9⟩ := h3_ptrs hkne
        have ⟨hzlo, hzhi, _, _⟩ := hok1 h1
        set zk : Int := (r1'.1.getReg .x11).toInt
        have hmo3 : MemOnlyIn s s3 outZPtr (outZPtr + 8 * (k + 2)) := by
          intro a ha hdisj
          rw [hne3 a ha (by omega)]
          unfold rdW MachineState.getMem; rw [hme']
        have hmem3 : KleinNDMemValid regions image s3 sb outZPtr m M params :=
          hmem.of_memExcept (MemExcept.of_memOnlyIn hmo3 fun a ha1 ha2 => Or.inl ⟨ha1, by omega⟩)
        have hsave3 : KleinNDSaveValid s3 s0 sb :=
          hsave.of_memOnlyIn hSbuf.lt_pow64
            (by rcases hdisj with h | h
                · exact Or.inl (by unfold KLEIN_OFF_M at h; unfold KLEIN_OFF_SAVE; omega)
                · exact Or.inr (by unfold KLEIN_OFF_QCNT at h; unfold KLEIN_OFF_SAVE; omega))
            hmo3
        have hsuff3_mem : ∀ t, t < m - 1 - k → (rdW s3 (outZPtr + 8 * (k + 1 + t))).toInt = (zk :: zSuff).getD t 0 := by
          intro t ht
          cases t with
          | zero => rw [Nat.add_zero, hw3]; rfl
          | succ t' =>
            rw [hne3 _ (by omega) (by omega),
                show rdW r1'.1 _ = rdW s _ from by unfold rdW MachineState.getMem; rw [hme']]
            have hget := hsuff_mem t' (by omega)
            rw [show k + 1 + 1 + t' = k + 1 + (t' + 1) by omega] at hget
            exact hget
        have hsuff3_bd : ∀ t, t < m - 1 - k → -(2 ^ 56 : Int) ≤ (zk :: zSuff).getD t 0 ∧ (zk :: zSuff).getD t 0 < 2 ^ 56 := by
          intro t ht
          cases t with
          | zero => exact ⟨hzlo, hzhi⟩
          | succ t' => exact hsuff_bd t' (by omega)
        have h3_8 : s3.getReg .x8 = BitVec.ofNat 64 (sb + KLEIN_OFF_M + 16 * ((m - 1 - k) * (m - 2 - k) / 2)) := by
          rw [hr3 .x8 (by decide) (by decide), hpre .x8 (by decide), h2_8]
          congr 1; congr 1; congr 1; congr 1
          have h1' : m - (k + 1) = m - 1 - k := by omega
          have h2' : m - 1 - (k + 1) = m - 2 - k := by omega
          rw [h1', h2']
        have h3_q : qcnt256Val (s3.getReg .x20) (s3.getReg .x21) (s3.getReg .x22) (s3.getReg .x23) = q1 := by
          rw [hr3 .x20 (by decide) (by decide), hr3 .x21 (by decide) (by decide),
              hr3 .x22 (by decide) (by decide), hr3 .x23 (by decide) (by decide)]
        obtain ⟨compR, hrcR, hsuppR, hpeqR⟩ :=
          ih (by omega) (zk :: zSuff) q1 s3 hmem3 hsave3 (by simp only [List.length_cons]; omega)
            hsuff3_mem hsuff3_bd hpc3 h3_8 (by simpa only [Nat.add_sub_cancel] using h3_9)
            ((hr3 .x18 (by decide) (by decide)).trans ((hpre' .x18 (by decide)).trans hx18))
            ((hr3 .x19 (by decide) (by decide)).trans ((hpre' .x19 (by decide)).trans hx19))
            h3_q (by simpa only [Nat.add_sub_cancel] using h3_24)
            ((hr3 .x25 (by decide) (by decide)).trans ((hpre' .x25 (by decide)).trans hx25))
            ((hr3 .x26 (by decide) (by decide)).trans ((hpre' .x26 (by decide)).trans hx26))
            (fun r hr => (hr3 r (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)
              (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)).trans
              ((hpre' r (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hpres0 r hr)))
        obtain ⟨compF, hrcF, hsuppF, hmapF⟩ := randCps_pre_exact r3 hrcR
        have hcap1 : capFS r1'.1 = 6 + (28 * triRem m k + 16 * (k + 1) + 5 + 28 * q1) := by
          dsimp only [capFS]; rw [if_pos h1]
        refine ⟨compF, hrcF.mono (by rw [hcap1]) (by rw [hcap1]), ?_, ?_⟩
        · intro res hres
          obtain ⟨rR, hrR, hrR_eq, hst_eq, hcy_eq⟩ := hsuppF res hres
          obtain ⟨hmoR, h18R, h19R, h25R, h26R, hpr0R, hqR, hleR, h10R, hokR, habR⟩ := hsuppR rR hrR
          refine ⟨hmo3.trans (hrR_eq ▸ (hmoR.mono le_rfl (by omega))),
            hrR_eq ▸ h18R, hrR_eq ▸ h19R, hrR_eq ▸ h25R, hrR_eq ▸ h26R,
            fun r hr => hrR_eq ▸ hpr0R r hr, hrR_eq ▸ hqR, by omega, hrR_eq ▸ h10R,
            (fun h => by rw [h1] at h; cases h), fun _ => ⟨?_, ?_⟩⟩
          · intro h1f
            have ⟨hpcf, hcyf, hbdf⟩ := hokR (hrR_eq ▸ h1f)
            exact ⟨hrR_eq ▸ hpcf, by rw [hrR_eq, hcy_eq]; omega, fun j hj => hrR_eq ▸ hbdf j hj⟩
          · intro h0f
            have ⟨hpcf, hcyf⟩ := habR (hrR_eq ▸ h0f)
            exact ⟨hrR_eq ▸ hpcf, by rw [hrR_eq, hcy_eq]; omega⟩
        · rw [hmapF]
          simp only [klein1DExtract, h1, ↓reduceIte]
          exact hpeqR
      · -- Abort: BEQ taken at 296 -> 309 (1 step/cyc)!
        have hpc_ft0 : r1'.1.pc = pcAt (base + KND_FOOTER_IDX + 0) := hpc_ft
        have h10z : r1'.1.getReg .x10 = r1'.1.getReg .x0 := by rw [h0, getReg_x0]
        obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
          step_beq_taken_ex (regions := regions) (fetch_of_slice hft (k := 0) (by decide) hpc_ft0) hpc_ft
            h10z (pcAt_add_signExtend13_rel (by decide) (by decide))
        have hcap0 : capFS r1'.1 = 1 := by
          dsimp only [capFS]; rw [h0, if_neg (by decide)]
        refine ⟨pure (sf, 1, 1), (RandCps.of_guardedRuns rf).mono (by rw [hcap0]) (by rw [hcap0]), ?_, ?_⟩
        · intro res hres
          simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
          exact ⟨MemOnlyIn.of_mem_eq (hmf.trans hme') _ _,
            (hrf .x18).trans ((hpre' .x18 (by decide)).trans hx18),
            (hrf .x19).trans ((hpre' .x19 (by decide)).trans hx19),
            (hrf .x25).trans ((hpre' .x25 (by decide)).trans hx25),
            (hrf .x26).trans ((hpre' .x26 (by decide)).trans hx26),
            fun r hr => (hrf r).trans ((hpre' r (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hpres0 r hr)),
            by rw [hrf .x20, hrf .x21, hrf .x22, hrf .x23], le_rfl,
            Or.inr ((hrf .x10).trans h0),
            fun _ => ⟨(hrf .x10).trans h0, hpcf, by rw [hrf .x20, hrf .x21, hrf .x22, hrf .x23], rfl⟩,
            fun h => by rw [h0] at h; cases h⟩
        · apply ProbEq.of_eq
          simp only [map_pure, klein1DExtract, h0, show (0#64 = 1#64) ↔ False by decide, ↓reduceIte,
            kleinNDLoopExtract, hrf .x10, hrf .x20, hrf .x21, hrf .x22, hrf .x23]
    classical
    let compF : State → ProbComp (State × Nat × Nat) := fun st =>
      if h : ∃ r' ∈ support comp1, r'.1 = st then (hcont h.choose h.choose_spec.1).choose
      else pure (st, 0, 0)
    have hbind := randCps_bind_tight
      (stTot := 28 * triRem m k + 16 * (k + 1) + 11 + 28 * q)
      (cyTot := 28 * triRem m k + 16 * (k + 1) + 11 + 28 * q)
      (st2 := capFS) (cy2 := capFS) (comp2 := compF) hrc1 (by omega)
      (fun r1' hr1' => by
        have hex : ∃ r' ∈ support comp1, r'.1 = r1'.1 := ⟨r1', hr1', rfl⟩
        dsimp only [compF]; rw [dif_pos hex]
        exact RandCps.cast_state (stF := capFS) (cyF := capFS) hex.choose_spec.2
          (hcont hex.choose hex.choose_spec.1).choose_spec.1)
      (fun r1' hr1' => by
        have h1s := hsupp1 r1' hr1'
        have hq1_le := h1s.2.2.2.1
        have hle1 := h1s.2.2.2.2.1
        dsimp only [capFS]
        rcases h1s.2.2.2.2.2.1 with h1 | h0
        · rw [if_pos h1]
          have ⟨_, _, _, hcy1⟩ := h1s.2.2.2.2.2.2.1 h1
          exact ⟨by omega, by omega⟩
        · rw [h0, if_neg (by decide)]
          have hcy1 := h1s.2.2.2.2.2.2.2 h0
          exact ⟨by omega, by omega⟩)
    obtain ⟨comp, hrc, hsupp, hmap⟩ := randCps_pre_exact (r1.thenDo r2) hbind
    have htri := triRem_succ hkm
    have htri_cur := triRem_ge_cur hkm
    refine ⟨comp, hrc.mono (by omega) (by omega), ?_, ?_⟩
    · intro res hres
      obtain ⟨rA, hrA, hrA_eq, hst_eq, hcy_eq⟩ := hsupp res hres
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hrA
      rcases hrA with ⟨r1', hr1', r2', hr2', rfl⟩
      dsimp only at hrA_eq hst_eq hcy_eq
      have hex : ∃ r' ∈ support comp1, r'.1 = r1'.1 := ⟨r1', hr1', rfl⟩
      dsimp only [compF] at hr2'; rw [dif_pos hex] at hr2'
      have h1s := hsupp1 r1' hr1'
      have hfs := (hcont hex.choose hex.choose_spec.1).choose_spec.2.1 r2' hr2'
      have hst' : hex.choose.1 = r1'.1 := hex.choose_spec.2
      obtain ⟨hmof, h18f, h19f, h25f, h26f, hpr0f, hqf, hlef, h10f, h0s, h1s'⟩ := hfs
      rw [hst'] at hqf h0s h1s'
      refine ⟨hrA_eq ▸ hmof, hrA_eq ▸ h18f, hrA_eq ▸ h19f, hrA_eq ▸ h25f, hrA_eq ▸ h26f,
        fun r hr => hrA_eq ▸ hpr0f r hr, (hrA_eq ▸ hqf).trans h1s.2.2.2.1,
        by have := h1s.2.2.2.2.1; omega, hrA_eq ▸ h10f, ?_, ?_⟩
      · intro h1f
        have h1f' : r2'.1.getReg .x10 = 1#64 := hrA_eq ▸ h1f
        rcases h1s.2.2.2.2.2.1 with h1r | h0r
        · have ⟨hpcf, hcyf, hbdf⟩ := (h1s' h1r).1 h1f'
          have ⟨_, _, _, hcy1⟩ := h1s.2.2.2.2.2.2.1 h1r
          refine ⟨hrA_eq ▸ hpcf, ?_, fun j hj => hrA_eq ▸ hbdf j hj⟩
          rw [hrA_eq, hcy_eq]; omega
        · exfalso; have ⟨h0'', _, _, _⟩ := h0s h0r; rw [h0''] at h1f'; cases h1f'
      · intro h0f
        have h0f' : r2'.1.getReg .x10 = 0#64 := hrA_eq ▸ h0f
        rcases h1s.2.2.2.2.2.1 with h1r | h0r
        · have ⟨hpcf, hcyf⟩ := (h1s' h1r).2 h0f'
          have ⟨_, _, _, hcy1⟩ := h1s.2.2.2.2.2.2.1 h1r
          exact ⟨hrA_eq ▸ hpcf, by rw [hrA_eq, hcy_eq]; omega⟩
        · have ⟨_, hpcf, hqeq, h1c⟩ := h0s h0r
          have hcy1 := h1s.2.2.2.2.2.2.2 h0r
          exact ⟨hrA_eq ▸ hpcf, by rw [hrA_eq, hqeq, hcy_eq, h1c]; omega⟩
    · rw [hmap, map_fst_randCps_bind]
      unfold kleinNDCoordLoop
      have hstep : ProbEq
          (do let r1' ← comp1
              (fun r2' : State × Nat × Nat => kleinNDLoopExtract outZPtr m r2'.1) <$> compF r1'.1)
          (do let r1' ← comp1
              match (klein1DExtract r1').1 with
              | none => pure (none, (klein1DExtract r1').2)
              | some zk => kleinNDCoordLoop m M params (k + 1) (zk :: zSuff) (klein1DExtract r1').2) := by
        refine ProbEq.bind_congr_right comp1 _ _ fun r1' hr1' => ?_
        have hex : ∃ r' ∈ support comp1, r'.1 = r1'.1 := ⟨r1', hr1', rfl⟩
        dsimp only [compF]; rw [dif_pos hex]
        have hst' : hex.choose.1 = r1'.1 := hex.choose_spec.2
        have heq_ext : klein1DExtract hex.choose = klein1DExtract r1' := by
          unfold klein1DExtract; rw [hst']
        rw [← heq_ext]; exact (hcont hex.choose hex.choose_spec.1).choose_spec.2.2
      refine hstep.trans ?_
      have hbm :
          (do let r1' ← comp1
              match (klein1DExtract r1').1 with
              | none => pure (none, (klein1DExtract r1').2)
              | some zk => kleinNDCoordLoop m M params (k + 1) (zk :: zSuff) (klein1DExtract r1').2) =
          (do let res ← klein1DExtract <$> comp1
              match res.1 with
              | none => pure (none, res.2)
              | some zk => kleinNDCoordLoop m M params (k + 1) (zk :: zSuff) res.2) := by
        simp only [bind_map_left]
      rw [hbm]
      exact ProbEq.bind_congr_left hpeq1 _

-- =====================================================================
-- Section 3: Master N-Dimensional Sampler Theorem (`kleinND_randCps`)
-- =====================================================================

/-- **Master N-Dimensional Klein Sampler Theorem (`kleinND_randCps`):**
Proves exact relocatable `RandCps` + `ProbEq` execution of `kleinNDCode` (`329` RV64IM instrs,
zero `.rodata`) matching `kleinNDModel m M params shift q`, preserving `IsCalleeSaved` + `x0, x2, x3, x4`,
strict `MemExcept` on `KleinNDWritten`, exact `qcnt256` memory update, `|w_j| < 2^{56+shift} ≤ 2^{59} < 2^{62}`,
and strict worst-case cycle bound:
`cy ≤ kleinNDFixedCyc m + 28 * (q - q') ≤ (28 * kleinTriWords m + 12 * m + 1200) + 28 * (q - q')`. -/
theorem kleinND_randCps {regions : MemoryRegions} {image : Image} {base sb outZPtr m shift retIdx : Nat}
    {s : State} {M : Nat → Nat → Int} {params : Nat → KleinCoordParam} {q : Nat}
    (hslice : SliceAt image base kleinNDCode)
    (hmem : KleinNDMemValid regions image s sb outZPtr m M params)
    (hsh : shift ≤ 3)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 m)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outZPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 shift)
    (hra : s.getReg .x1 = pcAt retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hq : qcnt256Val (rdW s (sb + KLEIN_OFF_QCNT + 0)) (rdW s (sb + KLEIN_OFF_QCNT + 8))
                     (rdW s (sb + KLEIN_OFF_QCNT + 16)) (rdW s (sb + KLEIN_OFF_QCNT + 24)) = q) :
    ∃ comp : ProbComp (State × Nat × Nat),
      RandCps image (some regions) s comp
        (kleinNDFixedCyc m + 28 * q) (kleinNDFixedCyc m + 28 * q) ∧
      (∀ res ∈ support comp,
        res.1.pc = pcAt retIdx ∧
        MemExcept s res.1 (KleinNDWritten sb outZPtr m) ∧
        (∀ r, KleinNDPreserved r → res.1.getReg r = s.getReg r) ∧
        let q' := qcnt256Val (rdW res.1 (sb + KLEIN_OFF_QCNT + 0)) (rdW res.1 (sb + KLEIN_OFF_QCNT + 8))
                             (rdW res.1 (sb + KLEIN_OFF_QCNT + 16)) (rdW res.1 (sb + KLEIN_OFF_QCNT + 24))
        q' ≤ q ∧ res.2.1 ≤ res.2.2 ∧
        res.2.2 ≤ kleinNDFixedCyc m + 28 * (q - q') ∧
        res.2.2 ≤ 28 * kleinTriWords m + 12 * m + 1200 + 28 * (q - q') ∧
        (res.1.getReg .x10 = 1#64 ∨ res.1.getReg .x10 = 0#64) ∧
        (res.1.getReg .x10 = 1#64 →
          ∀ j, j < m →
            -(2 ^ (56 + shift) : Int) ≤ (rdW res.1 (outZPtr + 8 * j)).toInt ∧
            (rdW res.1 (outZPtr + 8 * j)).toInt < (2 ^ (56 + shift) : Int) ∧
            -(2 ^ 62 : Int) < (rdW res.1 (outZPtr + 8 * j)).toInt ∧
            (rdW res.1 (outZPtr + 8 * j)).toInt < (2 ^ 62 : Int))) ∧
      ProbEq ((fun r : State × Nat × Nat => kleinNDExtract outZPtr m sb r.1) <$> comp)
             (kleinNDModel m M params shift q) := by
  have ⟨hm1, hm65, _, _, hSbuf, hQbuf, hObuf, hdisj, _, _⟩ := hmem
  have hSlt := hSbuf.lt_pow64
  have hOlt := hObuf.lt_pow64
  have hQlt := hQbuf.lt_pow64
  -- 1. Prologue (70 steps/cyc)
  obtain ⟨s1, r1, hpc1, hmo1, hsave1, h1_8, h1_9, h1_18, h1_19, h1_20, h1_21, h1_22, h1_23,
      h1_24, h1_25, h1_26, h1_pres0⟩ :=
    kleinNDPrologue_spec (regions := regions) hslice hmem hpc hx10 hx11 hx12 hx13
  have hmem1 : KleinNDMemValid regions image s1 sb outZPtr m M params :=
    hmem.of_memExcept (MemExcept.of_memOnlyIn hmo1 fun a ha1 ha2 => Or.inr (Or.inl ⟨ha1, ha2⟩))
  have h1_q : qcnt256Val (s1.getReg .x20) (s1.getReg .x21) (s1.getReg .x22) (s1.getReg .x23) = q := by
    rw [h1_20, h1_21, h1_22, h1_23, hq]
  have hz0 : (m - 1 - (m - 1)) * (m - 2 - (m - 1)) / 2 = 0 := by simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_div]
  -- 2. Coordinate loop (`k = m - 1`, i.e., `rem = m`)
  obtain ⟨compL, hrcL, hsuppL, hpeqL⟩ :=
    kleinNDCoordLoop_randCps (regions := regions) (shift := shift) (s0 := s) hslice (m - 1) (by omega)
      [] q s1 hmem1 hsave1 (by simp only [List.length_nil, Nat.sub_self]) (fun _ ht => absurd ht (by omega)) (fun _ ht => absurd ht (by omega))
      hpc1 (by rw [h1_8, hz0, Nat.mul_zero, Nat.add_zero]) h1_9 h1_18 h1_19 h1_q h1_24 h1_25 h1_26 h1_pres0
  rw [triRem_top hm1, show m - 1 + 1 = m by omega] at hrcL hsuppL
  rw [show m - 1 + 1 = m by omega] at hpeqL
  -- 3. Post-loop Shift + Epilogue continuation for each `rL ∈ support compL`
  have hcont : ∀ rL ∈ support compL,
      let q' := qcnt256Val (rL.1.getReg .x20) (rL.1.getReg .x21) (rL.1.getReg .x22) (rL.1.getReg .x23)
      ∃ compE : ProbComp (State × Nat × Nat),
        RandCps image (some regions) rL.1 compE (5 * m + 22) (5 * m + 22) ∧
        (∀ res ∈ support compE,
          res.1.pc = pcAt retIdx ∧
          MemExcept s res.1 (KleinNDWritten sb outZPtr m) ∧
          (∀ r, KleinNDPreserved r → res.1.getReg r = s.getReg r) ∧
          qcnt256Val (rdW res.1 (sb + KLEIN_OFF_QCNT + 0)) (rdW res.1 (sb + KLEIN_OFF_QCNT + 8))
                     (rdW res.1 (sb + KLEIN_OFF_QCNT + 16)) (rdW res.1 (sb + KLEIN_OFF_QCNT + 24)) = q' ∧
          res.2.1 ≤ res.2.2 ∧
          res.1.getReg .x10 = rL.1.getReg .x10 ∧
          (rL.1.getReg .x10 = 1#64 →
            res.2.2 ≤ 5 * m + 22 ∧
            ∀ j, j < m →
              -(2 ^ (56 + shift) : Int) ≤ (rdW res.1 (outZPtr + 8 * j)).toInt ∧
              (rdW res.1 (outZPtr + 8 * j)).toInt < (2 ^ (56 + shift) : Int)) ∧
          (rL.1.getReg .x10 = 0#64 → res.2.2 = 20)) ∧
        ProbEq ((fun r : State × Nat × Nat => kleinNDExtract outZPtr m sb r.1) <$> compE)
          (match (kleinNDLoopExtract outZPtr m rL.1).1 with
           | none => pure (none, (kleinNDLoopExtract outZPtr m rL.1).2)
           | some zs => pure (some (zs.map (fun z => z * (2 ^ shift : Int))), (kleinNDLoopExtract outZPtr m rL.1).2)) := by
    intro rL hrL
    dsimp only
    obtain ⟨hmoL, h18L, h19L, h25L, h26L, hpr0L, hqL, hleL, h10L, hokL, habL⟩ := hsuppL rL hrL
    have hmoL' : MemOnlyIn s1 rL.1 outZPtr (outZPtr + 8 * m) := hmoL
    have hdisj_os : outZPtr + 8 * m ≤ sb + KLEIN_OFF_SAVE ∨ sb + KLEIN_OFF_SAVE + 120 ≤ outZPtr := by
      rcases hdisj with h | h
      · exact Or.inl (by unfold KLEIN_OFF_M at h; unfold KLEIN_OFF_SAVE; omega)
      · exact Or.inr (by unfold KLEIN_OFF_QCNT at h; unfold KLEIN_OFF_SAVE; omega)
    have hdisj_oq : outZPtr + 8 * m ≤ sb + KLEIN_OFF_QCNT ∨ sb + KLEIN_OFF_QCNT + 32 ≤ outZPtr := by
      rcases hdisj with h | h
      · exact Or.inl (by unfold KLEIN_OFF_M at h; unfold KLEIN_OFF_QCNT; omega)
      · exact Or.inr h
    have hsaveL : KleinNDSaveValid rL.1 s sb := hsave1.of_memOnlyIn hSlt hdisj_os hmoL'
    rcases h10L with h1 | h0
    · -- Accept: run `kleinNDShift_spec` (`≤ 5*m+2` cyc) then `kleinNDEpilogue_spec` (`20` cyc)!
      have ⟨hpc_sh, _, hbdL⟩ := hokL h1
      set zs : List Int := (List.range m).map (fun j => (rdW rL.1 (outZPtr + 8 * j)).toInt)
      have hzs_len : zs.length = m := by rw [List.length_map, List.length_range]
      have hzs_mem : ∀ j, j < m → (rdW rL.1 (outZPtr + 8 * j)).toInt = zs.getD j 0 := fun j hj => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simp only [zs, List.getElem_map, List.getElem_range, Option.getD_some]
      have hzs_bd : ∀ j, j < m → -(2 ^ 56 : Int) ≤ zs.getD j 0 ∧ zs.getD j 0 < 2 ^ 56 := fun j hj => by
        rw [← hzs_mem j hj]; exact hbdL j hj
      obtain ⟨sSh, rSh, hpcSh, hmoSh, hrSh, hsh_vals⟩ :=
        kleinNDShift_spec (regions := regions) hslice hObuf hm1 hsh hzs_len hzs_mem hzs_bd hpc_sh h18L h19L h25L
      have hsaveSh : KleinNDSaveValid sSh s sb := hsaveL.of_memOnlyIn hSlt hdisj_os hmoSh
      obtain ⟨sEp, rEp, hpcEp, hmoEp, h10Ep, hprEp, hq0, hq1, hq2, hq3⟩ :=
        kleinNDEpilogue_spec (regions := regions) hslice hSbuf.toRead hQbuf hsaveSh hpcSh
          ((hrSh .x26 (by decide) (by decide)).trans h26L)
          ((hrSh .x1 (by decide) (by decide)).trans ((hpr0L .x1 (by decide)).trans hra))
          hret (fun r hr => (hrSh r (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)
            (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hpr0L r hr))
      rcases rSh with ⟨aS, cS, haS, hcS, hrS⟩
      have hleS := guardedRuns_steps_le_cycles hrS
      have hrun := hrS.thenDo rEp
      have hme_all : MemExcept s sEp (KleinNDWritten sb outZPtr m) := by
        have h1e : MemExcept s s1 (KleinNDWritten sb outZPtr m) :=
          MemExcept.of_memOnlyIn hmo1 fun a h1' h2' => Or.inr (Or.inl ⟨h1', h2'⟩)
        have h2e : MemExcept s1 rL.1 (KleinNDWritten sb outZPtr m) :=
          MemExcept.of_memOnlyIn hmoL' fun a h1' h2' => Or.inl ⟨h1', h2'⟩
        have h3e : MemExcept rL.1 sSh (KleinNDWritten sb outZPtr m) :=
          MemExcept.of_memOnlyIn hmoSh fun a h1' h2' => Or.inl ⟨h1', h2'⟩
        have h4e : MemExcept sSh sEp (KleinNDWritten sb outZPtr m) :=
          MemExcept.of_memOnlyIn hmoEp fun a h1' h2' => Or.inr (Or.inr ⟨h1', h2'⟩)
        exact ((h1e.trans h2e).trans h3e).trans h4e
      have hqEp : qcnt256Val (rdW sEp (sb + KLEIN_OFF_QCNT + 0)) (rdW sEp (sb + KLEIN_OFF_QCNT + 8))
                             (rdW sEp (sb + KLEIN_OFF_QCNT + 16)) (rdW sEp (sb + KLEIN_OFF_QCNT + 24)) =
                  qcnt256Val (rL.1.getReg .x20) (rL.1.getReg .x21) (rL.1.getReg .x22) (rL.1.getReg .x23) := by
        rw [hq0, hq1, hq2, hq3, hrSh .x20 (by decide) (by decide), hrSh .x21 (by decide) (by decide),
            hrSh .x22 (by decide) (by decide), hrSh .x23 (by decide) (by decide)]
      have h10Ep' : sEp.getReg .x10 = rL.1.getReg .x10 := h10Ep.trans (hrSh .x10 (by decide) (by decide))
      have houtEp : ∀ j, j < m → rdW sEp (outZPtr + 8 * j) = rdW sSh (outZPtr + 8 * j) := fun j hj =>
        hmoEp.rdW_eq (by omega) (by rcases hdisj_oq with h | h <;> omega)
      refine ⟨pure (sEp, aS + 20, cS + 20), (RandCps.of_guardedRuns hrun).mono (by omega) (by omega), ?_, ?_⟩
      · intro res hres
        simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
        dsimp only
        exact ⟨hpcEp, hme_all, hprEp, hqEp, by omega, h10Ep',
          fun _ => ⟨by omega, fun j hj => by rw [houtEp j hj]; exact (hsh_vals j hj).2⟩,
          fun h => by rw [h1] at h; cases h⟩
      · apply ProbEq.of_eq
        simp only [map_pure, kleinNDLoopExtract, kleinNDExtract, h10Ep', h1, ↓reduceIte, hqEp]
        congr 3
        rw [List.map_map]
        apply List.map_congr_left
        intro j hj
        have hjm : j < m := List.mem_range.mp hj
        simp only [Function.comp_apply]
        rw [houtEp j hjm, (hsh_vals j hjm).1, ← hzs_mem j hjm]
    · -- Abort: already at `KND_EPILOGUE_IDX`, run `kleinNDEpilogue_spec` (20 cyc)!
      have ⟨hpc_ep, _⟩ := habL h0
      obtain ⟨sEp, rEp, hpcEp, hmoEp, h10Ep, hprEp, hq0, hq1, hq2, hq3⟩ :=
        kleinNDEpilogue_spec (regions := regions) hslice hSbuf.toRead hQbuf hsaveL hpc_ep h26L
          ((hpr0L .x1 (by decide)).trans hra) hret hpr0L
      have hme_all : MemExcept s sEp (KleinNDWritten sb outZPtr m) := by
        have h1e : MemExcept s s1 (KleinNDWritten sb outZPtr m) :=
          MemExcept.of_memOnlyIn hmo1 fun a h1' h2' => Or.inr (Or.inl ⟨h1', h2'⟩)
        have h2e : MemExcept s1 rL.1 (KleinNDWritten sb outZPtr m) :=
          MemExcept.of_memOnlyIn hmoL' fun a h1' h2' => Or.inl ⟨h1', h2'⟩
        have h4e : MemExcept rL.1 sEp (KleinNDWritten sb outZPtr m) :=
          MemExcept.of_memOnlyIn hmoEp fun a h1' h2' => Or.inr (Or.inr ⟨h1', h2'⟩)
        exact (h1e.trans h2e).trans h4e
      have hqEp : qcnt256Val (rdW sEp (sb + KLEIN_OFF_QCNT + 0)) (rdW sEp (sb + KLEIN_OFF_QCNT + 8))
                             (rdW sEp (sb + KLEIN_OFF_QCNT + 16)) (rdW sEp (sb + KLEIN_OFF_QCNT + 24)) =
                  qcnt256Val (rL.1.getReg .x20) (rL.1.getReg .x21) (rL.1.getReg .x22) (rL.1.getReg .x23) := by
        rw [hq0, hq1, hq2, hq3]
      refine ⟨pure (sEp, 20, 20), (RandCps.of_guardedRuns rEp).mono (by omega) (by omega), ?_, ?_⟩
      · intro res hres
        simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
        exact ⟨hpcEp, hme_all, hprEp, hqEp, le_rfl, h10Ep,
          (fun h => by rw [h0] at h; cases h), fun _ => rfl⟩
      · apply ProbEq.of_eq
        simp only [map_pure, kleinNDLoopExtract, kleinNDExtract, h10Ep, h0,
          show (0#64 = 1#64) ↔ False by decide, ↓reduceIte, hqEp]
  classical
  let compE : State → ProbComp (State × Nat × Nat) := fun st =>
    if h : ∃ r' ∈ support compL, r'.1 = st then (hcont h.choose h.choose_spec.1).choose
    else pure (st, 0, 0)
  have hbind := hrcL.bind (comp2 := compE) (fun rL hrL => by
    have hex : ∃ r' ∈ support compL, r'.1 = rL.1 := ⟨rL, hrL, rfl⟩
    dsimp only [compE]; rw [dif_pos hex]
    exact RandCps.cast_state (stF := fun _ => 5 * m + 22) (cyF := fun _ => 5 * m + 22) hex.choose_spec.2
      (hcont hex.choose hex.choose_spec.1).choose_spec.1)
  obtain ⟨comp, hrc, hsupp, hmap⟩ := randCps_pre_exact r1 hbind
  have hfix_spec := kleinNDFixedCyc_le_spec hm1 hm65
  have hpow59_lt : (2 ^ (56 + shift) : Int) ≤ (2 ^ 59 : Int) := by
    have : (2 ^ (56 + shift) : Nat) ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  refine ⟨comp, hrc.mono (by unfold kleinNDFixedCyc; omega) (by unfold kleinNDFixedCyc; omega), ?_, ?_⟩
  · intro res hres
    obtain ⟨rA, hrA, hrA_eq, hst_eq, hcy_eq⟩ := hsupp res hres
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hrA
    rcases hrA with ⟨rL, hrL, rE, hrE, rfl⟩
    dsimp only at hrA_eq hst_eq hcy_eq
    have hex : ∃ r' ∈ support compL, r'.1 = rL.1 := ⟨rL, hrL, rfl⟩
    dsimp only [compE] at hrE; rw [dif_pos hex] at hrE
    have hLs := hsuppL rL hrL
    have hEs := (hcont hex.choose hex.choose_spec.1).choose_spec.2.1 rE hrE
    have hst' : hex.choose.1 = rL.1 := hex.choose_spec.2
    obtain ⟨hpcE, hmeE, hprE, hqE, hleE, h10E, hokE, habE⟩ := hEs
    rw [hst'] at hqE h10E hokE habE
    have hcy_bd : res.2.2 ≤ kleinNDFixedCyc m + 28 * (q - qcnt256Val
        (rdW res.1 (sb + KLEIN_OFF_QCNT + 0)) (rdW res.1 (sb + KLEIN_OFF_QCNT + 8))
        (rdW res.1 (sb + KLEIN_OFF_QCNT + 16)) (rdW res.1 (sb + KLEIN_OFF_QCNT + 24))) := by
      rw [hrA_eq, hqE, hcy_eq]; unfold kleinNDFixedCyc
      rcases hLs.2.2.2.2.2.2.2.2.1 with h1 | h0
      · have ⟨_, hcyL, _⟩ := hLs.2.2.2.2.2.2.2.2.2.1 h1
        have ⟨hcyE, _⟩ := hokE h1
        omega
      · have ⟨_, hcyL⟩ := hLs.2.2.2.2.2.2.2.2.2.2 h0
        have hcyE := habE h0
        omega
    refine ⟨hrA_eq ▸ hpcE, hrA_eq ▸ hmeE, fun r hr => hrA_eq ▸ hprE r hr,
      by rw [hrA_eq, hqE]; exact hLs.2.2.2.2.2.2.1,
      by have := hLs.2.2.2.2.2.2.2.1; omega, hcy_bd, by omega,
      by rw [hrA_eq, h10E]; exact hLs.2.2.2.2.2.2.2.2.1, ?_⟩
    intro h1 j hj
    have h1L : rL.1.getReg .x10 = 1#64 := by rw [← h10E, ← hrA_eq]; exact h1
    have ⟨hlo, hhi⟩ := (hokE h1L).2 j hj
    rw [hrA_eq]
    exact ⟨hlo, hhi, by omega, by omega⟩
  · rw [hmap, map_fst_randCps_bind]
    unfold kleinNDModel
    have hstep : ProbEq
        (do let rL ← compL
            (fun rE : State × Nat × Nat => kleinNDExtract outZPtr m sb rE.1) <$> compE rL.1)
        (do let rL ← compL
            match (kleinNDLoopExtract outZPtr m rL.1).1 with
            | none => pure (none, (kleinNDLoopExtract outZPtr m rL.1).2)
            | some zs => pure (some (zs.map (fun z => z * (2 ^ shift : Int))), (kleinNDLoopExtract outZPtr m rL.1).2)) := by
      refine ProbEq.bind_congr_right compL _ _ fun rL hrL => ?_
      have hex : ∃ r' ∈ support compL, r'.1 = rL.1 := ⟨rL, hrL, rfl⟩
      dsimp only [compE]; rw [dif_pos hex]
      have hst' : hex.choose.1 = rL.1 := hex.choose_spec.2
      have heq_ext : kleinNDLoopExtract outZPtr m hex.choose.1 = kleinNDLoopExtract outZPtr m rL.1 := by
        rw [hst']
      rw [← heq_ext]; exact (hcont hex.choose hex.choose_spec.1).choose_spec.2.2
    refine hstep.trans ?_
    have hbm :
        (do let rL ← compL
            match (kleinNDLoopExtract outZPtr m rL.1).1 with
            | none => pure (none, (kleinNDLoopExtract outZPtr m rL.1).2)
            | some zs => pure (some (zs.map (fun z => z * (2 ^ shift : Int))), (kleinNDLoopExtract outZPtr m rL.1).2)) =
        (do let res ← (fun r : State × Nat × Nat => kleinNDLoopExtract outZPtr m r.1) <$> compL
            match res.1 with
            | none => pure (none, res.2)
            | some zs => pure (some (zs.map (fun z => z * (2 ^ shift : Int))), res.2)) := by
      simp only [bind_map_left]
    rw [hbm]
    exact ProbEq.bind_congr_left hpeqL _

end Submission.Klein
