import Submission.Klein.Klein1DRand

/-!
# `dim-65` Klein 1D Master Sampler Proof (`Klein1DMain`)

Proves the master relocatable `RandCps` + `ProbEq` theorem `klein1D_randCps` for `klein1DCode`
(192 instrs) matching `klein1DModel`, with zero memory writes, strict register preservation,
`z_j ∈ [-2^56, 2^56)`, and worst-case cycle bound `cy ≤ 28 * (q - q') + (if accepted then 0 else 10)`.

Zero `sorry`, zero `native_decide`, zero `RiscvArtifact` imports.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Submission.Klein

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Rand
open OracleComp MeasureTheory ProbabilityTheory

instance instDecKlein1DPreserved (r : Reg) : Decidable (Klein1DPreserved r) := by
  unfold Klein1DPreserved; infer_instance

/-- State-only projection of `klein1DExtract` (so `(fun r => klein1DExtractSt r.1) <$> comp` matches `hmap`). -/
def klein1DExtractSt (s : State) : Option Int × Nat :=
  klein1DExtract (s, 0, 0)

-- =====================================================================
-- Section 4: Master 1D Sampler Theorem (`klein1D_randCps`)
-- =====================================================================

/-- Exact spec of `vnAccept` (`[184..191]`, `≤ 7` steps / `≤ 7` cycles):
checks `z_cand ∈ [-2^56, 2^56)` and exits to `base + 192` with `(x10 = 1, x11 = z_cand)` or `x10 = 0`. -/
theorem vnAccept_spec {regions : MemoryRegions} {image : Image} {base : Nat} {s : State}
    (hslice : SliceAt image base klein1DCode)
    (hpc : s.pc = pcAt (base + K1D_VNACCEPT_IDX)) :
    let z := s.getReg .x17
    ∃ s' : State, GuardedRunsLe regions image s s' 7 7 ∧
      s'.pc = pcAt (base + K1D_EXIT_IDX) ∧ s'.mem = s.mem ∧
      (∀ r, Klein1DPreserved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x20 = s.getReg .x20 ∧ s'.getReg .x21 = s.getReg .x21 ∧
      s'.getReg .x22 = s.getReg .x22 ∧ s'.getReg .x23 = s.getReg .x23 ∧
      (if -(2 ^ 56 : Int) ≤ z.toInt ∧ z.toInt < 2 ^ 56 then
        s'.getReg .x10 = 1#64 ∧ s'.getReg .x11 = z
      else
        s'.getReg .x10 = 0#64) := by
  dsimp only
  set z := s.getReg .x17
  have hd := slice_k1d_done hslice
  have hpc0 : s.pc = pcAt (base + 182 + 2) := by rw [hpc]; unfold K1D_VNACCEPT_IDX; congr 1
  obtain ⟨s1, r1, hpc1, hm1, hv1, hr1⟩ :=
    step_srai_ex (regions := regions) (fetch_of_slice hd (k := 2) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hv2, hr2⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hd (k := 3) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hv3, hr3⟩ :=
    step_sltiu_ex (regions := regions) (fetch_of_slice hd (k := 4) (by decide) hpc2) hpc2 (by decide)
  have hpc3' : s3.pc = pcAt (base + 182 + 5) := by rw [hpc3]; try congr 1
  have hpc3'' : s3.pc = pcAt (base + 187) := hpc3'
  have h3_7 : s3.getReg .x7 =
      if BitVec.ult (BitVec.sshiftRight z 56 + 1#64) 2#64 then 1#64 else 0#64 := by
    rw [hv3, hv2, hv1, show (56#6).toNat = 56 from rfl, sext12_one,
        show signExtend12 (2 : BitVec 12) = 2#64 from rfl]
  have h3_oth : ∀ r, r ≠ .x6 → r ≠ .x7 → s3.getReg r = s.getReg r :=
    fun r h6 h7 => (hr3 r h7).trans ((hr2 r h6).trans (hr1 r h6))
  have hrun3 : GuardedRuns regions image s s3 3 3 := (r1.thenDo r2).thenDo r3
  by_cases hok : -(2 ^ 56 : Int) ≤ z.toInt ∧ z.toInt < 2 ^ 56
  · have hult : BitVec.ult (BitVec.sshiftRight z 56 + 1#64) 2#64 = true :=
      (bv64_range56_iff z).mpr hok
    have hne0 : s3.getReg .x7 ≠ s3.getReg .x0 := by rw [h3_7, hult, getReg_x0]; decide
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hd (k := 5) (by decide) hpc3') hpc3' hne0
    obtain ⟨s5, r5, hpc5, hm5, hv5, hr5⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hd (k := 6) (by decide) hpc4) hpc4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hv6, hr6⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hd (k := 7) (by decide) hpc5) hpc5 (by decide)
    have hpc6' : s6.pc = pcAt (base + 182 + 8) := by rw [hpc6]; try congr 1
    have hpc6'' : s6.pc = pcAt (base + 190) := hpc6'
    obtain ⟨s7, r7, hpc7, hm7, hr7⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hd (k := 8) (by decide) hpc6') hpc6''
        (pcAt_add_signExtend21_rel (by decide) (by decide))
    have h7_oth : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → s7.getReg r = s.getReg r :=
      fun r h6 h7 h10 h11 =>
        (hr7 r).trans ((hr6 r h11).trans ((hr5 r h10).trans ((hr4 r).trans (h3_oth r h6 h7))))
    simp only [hok, and_self, ↓reduceIte]
    refine ⟨s7, GuardedRunsLe.of_exact ((((hrun3.thenDo r4).thenDo r5).thenDo r6).thenDo r7),
      hpc7, by rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1],
      fun r hp => by
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact h7_oth _ (by decide) (by decide) (by decide) (by decide),
      h7_oth .x20 (by decide) (by decide) (by decide) (by decide),
      h7_oth .x21 (by decide) (by decide) (by decide) (by decide),
      h7_oth .x22 (by decide) (by decide) (by decide) (by decide),
      h7_oth .x23 (by decide) (by decide) (by decide) (by decide),
      by rw [hr7 .x10, hr6 .x10 (by decide), hv5, sext12_one],
      by rw [hr7 .x11, hv6, hr5 .x17 (by decide), hr4 .x17, h3_oth .x17 (by decide) (by decide)]⟩
  · have hultf : BitVec.ult (BitVec.sshiftRight z 56 + 1#64) 2#64 = false :=
      Bool.eq_false_iff.mpr fun h => hok ((bv64_range56_iff z).mp h)
    have heq0 : s3.getReg .x7 = s3.getReg .x0 := by rw [h3_7, hultf, getReg_x0]; rfl
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hd (k := 5) (by decide) hpc3') hpc3''
        heq0 (pcAt_add_signExtend13_rel (by decide) (by decide))
    have hpc4' : s4.pc = pcAt (base + 182 + 9) := by rw [hpc4]; unfold K1D_ABORT_IDX; congr 1
    obtain ⟨s5, r5, hpc5, hm5, hv5, hr5⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hd (k := 9) (by decide) hpc4') hpc4' (by decide)
    have h5_oth : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → s5.getReg r = s.getReg r :=
      fun r h6 h7 h10 => (hr5 r h10).trans ((hr4 r).trans (h3_oth r h6 h7))
    simp only [hok, ↓reduceIte]
    refine ⟨s5, (GuardedRunsLe.of_exact ((hrun3.thenDo r4).thenDo r5)).mono (by decide) (by decide),
      by rw [hpc5]; unfold K1D_EXIT_IDX; congr 1, by rw [hm5, hm4, hm3, hm2, hm1],
      fun r hp => by
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact h5_oth _ (by decide) (by decide) (by decide),
      h5_oth .x20 (by decide) (by decide) (by decide),
      h5_oth .x21 (by decide) (by decide) (by decide),
      h5_oth .x22 (by decide) (by decide) (by decide),
      h5_oth .x23 (by decide) (by decide) (by decide),
      by rw [hv5, sext12_zero]⟩


/-- Single-step abort epilogue at index `191`: sets `x10 = 0#64` and falls through to `192`. -/
private theorem k1d_abortExit_spec {regions : MemoryRegions} {image : Image} {base : Nat} {s : State}
    (hslice : SliceAt image base klein1DCode)
    (hpc : s.pc = pcAt (base + K1D_ABORT_IDX)) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (base + K1D_EXIT_IDX) ∧ s'.mem = s.mem ∧
      s'.getReg .x10 = 0#64 ∧ (∀ r, r ≠ .x10 → s'.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hv1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_k1d_at (slice_k1d_done hslice) (k := 9) (by decide) hpc) hpc (by decide)
  exact ⟨s1, r1, by rw [hpc1]; congr 1, hm1, by rw [hv1, sext12_zero], hr1⟩

/-- Helper: compose `klein1DVN_randCps` from `K1D_VNSTART_IDX` (`129`) through `vnAccept_spec` /
`k1d_abortExit_spec` / recursive `klein1D` continuation! -/
private theorem k1d_after_bernE {regions : MemoryRegions} {image : Image} {base paramPtr savePtr : Nat}
    {p : KleinCoordParam} {c_fp qPrev : Nat} {z_base : Int}
    (hslice : SliceAt image base klein1DCode)
    (ih : ∀ q' < qPrev, ∀ s' : State,
      Klein1DMemValid regions image s' paramPtr savePtr p →
      s'.pc = pcAt base →
      s'.getReg .x9 = BitVec.ofNat 64 paramPtr →
      s'.getReg .x26 = BitVec.ofNat 64 savePtr →
      s'.getReg .x27 = BitVec.ofNat 64 c_fp →
      (s'.getReg .x16).toInt = z_base →
      qcnt256Val (s'.getReg .x20) (s'.getReg .x21) (s'.getReg .x22) (s'.getReg .x23) = q' →
      ∃ comp : ProbComp (State × Nat × Nat),
        RandCps image (some regions) s' comp (28 * q' + 10) (28 * q' + 10) ∧
        (∀ res ∈ support comp,
          res.1.pc = pcAt (base + K1D_EXIT_IDX) ∧ res.1.mem = s'.mem ∧
          (∀ r, Klein1DPreserved r → res.1.getReg r = s'.getReg r) ∧
          let qf := qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23)
          qf ≤ q' ∧ res.2.1 ≤ res.2.2 ∧
          (res.1.getReg .x10 = 1#64 ∨ res.1.getReg .x10 = 0#64) ∧
          (res.1.getReg .x10 = 1#64 →
            -(2 ^ 56 : Int) ≤ (res.1.getReg .x11).toInt ∧ (res.1.getReg .x11).toInt < 2 ^ 56 ∧
            qf + 6 ≤ q' ∧ res.2.2 ≤ 28 * (q' - qf)) ∧
          (res.1.getReg .x10 = 0#64 → res.2.2 ≤ 28 * (q' - qf) + 10)) ∧
        ProbEq (klein1DExtract <$> comp) (klein1DModel p c_fp z_base q'))
    {q2 : Nat} (hq2_lt : q2 < qPrev) (hq2_le : q2 ≤ qPrev - 5)
    {s : State} {pFrac : BitVec 64} {zCand : Int}
    (hmem : Klein1DMemValid regions image s paramPtr savePtr p)
    (hpc : s.pc = pcAt (base + K1D_VNSTART_IDX))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 paramPtr)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 savePtr)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 c_fp)
    (hx16 : (s.getReg .x16).toInt = z_base)
    (hx12 : s.getReg .x12 = pFrac)
    (hx17 : (s.getReg .x17).toInt = zCand)
    (hq2_eq : qcnt256Val (s.getReg .x20) (s.getReg .x21) (s.getReg .x22) (s.getReg .x23) = q2) :
    ∃ comp : ProbComp (State × Nat × Nat),
      RandCps image (some regions) s comp (28 * q2 + 18) (28 * q2 + 18) ∧
      (∀ res ∈ support comp,
        res.1.pc = pcAt (base + K1D_EXIT_IDX) ∧ res.1.mem = s.mem ∧
        (∀ r, Klein1DPreserved r → res.1.getReg r = s.getReg r) ∧
        let qf := qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23)
        qf ≤ q2 ∧ res.2.1 ≤ res.2.2 ∧
        (res.1.getReg .x10 = 1#64 ∨ res.1.getReg .x10 = 0#64) ∧
        (res.1.getReg .x10 = 1#64 →
          -(2 ^ 56 : Int) ≤ (res.1.getReg .x11).toInt ∧ (res.1.getReg .x11).toInt < 2 ^ 56 ∧
          qf + 1 ≤ q2 ∧ res.2.2 ≤ 28 * (q2 - qf) + 1) ∧
        (res.1.getReg .x10 = 0#64 → res.2.2 ≤ 28 * (q2 - qf) + 11)) ∧
      ProbEq (klein1DExtract <$> comp)
        (do let rvn ← klein1DVN pFrac.toNat 1 q2
            match rvn.1 with
            | none => pure (none, rvn.2)
            | some false => klein1DModel p c_fp z_base (min rvn.2 (qPrev - 5))
            | some true =>
              if -(2 ^ 56 : Int) ≤ zCand ∧ zCand < 2 ^ 56 then pure (some zCand, rvn.2)
              else pure (none, rvn.2)) := by
  obtain ⟨s1, r1, hpc1, hm1, hv1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 0) (by decide) hpc) hpc (by decide)
  have hpc1' : s1.pc = pcAt (base + K1D_VNLOOP_IDX) := by rw [hpc1]; try congr 1
  obtain ⟨compVN, hrcVN, hsuppVN, hpeqVN⟩ :=
    klein1DVN_randCps (regions := regions) hslice q2 1 s1 pFrac (by decide) (by decide) hpc1'
      ((hr1 .x12 (by decide)).trans hx12) (by rw [hv1, sext12_one])
      (by rw [hr1 .x20 (by decide), hr1 .x21 (by decide), hr1 .x22 (by decide), hr1 .x23 (by decide), hq2_eq])
  have hne_acc_out := pcAt_k1d_ne hslice (a := K1D_VNACCEPT_IDX) (b := K1D_OUTER_IDX) (by decide) (by decide) (by decide)
  have hne_out_acc := pcAt_k1d_ne hslice (a := K1D_OUTER_IDX) (b := K1D_VNACCEPT_IDX) (by decide) (by decide) (by decide)
  have hne_ab_acc := pcAt_k1d_ne hslice (a := K1D_ABORT_IDX) (b := K1D_VNACCEPT_IDX) (by decide) (by decide) (by decide)
  have hne_ab_out := pcAt_k1d_ne hslice (a := K1D_ABORT_IDX) (b := K1D_OUTER_IDX) (by decide) (by decide) (by decide)
  let capVN : State → Nat := fun st =>
    let q3 := qcnt256Val (st.getReg .x20) (st.getReg .x21) (st.getReg .x22) (st.getReg .x23)
    if st.pc = pcAt (base + K1D_VNACCEPT_IDX) then 7
    else if st.pc = pcAt (base + K1D_ABORT_IDX) then 1
    else 28 * q3 + 10
  have hcontVN : ∀ rvn ∈ support compVN,
      ∃ compC : ProbComp (State × Nat × Nat),
        RandCps image (some regions) rvn.1 compC (capVN rvn.1) (capVN rvn.1) ∧
        (∀ res ∈ support compC,
          res.1.pc = pcAt (base + K1D_EXIT_IDX) ∧ res.1.mem = s.mem ∧
          (∀ r, Klein1DPreserved r → res.1.getReg r = s.getReg r) ∧
          let q3 := qcnt256Val (rvn.1.getReg .x20) (rvn.1.getReg .x21) (rvn.1.getReg .x22) (rvn.1.getReg .x23)
          let qf := qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23)
          qf ≤ q3 ∧ res.2.1 ≤ res.2.2 ∧
          (res.1.getReg .x10 = 1#64 ∨ res.1.getReg .x10 = 0#64) ∧
          (rvn.1.pc = pcAt (base + K1D_VNACCEPT_IDX) → qf = q3 ∧ res.2.2 ≤ 7) ∧
          (rvn.1.pc = pcAt (base + K1D_ABORT_IDX) → res.1.getReg .x10 = 0#64 ∧ qf = q3 ∧ res.2.2 = 1) ∧
          (rvn.1.pc = pcAt (base + K1D_OUTER_IDX) →
            (res.1.getReg .x10 = 1#64 → qf + 6 ≤ q3 ∧ res.2.2 ≤ 28 * (q3 - qf)) ∧
            (res.1.getReg .x10 = 0#64 → res.2.2 ≤ 28 * (q3 - qf) + 10)) ∧
          (res.1.getReg .x10 = 1#64 → -(2 ^ 56 : Int) ≤ (res.1.getReg .x11).toInt ∧ (res.1.getReg .x11).toInt < 2 ^ 56)) ∧
        ProbEq (klein1DExtract <$> compC)
          (match (vnExtract base rvn.1).1 with
           | none => pure (none, (vnExtract base rvn.1).2)
           | some false => klein1DModel p c_fp z_base (min (vnExtract base rvn.1).2 (qPrev - 5))
           | some true =>
             if -(2 ^ 56 : Int) ≤ zCand ∧ zCand < 2 ^ 56 then pure (some zCand, (vnExtract base rvn.1).2)
             else pure (none, (vnExtract base rvn.1).2)) := by
    intro rvn hrvn
    obtain ⟨hmv, hprv, h17v, hpcv, hq3_le, _, _, _, _⟩ := hsuppVN rvn hrvn
    set q3 := qcnt256Val (rvn.1.getReg .x20) (rvn.1.getReg .x21) (rvn.1.getReg .x22) (rvn.1.getReg .x23)
    have hmv' : rvn.1.mem = s.mem := hmv.trans hm1
    have hprv' : ∀ r, Klein1DPreserved r → rvn.1.getReg r = s.getReg r := fun r hp =>
      (hprv r hp).trans (hr1 r (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
    have h17v' : (rvn.1.getReg .x17).toInt = zCand := by rw [h17v, hr1 .x17 (by decide), hx17]
    rcases hpcv with hacc | hout | hab
    · -- some true (pc = 184): run vnAccept_spec!
      obtain ⟨sf, rf, hpcf, hmf, hprf, h20, h21, h22, h23, hresf⟩ := vnAccept_spec (regions := regions) hslice hacc
      rcases rf with ⟨af, cf, haf, hcf, hrf_run⟩
      have hle_f := guardedRuns_steps_le_cycles hrf_run
      have hqf : qcnt256Val (sf.getReg .x20) (sf.getReg .x21) (sf.getReg .x22) (sf.getReg .x23) = q3 := by
        rw [h20, h21, h22, h23]
      have hcap_acc : capVN rvn.1 = 7 := by dsimp only [capVN]; rw [hacc, if_pos rfl]
      refine ⟨pure (sf, af, cf), (RandCps.of_guardedRuns hrf_run).mono (by rw [hcap_acc]; exact haf) (by rw [hcap_acc]; exact hcf), ?_, ?_⟩
      · intro res hres
        simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
        refine ⟨hpcf, hmf.trans hmv', fun r hp => (hprf r hp).trans (hprv' r hp),
          by rw [hqf], hle_f, ?_, fun _ => ⟨hqf, hcf⟩,
          fun h => absurd (hacc.symm.trans h) hne_ab_acc.symm,
          fun h => absurd (hacc.symm.trans h) hne_acc_out, ?_⟩
        · split_ifs at hresf
          · exact Or.inl hresf.1
          · exact Or.inr hresf
        · intro h10
          by_cases hrg : -(2 ^ 56 : Int) ≤ (rvn.1.getReg .x17).toInt ∧ (rvn.1.getReg .x17).toInt < 2 ^ 56
          · rw [if_pos hrg] at hresf; rw [hresf.2]; exact hrg
          · rw [if_neg hrg] at hresf; rw [hresf] at h10; cases h10
      · apply ProbEq.of_eq
        simp only [vnExtract, hacc, ↓reduceIte, map_pure, klein1DExtract, hqf]
        by_cases hrg : -(2 ^ 56 : Int) ≤ zCand ∧ zCand < 2 ^ 56
        · have hrg' : -(2 ^ 56 : Int) ≤ (rvn.1.getReg .x17).toInt ∧ (rvn.1.getReg .x17).toInt < 2 ^ 56 := by
            rw [h17v']; exact hrg
          rw [if_pos hrg'] at hresf
          simp only [hrg, and_self, hresf.1, hresf.2, h17v', ↓reduceIte]; rfl
        · have hrg' : ¬(-(2 ^ 56 : Int) ≤ (rvn.1.getReg .x17).toInt ∧ (rvn.1.getReg .x17).toInt < 2 ^ 56) := by
            rw [h17v']; exact hrg
          rw [if_neg hrg'] at hresf
          simp only [hrg, hresf, show (0#64 = 1#64) ↔ False by decide, ↓reduceIte]; rfl
    · -- some false (pc = 0): invoke ih at q3 <= q2 < qPrev!
      obtain ⟨comp_r, hrc_r, hsupp_r, hpeq_r⟩ :=
        ih q3 (by omega) rvn.1 (hmem.of_mem_eq hmv') hout
          ((hprv' .x9 (by decide)).trans hx9) ((hprv' .x26 (by decide)).trans hx26)
          ((hprv' .x27 (by decide)).trans hx27) (by rw [hprv' .x16 (by decide), hx16]) rfl
      have hcap_out : capVN rvn.1 = 28 * q3 + 10 := by
        dsimp only [capVN]; rw [hout, if_neg hne_out_acc, if_neg hne_ab_out.symm]
      refine ⟨comp_r, hrc_r.mono (by rw [hcap_out]) (by rw [hcap_out]), ?_, ?_⟩
      · intro res hres
        obtain ⟨hpcf, hmf, hprf, hqf, hlef, h10, hok, habf⟩ := hsupp_r res hres
        exact ⟨hpcf, hmf.trans hmv', fun r hp => (hprf r hp).trans (hprv' r hp),
          hqf, hlef, h10,
          fun h => absurd (hout.symm.trans h) hne_out_acc,
          fun h => absurd (hout.symm.trans h) hne_ab_out.symm,
          fun _ => ⟨fun h1 => let ⟨_, _, a, b⟩ := hok h1; ⟨a, b⟩, habf⟩,
          fun h1 => let ⟨a, b, _, _⟩ := hok h1; ⟨a, b⟩⟩
      · simp only [vnExtract, hout, hne_out_acc, ↓reduceIte]
        change ProbEq _ (klein1DModel p c_fp z_base (min q3 (qPrev - 5)))
        rw [Nat.min_eq_left (by omega : q3 ≤ qPrev - 5)]
        exact hpeq_r
    · -- none (abort at 191): run k1d_abortExit_spec (1 step/cyc)!
      obtain ⟨sf, rf, hpcf, hmf, h10f, hrf⟩ := k1d_abortExit_spec (regions := regions) hslice hab
      have hqf : qcnt256Val (sf.getReg .x20) (sf.getReg .x21) (sf.getReg .x22) (sf.getReg .x23) = q3 := by
        rw [hrf .x20 (by decide), hrf .x21 (by decide), hrf .x22 (by decide), hrf .x23 (by decide)]
      have hcap_ab : capVN rvn.1 = 1 := by
        dsimp only [capVN]; rw [hab, if_neg hne_ab_acc, if_pos rfl]
      refine ⟨pure (sf, 1, 1), (RandCps.of_guardedRuns rf).mono (by rw [hcap_ab]) (by rw [hcap_ab]), ?_, ?_⟩
      · intro res hres
        simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
        exact ⟨hpcf, hmf.trans hmv',
          fun r hp => (hrf r (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hprv' r hp),
          by rw [hqf], le_rfl, Or.inr h10f,
          fun h => absurd (hab.symm.trans h) hne_ab_acc,
          fun _ => ⟨h10f, hqf, rfl⟩,
          fun h => absurd (hab.symm.trans h) hne_ab_out,
          fun h1 => by rw [h10f] at h1; cases h1⟩
      · apply ProbEq.of_eq
        simp only [vnExtract, hab, hne_ab_acc, hne_ab_out, ↓reduceIte, map_pure, klein1DExtract, h10f, hqf,
          show (0#64 = 1#64) ↔ False by decide]; rfl
  classical
  let compC : State → ProbComp (State × Nat × Nat) := fun st =>
    if h : ∃ rvn ∈ support compVN, rvn.1 = st then (hcontVN h.choose h.choose_spec.1).choose
    else pure (st, 0, 0)
  have hbind := randCps_bind_tight
    (stTot := 28 * q2 + 10) (cyTot := 28 * q2 + 10)
    (st2 := capVN) (cy2 := capVN) (comp2 := compC) hrcVN le_rfl
    (fun rvn hrvn => by
      have hex : ∃ r' ∈ support compVN, r'.1 = rvn.1 := ⟨rvn, hrvn, rfl⟩
      dsimp only [compC]; rw [dif_pos hex]
      exact RandCps.cast_state (stF := capVN) (cyF := capVN) hex.choose_spec.2
        (hcontVN hex.choose hex.choose_spec.1).choose_spec.1)
    (fun rvn hrvn => by
      have hv_s := hsuppVN rvn hrvn
      have hq3_le := hv_s.2.2.2.2.1
      have hle_v := hv_s.2.2.2.2.2.1
      dsimp only [capVN]
      rcases hv_s.2.2.2.1 with hacc | hout | hab
      · rw [if_pos hacc]
        have ⟨_, hcyv⟩ := hv_s.2.2.2.2.2.2.2.2 hacc
        exact ⟨by omega, by omega⟩
      · rw [if_neg (by rw [hout]; exact hne_out_acc), if_neg (by rw [hout]; exact hne_ab_out.symm)]
        have ⟨_, hcyv⟩ := hv_s.2.2.2.2.2.2.2.1 hout
        exact ⟨by omega, by omega⟩
      · rw [if_neg (by rw [hab]; exact hne_ab_acc), if_pos hab]
        have hcyv := hv_s.2.2.2.2.2.2.1 hab
        exact ⟨by omega, by omega⟩)
  obtain ⟨comp, hrc, hsupp, hmap⟩ := randCps_pre_exact r1 hbind
  refine ⟨comp, hrc.mono (by omega) (by omega), ?_, ?_⟩
  · intro res hres
    obtain ⟨r1', hr1', hr1_eq, hst_eq, hcy_eq⟩ := hsupp res hres
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr1'
    rcases hr1' with ⟨rvn, hrvn, r2', hr2', rfl⟩
    dsimp only at hr1_eq hst_eq hcy_eq
    have hex : ∃ r' ∈ support compVN, r'.1 = rvn.1 := ⟨rvn, hrvn, rfl⟩
    dsimp only [compC] at hr2'; rw [dif_pos hex] at hr2'
    have hv_spec := hsuppVN rvn hrvn
    have hc_spec := (hcontVN hex.choose hex.choose_spec.1).choose_spec.2.1 r2' hr2'
    have hst_eq' : hex.choose.1 = rvn.1 := hex.choose_spec.2
    obtain ⟨hpcf, hmf, hprf, hqf, hlef, h10, hacc_s, hab_s, hout_s, hrg_s⟩ := hc_spec
    rw [hst_eq'] at hqf hacc_s hab_s hout_s
    refine ⟨hr1_eq ▸ hpcf, hr1_eq ▸ hmf, fun r hp => hr1_eq ▸ hprf r hp,
      by rw [hr1_eq]; exact hqf.trans hv_spec.2.2.2.2.1,
      by have := hv_spec.2.2.2.2.2.1; omega, hr1_eq ▸ h10, ?_, ?_⟩
    · intro h1
      have h1' : r2'.1.getReg .x10 = 1#64 := hr1_eq ▸ h1
      have ⟨hlo, hhi⟩ := hrg_s h1'
      refine ⟨hr1_eq ▸ hlo, hr1_eq ▸ hhi, ?_, ?_⟩
      · rcases hv_spec.2.2.2.1 with hacc | hout | hab
        · have ⟨heq, _⟩ := hacc_s hacc; have ⟨hge1, _⟩ := hv_spec.2.2.2.2.2.2.2.2 hacc
          rw [hr1_eq, heq]; exact hge1
        · have ⟨hge6, _⟩ := (hout_s hout).1 h1'; have ⟨hge1, _⟩ := hv_spec.2.2.2.2.2.2.2.1 hout
          rw [hr1_eq]; omega
        · exfalso; have ⟨h0, _, _⟩ := hab_s hab; rw [h0] at h1'; cases h1'
      · rw [hr1_eq, hcy_eq]
        rcases hv_spec.2.2.2.1 with hacc | hout | hab
        · have ⟨heq, hle7⟩ := hacc_s hacc; have ⟨_, hcyv⟩ := hv_spec.2.2.2.2.2.2.2.2 hacc
          rw [heq]; omega
        · have ⟨_, hcyc⟩ := (hout_s hout).1 h1'; have ⟨_, hcyv⟩ := hv_spec.2.2.2.2.2.2.2.1 hout
          omega
        · exfalso; have ⟨h0, _, _⟩ := hab_s hab; rw [h0] at h1'; cases h1'
    · intro h0
      have h0' : r2'.1.getReg .x10 = 0#64 := hr1_eq ▸ h0
      rw [hr1_eq, hcy_eq]
      rcases hv_spec.2.2.2.1 with hacc | hout | hab
      · have ⟨heq, hle7⟩ := hacc_s hacc; have ⟨_, hcyv⟩ := hv_spec.2.2.2.2.2.2.2.2 hacc
        rw [heq]; omega
      · have hcyc := (hout_s hout).2 h0'; have ⟨_, hcyv⟩ := hv_spec.2.2.2.2.2.2.2.1 hout
        omega
      · have ⟨_, heq, h1c⟩ := hab_s hab; have hcyv := hv_spec.2.2.2.2.2.2.1 hab
        rw [heq, h1c]; omega
  · rw [show klein1DExtract <$> comp = (fun r : State × Nat × Nat => klein1DExtractSt r.1) <$> comp from rfl]
    rw [hmap, map_fst_randCps_bind]
    have hstep_peq :
        ProbEq
          (do let r1 ← compVN
              (fun r2 : State × Nat × Nat => klein1DExtractSt r2.1) <$> compC r1.1)
          (do let r1 ← compVN
              match (vnExtract base r1.1).1 with
              | none => pure (none, (vnExtract base r1.1).2)
              | some false => klein1DModel p c_fp z_base (min (vnExtract base r1.1).2 (qPrev - 5))
              | some true =>
                if -(2 ^ 56 : Int) ≤ zCand ∧ zCand < 2 ^ 56 then pure (some zCand, (vnExtract base r1.1).2)
                else pure (none, (vnExtract base r1.1).2)) := by
      refine ProbEq.bind_congr_right compVN _ _ fun rvn hrvn => ?_
      have hex : ∃ r' ∈ support compVN, r'.1 = rvn.1 := ⟨rvn, hrvn, rfl⟩
      dsimp only [compC]; rw [dif_pos hex]
      have hst_eq' : hex.choose.1 = rvn.1 := hex.choose_spec.2
      simpa only [hst_eq', show (fun r2 : State × Nat × Nat => klein1DExtractSt r2.1) = klein1DExtract from rfl] using
        (hcontVN hex.choose hex.choose_spec.1).choose_spec.2.2
    refine hstep_peq.trans ?_
    have hbm :
        (do let r1 ← compVN
            match (vnExtract base r1.1).1 with
            | none => pure (none, (vnExtract base r1.1).2)
            | some false => klein1DModel p c_fp z_base (min (vnExtract base r1.1).2 (qPrev - 5))
            | some true =>
              if -(2 ^ 56 : Int) ≤ zCand ∧ zCand < 2 ^ 56 then pure (some zCand, (vnExtract base r1.1).2)
              else pure (none, (vnExtract base r1.1).2)) =
        (do let rvn ← (fun r : State × Nat × Nat => vnExtract base r.1) <$> compVN
            match rvn.1 with
            | none => pure (none, rvn.2)
            | some false => klein1DModel p c_fp z_base (min rvn.2 (qPrev - 5))
            | some true =>
              if -(2 ^ 56 : Int) ≤ zCand ∧ zCand < 2 ^ 56 then pure (some zCand, rvn.2)
              else pure (none, rvn.2)) := by
      simp only [bind_map_left]
    rw [hbm]
    exact ProbEq.bind_congr_left hpeqVN _

/-- **Master 1D Sampler Theorem (`klein1D_randCps`):**
Proves exact relocatable `RandCps` execution of `klein1DCode` (192 instrs) matching `klein1DModel`
in `ProbEq`, with zero memory writes, strict register preservation, `z_j ∈ [-2^56, 2^56)`, and
strict worst-case cycle bound `cy ≤ 28 * (q - q') + (if accepted then 0 else 10)`. -/
theorem klein1D_randCps {regions : MemoryRegions} {image : Image} {base paramPtr savePtr : Nat}
    {p : KleinCoordParam} {c_fp : Nat} {z_base : Int}
    (hslice : SliceAt image base klein1DCode)
    (hcfp : c_fp < 2 ^ 46)
    (hzb_lo : -(2 ^ 62 : Int) ≤ z_base) (hzb_hi : z_base ≤ (2 ^ 62 : Int)) :
    ∀ (q : Nat) (s : State),
      Klein1DMemValid regions image s paramPtr savePtr p →
      s.pc = pcAt base →
      s.getReg .x9 = BitVec.ofNat 64 paramPtr →
      s.getReg .x26 = BitVec.ofNat 64 savePtr →
      s.getReg .x27 = BitVec.ofNat 64 c_fp →
      (s.getReg .x16).toInt = z_base →
      qcnt256Val (s.getReg .x20) (s.getReg .x21) (s.getReg .x22) (s.getReg .x23) = q →
      ∃ comp : ProbComp (State × Nat × Nat),
        RandCps image (some regions) s comp (28 * q + 10) (28 * q + 10) ∧
        (∀ res ∈ support comp,
          res.1.pc = pcAt (base + K1D_EXIT_IDX) ∧
          res.1.mem = s.mem ∧
          (∀ r, Klein1DPreserved r → res.1.getReg r = s.getReg r) ∧
          let q' := qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23)
          q' ≤ q ∧ res.2.1 ≤ res.2.2 ∧
          (res.1.getReg .x10 = 1#64 ∨ res.1.getReg .x10 = 0#64) ∧
          (res.1.getReg .x10 = 1#64 →
            -(2 ^ 56 : Int) ≤ (res.1.getReg .x11).toInt ∧
            (res.1.getReg .x11).toInt < 2 ^ 56 ∧
            q' + 6 ≤ q ∧
            res.2.2 ≤ 28 * (q - q')) ∧
          (res.1.getReg .x10 = 0#64 →
            res.2.2 ≤ 28 * (q - q') + 10)) ∧
        ProbEq (klein1DExtract <$> comp) (klein1DModel p c_fp z_base q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro s hmem hpc hx9 hx26 hx27 hx16 hq_eq
    have hqsub := qcntSub_spec (regions := regions) (delta := 5) (abortRel := K1D_ABORT_IDX)
      (by decide) (by decide) (by decide) (slice_k1d_qsub5 hslice) hpc
    dsimp only at hqsub
    rw [hq_eq] at hqsub
    by_cases hq5 : q < 5
    · -- Budget abort at start: qcntSub 5 -> 191 (9 cyc) + ADDI x10=0 (1 cyc) = 10 cyc!
      have hnot : ¬(5 ≤ q) := by omega
      simp only [hnot, ↓reduceIte] at hqsub
      obtain ⟨sa, ra, hpca, hma, hra⟩ := hqsub
      obtain ⟨sf, rf, hpcf, hmf, h10f, hrf⟩ := k1d_abortExit_spec (regions := regions) hslice hpca
      have hqf : qcnt256Val (sf.getReg .x20) (sf.getReg .x21) (sf.getReg .x22) (sf.getReg .x23) = q := by
        rw [hrf .x20 (by decide), hrf .x21 (by decide), hrf .x22 (by decide), hrf .x23 (by decide),
            hra .x20 (by decide) (by decide) (by decide) (by decide) (by decide),
            hra .x21 (by decide) (by decide) (by decide) (by decide) (by decide),
            hra .x22 (by decide) (by decide) (by decide) (by decide) (by decide),
            hra .x23 (by decide) (by decide) (by decide) (by decide) (by decide), hq_eq]
      refine ⟨pure (sf, 10, 10), (RandCps.of_guardedRuns (ra.thenDo rf)).mono (by omega) (by omega), ?_, ?_⟩
      · intro res hres
        simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
        exact ⟨hpcf, hmf.trans hma,
          fun r hp => by
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact (hrf _ (by decide)).trans (hra _ (by decide) (by decide) (by decide) (by decide) (by decide)),
          by rw [hqf], le_rfl, Or.inr h10f,
          (fun h1 => by rw [h10f] at h1; cases h1), fun _ => by dsimp only; rw [hqf]; omega⟩
      · apply ProbEq.of_eq
        unfold klein1DModel
        simp only [hq5, ↓reduceDIte, map_pure, klein1DExtract, h10f, hqf,
          show (0#64 = 1#64) ↔ False by decide, ↓reduceIte]
    · -- q >= 5: subtract 5 (13 cyc), ADDI x5=2 (1), ECALL w0 (1) -> contW0!
      have hge5 : 5 ≤ q := by omega
      simp only [hge5, ↓reduceIte] at hqsub
      obtain ⟨s1, r1, hpc1, hm1, hq1, hr1⟩ := hqsub
      have hpc1' : s1.pc = pcAt (base + 13) := by rw [hpc1]; try congr 1
      obtain ⟨s2, r2, hpc2, hm2, hv2, hr2⟩ :=
        step_li12_ex (regions := regions) (fetch_k1d_at (slice_k1d_outerA hslice) (k := 13) (by decide) hpc1') hpc1' (by decide)
      have hpc2' : s2.pc = pcAt (base + 14) := by rw [hpc2]; try congr 1
      have hx5_2 : s2.getReg .x5 = 2#64 := by rw [hv2]; rfl
      have h14_lt : base + 14 < 2 ^ 40 := hslice.idx_lt (by rw [klein1DCode_length]; decide)
      have h37_lt : base + 37 < 2 ^ 40 := hslice.idx_lt (by rw [klein1DCode_length]; decide)
      have hcode14 : (image.code[base + 14]?).bind decodeInstruction = some (.base .ECALL) :=
        decoded_k1d_at (slice_k1d_outerA hslice) (k := 14) (by decide)
      have hcode37 : (image.code[base + 37]?).bind decodeInstruction = some (.base .ECALL) :=
        decoded_k1d_at (slice_k1d_outerC hslice) (k := 0) (by decide)
      have hne_vn_out := pcAt_k1d_ne hslice (a := K1D_VNSTART_IDX) (b := K1D_OUTER_IDX) (by decide) (by decide) (by decide)
      have hne_out_vn := pcAt_k1d_ne hslice (a := K1D_OUTER_IDX) (b := K1D_VNSTART_IDX) (by decide) (by decide) (by decide)
      have hne_ab_vn := pcAt_k1d_ne hslice (a := K1D_ABORT_IDX) (b := K1D_VNSTART_IDX) (by decide) (by decide) (by decide)
      have hne_ab_out := pcAt_k1d_ne hslice (a := K1D_ABORT_IDX) (b := K1D_OUTER_IDX) (by decide) (by decide) (by decide)
      have hcontW0 : ∀ w0 : BitVec 64,
          let s3 := (s2.setReg .x10 w0).setPC (pcAt (base + 15))
          ∃ compW0 : ProbComp (State × Nat × Nat),
            RandCps image (some regions) s3 compW0 (28 * (q - 5) + 125) (28 * (q - 5) + 125) ∧
            (∀ res ∈ support compW0,
              res.1.pc = pcAt (base + K1D_EXIT_IDX) ∧ res.1.mem = s.mem ∧
              (∀ r, Klein1DPreserved r → res.1.getReg r = s.getReg r) ∧
              let q' := qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23)
              q' ≤ q - 5 ∧ res.2.1 ≤ res.2.2 ∧
              (res.1.getReg .x10 = 1#64 ∨ res.1.getReg .x10 = 0#64) ∧
              (res.1.getReg .x10 = 1#64 →
                -(2 ^ 56 : Int) ≤ (res.1.getReg .x11).toInt ∧ (res.1.getReg .x11).toInt < 2 ^ 56 ∧
                q' + 1 ≤ q - 5 ∧ res.2.2 ≤ 28 * (q - 5 - q') + 125) ∧
              (res.1.getReg .x10 = 0#64 → res.2.2 ≤ 28 * (q - 5 - q') + 125)) ∧
            ProbEq (klein1DExtract <$> compW0)
              (if w0.toNat % 2 ^ 24 = 0 then klein1DModel p c_fp z_base (q - 5)
               else do
                 let w2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
                 let prop := kleinProposalEval p c_fp z_base w0 w2
                 if 96 ≤ prop.eInt then klein1DModel p c_fp z_base (q - 5)
                 else do
                   let re ← klein1DBernE prop.eInt (q - 5)
                   match re.1 with
                   | none => pure (none, re.2)
                   | some false => klein1DModel p c_fp z_base (min re.2 (q - 5))
                   | some true => do
                     let rvn ← klein1DVN prop.pFrac 1 (min re.2 (q - 5))
                     match rvn.1 with
                     | none => pure (none, rvn.2)
                     | some false => klein1DModel p c_fp z_base (min rvn.2 (q - 5))
                     | some true =>
                       if -(2 ^ 56 : Int) ≤ prop.zCand ∧ prop.zCand < 2 ^ 56 then pure (some prop.zCand, rvn.2)
                       else pure (none, rvn.2)) := by
        intro w0
        set s3 := (s2.setReg .x10 w0).setPC (pcAt (base + 15))
        have h3_pc : s3.pc = pcAt (base + 15) := rfl
        have h3_10 : s3.getReg .x10 = w0 := by rw [getReg_setPC, getReg_setReg_eq_ne (by decide)]
        have h3_5 : s3.getReg .x5 = 2#64 := by rw [getReg_setPC, getReg_setReg_other (by decide), hx5_2]
        have h3_oth : ∀ r, QcntSubPreserved r → r ≠ .x10 → s3.getReg r = s.getReg r :=
          fun r hp h10 => by rw [getReg_setPC, getReg_setReg_other h10, hr2 r hp.1, hr1 r hp]
        have h3_q : qcnt256Val (s3.getReg .x20) (s3.getReg .x21) (s3.getReg .x22) (s3.getReg .x23) = q - 5 := by
          rw [getReg_setPC, getReg_setReg_other (by decide), getReg_setPC, getReg_setReg_other (by decide),
              getReg_setPC, getReg_setReg_other (by decide), getReg_setPC, getReg_setReg_other (by decide),
              hr2 .x20 (by decide), hr2 .x21 (by decide), hr2 .x22 (by decide), hr2 .x23 (by decide), hq1]
        have h3_mem : s3.mem = s.mem := by dsimp only [s3]; rw [mem_setPC, mem_setReg, hm2, hm1]
        obtain ⟨s4, r4, hpc4, hm4, hv4, hr4⟩ :=
          step_slli_ex (regions := regions) (fetch_k1d_at (slice_k1d_outerA hslice) (k := 15) (by decide) h3_pc) h3_pc (by decide)
        have hpc4' : s4.pc = pcAt (base + 16) := by rw [hpc4]; try congr 1
        have h4_6 : s4.getReg .x6 = w0 <<< 40 := by rw [hv4, h3_10, show (40#6).toNat = 40 from rfl]
        by_cases hw0 : w0.toNat % 2 ^ 24 = 0
        · -- G >= 24 immediate reject: BEQ taken to 0 -> ih (q - 5)!
          have hx6_0 : s4.getReg .x6 = s4.getReg .x0 := by
            rw [h4_6, getReg_x0]; exact (bv64_shl_eq_zero_iff w0 (k := 24) (by decide) (by decide)).mpr hw0
          obtain ⟨s5, r5, hpc5, hm5, hr5⟩ :=
            step_beq_taken_ex (regions := regions) (fetch_k1d_at (slice_k1d_outerA hslice) (k := 16) (by decide) hpc4') hpc4'
              hx6_0 (pcAt_add_signExtend13_rel (by decide) (by decide))
          have h5_mem : s5.mem = s.mem := by rw [hm5, hm4, h3_mem]
          have h5_oth : ∀ r, Klein1DPreserved r → s5.getReg r = s.getReg r := fun r hp => by
            rw [hr5 r, hr4 r (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact h3_oth _ (by decide) (by decide)
          obtain ⟨comp_r, hrc_r, hsupp_r, hpeq_r⟩ :=
            ih (q - 5) (by omega) s5 (hmem.of_mem_eq h5_mem) hpc5
              ((h5_oth .x9 (by decide)).trans hx9) ((h5_oth .x26 (by decide)).trans hx26)
              ((h5_oth .x27 (by decide)).trans hx27) (by rw [h5_oth .x16 (by decide), hx16])
              (by rw [hr5 .x20, hr4 .x20 (by decide), hr5 .x21, hr4 .x21 (by decide),
                      hr5 .x22, hr4 .x22 (by decide), hr5 .x23, hr4 .x23 (by decide), h3_q])
          obtain ⟨compW0, hrcW0, hsuppW0, hmapW0⟩ := randCps_pre_exact (r4.thenDo r5) hrc_r
          refine ⟨compW0, hrcW0.mono (by omega) (by omega), ?_, ?_⟩
          · intro res hres
            obtain ⟨r1', hr1', hr1_eq, hst_eq, hcy_eq⟩ := hsuppW0 res hres
            obtain ⟨hpcf, hmf, hprf, hqf, hlef, h10, hok, habf⟩ := hsupp_r r1' hr1'
            exact ⟨hr1_eq ▸ hpcf, by rw [hr1_eq, hmf, h5_mem],
              fun r hp => by rw [hr1_eq, hprf r hp, h5_oth r hp],
              hr1_eq ▸ hqf, by omega, hr1_eq ▸ h10,
              fun h1 => let ⟨a, b, c, d⟩ := hok (hr1_eq ▸ h1); ⟨hr1_eq ▸ a, hr1_eq ▸ b, by rw [hr1_eq]; omega, by rw [hr1_eq, hcy_eq]; omega⟩,
              fun h0 => by have := habf (hr1_eq ▸ h0); rw [hr1_eq, hcy_eq]; omega⟩
          · rw [if_pos hw0, show klein1DExtract <$> compW0 = (fun r : State × Nat × Nat => klein1DExtractSt r.1) <$> compW0 from rfl, hmapW0]
            exact hpeq_r
        · -- G < 24: BEQ nt (16 -> 17), swCtz24 (<= 20 cyc -> 37), ECALL w2 -> contW2!
          have hx6_ne : s4.getReg .x6 ≠ s4.getReg .x0 := by
            rw [h4_6, getReg_x0]; intro h
            exact hw0 ((bv64_shl_eq_zero_iff w0 (k := 24) (by decide) (by decide)).mp h)
          obtain ⟨s5, r5, hpc5, hm5, hr5⟩ :=
            step_beq_nt_ex (regions := regions) (fetch_k1d_at (slice_k1d_outerA hslice) (k := 16) (by decide) hpc4') hpc4' hx6_ne
          have hpc5' : s5.pc = pcAt (base + K1D_CTZ_IDX) := by rw [hpc5]; try congr 1
          have h5_10 : s5.getReg .x10 = w0 := by rw [hr5 .x10, hr4 .x10 (by decide), h3_10]
          obtain ⟨s6, r6, hpc6, hm6, h6_11, hr6⟩ :=
            swCtz24_spec (regions := regions) (slice_k1d_ctz hslice) hpc5' (by rw [h5_10]; exact hw0)
          rw [h5_10] at h6_11
          have hpc6' : s6.pc = pcAt (base + 37) := by rw [hpc6]; try congr 1
          have h6_5 : s6.getReg .x5 = 2#64 := by rw [hr6 .x5 (by decide) (by decide) (by decide), hr5 .x5, hr4 .x5 (by decide), h3_5]
          have h6_mem : s6.mem = s.mem := by rw [hm6, hm5, hm4, h3_mem]
          have h6_oth : ∀ r, QcntSubPreserved r → r ≠ .x10 → r ≠ .x11 → s6.getReg r = s.getReg r :=
            fun r hp h10 h11 => (hr6 r hp.2.1 h10 h11).trans ((hr5 r).trans ((hr4 r hp.2.1).trans (h3_oth r hp h10)))
          have h6_q : qcnt256Val (s6.getReg .x20) (s6.getReg .x21) (s6.getReg .x22) (s6.getReg .x23) = q - 5 := by
            rw [hr6 .x20 (by decide) (by decide) (by decide), hr5 .x20, hr4 .x20 (by decide),
                hr6 .x21 (by decide) (by decide) (by decide), hr5 .x21, hr4 .x21 (by decide),
                hr6 .x22 (by decide) (by decide) (by decide), hr5 .x22, hr4 .x22 (by decide),
                hr6 .x23 (by decide) (by decide) (by decide), hr5 .x23, hr4 .x23 (by decide), h3_q]
          have hG_lt : ctz24 w0 < 24 := ctzNat_lt hw0
          have hcontW2 : ∀ w2 : BitVec 64,
              let s7 := (s6.setReg .x10 w2).setPC (pcAt (base + 38))
              let prop := kleinProposalEval p c_fp z_base w0 w2
              ∃ compW2 : ProbComp (State × Nat × Nat),
                RandCps image (some regions) s7 compW2 (28 * (q - 5) + 102) (28 * (q - 5) + 102) ∧
                (∀ res ∈ support compW2,
                  res.1.pc = pcAt (base + K1D_EXIT_IDX) ∧ res.1.mem = s.mem ∧
                  (∀ r, Klein1DPreserved r → res.1.getReg r = s.getReg r) ∧
                  let q' := qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23)
                  q' ≤ q - 5 ∧ res.2.1 ≤ res.2.2 ∧
                  (res.1.getReg .x10 = 1#64 ∨ res.1.getReg .x10 = 0#64) ∧
                  (res.1.getReg .x10 = 1#64 →
                    -(2 ^ 56 : Int) ≤ (res.1.getReg .x11).toInt ∧ (res.1.getReg .x11).toInt < 2 ^ 56 ∧
                    q' + 1 ≤ q - 5 ∧ res.2.2 ≤ 28 * (q - 5 - q') + 102) ∧
                  (res.1.getReg .x10 = 0#64 → res.2.2 ≤ 28 * (q - 5 - q') + 102)) ∧
                ProbEq (klein1DExtract <$> compW2)
                  (if 96 ≤ prop.eInt then klein1DModel p c_fp z_base (q - 5)
                   else do
                     let re ← klein1DBernE prop.eInt (q - 5)
                     match re.1 with
                     | none => pure (none, re.2)
                     | some false => klein1DModel p c_fp z_base (min re.2 (q - 5))
                     | some true => do
                       let rvn ← klein1DVN prop.pFrac 1 (min re.2 (q - 5))
                       match rvn.1 with
                       | none => pure (none, rvn.2)
                       | some false => klein1DModel p c_fp z_base (min rvn.2 (q - 5))
                       | some true =>
                         if -(2 ^ 56 : Int) ≤ prop.zCand ∧ prop.zCand < 2 ^ 56 then pure (some prop.zCand, rvn.2)
                         else pure (none, rvn.2)) := by
            intro w2
            set s7 := (s6.setReg .x10 w2).setPC (pcAt (base + 38))
            set prop := kleinProposalEval p c_fp z_base w0 w2
            have h7_mem : s7.mem = s.mem := by dsimp only [s7]; rw [mem_setPC, mem_setReg, h6_mem]
            have h7_10 : s7.getReg .x10 = w2 := by rw [getReg_setPC, getReg_setReg_eq_ne (by decide)]
            have h7_11 : s7.getReg .x11 = BitVec.ofNat 64 (ctz24 w0) := by
              rw [getReg_setPC, getReg_setReg_other (by decide), h6_11]
            have h7_oth : ∀ r, Klein1DPreserved r → s7.getReg r = s.getReg r := fun r hp => by
              rw [getReg_setPC, getReg_setReg_other (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                exact h6_oth _ (by decide) (by decide) (by decide)
            have h7_q : qcnt256Val (s7.getReg .x20) (s7.getReg .x21) (s7.getReg .x22) (s7.getReg .x23) = q - 5 := by
              rw [getReg_setPC, getReg_setReg_other (by decide), getReg_setPC, getReg_setReg_other (by decide),
                  getReg_setPC, getReg_setReg_other (by decide), getReg_setPC, getReg_setReg_other (by decide), h6_q]
            -- Run outerCTail (<=17 cyc) + d2Term1 (38 cyc) + eFpClamp (<=21 cyc) = <=76 cyc!
            have h7_pc : s7.pc = pcAt (base + K1D_OUTERC_IDX + 1) := rfl
            obtain ⟨s8, r8, hpc8, hm8, h8_10, h8_11, h8_17, hdFp_lt, h8_pr, h8_20, h8_21, h8_22, h8_23⟩ :=
              outerCTail_spec (regions := regions) (slice_k1d_outerC hslice) (hmem.of_mem_eq h7_mem)
                h7_pc ((h7_oth .x9 (by decide)).trans hx9) h7_11 hG_lt
                (by rw [h7_oth .x16 (by decide), hx16]) hzb_lo hzb_hi
                ((h7_oth .x27 (by decide)).trans hx27) hcfp
            rw [h7_10] at h8_10 h8_17 hdFp_lt
            have hpc8' : s8.pc = pcAt (base + K1D_D2TERM1_IDX) := by rw [hpc8]; try congr 1
            have h8_mem : s8.mem = s.mem := hm8.trans h7_mem
            obtain ⟨s9, r9, hpc9, hm9, h9_t1, h9_hi, h9_pr, h9_11, h9_17, h9_20, h9_21, h9_22, h9_23⟩ :=
              d2Term1_spec (regions := regions) (slice_k1d_d2Term1 hslice) (hmem.of_mem_eq h8_mem)
                hpc8' ((h8_pr .x9 (by decide)).trans ((h7_oth .x9 (by decide)).trans hx9))
            rw [h8_10, bv64_toNat_eq hdFp_lt] at h9_t1
            have hpc9' : s9.pc = pcAt (base + K1D_EFP_IDX) := by rw [hpc9]; try congr 1
            have h9_mem : s9.mem = s.mem := hm9.trans h8_mem
            obtain ⟨s10, r10, hm10, h10_pr, h10_17, h10_20, h10_21, h10_22, h10_23, h10_96, h10_0, h10_pos⟩ :=
              eFpClamp_spec (regions := regions) hslice (hmem.of_mem_eq h9_mem) hpc9'
                ((h9_pr .x9 (by decide)).trans ((h8_pr .x9 (by decide)).trans ((h7_oth .x9 (by decide)).trans hx9)))
                ((h9_pr .x26 (by decide)).trans ((h8_pr .x26 (by decide)).trans ((h7_oth .x26 (by decide)).trans hx26)))
                (h9_11.trans h8_11) hG_lt h9_hi
            rw [h9_t1] at h10_96 h10_0 h10_pos
            change 96 ≤ prop.eInt → s10.pc = pcAt (base + K1D_OUTER_IDX) at h10_96
            change prop.eInt = 0 → s10.pc = pcAt (base + K1D_VNSTART_IDX) ∧ s10.getReg .x12 = BitVec.ofNat 64 prop.pFrac at h10_0
            change 0 < prop.eInt → prop.eInt < 96 →
              s10.pc = pcAt (base + K1D_BERNE_IDX) ∧ s10.getReg .x12 = BitVec.ofNat 64 prop.pFrac ∧
              s10.getReg .x13 = BitVec.ofNat 64 prop.eInt ∧ s10.getReg .x14 = BitVec.ofNat 64 INV_E_LO ∧
              s10.getReg .x15 = BitVec.ofNat 64 INV_E_HI at h10_pos
            have h10_mem : s10.mem = s.mem := hm10.trans h9_mem
            have h10_oth : ∀ r, Klein1DPreserved r → s10.getReg r = s.getReg r := fun r hp =>
              (h10_pr r hp).trans ((h9_pr r hp).trans ((h8_pr r hp).trans (h7_oth r hp)))
            have h10_q : qcnt256Val (s10.getReg .x20) (s10.getReg .x21) (s10.getReg .x22) (s10.getReg .x23) = q - 5 := by
              rw [h10_20, h9_20, h8_20, h10_21, h9_21, h8_21, h10_22, h9_22, h8_22, h10_23, h9_23, h8_23, h7_q]
            have h10_17_eq : (s10.getReg .x17).toInt = prop.zCand := by rw [h10_17, h9_17, h8_17]; rfl
            have hpre76 : GuardedRunsLe regions image s7 s10 65 76 :=
              ((r8.thenDo (GuardedRunsLe.of_exact r9)).thenDo r10).mono (by decide) (by decide)
            by_cases he96 : 96 ≤ prop.eInt
            · -- Reject E_int >= 96 -> ih (q - 5)!
              obtain ⟨comp_r, hrc_r, hsupp_r, hpeq_r⟩ :=
                ih (q - 5) (by omega) s10 (hmem.of_mem_eq h10_mem) (h10_96 he96)
                  ((h10_oth .x9 (by decide)).trans hx9) ((h10_oth .x26 (by decide)).trans hx26)
                  ((h10_oth .x27 (by decide)).trans hx27) (by rw [h10_oth .x16 (by decide), hx16]) h10_q
              obtain ⟨compW2, hrcW2, hsuppW2, hmapW2⟩ := randCps_pre_guardedLe hpre76 hrc_r
              refine ⟨compW2, hrcW2.mono (by omega) (by omega), ?_, ?_⟩
              · intro res hres
                obtain ⟨r1', hr1', hr1_eq, hst_le, hcy_le, hle_sc⟩ := hsuppW2 res hres
                obtain ⟨hpcf, hmf, hprf, hqf, hlef, h10, hok, habf⟩ := hsupp_r r1' hr1'
                exact ⟨hr1_eq ▸ hpcf, by rw [hr1_eq, hmf, h10_mem],
                  fun r hp => by rw [hr1_eq, hprf r hp, h10_oth r hp],
                  hr1_eq ▸ hqf, hle_sc hlef, hr1_eq ▸ h10,
                  fun h1 => let ⟨a, b, c, d⟩ := hok (hr1_eq ▸ h1); ⟨hr1_eq ▸ a, hr1_eq ▸ b, by rw [hr1_eq]; omega, by rw [hr1_eq]; omega⟩,
                  fun h0 => by have := habf (hr1_eq ▸ h0); rw [hr1_eq]; omega⟩
              · rw [if_pos he96, show klein1DExtract <$> compW2 = (fun r : State × Nat × Nat => klein1DExtractSt r.1) <$> compW2 from rfl, hmapW2]
                exact hpeq_r
            · -- E_int < 96: run klein1DBernE_randCps, then k1d_after_bernE / ih / k1d_abortExit!
              have h10_12 : s10.getReg .x12 = BitVec.ofNat 64 prop.pFrac := by
                by_cases h0 : prop.eInt = 0
                · exact (h10_0 h0).2
                · exact (h10_pos (by omega) (by omega)).2.1
              have hpFrac_lt : prop.pFrac < 2 ^ 64 := Nat.mod_lt _ (by decide)
              obtain ⟨compE, hrcE, hsuppE, hpeqE⟩ :=
                klein1DBernE_randCps (regions := regions) hslice prop.eInt s10 (BitVec.ofNat 64 prop.pFrac)
                  (by omega) (fun h0 => (h10_0 h0).1)
                  (fun hpos => let ⟨a, _, c, d, e⟩ := h10_pos hpos (by omega); ⟨a, c, d, e⟩) h10_12
              rw [h10_q] at hrcE hsuppE hpeqE
              let capE : State → Nat := fun st =>
                let q2 := qcnt256Val (st.getReg .x20) (st.getReg .x21) (st.getReg .x22) (st.getReg .x23)
                if st.pc = pcAt (base + K1D_ABORT_IDX) then 1
                else if st.pc = pcAt (base + K1D_VNSTART_IDX) then 28 * q2 + 18
                else 28 * q2 + 10
              have hcontE : ∀ re ∈ support compE,
                  ∃ compCE : ProbComp (State × Nat × Nat),
                    RandCps image (some regions) re.1 compCE (capE re.1) (capE re.1) ∧
                    (∀ res ∈ support compCE,
                      res.1.pc = pcAt (base + K1D_EXIT_IDX) ∧ res.1.mem = s.mem ∧
                      (∀ r, Klein1DPreserved r → res.1.getReg r = s.getReg r) ∧
                      let q2 := qcnt256Val (re.1.getReg .x20) (re.1.getReg .x21) (re.1.getReg .x22) (re.1.getReg .x23)
                      let qf := qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23)
                      qf ≤ q2 ∧ res.2.1 ≤ res.2.2 ∧
                      (res.1.getReg .x10 = 1#64 ∨ res.1.getReg .x10 = 0#64) ∧
                      (re.1.pc = pcAt (base + K1D_ABORT_IDX) → res.1.getReg .x10 = 0#64 ∧ qf = q2 ∧ res.2.2 = 1) ∧
                      (re.1.pc ≠ pcAt (base + K1D_ABORT_IDX) →
                        (res.1.getReg .x10 = 1#64 →
                          -(2 ^ 56 : Int) ≤ (res.1.getReg .x11).toInt ∧ (res.1.getReg .x11).toInt < 2 ^ 56 ∧
                          qf + 1 ≤ q2 ∧ res.2.2 ≤ 28 * (q2 - qf) + 1) ∧
                        (res.1.getReg .x10 = 0#64 → res.2.2 ≤ 28 * (q2 - qf) + 11))) ∧
                    ProbEq (klein1DExtract <$> compCE)
                      (match (bernEExtract base re.1).1 with
                       | none => pure (none, (bernEExtract base re.1).2)
                       | some false => klein1DModel p c_fp z_base (min (bernEExtract base re.1).2 (q - 5))
                       | some true => do
                         let rvn ← klein1DVN prop.pFrac 1 (min (bernEExtract base re.1).2 (q - 5))
                         match rvn.1 with
                         | none => pure (none, rvn.2)
                         | some false => klein1DModel p c_fp z_base (min rvn.2 (q - 5))
                         | some true =>
                           if -(2 ^ 56 : Int) ≤ prop.zCand ∧ prop.zCand < 2 ^ 56 then pure (some prop.zCand, rvn.2)
                           else pure (none, rvn.2)) := by
                intro re hre
                obtain ⟨hme, hpre, h12e, h17e, hpce, hq2_le, _, _⟩ := hsuppE re hre
                set q2 := qcnt256Val (re.1.getReg .x20) (re.1.getReg .x21) (re.1.getReg .x22) (re.1.getReg .x23)
                have hme' : re.1.mem = s.mem := hme.trans h10_mem
                have hpre' : ∀ r, Klein1DPreserved r → re.1.getReg r = s.getReg r :=
                  fun r hp => (hpre r hp).trans (h10_oth r hp)
                rcases hpce with hvn | hout | hab
                · -- some true (pc = 129): invoke k1d_after_bernE!
                  obtain ⟨compCE, hrcCE, hsuppCE, hpeqCE⟩ :=
                    k1d_after_bernE (regions := regions) hslice ih (q2 := q2) (by omega) hq2_le
                      (hmem.of_mem_eq hme') hvn ((hpre' .x9 (by decide)).trans hx9)
                      ((hpre' .x26 (by decide)).trans hx26) ((hpre' .x27 (by decide)).trans hx27)
                      (by rw [hpre' .x16 (by decide), hx16]) h12e (by rw [h17e, h10_17_eq]) rfl
                  have hcap_vn : capE re.1 = 28 * q2 + 18 := by
                    dsimp only [capE]; rw [hvn, if_neg hne_ab_vn.symm, if_pos rfl]
                  refine ⟨compCE, hrcCE.mono (by rw [hcap_vn]) (by rw [hcap_vn]), ?_, ?_⟩
                  · intro res hres
                    obtain ⟨hpcf, hmf, hprf, hqf, hlef, h10, hok, habf⟩ := hsuppCE res hres
                    exact ⟨hpcf, hmf.trans hme', fun r hp => (hprf r hp).trans (hpre' r hp),
                      hqf, hlef, h10,
                      fun h => absurd (hvn.symm.trans h) hne_ab_vn.symm,
                      fun _ => ⟨hok, habf⟩⟩
                  · simp only [bernEExtract, hvn, ↓reduceIte]
                    change ProbEq _ (do let rvn ← klein1DVN prop.pFrac 1 (min q2 (q - 5)); _)
                    rw [Nat.min_eq_left hq2_le]
                    rw [bv64_toNat_eq hpFrac_lt] at hpeqCE
                    exact hpeqCE
                · -- some false (pc = 0): invoke ih at q2 <= q - 5 < q!
                  obtain ⟨compCE, hrcCE, hsuppCE, hpeqCE⟩ :=
                    ih q2 (by omega) re.1 (hmem.of_mem_eq hme') hout
                      ((hpre' .x9 (by decide)).trans hx9) ((hpre' .x26 (by decide)).trans hx26)
                      ((hpre' .x27 (by decide)).trans hx27) (by rw [hpre' .x16 (by decide), hx16]) rfl
                  have hcap_out : capE re.1 = 28 * q2 + 10 := by
                    dsimp only [capE]; rw [hout, if_neg hne_ab_out.symm, if_neg hne_out_vn]
                  refine ⟨compCE, hrcCE.mono (by rw [hcap_out]) (by rw [hcap_out]), ?_, ?_⟩
                  · intro res hres
                    obtain ⟨hpcf, hmf, hprf, hqf, hlef, h10, hok, habf⟩ := hsuppCE res hres
                    exact ⟨hpcf, hmf.trans hme', fun r hp => (hprf r hp).trans (hpre' r hp),
                      hqf, hlef, h10,
                      fun h => absurd (hout.symm.trans h) hne_ab_out.symm,
                      fun _ => ⟨fun h1 => let ⟨a, b, c, d⟩ := hok h1; ⟨a, b, by omega, by omega⟩,
                                fun h0 => by have := habf h0; omega⟩⟩
                  · simp only [bernEExtract, hout, hne_out_vn, ↓reduceIte]
                    change ProbEq _ (klein1DModel p c_fp z_base (min q2 (q - 5)))
                    rw [Nat.min_eq_left hq2_le]
                    exact hpeqCE
                · -- none (abort at 191): k1d_abortExit_spec (1 step/cyc)!
                  obtain ⟨sf, rf, hpcf, hmf, h10f, hrf⟩ := k1d_abortExit_spec (regions := regions) hslice hab
                  have hqf : qcnt256Val (sf.getReg .x20) (sf.getReg .x21) (sf.getReg .x22) (sf.getReg .x23) = q2 := by
                    rw [hrf .x20 (by decide), hrf .x21 (by decide), hrf .x22 (by decide), hrf .x23 (by decide)]
                  have hcap_ab : capE re.1 = 1 := by
                    dsimp only [capE]; rw [hab, if_pos rfl]
                  refine ⟨pure (sf, 1, 1), (RandCps.of_guardedRuns rf).mono (by rw [hcap_ab]) (by rw [hcap_ab]), ?_, ?_⟩
                  · intro res hres
                    simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
                    exact ⟨hpcf, hmf.trans hme',
                      fun r hp => (hrf r (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hpre' r hp),
                      by rw [hqf], le_rfl, Or.inr h10f, fun _ => ⟨h10f, hqf, rfl⟩,
                      fun h => absurd hab h⟩
                  · apply ProbEq.of_eq
                    simp only [bernEExtract, hab, hne_ab_vn, hne_ab_out, ↓reduceIte, map_pure, klein1DExtract,
                      h10f, hqf, show (0#64 = 1#64) ↔ False by decide]; rfl
              classical
              let compCE : State → ProbComp (State × Nat × Nat) := fun st =>
                if h : ∃ re ∈ support compE, re.1 = st then (hcontE h.choose h.choose_spec.1).choose
                else pure (st, 0, 0)
              have hbindE := randCps_bind_tight
                (stTot := 28 * (q - 5) + 18) (cyTot := 28 * (q - 5) + 18)
                (st2 := capE) (cy2 := capE) (comp2 := compCE) hrcE (by omega)
                (fun re hre => by
                  have hex : ∃ r' ∈ support compE, r'.1 = re.1 := ⟨re, hre, rfl⟩
                  dsimp only [compCE]; rw [dif_pos hex]
                  exact RandCps.cast_state (stF := capE) (cyF := capE) hex.choose_spec.2
                    (hcontE hex.choose hex.choose_spec.1).choose_spec.1)
                (fun re hre => by
                  have he_s := hsuppE re hre
                  have hq2_le := he_s.2.2.2.2.2.1
                  have hle_e := he_s.2.2.2.2.2.2.1
                  have hcy_e := he_s.2.2.2.2.2.2.2
                  dsimp only [capE]
                  by_cases hab : re.1.pc = pcAt (base + K1D_ABORT_IDX)
                  · rw [if_pos hab] at hcy_e ⊢
                    exact ⟨by omega, by omega⟩
                  · rw [if_neg hab] at hcy_e ⊢
                    split_ifs <;> exact ⟨by omega, by omega⟩)
              obtain ⟨compW2, hrcW2, hsuppW2, hmapW2⟩ := randCps_pre_guardedLe hpre76 hbindE
              refine ⟨compW2, hrcW2.mono (by omega) (by omega), ?_, ?_⟩
              · intro res hres
                obtain ⟨r1', hr1', hr1_eq, _, hcy_le, hle_sc⟩ := hsuppW2 res hres
                simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr1'
                rcases hr1' with ⟨re, hre, r2', hr2', rfl⟩
                dsimp only at hr1_eq hcy_le hle_sc
                have hex : ∃ r' ∈ support compE, r'.1 = re.1 := ⟨re, hre, rfl⟩
                dsimp only [compCE] at hr2'; rw [dif_pos hex] at hr2'
                have he_spec := hsuppE re hre
                have hc_spec := (hcontE hex.choose hex.choose_spec.1).choose_spec.2.1 r2' hr2'
                have hst_eq' : hex.choose.1 = re.1 := hex.choose_spec.2
                obtain ⟨hpcf, hmf, hprf, hqf, hlef, h10, hab_s, hna_s⟩ := hc_spec
                rw [hst_eq'] at hqf hab_s hna_s
                have hq2_le := he_spec.2.2.2.2.2.1
                have hcye := he_spec.2.2.2.2.2.2.2
                refine ⟨hr1_eq ▸ hpcf, hr1_eq ▸ hmf, fun r hp => hr1_eq ▸ hprf r hp,
                  by rw [hr1_eq]; exact hqf.trans hq2_le,
                  hle_sc (by have := he_spec.2.2.2.2.2.2.1; omega), hr1_eq ▸ h10, ?_, ?_⟩
                · intro h1
                  have h1' : r2'.1.getReg .x10 = 1#64 := hr1_eq ▸ h1
                  by_cases heab : re.1.pc = pcAt (base + K1D_ABORT_IDX)
                  · exfalso; have ⟨h0, _, _⟩ := hab_s heab; rw [h0] at h1'; cases h1'
                  · have ⟨a, b, c, d⟩ := (hna_s heab).1 h1'
                    rw [if_neg heab] at hcye
                    exact ⟨hr1_eq ▸ a, hr1_eq ▸ b, by rw [hr1_eq]; omega, by rw [hr1_eq]; omega⟩
                · intro h0
                  have h0' : r2'.1.getReg .x10 = 0#64 := hr1_eq ▸ h0
                  by_cases heab : re.1.pc = pcAt (base + K1D_ABORT_IDX)
                  · have ⟨_, heq, h1c⟩ := hab_s heab
                    rw [if_pos heab] at hcye
                    rw [hr1_eq]; rw [heq] at *; omega
                  · have hcyc := (hna_s heab).2 h0'
                    rw [if_neg heab] at hcye
                    rw [hr1_eq]; omega
              · rw [if_neg he96, show klein1DExtract <$> compW2 = (fun r : State × Nat × Nat => klein1DExtractSt r.1) <$> compW2 from rfl,
                    hmapW2, map_fst_randCps_bind]
                have hstep_peq :
                    ProbEq
                      (do let r1 ← compE
                          (fun r2 : State × Nat × Nat => klein1DExtractSt r2.1) <$> compCE r1.1)
                      (do let r1 ← compE
                          match (bernEExtract base r1.1).1 with
                          | none => pure (none, (bernEExtract base r1.1).2)
                          | some false => klein1DModel p c_fp z_base (min (bernEExtract base r1.1).2 (q - 5))
                          | some true => do
                            let rvn ← klein1DVN prop.pFrac 1 (min (bernEExtract base r1.1).2 (q - 5))
                            match rvn.1 with
                            | none => pure (none, rvn.2)
                            | some false => klein1DModel p c_fp z_base (min rvn.2 (q - 5))
                            | some true =>
                              if -(2 ^ 56 : Int) ≤ prop.zCand ∧ prop.zCand < 2 ^ 56 then pure (some prop.zCand, rvn.2)
                              else pure (none, rvn.2)) := by
                  refine ProbEq.bind_congr_right compE _ _ fun re hre => ?_
                  have hex : ∃ r' ∈ support compE, r'.1 = re.1 := ⟨re, hre, rfl⟩
                  dsimp only [compCE]; rw [dif_pos hex]
                  have hst_eq' : hex.choose.1 = re.1 := hex.choose_spec.2
                  simpa only [hst_eq', show (fun r2 : State × Nat × Nat => klein1DExtractSt r2.1) = klein1DExtract from rfl] using
                    (hcontE hex.choose hex.choose_spec.1).choose_spec.2.2
                refine hstep_peq.trans ?_
                have hbm :
                    (do let r1 ← compE
                        match (bernEExtract base r1.1).1 with
                        | none => pure (none, (bernEExtract base r1.1).2)
                        | some false => klein1DModel p c_fp z_base (min (bernEExtract base r1.1).2 (q - 5))
                        | some true => do
                          let rvn ← klein1DVN prop.pFrac 1 (min (bernEExtract base r1.1).2 (q - 5))
                          match rvn.1 with
                          | none => pure (none, rvn.2)
                          | some false => klein1DModel p c_fp z_base (min rvn.2 (q - 5))
                          | some true =>
                            if -(2 ^ 56 : Int) ≤ prop.zCand ∧ prop.zCand < 2 ^ 56 then pure (some prop.zCand, rvn.2)
                            else pure (none, rvn.2)) =
                    (do let re ← (fun r : State × Nat × Nat => bernEExtract base r.1) <$> compE
                        match re.1 with
                        | none => pure (none, re.2)
                        | some false => klein1DModel p c_fp z_base (min re.2 (q - 5))
                        | some true => do
                          let rvn ← klein1DVN prop.pFrac 1 (min re.2 (q - 5))
                          match rvn.1 with
                          | none => pure (none, rvn.2)
                          | some false => klein1DModel p c_fp z_base (min rvn.2 (q - 5))
                          | some true =>
                            if -(2 ^ 56 : Int) ≤ prop.zCand ∧ prop.zCand < 2 ^ 56 then pure (some prop.zCand, rvn.2)
                            else pure (none, rvn.2)) := by
                  simp only [bind_map_left]
                rw [hbm]
                exact ProbEq.bind_congr_left hpeqE _
          choose compW2F hrcW2F hsuppW2F hpeqW2F using hcontW2
          have hrc_w2 := randCps_rand64_bind (regions := regions) h37_lt hpc6' hcode37 h6_5 hrcW2F
          have hpre_ctz : GuardedRunsLe regions image s3 s6 22 22 :=
            ((GuardedRunsLe.of_exact (r4.thenDo r5)).thenDo r6).mono (by decide) (by decide)
          obtain ⟨compW0, hrcW0, hsuppW0, hmapW0⟩ := randCps_pre_guardedLe hpre_ctz hrc_w2
          refine ⟨compW0, hrcW0.mono (by omega) (by omega), ?_, ?_⟩
          · intro res hres
            obtain ⟨r1', hr1', hr1_eq, _, hcy_le, hle_sc⟩ := hsuppW0 res hres
            simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr1'
            rcases hr1' with ⟨w2, _, r2', hr2', rfl⟩
            dsimp only at hr1_eq hcy_le hle_sc
            obtain ⟨hpcf, hmf, hprf, hqf, hlef, h10, hok, habf⟩ := hsuppW2F w2 r2' hr2'
            exact ⟨hr1_eq ▸ hpcf, hr1_eq ▸ hmf, fun r hp => hr1_eq ▸ hprf r hp,
              hr1_eq ▸ hqf, hle_sc (by omega), hr1_eq ▸ h10,
              fun h1 => let ⟨a, b, c, d⟩ := hok (hr1_eq ▸ h1); ⟨hr1_eq ▸ a, hr1_eq ▸ b, hr1_eq ▸ c, by rw [hr1_eq]; omega⟩,
              fun h0 => by have := habf (hr1_eq ▸ h0); rw [hr1_eq]; omega⟩
          · rw [if_neg hw0, show klein1DExtract <$> compW0 = (fun r : State × Nat × Nat => klein1DExtractSt r.1) <$> compW0 from rfl, hmapW0]
            simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
            refine ProbEq.bind_congr_right ($ᵗ BitVec 64) _ _ fun w2 _ => ?_
            rw [show (compW2F w2 >>= fun x => pure (klein1DExtractSt x.1)) =
                klein1DExtract <$> compW2F w2 from by rw [map_eq_bind_pure_comp]; rfl]
            exact hpeqW2F w2
      choose compW0F hrcW0F hsuppW0F hpeqW0F using hcontW0
      have hrc_w0 := randCps_rand64_bind (regions := regions) h14_lt hpc2' hcode14 hx5_2 hrcW0F
      obtain ⟨compAll, hrcAll, hsuppAll, hmapAll⟩ := randCps_pre_exact (r1.thenDo r2) hrc_w0
      refine ⟨compAll, hrcAll.mono (by omega) (by omega), ?_, ?_⟩
      · intro res hres
        obtain ⟨r1', hr1', hr1_eq, hst_eq, hcy_eq⟩ := hsuppAll res hres
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr1'
        rcases hr1' with ⟨w0, _, r2', hr2', rfl⟩
        dsimp only at hr1_eq hst_eq hcy_eq
        obtain ⟨hpcf, hmf, hprf, hqf, hlef, h10, hok, habf⟩ := hsuppW0F w0 r2' hr2'
        exact ⟨hr1_eq ▸ hpcf, hr1_eq ▸ hmf, fun r hp => hr1_eq ▸ hprf r hp,
          by rw [hr1_eq]; omega, by omega, hr1_eq ▸ h10,
          fun h1 => let ⟨a, b, c, d⟩ := hok (hr1_eq ▸ h1); ⟨hr1_eq ▸ a, hr1_eq ▸ b, by rw [hr1_eq]; omega, by rw [hr1_eq, hcy_eq]; omega⟩,
          fun h0 => by have := habf (hr1_eq ▸ h0); rw [hr1_eq, hcy_eq]; omega⟩
      · rw [show klein1DExtract <$> compAll = (fun r : State × Nat × Nat => klein1DExtractSt r.1) <$> compAll from rfl, hmapAll]
        unfold klein1DModel
        simp only [hq5, ↓reduceDIte, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        refine ProbEq.bind_congr_right ($ᵗ BitVec 64) _ _ fun w0 _ => ?_
        rw [show (compW0F w0 >>= fun x => pure (klein1DExtractSt x.1)) =
            klein1DExtract <$> compW0F w0 from by rw [map_eq_bind_pure_comp]; rfl]
        exact hpeqW0F w0

end Submission.Klein
