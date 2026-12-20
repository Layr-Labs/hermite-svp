import Submission.RiscvLLLCore

namespace HermiteSVP.LLL12

open Riscv RiscvZkvm.Rv64

-- ============================================================================
-- 1. `size_reduce` Subroutine (`432..527`, returns via `x26`)
-- ============================================================================

private theorem sr_b_loop {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {st : LLLState k} (hv : ScratchValid s0 regions) (hk12 : k ≤ 12)
    (m j : Fin k) (hjm : j < m) (q : Int)
    (hB_bounds : ∀ t : Fin k, |q * st.B j t| ≤ (2 : Int) ^ 775 ∧ |st.B m t - q * st.B j t| ≤ (2 : Int) ^ 1050)
    (rem : Nat) :
    ∀ {t : Nat} {s : State}, t + rem = k →
      s.pc = pcAt 446 → CoreRegs s0 k outBase inBase s →
      s.getReg .x20 = word m.val → s.getReg .x22 = word j.val →
      s.getReg .x21 = word t → s.getReg .x26 = s.getReg .x26 →
      readS20 s.getMem (slotAddr s0 301) = q →
      (∀ u v : Fin k, readS20 s.getMem (slotAddr s0 (12 * u.val + v.val)) =
        if u = m ∧ v.val < t then st.B m v - q * st.B j v else st.B u v) →
      (∀ u v : Fin k, v < u → readS20 s.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) = st.lam u v) →
      (∀ r ≤ k, readS20 s.getMem (slotAddr s0 (288 + r)) = st.d r) →
      ∃ s', BoundedRuns regions RiscvArtifact.image s s' (9000 * rem + 1) (9000 * rem + 1) ∧
        s'.pc = pcAt 472 ∧ CoreRegs s0 k outBase inBase s' ∧
        s'.getReg .x20 = word m.val ∧ s'.getReg .x22 = word j.val ∧
        s'.getReg .x26 = s.getReg .x26 ∧
        MemOnlyScratch s0 s s' ∧
        readS20 s'.getMem (slotAddr s0 301) = q ∧
        (∀ u v : Fin k, readS20 s'.getMem (slotAddr s0 (12 * u.val + v.val)) =
          if u = m then st.B m v - q * st.B j v else st.B u v) ∧
        (∀ u v : Fin k, v < u → readS20 s'.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) = st.lam u v) ∧
        (∀ r ≤ k, readS20 s'.getMem (slotAddr s0 (288 + r)) = st.d r) := by
  induction rem with
  | zero =>
    intro t s htr hpc hc hx20 hx22 hx21 _ hq hB hL hD
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 472) hpc (by decide) dec_446 (by decide)
    have hge : BitVec.slt (s.getReg .x21) (s.getReg .x9) = false := by
      rw [hx21, hc.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp; omega
    rw [if_pos hge] at hpc1
    refine ⟨s1, r1.mono (by omega) (by omega), hpc1, hc.of_regEq hrg1,
      (hrg1 .x20).trans hx20, (hrg1 .x22).trans hx22, hrg1 .x26,
      MemOnlyScratch.of_memEq hme1,
      (readS20_congr (fun _ _ => hme1 _)).trans hq, ?_,
      fun u v hv => (readS20_congr (fun _ _ => hme1 _)).trans (hL u v hv),
      fun r hr => (readS20_congr (fun _ _ => hme1 _)).trans (hD r hr)⟩
    intro u v
    rw [readS20_congr (fun _ _ => hme1 _), hB u v]
    have hvlt : v.val < t := by have := v.isLt; omega
    by_cases hu : u = m <;> simp [hu, hvlt]
  | succ rem ih =>
    intro t s htr hpc hc hx20 hx22 hx21 _ hq hB hL hD
    have htk : t < k := by omega
    let tf : Fin k := ⟨t, htk⟩
    have ⟨hp_b, hd_b⟩ := hB_bounds tf
    have h775_lt : (2 : Int) ^ 775 < (HALF20 : Int) := by unfold HALF20; exact pow_lt_pow_right₀ (by decide) (by decide)
    have h1050_lt : (2 : Int) ^ 1050 < (HALF20 : Int) := by unfold HALF20; exact pow_lt_pow_right₀ (by decide) (by decide)
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 472) hpc (by decide) dec_446 (by decide)
    have hlt : BitVec.slt (s.getReg .x21) (s.getReg .x9) = true := by
      rw [hx21, hc.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp [htk]
    rw [if_neg (by rw [hlt]; decide)] at hpc1
    have hc1 := hc.of_regEq hrg1
    have hx20_1 : s1.getReg .x20 = word m.val := (hrg1 .x20).trans hx20
    have hx21_1 : s1.getReg .x21 = word t := (hrg1 .x21).trans hx21
    have hx22_1 : s1.getReg .x22 = word j.val := (hrg1 .x22).trans hx22
    -- T1 = T0 * B[j][t]
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_slot_addr regions 302 hpc1 (by decide) dec_447 dec_448 dec_449 (by decide)
      hc1.1 hc1.2.2.1 (by decide) (by decide) (by decide)
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_slot_addr regions 301 hpc2 (by decide) dec_450 dec_451 dec_452 (by decide)
      (by rw [hu2.get_ne (by decide), hc1.1]) (by rw [hu2.get_ne (by decide), hc1.2.2.1]) (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_mat0_addr regions hpc3 (by decide) dec_453 dec_454 dec_455 dec_456
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.1])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.2.1])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.2.2.1])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hx22_1])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hx21_1])
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_jal (regions := regions) (tgtIdx := 614) hpc4 (by decide) dec_457 (by decide)
    have hsj : 12 * j.val + t < NUM_SLOTS := by have := j.isLt; unfold NUM_SLOTS; omega
    obtain ⟨s6, rmul, hpc6, hregs6, hmem6, hmul6⟩ :=
      mul20_spec (dstSlot := 302) (aSlot := 301) (bSlot := 12 * j.val + t)
        hv (by decide) (by decide) hsj (by decide) (by have := j.isLt; omega) (by decide)
        hpc5 (hu5.get_eq (by decide))
        (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.1])
        (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_eq (by decide)])
        (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_eq (by decide)])
        (by rw [hu5.get_ne (by decide), hu4.get_eq (by decide)])
    have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => by rw [hu5.2, hu4.2, hu3.2, hu2.2, hme1]
    have hT1_6 : readS20 s6.getMem (slotAddr s0 302) = q * st.B j tf := by
      have ha : readS20 s5.getMem (slotAddr s0 301) = q := (readS20_congr (fun _ _ => hmem5 _)).trans hq
      have hb : readS20 s5.getMem (slotAddr s0 (12 * j.val + t)) = st.B j tf := by
        rw [readS20_congr (fun _ _ => hmem5 _), hB j tf, if_neg (fun h => ne_of_lt hjm h.1)]
      have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hp_b
      exact (readS20_mul_of_modEq hmul6 (by rw [ha, hb]; exact le_of_lt hlo)
        (by rw [ha, hb]; exact hhi)).trans (by rw [ha, hb])
    have hc6 : CoreRegs s0 k outBase inBase s6 :=
      ((((hc1.of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs6
    have hx20_6 : s6.getReg .x20 = word m.val := by
      rw [hregs6.2.2.2.2.2.2.1, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hx20_1]
    have hx21_6 : s6.getReg .x21 = word t := by
      rw [hregs6.2.2.2.2.2.2.2.1, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hx21_1]
    have hx22_6 : s6.getReg .x22 = word j.val := by
      rw [hregs6.2.2.2.2.2.2.2.2.1, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hx22_1]
    have hx26_6 : s6.getReg .x26 = s.getReg .x26 := by
      rw [hregs6.2.2.2.2.2.2.2.2.2.2.2.2.1, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x26]
    -- B[m][t] = B[m][t] - T1
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_mat0_addr regions hpc6 (by decide) dec_458 dec_459 dec_460 dec_461
      (by decide) (by decide) (by decide) (by decide) hc6.1 hc6.2.1 hc6.2.2.1 hx20_6 hx21_6
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_mat0_addr regions hpc7 (by decide) dec_462 dec_463 dec_464 dec_465
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hu7.get_ne (by decide), hc6.1]) (by rw [hu7.get_ne (by decide), hc6.2.1])
      (by rw [hu7.get_ne (by decide), hc6.2.2.1]) (by rw [hu7.get_ne (by decide), hx20_6])
      (by rw [hu7.get_ne (by decide), hx21_6])
    obtain ⟨s9, r9, hpc9, hu9⟩ := exec_slot_addr regions 302 hpc8 (by decide) dec_466 dec_467 dec_468 (by decide)
      (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hc6.1])
      (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hc6.2.2.1]) (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hu10⟩ := exec_jal (regions := regions) (tgtIdx := 566) hpc9 (by decide) dec_469 (by decide)
    have hsm : 12 * m.val + t < NUM_SLOTS := by have := m.isLt; unfold NUM_SLOTS; omega
    obtain ⟨s11, b11, _, rsub, hpc11, hregs11, hmem11, hsub11⟩ :=
      sub20_spec (dstSlot := 12 * m.val + t) (aSlot := 12 * m.val + t) (bSlot := 302)
        hv hsm hsm (by decide) (by decide) hpc10 (hu10.get_eq (by decide))
        (by rw [hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hc6.1])
        (by rw [hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_eq (by decide)])
        (by rw [hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_eq (by decide)])
        (by rw [hu10.get_ne (by decide), hu9.get_eq (by decide)])
    have hmem10_6 : ∀ a, s10.getMem a = s6.getMem a := fun a => by rw [hu10.2, hu9.2, hu8.2, hu7.2]
    have hBm_11 : readS20 s11.getMem (slotAddr s0 (12 * m.val + t)) = st.B m tf - q * st.B j tf := by
      have ha : readS20 s10.getMem (slotAddr s0 (12 * m.val + t)) = st.B m tf := by
        rw [readS20_congr (fun _ _ => hmem10_6 _),
            hmem6.readS20_other hv.inMem (by decide) hsm (by have := m.isLt; omega),
            readS20_congr (fun _ _ => hmem5 _), hB m tf, if_neg (by intro h; dsimp only [tf] at h; omega)]
      have hb : readS20 s10.getMem (slotAddr s0 302) = q * st.B j tf :=
        (readS20_congr (fun _ _ => hmem10_6 _)).trans hT1_6
      have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hd_b
      exact (readS20_sub_of_u hsub11 (by rw [ha, hb]; exact le_of_lt hlo)
        (by rw [ha, hb]; exact hhi)).trans (by rw [ha, hb])
    obtain ⟨s12, r12, hpc12, hu12⟩ := exec_addi (regions := regions) hpc11 (by decide) dec_470
    obtain ⟨s13, r13, hpc13, hu13⟩ := exec_jal (regions := regions) (tgtIdx := 446) hpc12 (by decide) dec_471 (by decide)
    have hmem_s_s13 : MemOnlySlots s0 [302, 12 * m.val + t] s s13 :=
      (((MemOnlySlots.of_eq hmem5).trans (MemOnlySlots.of_slot (by simp) hmem6))
        |>.of_memEq hmem10_6 |>.trans (MemOnlySlots.of_slot (by simp) hmem11)).of_memEq (fun a => by rw [hu13.2, hu12.2])
    have hc13 : CoreRegs s0 k outBase inBase s13 :=
      ((((((hc6.of_regUpdate hu7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs11)
        |>.of_regUpdate hu12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hx20_13 : s13.getReg .x20 = word m.val := by
      rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hregs11.2.2.2.2.2.2.1,
          hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hx20_6]
    have hx21_13 : s13.getReg .x21 = word (t + 1) := by
      rw [hu13.get_ne (by decide), hu12.get_eq (by decide), hregs11.2.2.2.2.2.2.2.1,
          hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hx21_6, word_add_sext_one]
    have hx22_13 : s13.getReg .x22 = word j.val := by
      rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hregs11.2.2.2.2.2.2.2.2.1,
          hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hx22_6]
    have hx26_13 : s13.getReg .x26 = s.getReg .x26 := by
      rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hregs11.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hx26_6]
    have hdisj : ∀ sl < NUM_SLOTS, sl ≠ 302 → sl ≠ 12 * m.val + t →
        ∀ x ∈ [302, 12 * m.val + t], x < NUM_SLOTS ∧ x ≠ sl := by
      intro sl hsl h1 h2 x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨by decide, h1.symm⟩
      · exact ⟨hsm, h2.symm⟩
    have hq13 : readS20 s13.getMem (slotAddr s0 301) = q :=
      (hmem_s_s13.readS20_not_mem hv.inMem (by decide) (hdisj 301 (by decide) (by decide) (by have := m.isLt; omega))).trans hq
    have hB13 : ∀ u v : Fin k, readS20 s13.getMem (slotAddr s0 (12 * u.val + v.val)) =
        if u = m ∧ v.val < t + 1 then st.B m v - q * st.B j v else st.B u v := by
      intro u v
      by_cases hhit : u = m ∧ v.val = t
      · rcases hhit with ⟨rfl, hvt⟩
        have hv_eq : v = tf := Fin.ext hvt
        rw [hv_eq, if_pos ⟨rfl, by dsimp only [tf]; omega⟩, readS20_congr (fun _ _ => by rw [hu13.2, hu12.2])]
        exact hBm_11
      · have hne : 12 * u.val + v.val ≠ 12 * m.val + t := by
          intro heq; apply hhit
          have hu_eq : u.val = m.val := by have := v.isLt; omega
          exact ⟨Fin.ext hu_eq, by omega⟩
        rw [hmem_s_s13.readS20_not_mem hv.inMem (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
            (hdisj _ (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega) (by have := u.isLt; have := v.isLt; omega) hne),
            hB u v]
        by_cases hu : u = m
        · subst hu
          have hvt : v.val ≠ t := fun h => hhit ⟨rfl, h⟩
          by_cases hlt' : v.val < t
          · rw [if_pos ⟨rfl, hlt'⟩, if_pos ⟨rfl, by omega⟩]
          · rw [if_neg (by omega), if_neg (by omega)]
        · simp [hu]
    have hL13 : ∀ u v : Fin k, v < u → readS20 s13.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) = st.lam u v := fun u v hv' =>
      (hmem_s_s13.readS20_not_mem hv.inMem (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
        (hdisj _ (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
          (by have := u.isLt; have := v.isLt; omega) (by have := m.isLt; omega))).trans (hL u v hv')
    have hD13 : ∀ r ≤ k, readS20 s13.getMem (slotAddr s0 (288 + r)) = st.d r := fun r hr =>
      (hmem_s_s13.readS20_not_mem hv.inMem (by unfold NUM_SLOTS; omega)
        (hdisj _ (by unfold NUM_SLOTS; omega) (by omega) (by have := m.isLt; omega))).trans (hD r hr)
    obtain ⟨fin, rrest, hpcF, hcF, hx20F, hx22F, hx26F, hmemF, hqF, hBF, hLF, hDF⟩ :=
      ih (t := t + 1) (by omega) hpc13 hc13 hx20_13 hx22_13 hx21_13 rfl hq13 hB13 hL13 hD13
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo rmul
      |>.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo rsub |>.thenDo r12 |>.thenDo r13
    exact ⟨fin, (rstep.thenDo rrest).mono (by omega) (by omega), hpcF, hcF, hx20F, hx22F, hx26F.trans hx26_13,
      (MemOnlyScratch.of_slots (by
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · decide
          · exact hsm) hmem_s_s13).trans hmemF,
      hqF, hBF, hLF, hDF⟩

private theorem sr_lam_loop {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {st : LLLState k} (hv : ScratchValid s0 regions) (hk12 : k ≤ 12)
    (m j : Fin k) (hjm : j < m) (q : Int)
    (hlam_bounds : ∀ r : Fin k, r < j → |q * st.lam j r| ≤ (2 : Int) ^ 1025 ∧ |st.lam m r - q * st.lam j r| ≤ (2 : Int) ^ 1026)
    (rem : Nat) :
    ∀ {r : Nat} {s : State}, r + rem = j.val →
      s.pc = pcAt 498 → CoreRegs s0 k outBase inBase s →
      s.getReg .x20 = word m.val → s.getReg .x22 = word j.val →
      s.getReg .x21 = word r →
      readS20 s.getMem (slotAddr s0 301) = q →
      (∀ u v : Fin k, readS20 s.getMem (slotAddr s0 (12 * u.val + v.val)) =
        if u = m then st.B m v - q * st.B j v else st.B u v) →
      (∀ u v : Fin k, v < u → readS20 s.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) =
        if u = m ∧ v = j then st.lam m j - q * st.d (j.val + 1)
        else if u = m ∧ v.val < r then st.lam m v - q * st.lam j v
        else st.lam u v) →
      (∀ l ≤ k, readS20 s.getMem (slotAddr s0 (288 + l)) = st.d l) →
      ∃ s', BoundedRuns regions RiscvArtifact.image s s' (9000 * rem + 1) (9000 * rem + 1) ∧
        s'.pc = pcAt 527 ∧ CoreRegs s0 k outBase inBase s' ∧
        s'.getReg .x20 = word m.val ∧ s'.getReg .x22 = word j.val ∧
        s'.getReg .x26 = s.getReg .x26 ∧
        MemOnlyScratch s0 s s' ∧
        (∀ u v : Fin k, readS20 s'.getMem (slotAddr s0 (12 * u.val + v.val)) =
          if u = m then st.B m v - q * st.B j v else st.B u v) ∧
        (∀ u v : Fin k, v < u → readS20 s'.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) =
          if u = m ∧ v = j then st.lam m j - q * st.d (j.val + 1)
          else if u = m ∧ v < j then st.lam m v - q * st.lam j v
          else st.lam u v) ∧
        (∀ l ≤ k, readS20 s'.getMem (slotAddr s0 (288 + l)) = st.d l) := by
  induction rem with
  | zero =>
    intro r s hrr hpc hc hx20 hx22 hx21 hq hB hL hD
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 527) hpc (by decide) dec_498 (by decide)
    have hge : BitVec.slt (s.getReg .x21) (s.getReg .x22) = false := by
      rw [hx21, hx22, bv64_slt_word_iff (by have := j.isLt; omega) (by have := j.isLt; omega)]; simp; omega
    rw [if_pos hge] at hpc1
    have hrj : r = j.val := by omega
    refine ⟨s1, r1.mono (by omega) (by omega), hpc1, hc.of_regEq hrg1,
      (hrg1 .x20).trans hx20, (hrg1 .x22).trans hx22, hrg1 .x26,
      MemOnlyScratch.of_memEq hme1,
      fun u v => (readS20_congr (fun _ _ => hme1 _)).trans (hB u v), ?_,
      fun l hl => (readS20_congr (fun _ _ => hme1 _)).trans (hD l hl)⟩
    intro u v hv
    rw [readS20_congr (fun _ _ => hme1 _), hL u v hv, hrj]; rfl
  | succ rem ih =>
    intro r s hrr hpc hc hx20 hx22 hx21 hq hB hL hD
    have hrj : r < j.val := by omega
    let rf : Fin k := ⟨r, Nat.lt_trans hrj j.isLt⟩
    have ⟨hp_b, hd_b⟩ := hlam_bounds rf hrj
    have h1026_lt : (2 : Int) ^ 1026 < (HALF20 : Int) := by unfold HALF20; exact pow_lt_pow_right₀ (by decide) (by decide)
    have h1025_lt : (2 : Int) ^ 1025 < (HALF20 : Int) := by unfold HALF20; exact pow_lt_pow_right₀ (by decide) (by decide)
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 527) hpc (by decide) dec_498 (by decide)
    have hlt : BitVec.slt (s.getReg .x21) (s.getReg .x22) = true := by
      rw [hx21, hx22, bv64_slt_word_iff (by have := j.isLt; omega) (by have := j.isLt; omega)]; simp [hrj]
    rw [if_neg (by rw [hlt]; decide)] at hpc1
    have hc1 := hc.of_regEq hrg1
    have hx20_1 : s1.getReg .x20 = word m.val := (hrg1 .x20).trans hx20
    have hx21_1 : s1.getReg .x21 = word r := (hrg1 .x21).trans hx21
    have hx22_1 : s1.getReg .x22 = word j.val := (hrg1 .x22).trans hx22
    -- T1 = T0 * lam[j][r]
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_slot_addr regions 302 hpc1 (by decide) dec_499 dec_500 dec_501 (by decide)
      hc1.1 hc1.2.2.1 (by decide) (by decide) (by decide)
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_slot_addr regions 301 hpc2 (by decide) dec_502 dec_503 dec_504 (by decide)
      (by rw [hu2.get_ne (by decide), hc1.1]) (by rw [hu2.get_ne (by decide), hc1.2.2.1]) (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_mat144_addr regions hpc3 (by decide) dec_505 dec_506 dec_507 dec_508 dec_509
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.1])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.2.1])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.2.2.1])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hx22_1])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hx21_1])
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_jal (regions := regions) (tgtIdx := 614) hpc4 (by decide) dec_510 (by decide)
    have hsjr : 144 + 12 * j.val + r < NUM_SLOTS := by have := j.isLt; unfold NUM_SLOTS; omega
    obtain ⟨s6, rmul, hpc6, hregs6, hmem6, hmul6⟩ :=
      mul20_spec (dstSlot := 302) (aSlot := 301) (bSlot := 144 + 12 * j.val + r)
        hv (by decide) (by decide) hsjr (by decide) (by have := j.isLt; omega) (by decide)
        hpc5 (hu5.get_eq (by decide))
        (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.1])
        (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_eq (by decide)])
        (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_eq (by decide)])
        (by rw [hu5.get_ne (by decide), hu4.get_eq (by decide)])
    have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => by rw [hu5.2, hu4.2, hu3.2, hu2.2, hme1]
    have hT1_6 : readS20 s6.getMem (slotAddr s0 302) = q * st.lam j rf := by
      have ha : readS20 s5.getMem (slotAddr s0 301) = q := (readS20_congr (fun _ _ => hmem5 _)).trans hq
      have hb : readS20 s5.getMem (slotAddr s0 (144 + 12 * j.val + r)) = st.lam j rf := by
        rw [readS20_congr (fun _ _ => hmem5 _), hL j rf hrj,
            if_neg (fun h => ne_of_lt hjm h.1), if_neg (fun h => ne_of_lt hjm h.1)]
      have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hp_b
      exact (readS20_mul_of_modEq hmul6 (by rw [ha, hb]; exact le_of_lt hlo)
        (by rw [ha, hb]; exact hhi)).trans (by rw [ha, hb])
    have hc6 : CoreRegs s0 k outBase inBase s6 :=
      ((((hc1.of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs6
    have hx20_6 : s6.getReg .x20 = word m.val := by
      rw [hregs6.2.2.2.2.2.2.1, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hx20_1]
    have hx21_6 : s6.getReg .x21 = word r := by
      rw [hregs6.2.2.2.2.2.2.2.1, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hx21_1]
    have hx22_6 : s6.getReg .x22 = word j.val := by
      rw [hregs6.2.2.2.2.2.2.2.2.1, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hx22_1]
    have hx26_6 : s6.getReg .x26 = s.getReg .x26 := by
      rw [hregs6.2.2.2.2.2.2.2.2.2.2.2.2.1, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x26]
    -- lam[m][r] = lam[m][r] - T1
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_mat144_addr regions hpc6 (by decide) dec_511 dec_512 dec_513 dec_514 dec_515
      (by decide) (by decide) (by decide) (by decide) hc6.1 hc6.2.1 hc6.2.2.1 hx20_6 hx21_6
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_mat144_addr regions hpc7 (by decide) dec_516 dec_517 dec_518 dec_519 dec_520
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hu7.get_ne (by decide), hc6.1]) (by rw [hu7.get_ne (by decide), hc6.2.1])
      (by rw [hu7.get_ne (by decide), hc6.2.2.1]) (by rw [hu7.get_ne (by decide), hx20_6])
      (by rw [hu7.get_ne (by decide), hx21_6])
    obtain ⟨s9, r9, hpc9, hu9⟩ := exec_slot_addr regions 302 hpc8 (by decide) dec_521 dec_522 dec_523 (by decide)
      (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hc6.1])
      (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hc6.2.2.1]) (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hu10⟩ := exec_jal (regions := regions) (tgtIdx := 566) hpc9 (by decide) dec_524 (by decide)
    have hsmr : 144 + 12 * m.val + r < NUM_SLOTS := by have := m.isLt; have := j.isLt; unfold NUM_SLOTS; omega
    obtain ⟨s11, b11, _, rsub, hpc11, hregs11, hmem11, hsub11⟩ :=
      sub20_spec (dstSlot := 144 + 12 * m.val + r) (aSlot := 144 + 12 * m.val + r) (bSlot := 302)
        hv hsmr hsmr (by decide) (by decide) hpc10 (hu10.get_eq (by decide))
        (by rw [hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hc6.1])
        (by rw [hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_eq (by decide)])
        (by rw [hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_eq (by decide)])
        (by rw [hu10.get_ne (by decide), hu9.get_eq (by decide)])
    have hmem10_6 : ∀ a, s10.getMem a = s6.getMem a := fun a => by rw [hu10.2, hu9.2, hu8.2, hu7.2]
    have hLm_11 : readS20 s11.getMem (slotAddr s0 (144 + 12 * m.val + r)) = st.lam m rf - q * st.lam j rf := by
      have ha : readS20 s10.getMem (slotAddr s0 (144 + 12 * m.val + r)) = st.lam m rf := by
        rw [readS20_congr (fun _ _ => hmem10_6 _),
            hmem6.readS20_other hv.inMem (by decide) hsmr (by have := m.isLt; have := j.isLt; omega),
            readS20_congr (fun _ _ => hmem5 _), hL m rf (lt_trans hrj hjm),
            if_neg (by intro h; have := congrArg Fin.val h.2; dsimp only [rf] at this; omega),
            if_neg (by intro h; dsimp only [rf] at h; omega)]
      have hb : readS20 s10.getMem (slotAddr s0 302) = q * st.lam j rf :=
        (readS20_congr (fun _ _ => hmem10_6 _)).trans hT1_6
      have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hd_b
      exact (readS20_sub_of_u hsub11 (by rw [ha, hb]; exact le_of_lt hlo)
        (by rw [ha, hb]; exact hhi)).trans (by rw [ha, hb])
    obtain ⟨s12, r12, hpc12, hu12⟩ := exec_addi (regions := regions) hpc11 (by decide) dec_525
    obtain ⟨s13, r13, hpc13, hu13⟩ := exec_jal (regions := regions) (tgtIdx := 498) hpc12 (by decide) dec_526 (by decide)
    have hmem_s_s13 : MemOnlySlots s0 [302, 144 + 12 * m.val + r] s s13 :=
      (((MemOnlySlots.of_eq hmem5).trans (MemOnlySlots.of_slot (by simp) hmem6))
        |>.of_memEq hmem10_6 |>.trans (MemOnlySlots.of_slot (by simp) hmem11)).of_memEq (fun a => by rw [hu13.2, hu12.2])
    have hc13 : CoreRegs s0 k outBase inBase s13 :=
      ((((((hc6.of_regUpdate hu7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs11)
        |>.of_regUpdate hu12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hx20_13 : s13.getReg .x20 = word m.val := by
      rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hregs11.2.2.2.2.2.2.1,
          hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hx20_6]
    have hx21_13 : s13.getReg .x21 = word (r + 1) := by
      rw [hu13.get_ne (by decide), hu12.get_eq (by decide), hregs11.2.2.2.2.2.2.2.1,
          hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hx21_6, word_add_sext_one]
    have hx22_13 : s13.getReg .x22 = word j.val := by
      rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hregs11.2.2.2.2.2.2.2.2.1,
          hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hx22_6]
    have hx26_13 : s13.getReg .x26 = s.getReg .x26 := by
      rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hregs11.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hx26_6]
    have hdisj : ∀ sl < NUM_SLOTS, sl ≠ 302 → sl ≠ 144 + 12 * m.val + r →
        ∀ x ∈ [302, 144 + 12 * m.val + r], x < NUM_SLOTS ∧ x ≠ sl := by
      intro sl hsl h1 h2 x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨by decide, h1.symm⟩
      · exact ⟨hsmr, h2.symm⟩
    have hq13 : readS20 s13.getMem (slotAddr s0 301) = q :=
      (hmem_s_s13.readS20_not_mem hv.inMem (by decide) (hdisj 301 (by decide) (by decide) (by have := m.isLt; have := j.isLt; omega))).trans hq
    have hB13 : ∀ u v : Fin k, readS20 s13.getMem (slotAddr s0 (12 * u.val + v.val)) =
        if u = m then st.B m v - q * st.B j v else st.B u v := fun u v =>
      (hmem_s_s13.readS20_not_mem hv.inMem (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
        (hdisj _ (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
          (by have := u.isLt; have := v.isLt; omega) (by have := u.isLt; have := v.isLt; omega))).trans (hB u v)
    have hL13 : ∀ u v : Fin k, v < u → readS20 s13.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) =
        if u = m ∧ v = j then st.lam m j - q * st.d (j.val + 1)
        else if u = m ∧ v.val < r + 1 then st.lam m v - q * st.lam j v
        else st.lam u v := by
      intro u v hvu
      by_cases hhit : u = m ∧ v.val = r
      · rcases hhit with ⟨rfl, hvr⟩
        have hv_eq : v = rf := Fin.ext hvr
        rw [hv_eq, if_neg (by intro h; have := congrArg Fin.val h.2; dsimp only [rf] at this; omega),
            if_pos ⟨rfl, by dsimp only [rf]; omega⟩, readS20_congr (fun _ _ => by rw [hu13.2, hu12.2])]
        exact hLm_11
      · have hne : 144 + 12 * u.val + v.val ≠ 144 + 12 * m.val + r := by
          intro heq; apply hhit
          have hu_eq : u.val = m.val := by have := v.isLt; have := j.isLt; omega
          exact ⟨Fin.ext hu_eq, by omega⟩
        rw [hmem_s_s13.readS20_not_mem hv.inMem (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
            (hdisj _ (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
              (by have := u.isLt; have := v.isLt; omega) hne), hL u v hvu]
        by_cases h1 : u = m ∧ v = j
        · rw [if_pos h1, if_pos h1]
        · rw [if_neg h1, if_neg h1]
          by_cases hu : u = m
          · subst hu
            have hvr : v.val ≠ r := fun h => hhit ⟨rfl, h⟩
            by_cases hlt' : v.val < r
            · rw [if_pos ⟨rfl, hlt'⟩, if_pos ⟨rfl, by omega⟩]
            · rw [if_neg (by omega), if_neg (by omega)]
          · simp [hu]
    have hD13 : ∀ l ≤ k, readS20 s13.getMem (slotAddr s0 (288 + l)) = st.d l := fun l hl =>
      (hmem_s_s13.readS20_not_mem hv.inMem (by unfold NUM_SLOTS; omega)
        (hdisj _ (by unfold NUM_SLOTS; omega) (by omega) (by have := m.isLt; have := j.isLt; omega))).trans (hD l hl)
    obtain ⟨fin, rrest, hpcF, hcF, hx20F, hx22F, hx26F, hmemF, hBF, hLF, hDF⟩ :=
      ih (r := r + 1) (by omega) hpc13 hc13 hx20_13 hx22_13 hx21_13 hq13 hB13 hL13 hD13
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo rmul
      |>.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo rsub |>.thenDo r12 |>.thenDo r13
    exact ⟨fin, (rstep.thenDo rrest).mono (by omega) (by omega), hpcF, hcF, hx20F, hx22F, hx26F.trans hx26_13,
      (MemOnlyScratch.of_slots (by
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · decide
          · exact hsmr) hmem_s_s13).trans hmemF,
      hBF, hLF, hDF⟩

theorem size_reduce_spec {regions : MemoryRegions} {s0 k outBase inBase retIdx : Nat}
    {basis0 : Basis k} {st : LLLState k} {bstar mu}
    (hv : ScratchValid s0 regions) (hk12 : k ≤ 12) (hret : retIdx < 2 ^ 40)
    (gs : GSWitness basis0 st bstar mu)
    (m j : Fin k) (hjm : j < m)
    (hredJ : ∀ r : Fin k, r < j → 2 * |st.lam j r| ≤ st.d (r.val + 1))
    (hnormJ : normSqZ (st.B j) ≤ (2 : Int) ^ 506)
    (Bexp : Nat) (hBexp : Bexp ≤ 516)
    (hmuM : ∀ r : Fin k, r < m → |mu m r| ≤ (2 : ℚ) ^ Bexp)
    {s : State} (hpc : s.pc = pcAt 432) (hc : CoreRegs s0 k outBase inBase s)
    (hx20 : s.getReg .x20 = word m.val) (hx22 : s.getReg .x22 = word j.val)
    (hx26 : s.getReg .x26 = pcAt retIdx)
    (hmat : StateMatchesLLL s0 k s st) :
    let q : Int := (2 * st.lam m j + st.d (j.val + 1)) / (2 * st.d (j.val + 1))
    let st' : LLLState k :=
      { B := fun i t => if i = m then st.B m t - q * st.B j t else st.B i t
        lam := fun i r =>
          if i = m ∧ r = j then st.lam m j - q * st.d (j.val + 1)
          else if i = m ∧ r < j then st.lam m r - q * st.lam j r
          else st.lam i r
        d := st.d }
    let mu' : Fin k → Fin k → ℚ := fun i r =>
      if i = m ∧ r = j then mu m j - (q : ℚ)
      else if i = m ∧ r < j then mu m r - (q : ℚ) * mu j r
      else mu i r
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1310000 1310000 ∧
      s'.pc = pcAt retIdx ∧
      CoreRegs s0 k outBase inBase s' ∧
      s'.getReg .x20 = word m.val ∧
      s'.getReg .x22 = word j.val ∧
      MemOnlyScratch s0 s s' ∧
      StateMatchesLLL s0 k s' st' ∧
      GSWitness basis0 st' bstar mu' ∧
      2 * |st'.lam m j| ≤ st'.d (j.val + 1) ∧
      (∀ r : Fin k, r < m → |mu' m r| ≤ (2 : ℚ) ^ (Bexp + 1)) := by
  dsimp only
  have ⟨⟨hdj1_pos, h2lam, hnum_le, h2dj1, _, hB_bounds, hqd_le, hnew_lam_mj, hlam_r_bounds⟩,
        hgs', hrem_mj, hmu'_bound⟩ :=
    sizeReduce_step hk12 gs m j hjm hredJ hnormJ Bexp hBexp hmuM
  set q : Int := (2 * st.lam m j + st.d (j.val + 1)) / (2 * st.d (j.val + 1))
  have h986_lt : (2 : Int) ^ 986 < (HALF20 : Int) := by unfold HALF20; exact pow_lt_pow_right₀ (by decide) (by decide)
  have h985_lt : (2 : Int) ^ 985 < (HALF20 : Int) := by unfold HALF20; exact pow_lt_pow_right₀ (by decide) (by decide)
  have h505_lt : (2 : Int) ^ 505 < (HALF20 : Int) := by unfold HALF20; exact pow_lt_pow_right₀ (by decide) (by decide)
  have h504_lt : (2 : Int) ^ 504 < (HALF20 : Int) := by unfold HALF20; exact pow_lt_pow_right₀ (by decide) (by decide)
  -- 1. rdiv20(T0=301, lam[m][j], d[j+1])
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_slot_addr regions 301 hpc (by decide) dec_432 dec_433 dec_434 (by decide)
    hc.1 hc.2.2.1 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hu2⟩ := exec_mat144_addr regions hpc1 (by decide) dec_435 dec_436 dec_437 dec_438 dec_439
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hu1.get_ne (by decide), hc.1]) (by rw [hu1.get_ne (by decide), hc.2.1])
    (by rw [hu1.get_ne (by decide), hc.2.2.1]) (by rw [hu1.get_ne (by decide), hx20])
    (by rw [hu1.get_ne (by decide), hx22])
  obtain ⟨s3, r3, hpc3, hu3⟩ := exec_addi (regions := regions) hpc2 (by decide) dec_440
  obtain ⟨s4, r4, hpc4, hu4⟩ := exec_d_addr regions hpc3 (by decide) dec_441 dec_442 dec_443 (by decide) (by decide) (by decide)
    (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hc.1])
    (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hc.2.2.1])
    (by rw [hu3.get_eq (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx22, word_add_sext_one])
  obtain ⟨s5, r5, hpc5, hu5⟩ := exec_jal (regions := regions) (tgtIdx := 743) hpc4 (by decide) dec_444 (by decide)
  have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => by rw [hu5.2, hu4.2, hu3.2, hu2.2, hu1.2]
  have hlam5 : readS20 s5.getMem (slotAddr s0 (144 + 12 * m.val + j.val)) = st.lam m j :=
    (readS20_congr (fun _ _ => hmem5 _)).trans (hmat.match_lam m j hjm)
  have hd5 : readS20 s5.getMem (slotAddr s0 (288 + (j.val + 1))) = st.d (j.val + 1) :=
    (readS20_congr (fun _ _ => hmem5 _)).trans (hmat.match_d (j.val + 1) (by have := j.isLt; omega))
  have ⟨h2lam_lo, h2lam_hi⟩ := abs_le_pow_imp_half20 (by decide) h2lam
  have ⟨hnum_lo, hnum_hi⟩ := abs_le_pow_imp_half20 (by decide) hnum_le
  have h2dj1_hi : 2 * st.d (j.val + 1) < (HALF20 : Int) :=
    (abs_le_pow_imp_half20 (x := 2 * st.d (j.val + 1)) (e := 505) (by decide)
      (by rw [abs_of_pos (by omega : 0 < 2 * st.d (j.val + 1))]; exact h2dj1)).2
  obtain ⟨s6, rrdiv, hpc6, hregs6, hmem6, hT0_6⟩ :=
    rdiv20_spec (dstSlot := 301) (aSlot := 144 + 12 * m.val + j.val) (bSlot := 288 + (j.val + 1))
      hv (by decide) (by have := m.isLt; have := j.isLt; omega) (by have := j.isLt; omega) (by decide)
      (by rw [hd5]; exact hdj1_pos)
      (by rw [hlam5]; exact le_of_lt h2lam_lo)
      (by rw [hlam5]; exact h2lam_hi)
      (by rw [hlam5, hd5]; exact hnum_lo)
      (by rw [hlam5, hd5]; exact hnum_hi)
      (by rw [hd5]; exact h2dj1_hi)
      hpc5 (hu5.get_eq (by decide))
      (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hc.1])
      (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hc.2.2.1])
      (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_eq (by decide)])
      (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_eq (by decide)])
      (by rw [hu5.get_ne (by decide), hu4.get_eq (by decide)])
  rw [hlam5, hd5] at hT0_6
  obtain ⟨s7, r7, hpc7, hu7⟩ := exec_addi (regions := regions) hpc6 (by decide) dec_445
  have hmem_s_s7 : MemOnlySlots s0 [301, 309, 310, 311, 312] s s7 :=
    ((MemOnlySlots.of_eq hmem5).trans hmem6).of_memEq hu7.2
  have hmat7 : StateMatchesLLL s0 k s7 st :=
    hmat.preserve_temps hv.inMem hk12 (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩) hmem_s_s7
  have hc7 : CoreRegs s0 k outBase inBase s7 :=
    ((((((hc.of_regUpdate hu1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_sdiv hregs6)
      |>.of_regUpdate hu7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hx20_7 : s7.getReg .x20 = word m.val := by
    rw [hu7.get_ne (by decide), hregs6.2.2.2.2.2.2.1, hu5.get_ne (by decide), hu4.get_ne (by decide),
        hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx20]
  have hx22_7 : s7.getReg .x22 = word j.val := by
    rw [hu7.get_ne (by decide), hregs6.2.2.2.2.2.2.2.2.1, hu5.get_ne (by decide), hu4.get_ne (by decide),
        hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx22]
  have hx21_7 : s7.getReg .x21 = word 0 := by rw [hu7.get_eq (by decide), show s6.getReg .x0 = 0#64 from rfl]; decide
  have hx26_7 : s7.getReg .x26 = pcAt retIdx := by
    rw [hu7.get_ne (by decide), hregs6.2.2.2.2.2.2.2.2.2.2.2, hu5.get_ne (by decide), hu4.get_ne (by decide),
        hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx26]
  -- 2. sr_b loop
  obtain ⟨s8, rsrb, hpc8, hc8, hx20_8, hx22_8, hx26_8, hmem8, hq8, hB8, hL8, hD8⟩ :=
    sr_b_loop hv hk12 m j hjm q hB_bounds k (t := 0) (by omega) hpc7 hc7 hx20_7 hx22_7 hx21_7 rfl
      ((readS20_congr (fun _ _ => hu7.2 _)).trans hT0_6)
      (fun u v => by simp [hmat7.match_B u v]) hmat7.match_lam hmat7.match_d
  -- 3. lam[m][j] = lam[m][j] - q * d[j+1] (`472..497`)
  obtain ⟨s9, r9, hpc9, hu9⟩ := exec_slot_addr regions 302 hpc8 (by decide) dec_472 dec_473 dec_474 (by decide)
    hc8.1 hc8.2.2.1 (by decide) (by decide) (by decide)
  obtain ⟨s10, r10, hpc10, hu10⟩ := exec_slot_addr regions 301 hpc9 (by decide) dec_475 dec_476 dec_477 (by decide)
    (by rw [hu9.get_ne (by decide), hc8.1]) (by rw [hu9.get_ne (by decide), hc8.2.2.1]) (by decide) (by decide) (by decide)
  obtain ⟨s11, r11, hpc11, hu11⟩ := exec_addi (regions := regions) hpc10 (by decide) dec_478
  obtain ⟨s12, r12, hpc12, hu12⟩ := exec_d_addr regions hpc11 (by decide) dec_479 dec_480 dec_481 (by decide) (by decide) (by decide)
    (by rw [hu11.get_ne (by decide), hu10.get_ne (by decide), hu9.get_ne (by decide), hc8.1])
    (by rw [hu11.get_ne (by decide), hu10.get_ne (by decide), hu9.get_ne (by decide), hc8.2.2.1])
    (by rw [hu11.get_eq (by decide), hu10.get_ne (by decide), hu9.get_ne (by decide), hx22_8, word_add_sext_one])
  obtain ⟨s13, r13, hpc13, hu13⟩ := exec_jal (regions := regions) (tgtIdx := 614) hpc12 (by decide) dec_482 (by decide)
  have hdj1_N : 288 + (j.val + 1) < NUM_SLOTS := by have := j.isLt; unfold NUM_SLOTS; omega
  obtain ⟨s14, rmul_d, hpc14, hregs14, hmem14, hmul14⟩ :=
    mul20_spec (dstSlot := 302) (aSlot := 301) (bSlot := 288 + (j.val + 1))
      hv (by decide) (by decide) hdj1_N (by decide) (by have := j.isLt; omega) (by decide)
      hpc13 (hu13.get_eq (by decide))
      (by rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide), hu9.get_ne (by decide), hc8.1])
      (by rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide), hu9.get_eq (by decide)])
      (by rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_eq (by decide)])
      (by rw [hu13.get_ne (by decide), hu12.get_eq (by decide)])
  have hmem13_8 : ∀ a, s13.getMem a = s8.getMem a := fun a => by rw [hu13.2, hu12.2, hu11.2, hu10.2, hu9.2]
  have hT1_14 : readS20 s14.getMem (slotAddr s0 302) = q * st.d (j.val + 1) := by
    have ha : readS20 s13.getMem (slotAddr s0 301) = q := (readS20_congr (fun _ _ => hmem13_8 _)).trans hq8
    have hb : readS20 s13.getMem (slotAddr s0 (288 + (j.val + 1))) = st.d (j.val + 1) :=
      (readS20_congr (fun _ _ => hmem13_8 _)).trans (hD8 (j.val + 1) (by have := j.isLt; omega))
    have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hqd_le
    exact (readS20_mul_of_modEq hmul14 (by rw [ha, hb]; exact le_of_lt hlo)
      (by rw [ha, hb]; exact hhi)).trans (by rw [ha, hb])
  have hc14 : CoreRegs s0 k outBase inBase s14 :=
    (((((hc8.of_regUpdate hu9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_leaf hregs14
  have hx20_14 : s14.getReg .x20 = word m.val := by
    rw [hregs14.2.2.2.2.2.2.1, hu13.get_ne (by decide), hu12.get_ne (by decide), hu11.get_ne (by decide),
        hu10.get_ne (by decide), hu9.get_ne (by decide), hx20_8]
  have hx22_14 : s14.getReg .x22 = word j.val := by
    rw [hregs14.2.2.2.2.2.2.2.2.1, hu13.get_ne (by decide), hu12.get_ne (by decide), hu11.get_ne (by decide),
        hu10.get_ne (by decide), hu9.get_ne (by decide), hx22_8]
  have hx26_14 : s14.getReg .x26 = pcAt retIdx := by
    rw [hregs14.2.2.2.2.2.2.2.2.2.2.2.2.1, hu13.get_ne (by decide), hu12.get_ne (by decide), hu11.get_ne (by decide),
        hu10.get_ne (by decide), hu9.get_ne (by decide), hx26_8, hx26_7]
  obtain ⟨s15, r15, hpc15, hu15⟩ := exec_mat144_addr regions hpc14 (by decide) dec_483 dec_484 dec_485 dec_486 dec_487
    (by decide) (by decide) (by decide) (by decide) hc14.1 hc14.2.1 hc14.2.2.1 hx20_14 hx22_14
  obtain ⟨s16, r16, hpc16, hu16⟩ := exec_mat144_addr regions hpc15 (by decide) dec_488 dec_489 dec_490 dec_491 dec_492
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hu15.get_ne (by decide), hc14.1]) (by rw [hu15.get_ne (by decide), hc14.2.1])
    (by rw [hu15.get_ne (by decide), hc14.2.2.1]) (by rw [hu15.get_ne (by decide), hx20_14])
    (by rw [hu15.get_ne (by decide), hx22_14])
  obtain ⟨s17, r17, hpc17, hu17⟩ := exec_slot_addr regions 302 hpc16 (by decide) dec_493 dec_494 dec_495 (by decide)
    (by rw [hu16.get_ne (by decide), hu15.get_ne (by decide), hc14.1])
    (by rw [hu16.get_ne (by decide), hu15.get_ne (by decide), hc14.2.2.1]) (by decide) (by decide) (by decide)
  obtain ⟨s18, r18, hpc18, hu18⟩ := exec_jal (regions := regions) (tgtIdx := 566) hpc17 (by decide) dec_496 (by decide)
  have hsmj : 144 + 12 * m.val + j.val < NUM_SLOTS := by have := m.isLt; have := j.isLt; unfold NUM_SLOTS; omega
  obtain ⟨s19, b19, _, rsub_d, hpc19, hregs19, hmem19, hsub19⟩ :=
    sub20_spec (dstSlot := 144 + 12 * m.val + j.val) (aSlot := 144 + 12 * m.val + j.val) (bSlot := 302)
      hv hsmj hsmj (by decide) (by decide) hpc18 (hu18.get_eq (by decide))
      (by rw [hu18.get_ne (by decide), hu17.get_ne (by decide), hu16.get_ne (by decide), hu15.get_ne (by decide), hc14.1])
      (by rw [hu18.get_ne (by decide), hu17.get_ne (by decide), hu16.get_ne (by decide), hu15.get_eq (by decide)])
      (by rw [hu18.get_ne (by decide), hu17.get_ne (by decide), hu16.get_eq (by decide)])
      (by rw [hu18.get_ne (by decide), hu17.get_eq (by decide)])
  have hmem18_14 : ∀ a, s18.getMem a = s14.getMem a := fun a => by rw [hu18.2, hu17.2, hu16.2, hu15.2]
  have hLm_19 : readS20 s19.getMem (slotAddr s0 (144 + 12 * m.val + j.val)) = st.lam m j - q * st.d (j.val + 1) := by
    have ha : readS20 s18.getMem (slotAddr s0 (144 + 12 * m.val + j.val)) = st.lam m j := by
      rw [readS20_congr (fun _ _ => hmem18_14 _),
          hmem14.readS20_other hv.inMem (by decide) hsmj (by have := m.isLt; have := j.isLt; omega),
          readS20_congr (fun _ _ => hmem13_8 _), hL8 m j hjm]
    have hb : readS20 s18.getMem (slotAddr s0 302) = q * st.d (j.val + 1) :=
      (readS20_congr (fun _ _ => hmem18_14 _)).trans hT1_14
    have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hnew_lam_mj
    exact (readS20_sub_of_u hsub19 (by rw [ha, hb]; exact le_of_lt hlo)
      (by rw [ha, hb]; exact hhi)).trans (by rw [ha, hb])
  obtain ⟨s20, r20, hpc20, hu20⟩ := exec_addi (regions := regions) hpc19 (by decide) dec_497
  have hmem_s8_s20 : MemOnlySlots s0 [302, 144 + 12 * m.val + j.val] s8 s20 :=
    (((MemOnlySlots.of_eq hmem13_8).trans (MemOnlySlots.of_slot (by simp) hmem14))
      |>.of_memEq hmem18_14 |>.trans (MemOnlySlots.of_slot (by simp) hmem19)).of_memEq hu20.2
  have hdisj2 : ∀ sl < NUM_SLOTS, sl ≠ 302 → sl ≠ 144 + 12 * m.val + j.val →
      ∀ x ∈ [302, 144 + 12 * m.val + j.val], x < NUM_SLOTS ∧ x ≠ sl := by
    intro sl hsl h1 h2 x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨by decide, h1.symm⟩
    · exact ⟨hsmj, h2.symm⟩
  have hc20 : CoreRegs s0 k outBase inBase s20 :=
    (((((hc14.of_regUpdate hu15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_leaf hregs19)
      |>.of_regUpdate hu20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hx20_20 : s20.getReg .x20 = word m.val := by
    rw [hu20.get_ne (by decide), hregs19.2.2.2.2.2.2.1, hu18.get_ne (by decide), hu17.get_ne (by decide),
        hu16.get_ne (by decide), hu15.get_ne (by decide), hx20_14]
  have hx22_20 : s20.getReg .x22 = word j.val := by
    rw [hu20.get_ne (by decide), hregs19.2.2.2.2.2.2.2.2.1, hu18.get_ne (by decide), hu17.get_ne (by decide),
        hu16.get_ne (by decide), hu15.get_ne (by decide), hx22_14]
  have hx21_20 : s20.getReg .x21 = word 0 := by rw [hu20.get_eq (by decide), show s19.getReg .x0 = 0#64 from rfl]; decide
  have hx26_20 : s20.getReg .x26 = pcAt retIdx := by
    rw [hu20.get_ne (by decide), hregs19.2.2.2.2.2.2.2.2.2.2.2.2.1, hu18.get_ne (by decide), hu17.get_ne (by decide),
        hu16.get_ne (by decide), hu15.get_ne (by decide), hx26_14]
  -- 4. sr_lam loop + return via `x26`
  obtain ⟨s21, rsrl, hpc21, hc21, hx20_21, hx22_21, hx26_21, hmem21, hB21, hL21, hD21⟩ :=
    sr_lam_loop hv hk12 m j hjm q hlam_r_bounds j.val (r := 0) (by omega) hpc20 hc20 hx20_20 hx22_20 hx21_20
      ((hmem_s8_s20.readS20_not_mem hv.inMem (by decide) (hdisj2 301 (by decide) (by decide) (by have := m.isLt; have := j.isLt; omega))).trans hq8)
      (fun u v => (hmem_s8_s20.readS20_not_mem hv.inMem (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
        (hdisj2 _ (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
          (by have := u.isLt; have := v.isLt; omega) (by have := u.isLt; have := v.isLt; omega))).trans (hB8 u v))
      (fun u v hvu => by
        by_cases hhit : u = m ∧ v = j
        · rcases hhit with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl⟩, readS20_congr (fun _ _ => hu20.2 _)]; exact hLm_19
        · have hne : 144 + 12 * u.val + v.val ≠ 144 + 12 * m.val + j.val := by
            intro heq; apply hhit
            have hu : u.val = m.val := by have := v.isLt; have := j.isLt; omega
            exact ⟨Fin.ext hu, Fin.ext (by omega)⟩
          rw [hmem_s8_s20.readS20_not_mem hv.inMem (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
              (hdisj2 _ (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
                (by have := u.isLt; have := v.isLt; omega) hne),
              if_neg hhit, if_neg (by omega), hL8 u v hvu])
      (fun l hl => (hmem_s8_s20.readS20_not_mem hv.inMem (by unfold NUM_SLOTS; omega)
        (hdisj2 _ (by unfold NUM_SLOTS; omega) (by omega) (by have := m.isLt; have := j.isLt; omega))).trans (hD8 l hl))
  obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret (regions := regions) hpc21 (by decide) hret dec_527 (hx26_21.trans hx26_20)
  have hmem_all : MemOnlyScratch s0 s fin :=
    (((MemOnlyScratch.of_slots (by
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide) hmem_s_s7).trans hmem8).trans
      (MemOnlyScratch.of_slots (by
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · decide
          · exact hsmj) hmem_s8_s20)).trans
      (hmem21.trans (MemOnlyScratch.of_memEq hmeF))
  have rp1 := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo rrdiv |>.thenDo r7
  have rp2 := r9.thenDo r10 |>.thenDo r11 |>.thenDo r12 |>.thenDo r13 |>.thenDo rmul_d
    |>.thenDo r15 |>.thenDo r16 |>.thenDo r17 |>.thenDo r18 |>.thenDo rsub_d |>.thenDo r20
  have rfull := rp1.thenDo rsrb |>.thenDo rp2 |>.thenDo rsrl |>.thenDo rret
  exact ⟨fin, rfull.mono (by have := j.isLt; omega) (by have := j.isLt; omega), hpcF, hc21.of_regEq hrgF, (hrgF .x20).trans hx20_21, (hrgF .x22).trans hx22_21, hmem_all,
    { match_B := fun u v => (readS20_congr (fun _ _ => hmeF _)).trans (hB21 u v)
      match_lam := fun u v hvu => (readS20_congr (fun _ _ => hmeF _)).trans (hL21 u v hvu)
      match_d := fun l hl => (readS20_congr (fun _ _ => hmeF _)).trans (hD21 l hl) },
    hgs', hrem_mj, hmu'_bound⟩

end HermiteSVP.LLL12
