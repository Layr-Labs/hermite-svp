import Submission.RiscvLLLCore

namespace HermiteSVP.LLL12

open Riscv RiscvZkvm.Rv64

-- ============================================================================
-- 1. Lovász Check (`140..224` -> `225` if fail, `410` if OK)
-- ============================================================================

theorem lovasz_check_spec {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {basis0 : Basis k} {st : LLLState k} {bstar mu}
    (hv : ScratchValid s0 regions) (hk12 : k ≤ 12)
    (gs : GSWitness basis0 st bstar mu)
    (m : Nat) (hm1 : 1 ≤ m) (hmk : m < k)
    (hred : 2 * |st.lam ⟨m, hmk⟩ ⟨m - 1, by omega⟩| ≤ st.d m)
    {s : State} (hpc : s.pc = pcAt 140) (hc : CoreRegs s0 k outBase inBase s)
    (hx20 : s.getReg .x20 = word m)
    (hmat : StateMatchesLLL s0 k s st) :
    let m0 : Fin k := ⟨m - 1, by omega⟩
    let m1 : Fin k := ⟨m, hmk⟩
    let T3 : Int := st.d (m - 1) * st.d (m + 1) + (st.lam m1 m0) ^ 2
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 41000 41000 ∧
      s'.pc = (if DELTA_DEN * T3 < DELTA_NUM * (st.d m) ^ 2 then pcAt 225 else pcAt 410) ∧
      CoreRegs s0 k outBase inBase s' ∧
      s'.getReg .x20 = word m ∧
      MemOnlyScratch s0 s s' ∧
      StateMatchesLLL s0 k s' st ∧
      readS20 s'.getMem (slotAddr s0 304) = T3 := by
  dsimp only
  set m0 : Fin k := ⟨m - 1, by omega⟩
  set m1 : Fin k := ⟨m, hmk⟩
  have ⟨_, _, _, _, _, _, hdm_sq, hdnum_sq, hprod_d, _, hlam_sq, hsum_b, hdden_b⟩ :=
    lovasz_bounds hk12 gs m hm1 hmk hred
  -- Part A (140..164): T0 = d[m]^2, T1 = 999, T2 = 999 * d[m]^2
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_slot_addr regions 301 hpc (by decide) dec_140 dec_141 dec_142 (by decide)
    hc.1 hc.2.2.1 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hu2⟩ := exec_d_addr regions hpc1 (by decide) dec_143 dec_144 dec_145 (by decide) (by decide) (by decide)
    (by rw [hu1.get_ne (by decide), hc.1]) (by rw [hu1.get_ne (by decide), hc.2.2.1]) (by rw [hu1.get_ne (by decide), hx20])
  obtain ⟨s3, r3, hpc3, hu3⟩ := exec_d_addr regions hpc2 (by decide) dec_146 dec_147 dec_148 (by decide) (by decide) (by decide)
    (by rw [hu2.get_ne (by decide), hu1.get_ne (by decide), hc.1])
    (by rw [hu2.get_ne (by decide), hu1.get_ne (by decide), hc.2.2.1])
    (by rw [hu2.get_ne (by decide), hu1.get_ne (by decide), hx20])
  obtain ⟨s4, r4, hpc4, hu4⟩ := exec_jal (regions := regions) (tgtIdx := 614) hpc3 (by decide) dec_149 (by decide)
  have hdm_N : 288 + m < NUM_SLOTS := by unfold NUM_SLOTS; omega
  obtain ⟨s5, rmul1, hpc5, hregs5, hmem5, hmul5⟩ :=
    mul20_spec (dstSlot := 301) (aSlot := 288 + m) (bSlot := 288 + m)
      hv (by decide) hdm_N hdm_N (by omega) (by omega) (by decide) hpc4 (hu4.get_eq (by decide))
      (by rw [hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hc.1])
      (by rw [hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_eq (by decide)])
      (by rw [hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_eq (by decide)])
      (by rw [hu4.get_ne (by decide), hu3.get_eq (by decide)])
  have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => by rw [hu4.2, hu3.2, hu2.2, hu1.2]
  have hT0_5 : readS20 s5.getMem (slotAddr s0 301) = st.d m * st.d m := by
    have hd : readS20 s4.getMem (slotAddr s0 (288 + m)) = st.d m :=
      (readS20_congr (fun _ _ => hmem4 _)).trans (hmat.match_d m (by omega))
    have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hdm_sq
    exact (readS20_mul_of_modEq hmul5 (by rw [hd]; exact le_of_lt hlo) (by rw [hd]; exact hhi)).trans (by rw [hd])
  have hc5 : CoreRegs s0 k outBase inBase s5 :=
    ((((hc.of_regUpdate hu1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_leaf hregs5
  have hx20_5 : s5.getReg .x20 = word m := by
    rw [hregs5.2.2.2.2.2.2.1, hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx20]
  -- T1 = 999, T2 = 999 * T0
  obtain ⟨s6, r6, hpc6, hu6⟩ := exec_slot_addr regions 302 hpc5 (by decide) dec_150 dec_151 dec_152 (by decide)
    hc5.1 hc5.2.2.1 (by decide) (by decide) (by decide)
  obtain ⟨s7, r7, hpc7, hu7⟩ := exec_addi (regions := regions) hpc6 (by decide) dec_153
  obtain ⟨s8, r8, hpc8, hu8⟩ := exec_jal (regions := regions) (tgtIdx := 534) hpc7 (by decide) dec_154 (by decide)
  obtain ⟨s9, rset1, hpc9, hregs9, hmem9, hT1_9⟩ :=
    set_i64_spec (dstSlot := 302) hv (by decide) (by decide) hpc8 (hu8.get_eq (by decide))
      (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hc5.1])
      (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_eq (by decide)])
      (by rw [hu8.get_ne (by decide), hu7.get_eq (by decide), show s6.getReg .x0 = 0#64 from rfl])
  have h999 : ((0#64 : Word) + signExtend12 (999#12)).toInt = DELTA_NUM := by unfold DELTA_NUM; decide
  rw [h999] at hT1_9
  have hc9 : CoreRegs s0 k outBase inBase s9 :=
    (((hc5.of_regUpdate hu6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_leaf hregs9
  have hx20_9 : s9.getReg .x20 = word m := by
    rw [hregs9.2.2.2.2.2.2.1, hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hx20_5]
  obtain ⟨s10, r10, hpc10, hu10⟩ := exec_slot_addr regions 303 hpc9 (by decide) dec_155 dec_156 dec_157 (by decide)
    hc9.1 hc9.2.2.1 (by decide) (by decide) (by decide)
  obtain ⟨s11, r11, hpc11, hu11⟩ := exec_slot_addr regions 302 hpc10 (by decide) dec_158 dec_159 dec_160 (by decide)
    (by rw [hu10.get_ne (by decide), hc9.1]) (by rw [hu10.get_ne (by decide), hc9.2.2.1]) (by decide) (by decide) (by decide)
  obtain ⟨s12, r12, hpc12, hu12⟩ := exec_slot_addr regions 301 hpc11 (by decide) dec_161 dec_162 dec_163 (by decide)
    (by rw [hu11.get_ne (by decide), hu10.get_ne (by decide), hc9.1])
    (by rw [hu11.get_ne (by decide), hu10.get_ne (by decide), hc9.2.2.1]) (by decide) (by decide) (by decide)
  obtain ⟨s13, r13, hpc13, hu13⟩ := exec_jal (regions := regions) (tgtIdx := 614) hpc12 (by decide) dec_164 (by decide)
  obtain ⟨s14, rmul2, hpc14, hregs14, hmem14, hmul14⟩ :=
    mul20_spec (dstSlot := 303) (aSlot := 302) (bSlot := 301)
      hv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc13 (hu13.get_eq (by decide))
      (by rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide), hc9.1])
      (by rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_eq (by decide)])
      (by rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hu11.get_eq (by decide)])
      (by rw [hu13.get_ne (by decide), hu12.get_eq (by decide)])
  have hmem13_9 : ∀ a, s13.getMem a = s9.getMem a := fun a => by rw [hu13.2, hu12.2, hu11.2, hu10.2]
  have hT2_14 : readS20 s14.getMem (slotAddr s0 303) = DELTA_NUM * (st.d m * st.d m) := by
    have ha : readS20 s13.getMem (slotAddr s0 302) = DELTA_NUM := (readS20_congr (fun _ _ => hmem13_9 _)).trans hT1_9
    have hb : readS20 s13.getMem (slotAddr s0 301) = st.d m * st.d m := by
      rw [readS20_congr (fun _ _ => hmem13_9 _), hmem9.readS20_other hv.inMem (by decide) (by decide) (by decide),
          readS20_congr (fun _ _ => by rw [hu8.2, hu7.2, hu6.2]), hT0_5]
    have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hdnum_sq
    exact (readS20_mul_of_modEq hmul14 (by rw [ha, hb]; exact le_of_lt hlo) (by rw [ha, hb]; exact hhi)).trans (by rw [ha, hb])
  have hc14 : CoreRegs s0 k outBase inBase s14 :=
    ((((hc9.of_regUpdate hu10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_leaf hregs14
  have hx20_14 : s14.getReg .x20 = word m := by
    rw [hregs14.2.2.2.2.2.2.1, hu13.get_ne (by decide), hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide), hx20_9]
  have hmem_s_s14 : MemOnlySlots s0 [301, 302, 303] s s14 :=
    (((MemOnlySlots.of_eq hmem4).trans (MemOnlySlots.of_slot (by simp) hmem5))
      |>.of_memEq (fun a => by rw [hu8.2, hu7.2, hu6.2]) |>.trans (MemOnlySlots.of_slot (by simp) hmem9))
      |>.of_memEq hmem13_9 |>.trans (MemOnlySlots.of_slot (by simp) hmem14)
  have hmat14 : StateMatchesLLL s0 k s14 st :=
    hmat.preserve_temps hv.inMem hk12 (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩) hmem_s_s14
  -- Part B (165..201): T0 = d[m-1]*d[m+1], T1 = lam[m][m-1]^2, T3 = T0 + T1
  obtain ⟨s15, r15, hpc15, hu15⟩ := exec_slot_addr regions 301 hpc14 (by decide) dec_165 dec_166 dec_167 (by decide)
    hc14.1 hc14.2.2.1 (by decide) (by decide) (by decide)
  obtain ⟨s16, r16, hpc16, hu16⟩ := exec_addi (regions := regions) hpc15 (by decide) dec_168
  obtain ⟨s17, r17, hpc17, hu17⟩ := exec_d_addr regions hpc16 (by decide) dec_169 dec_170 dec_171 (by decide) (by decide) (by decide)
    (by rw [hu16.get_ne (by decide), hu15.get_ne (by decide), hc14.1])
    (by rw [hu16.get_ne (by decide), hu15.get_ne (by decide), hc14.2.2.1])
    (by rw [hu16.get_eq (by decide), hu15.get_ne (by decide), hx20_14, show (4095#12 : BitVec 12) = BitVec.ofInt 12 (-1) from rfl, word_add_sext_neg_one hm1])
  obtain ⟨s18, r18, hpc18, hu18⟩ := exec_addi (regions := regions) hpc17 (by decide) dec_172
  obtain ⟨s19, r19, hpc19, hu19⟩ := exec_d_addr regions hpc18 (by decide) dec_173 dec_174 dec_175 (by decide) (by decide) (by decide)
    (by rw [hu18.get_ne (by decide), hu17.get_ne (by decide), hu16.get_ne (by decide), hu15.get_ne (by decide), hc14.1])
    (by rw [hu18.get_ne (by decide), hu17.get_ne (by decide), hu16.get_ne (by decide), hu15.get_ne (by decide), hc14.2.2.1])
    (by rw [hu18.get_eq (by decide), hu17.get_ne (by decide), hu16.get_ne (by decide), hu15.get_ne (by decide), hx20_14, word_add_sext_one])
  obtain ⟨s20, r20, hpc20, hu20⟩ := exec_jal (regions := regions) (tgtIdx := 614) hpc19 (by decide) dec_176 (by decide)
  have hdm0_N : 288 + (m - 1) < NUM_SLOTS := by unfold NUM_SLOTS; omega
  have hdm1_N : 288 + (m + 1) < NUM_SLOTS := by unfold NUM_SLOTS; omega
  obtain ⟨s21, rmul3, hpc21, hregs21, hmem21, hmul21⟩ :=
    mul20_spec (dstSlot := 301) (aSlot := 288 + (m - 1)) (bSlot := 288 + (m + 1))
      hv (by decide) hdm0_N hdm1_N (by omega) (by omega) (by decide) hpc20 (hu20.get_eq (by decide))
      (by rw [hu20.get_ne (by decide), hu19.get_ne (by decide), hu18.get_ne (by decide), hu17.get_ne (by decide), hu16.get_ne (by decide), hu15.get_ne (by decide), hc14.1])
      (by rw [hu20.get_ne (by decide), hu19.get_ne (by decide), hu18.get_ne (by decide), hu17.get_ne (by decide), hu16.get_ne (by decide), hu15.get_eq (by decide)])
      (by rw [hu20.get_ne (by decide), hu19.get_ne (by decide), hu18.get_ne (by decide), hu17.get_eq (by decide)])
      (by rw [hu20.get_ne (by decide), hu19.get_eq (by decide)])
  have hmem20_14 : ∀ a, s20.getMem a = s14.getMem a := fun a => by rw [hu20.2, hu19.2, hu18.2, hu17.2, hu16.2, hu15.2]
  have hT0_21 : readS20 s21.getMem (slotAddr s0 301) = st.d (m - 1) * st.d (m + 1) := by
    have ha : readS20 s20.getMem (slotAddr s0 (288 + (m - 1))) = st.d (m - 1) :=
      (readS20_congr (fun _ _ => hmem20_14 _)).trans (hmat14.match_d (m - 1) (by omega))
    have hb : readS20 s20.getMem (slotAddr s0 (288 + (m + 1))) = st.d (m + 1) :=
      (readS20_congr (fun _ _ => hmem20_14 _)).trans (hmat14.match_d (m + 1) (by omega))
    have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hprod_d
    exact (readS20_mul_of_modEq hmul21 (by rw [ha, hb]; exact le_of_lt hlo) (by rw [ha, hb]; exact hhi)).trans (by rw [ha, hb])
  have hc21 : CoreRegs s0 k outBase inBase s21 :=
    ((((((hc14.of_regUpdate hu15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_leaf hregs21
  have hx20_21 : s21.getReg .x20 = word m := by
    rw [hregs21.2.2.2.2.2.2.1, hu20.get_ne (by decide), hu19.get_ne (by decide), hu18.get_ne (by decide),
        hu17.get_ne (by decide), hu16.get_ne (by decide), hu15.get_ne (by decide), hx20_14]
  have hmat21 : StateMatchesLLL s0 k s21 st :=
    (hmat14.of_memEq hmem20_14).preserve_temp_slot hv.inMem hk12 (by decide) (by decide) hmem21
  -- T1 = lam[m][m-1]^2
  obtain ⟨s22, r22, hpc22, hu22⟩ := exec_slot_addr regions 302 hpc21 (by decide) dec_177 dec_178 dec_179 (by decide)
    hc21.1 hc21.2.2.1 (by decide) (by decide) (by decide)
  obtain ⟨s23, r23, hpc23, hu23⟩ := exec_addi (regions := regions) hpc22 (by decide) dec_180
  obtain ⟨s24, r24, hpc24, hu24⟩ := exec_mat144_addr regions hpc23 (by decide) dec_181 dec_182 dec_183 dec_184 dec_185
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hu23.get_ne (by decide), hu22.get_ne (by decide), hc21.1])
    (by rw [hu23.get_ne (by decide), hu22.get_ne (by decide), hc21.2.1])
    (by rw [hu23.get_ne (by decide), hu22.get_ne (by decide), hc21.2.2.1])
    (by rw [hu23.get_ne (by decide), hu22.get_ne (by decide), hx20_21])
    (by rw [hu23.get_eq (by decide), hu22.get_ne (by decide), hx20_21, show (4095#12 : BitVec 12) = BitVec.ofInt 12 (-1) from rfl, word_add_sext_neg_one hm1])
  obtain ⟨s25, r25, hpc25, hu25⟩ := exec_mat144_addr regions hpc24 (by decide) dec_186 dec_187 dec_188 dec_189 dec_190
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hu24.get_ne (by decide), hu23.get_ne (by decide), hu22.get_ne (by decide), hc21.1])
    (by rw [hu24.get_ne (by decide), hu23.get_ne (by decide), hu22.get_ne (by decide), hc21.2.1])
    (by rw [hu24.get_ne (by decide), hu23.get_ne (by decide), hu22.get_ne (by decide), hc21.2.2.1])
    (by rw [hu24.get_ne (by decide), hu23.get_ne (by decide), hu22.get_ne (by decide), hx20_21])
    (by rw [hu24.get_ne (by decide), hu23.get_eq (by decide), hu22.get_ne (by decide), hx20_21, show (4095#12 : BitVec 12) = BitVec.ofInt 12 (-1) from rfl, word_add_sext_neg_one hm1])
  obtain ⟨s26, r26, hpc26, hu26⟩ := exec_jal (regions := regions) (tgtIdx := 614) hpc25 (by decide) dec_191 (by decide)
  have hlm_N : 144 + 12 * m + (m - 1) < NUM_SLOTS := by unfold NUM_SLOTS; omega
  obtain ⟨s27, rmul4, hpc27, hregs27, hmem27, hmul27⟩ :=
    mul20_spec (dstSlot := 302) (aSlot := 144 + 12 * m + (m - 1)) (bSlot := 144 + 12 * m + (m - 1))
      hv (by decide) hlm_N hlm_N (by omega) (by omega) (by decide) hpc26 (hu26.get_eq (by decide))
      (by rw [hu26.get_ne (by decide), hu25.get_ne (by decide), hu24.get_ne (by decide), hu23.get_ne (by decide), hu22.get_ne (by decide), hc21.1])
      (by rw [hu26.get_ne (by decide), hu25.get_ne (by decide), hu24.get_ne (by decide), hu23.get_ne (by decide), hu22.get_eq (by decide)])
      (by rw [hu26.get_ne (by decide), hu25.get_ne (by decide), hu24.get_eq (by decide)])
      (by rw [hu26.get_ne (by decide), hu25.get_eq (by decide)])
  have hmem26_21 : ∀ a, s26.getMem a = s21.getMem a := fun a => by rw [hu26.2, hu25.2, hu24.2, hu23.2, hu22.2]
  have hT1_27 : readS20 s27.getMem (slotAddr s0 302) = st.lam m1 m0 * st.lam m1 m0 := by
    have ha : readS20 s26.getMem (slotAddr s0 (144 + 12 * m + (m - 1))) = st.lam m1 m0 :=
      (readS20_congr (fun _ _ => hmem26_21 _)).trans (hmat21.match_lam m1 m0 (by change m - 1 < m; omega))
    have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hlam_sq
    exact (readS20_mul_of_modEq hmul27 (by rw [ha]; exact le_of_lt hlo) (by rw [ha]; exact hhi)).trans (by rw [ha])
  have hc27 : CoreRegs s0 k outBase inBase s27 :=
    (((((hc21.of_regUpdate hu22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_leaf hregs27
  have hx20_27 : s27.getReg .x20 = word m := by
    rw [hregs27.2.2.2.2.2.2.1, hu26.get_ne (by decide), hu25.get_ne (by decide), hu24.get_ne (by decide),
        hu23.get_ne (by decide), hu22.get_ne (by decide), hx20_21]
  -- T3 = T0 + T1 (192..201)
  obtain ⟨s28, r28, hpc28, hu28⟩ := exec_slot_addr regions 304 hpc27 (by decide) dec_192 dec_193 dec_194 (by decide)
    hc27.1 hc27.2.2.1 (by decide) (by decide) (by decide)
  obtain ⟨s29, r29, hpc29, hu29⟩ := exec_slot_addr regions 301 hpc28 (by decide) dec_195 dec_196 dec_197 (by decide)
    (by rw [hu28.get_ne (by decide), hc27.1]) (by rw [hu28.get_ne (by decide), hc27.2.2.1]) (by decide) (by decide) (by decide)
  obtain ⟨s30, r30, hpc30, hu30⟩ := exec_slot_addr regions 302 hpc29 (by decide) dec_198 dec_199 dec_200 (by decide)
    (by rw [hu29.get_ne (by decide), hu28.get_ne (by decide), hc27.1])
    (by rw [hu29.get_ne (by decide), hu28.get_ne (by decide), hc27.2.2.1]) (by decide) (by decide) (by decide)
  obtain ⟨s31, r31, hpc31, hu31⟩ := exec_jal (regions := regions) (tgtIdx := 550) hpc30 (by decide) dec_201 (by decide)
  obtain ⟨s32, c32, _, radd, hpc32, hregs32, hmem32, hadd32⟩ :=
    add20_spec (dstSlot := 304) (aSlot := 301) (bSlot := 302)
      hv (by decide) (by decide) (by decide) (by decide) hpc31 (hu31.get_eq (by decide))
      (by rw [hu31.get_ne (by decide), hu30.get_ne (by decide), hu29.get_ne (by decide), hu28.get_ne (by decide), hc27.1])
      (by rw [hu31.get_ne (by decide), hu30.get_ne (by decide), hu29.get_ne (by decide), hu28.get_eq (by decide)])
      (by rw [hu31.get_ne (by decide), hu30.get_ne (by decide), hu29.get_eq (by decide)])
      (by rw [hu31.get_ne (by decide), hu30.get_eq (by decide)])
  have hmem31_27 : ∀ a, s31.getMem a = s27.getMem a := fun a => by rw [hu31.2, hu30.2, hu29.2, hu28.2]
  have hT3_32 : readS20 s32.getMem (slotAddr s0 304) = st.d (m - 1) * st.d (m + 1) + st.lam m1 m0 * st.lam m1 m0 := by
    have ha : readS20 s31.getMem (slotAddr s0 301) = st.d (m - 1) * st.d (m + 1) := by
      rw [readS20_congr (fun _ _ => hmem31_27 _), hmem27.readS20_other hv.inMem (by decide) (by decide) (by decide),
          readS20_congr (fun _ _ => hmem26_21 _), hT0_21]
    have hb : readS20 s31.getMem (slotAddr s0 302) = st.lam m1 m0 * st.lam m1 m0 :=
      (readS20_congr (fun _ _ => hmem31_27 _)).trans hT1_27
    have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hsum_b
    exact (readS20_add_of_u hadd32 (by rw [ha, hb]; exact le_of_lt hlo) (by rw [ha, hb]; exact hhi)).trans (by rw [ha, hb])
  have hc32 : CoreRegs s0 k outBase inBase s32 :=
    ((((hc27.of_regUpdate hu28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_leaf hregs32
  have hx20_32 : s32.getReg .x20 = word m := by
    rw [hregs32.2.2.2.2.2.2.1, hu31.get_ne (by decide), hu30.get_ne (by decide), hu29.get_ne (by decide), hu28.get_ne (by decide), hx20_27]
  -- Part C (202..224): T1 = 1000, T4 = 1000 * T3, lt20(T4, T2), beq x10, x0, 410
  obtain ⟨s33, r33, hpc33, hu33⟩ := exec_slot_addr regions 302 hpc32 (by decide) dec_202 dec_203 dec_204 (by decide)
    hc32.1 hc32.2.2.1 (by decide) (by decide) (by decide)
  obtain ⟨s34, r34, hpc34, hu34⟩ := exec_addi (regions := regions) hpc33 (by decide) dec_205
  obtain ⟨s35, r35, hpc35, hu35⟩ := exec_jal (regions := regions) (tgtIdx := 534) hpc34 (by decide) dec_206 (by decide)
  obtain ⟨s36, rset2, hpc36, hregs36, hmem36, hT1_36⟩ :=
    set_i64_spec (dstSlot := 302) hv (by decide) (by decide) hpc35 (hu35.get_eq (by decide))
      (by rw [hu35.get_ne (by decide), hu34.get_ne (by decide), hu33.get_ne (by decide), hc32.1])
      (by rw [hu35.get_ne (by decide), hu34.get_ne (by decide), hu33.get_eq (by decide)])
      (by rw [hu35.get_ne (by decide), hu34.get_eq (by decide), show s33.getReg .x0 = 0#64 from rfl])
  have h1000 : ((0#64 : Word) + signExtend12 (1000#12)).toInt = DELTA_DEN := by unfold DELTA_DEN; decide
  rw [h1000] at hT1_36
  have hc36 : CoreRegs s0 k outBase inBase s36 :=
    (((hc32.of_regUpdate hu33 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_leaf hregs36
  have hx20_36 : s36.getReg .x20 = word m := by
    rw [hregs36.2.2.2.2.2.2.1, hu35.get_ne (by decide), hu34.get_ne (by decide), hu33.get_ne (by decide), hx20_32]
  obtain ⟨s37, r37, hpc37, hu37⟩ := exec_slot_addr regions 305 hpc36 (by decide) dec_207 dec_208 dec_209 (by decide)
    hc36.1 hc36.2.2.1 (by decide) (by decide) (by decide)
  obtain ⟨s38, r38, hpc38, hu38⟩ := exec_slot_addr regions 302 hpc37 (by decide) dec_210 dec_211 dec_212 (by decide)
    (by rw [hu37.get_ne (by decide), hc36.1]) (by rw [hu37.get_ne (by decide), hc36.2.2.1]) (by decide) (by decide) (by decide)
  obtain ⟨s39, r39, hpc39, hu39⟩ := exec_slot_addr regions 304 hpc38 (by decide) dec_213 dec_214 dec_215 (by decide)
    (by rw [hu38.get_ne (by decide), hu37.get_ne (by decide), hc36.1])
    (by rw [hu38.get_ne (by decide), hu37.get_ne (by decide), hc36.2.2.1]) (by decide) (by decide) (by decide)
  obtain ⟨s40, r40, hpc40, hu40⟩ := exec_jal (regions := regions) (tgtIdx := 614) hpc39 (by decide) dec_216 (by decide)
  obtain ⟨s41, rmul5, hpc41, hregs41, hmem41, hmul41⟩ :=
    mul20_spec (dstSlot := 305) (aSlot := 302) (bSlot := 304)
      hv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc40 (hu40.get_eq (by decide))
      (by rw [hu40.get_ne (by decide), hu39.get_ne (by decide), hu38.get_ne (by decide), hu37.get_ne (by decide), hc36.1])
      (by rw [hu40.get_ne (by decide), hu39.get_ne (by decide), hu38.get_ne (by decide), hu37.get_eq (by decide)])
      (by rw [hu40.get_ne (by decide), hu39.get_ne (by decide), hu38.get_eq (by decide)])
      (by rw [hu40.get_ne (by decide), hu39.get_eq (by decide)])
  have hmem40_36 : ∀ a, s40.getMem a = s36.getMem a := fun a => by rw [hu40.2, hu39.2, hu38.2, hu37.2]
  have hT3_40 : readS20 s40.getMem (slotAddr s0 304) = st.d (m - 1) * st.d (m + 1) + st.lam m1 m0 * st.lam m1 m0 := by
    rw [readS20_congr (fun _ _ => hmem40_36 _), hmem36.readS20_other hv.inMem (by decide) (by decide) (by decide),
        readS20_congr (fun _ _ => by rw [hu35.2, hu34.2, hu33.2]), hT3_32]
  have hT4_41 : readS20 s41.getMem (slotAddr s0 305) =
      DELTA_DEN * (st.d (m - 1) * st.d (m + 1) + st.lam m1 m0 * st.lam m1 m0) := by
    have ha : readS20 s40.getMem (slotAddr s0 302) = DELTA_DEN := (readS20_congr (fun _ _ => hmem40_36 _)).trans hT1_36
    have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hdden_b
    exact (readS20_mul_of_modEq hmul41 (by rw [ha, hT3_40]; exact le_of_lt hlo) (by rw [ha, hT3_40]; exact hhi)).trans (by rw [ha, hT3_40])
  have hc41 : CoreRegs s0 k outBase inBase s41 :=
    ((((hc36.of_regUpdate hu37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_leaf hregs41
  have hx20_41 : s41.getReg .x20 = word m := by
    rw [hregs41.2.2.2.2.2.2.1, hu40.get_ne (by decide), hu39.get_ne (by decide), hu38.get_ne (by decide), hu37.get_ne (by decide), hx20_36]
  have hmem_s14_s41 : MemOnlySlots s0 [301, 302, 304, 305] s14 s41 :=
    ((((MemOnlySlots.of_eq hmem20_14).trans (MemOnlySlots.of_slot (by simp) hmem21))
      |>.of_memEq hmem26_21 |>.trans (MemOnlySlots.of_slot (by simp) hmem27))
      |>.of_memEq hmem31_27 |>.trans (MemOnlySlots.of_slot (by simp) hmem32))
      |>.of_memEq (fun a => by rw [hu35.2, hu34.2, hu33.2]) |>.trans (MemOnlySlots.of_slot (by simp) hmem36)
      |>.of_memEq hmem40_36 |>.trans (MemOnlySlots.of_slot (by simp) hmem41)
  -- lt20(305, 303) + beq x10, x0, 410
  obtain ⟨s42, r42, hpc42, hu42⟩ := exec_slot_addr regions 305 hpc41 (by decide) dec_217 dec_218 dec_219 (by decide)
    hc41.1 hc41.2.2.1 (by decide) (by decide) (by decide)
  obtain ⟨s43, r43, hpc43, hu43⟩ := exec_slot_addr regions 303 hpc42 (by decide) dec_220 dec_221 dec_222 (by decide)
    (by rw [hu42.get_ne (by decide), hc41.1]) (by rw [hu42.get_ne (by decide), hc41.2.2.1]) (by decide) (by decide) (by decide)
  obtain ⟨s44, r44, hpc44, hu44⟩ := exec_jal (regions := regions) (tgtIdx := 596) hpc43 (by decide) dec_223 (by decide)
  obtain ⟨s45, rlt, hpc45, hregs45, hme45, hlt_a0⟩ :=
    lt20_spec (aSlot := 305) (bSlot := 303) hv (by decide) (by decide) (by decide) hpc44 (hu44.get_eq (by decide))
      (by rw [hu44.get_ne (by decide), hu43.get_ne (by decide), hu42.get_eq (by decide)])
      (by rw [hu44.get_ne (by decide), hu43.get_eq (by decide)])
  have hmem44_41 : ∀ a, s44.getMem a = s41.getMem a := fun a => by rw [hu44.2, hu43.2, hu42.2]
  have hT2_44 : readS20 s44.getMem (slotAddr s0 303) = DELTA_NUM * (st.d m * st.d m) := by
    rw [readS20_congr (fun _ _ => hmem44_41 _)]
    exact (hmem_s14_s41.readS20_not_mem hv.inMem (by decide) (by
      intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩)).trans hT2_14
  have hT4_44 : readS20 s44.getMem (slotAddr s0 305) =
      DELTA_DEN * (st.d (m - 1) * st.d (m + 1) + st.lam m1 m0 * st.lam m1 m0) :=
    (readS20_congr (fun _ _ => hmem44_41 _)).trans hT4_41
  obtain ⟨fin, rbr, hpcF, hrgF, hmeF⟩ := exec_beq (regions := regions) (tgtIdx := 410) hpc45 (by decide) dec_224 (by decide)
  have hpcF_eq : fin.pc = (if DELTA_DEN * (st.d (m - 1) * st.d (m + 1) + (st.lam m1 m0) ^ 2) < DELTA_NUM * (st.d m) ^ 2 then pcAt 225 else pcAt 410) := by
    rw [hpcF, hlt_a0, hT4_44, hT2_44, ← sq, ← sq, show s45.getReg .x0 = 0#64 from rfl]
    by_cases hlt : DELTA_DEN * (st.d (m - 1) * st.d (m + 1) + (st.lam m1 m0) ^ 2) < DELTA_NUM * (st.d m) ^ 2
    · rw [if_pos hlt, if_pos hlt, if_neg (by decide)]
    · rw [if_neg hlt, if_neg hlt, if_pos (by decide)]
  have hmem_s_fin : MemOnlySlots s0 [301, 302, 303, 304, 305] s fin :=
    (((hmem_s_s14.subset (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)).trans
      (hmem_s14_s41.subset (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp))).of_memEq
      (fun a => by rw [hmeF, hme45, hmem44_41]))
  have hT3_fin : readS20 fin.getMem (slotAddr s0 304) = st.d (m - 1) * st.d (m + 1) + (st.lam m1 m0) ^ 2 := by
    rw [readS20_congr (fun _ _ => by rw [hmeF, hme45, hmem44_41]),
        hmem41.readS20_other hv.inMem (by decide) (by decide) (by decide), hT3_40, sq]
  have hcF : CoreRegs s0 k outBase inBase fin :=
    ((((hc41.of_regUpdate hu42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_leaf hregs45).of_regEq hrgF
  have hx20_F : fin.getReg .x20 = word m := by
    rw [hrgF .x20, hregs45.2.2.2.2.2.2.1, hu44.get_ne (by decide), hu43.get_ne (by decide), hu42.get_ne (by decide), hx20_41]
  have rp1 := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo rmul1 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo rset1
  have rp2 := r10.thenDo r11 |>.thenDo r12 |>.thenDo r13 |>.thenDo rmul2 |>.thenDo r15 |>.thenDo r16 |>.thenDo r17 |>.thenDo r18 |>.thenDo r19 |>.thenDo r20 |>.thenDo rmul3
  have rp3 := r22.thenDo r23 |>.thenDo r24 |>.thenDo r25 |>.thenDo r26 |>.thenDo rmul4 |>.thenDo r28 |>.thenDo r29 |>.thenDo r30 |>.thenDo r31 |>.thenDo radd
  have rp4 := r33.thenDo r34 |>.thenDo r35 |>.thenDo rset2 |>.thenDo r37 |>.thenDo r38 |>.thenDo r39 |>.thenDo r40 |>.thenDo rmul5 |>.thenDo r42 |>.thenDo r43 |>.thenDo r44 |>.thenDo rlt |>.thenDo rbr
  exact ⟨fin, (rp1.thenDo rp2 |>.thenDo rp3 |>.thenDo rp4).mono (by norm_num) (by norm_num),
    hpcF_eq, hcF, hx20_F,
    MemOnlyScratch.of_slots (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide) hmem_s_fin,
    hmat.preserve_temps hv.inMem hk12 (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩) hmem_s_fin,
    hT3_fin⟩

-- ============================================================================
-- 2. Swap Execution (`225..409` -> `137`)
-- ============================================================================

private theorem swap_b_loop {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {st : LLLState k} (hv : ScratchValid s0 regions) (hk12 : k ≤ 12)
    (m : Nat) (hm1 : 1 ≤ m) (hmk : m < k) (rem : Nat) :
    let m0 : Fin k := ⟨m - 1, by omega⟩
    let m1 : Fin k := ⟨m, hmk⟩
    ∀ {t : Nat} {s : State}, t + rem = k →
      s.pc = pcAt 227 → CoreRegs s0 k outBase inBase s →
      s.getReg .x20 = word m → s.getReg .x22 = word (m - 1) → s.getReg .x21 = word t →
      (∀ u v : Fin k, readS20 s.getMem (slotAddr s0 (12 * u.val + v.val)) =
        if u = m0 ∧ v.val < t then st.B m1 v else if u = m1 ∧ v.val < t then st.B m0 v else st.B u v) →
      (∀ u v : Fin k, v < u → readS20 s.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) = st.lam u v) →
      (∀ r ≤ k, readS20 s.getMem (slotAddr s0 (288 + r)) = st.d r) →
      readS20 s.getMem (slotAddr s0 304) = st.d (m - 1) * st.d (m + 1) + (st.lam m1 m0) ^ 2 →
      ∃ s', BoundedRuns regions RiscvArtifact.image s s' (450 * rem + 1) (450 * rem + 1) ∧
        s'.pc = pcAt 255 ∧ CoreRegs s0 k outBase inBase s' ∧
        s'.getReg .x20 = word m ∧ s'.getReg .x22 = word (m - 1) ∧
        MemOnlyScratch s0 s s' ∧
        (∀ u v : Fin k, readS20 s'.getMem (slotAddr s0 (12 * u.val + v.val)) =
          if u = m0 then st.B m1 v else if u = m1 then st.B m0 v else st.B u v) ∧
        (∀ u v : Fin k, v < u → readS20 s'.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) = st.lam u v) ∧
        (∀ r ≤ k, readS20 s'.getMem (slotAddr s0 (288 + r)) = st.d r) ∧
        readS20 s'.getMem (slotAddr s0 304) = st.d (m - 1) * st.d (m + 1) + (st.lam m1 m0) ^ 2 := by
  dsimp only
  set m0 : Fin k := ⟨m - 1, by omega⟩
  set m1 : Fin k := ⟨m, hmk⟩
  have hm0_ne_m1 : m0 ≠ m1 := fun h => by have := congrArg Fin.val h; dsimp only [m0, m1] at this; omega
  induction rem with
  | zero =>
    intro t s htr hpc hc hx20 hx22 hx21 hB hL hD hT3
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 255) hpc (by decide) dec_227 (by decide)
    have hge : BitVec.slt (s.getReg .x21) (s.getReg .x9) = false := by
      rw [hx21, hc.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp; omega
    rw [if_pos hge] at hpc1
    refine ⟨s1, r1.mono (by omega) (by omega), hpc1, hc.of_regEq hrg1,
      (hrg1 .x20).trans hx20, (hrg1 .x22).trans hx22, MemOnlyScratch.of_memEq hme1, ?_,
      fun u v hv => (readS20_congr (fun _ _ => hme1 _)).trans (hL u v hv),
      fun r hr => (readS20_congr (fun _ _ => hme1 _)).trans (hD r hr),
      (readS20_congr (fun _ _ => hme1 _)).trans hT3⟩
    intro u v; rw [readS20_congr (fun _ _ => hme1 _), hB u v]
    have hvlt : v.val < t := by have := v.isLt; omega
    by_cases h0 : u = m0 <;> by_cases h1 : u = m1 <;> simp [h0, h1, hvlt]
  | succ rem ih =>
    intro t s htr hpc hc hx20 hx22 hx21 hB hL hD hT3
    have htk : t < k := by omega
    let tf : Fin k := ⟨t, htk⟩
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 255) hpc (by decide) dec_227 (by decide)
    have hlt : BitVec.slt (s.getReg .x21) (s.getReg .x9) = true := by
      rw [hx21, hc.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp [htk]
    rw [if_neg (by rw [hlt]; decide)] at hpc1
    have hc1 := hc.of_regEq hrg1
    have hx20_1 : s1.getReg .x20 = word m := (hrg1 .x20).trans hx20
    have hx21_1 : s1.getReg .x21 = word t := (hrg1 .x21).trans hx21
    have hx22_1 : s1.getReg .x22 = word (m - 1) := (hrg1 .x22).trans hx22
    have hsm0 : 12 * (m - 1) + t < NUM_SLOTS := by unfold NUM_SLOTS; omega
    have hsm1 : 12 * m + t < NUM_SLOTS := by unfold NUM_SLOTS; omega
    -- copy20(301, B[m-1][t])
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_slot_addr regions 301 hpc1 (by decide) dec_228 dec_229 dec_230 (by decide)
      hc1.1 hc1.2.2.1 (by decide) (by decide) (by decide)
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_mat0_addr regions hpc2 (by decide) dec_231 dec_232 dec_233 dec_234
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hu2.get_ne (by decide), hc1.1]) (by rw [hu2.get_ne (by decide), hc1.2.1])
      (by rw [hu2.get_ne (by decide), hc1.2.2.1]) (by rw [hu2.get_ne (by decide), hx22_1])
      (by rw [hu2.get_ne (by decide), hx21_1])
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_jal (regions := regions) (tgtIdx := 542) hpc3 (by decide) dec_235 (by decide)
    obtain ⟨s5, rcp1, hpc5, hregs5, hmem5, _, hval5⟩ :=
      copy20_spec (dstSlot := 301) (srcSlot := 12 * (m - 1) + t) hv (by decide) hsm0 (by decide) hpc4 (hu4.get_eq (by decide))
        (by rw [hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.1])
        (by rw [hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_eq (by decide)])
        (by rw [hu4.get_ne (by decide), hu3.get_eq (by decide)])
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => by rw [hu4.2, hu3.2, hu2.2, hme1]
    have hT0_5 : readS20 s5.getMem (slotAddr s0 301) = st.B m0 tf := by
      rw [hval5, readS20_congr (fun _ _ => hmem4 _)]
      have := hB m0 tf; simp only [m0, tf, lt_irrefl, and_false, ↓reduceIte] at this; exact this
    have hc5 : CoreRegs s0 k outBase inBase s5 :=
      (((hc1.of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs5
    have hx20_5 : s5.getReg .x20 = word m := by
      rw [hregs5.2.2.2.2.2.2.1, hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hx20_1]
    have hx21_5 : s5.getReg .x21 = word t := by
      rw [hregs5.2.2.2.2.2.2.2.1, hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hx21_1]
    have hx22_5 : s5.getReg .x22 = word (m - 1) := by
      rw [hregs5.2.2.2.2.2.2.2.2.1, hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hx22_1]
    -- copy20(B[m-1][t], B[m][t])
    obtain ⟨s6, r6, hpc6, hu6⟩ := exec_mat0_addr regions hpc5 (by decide) dec_236 dec_237 dec_238 dec_239
      (by decide) (by decide) (by decide) (by decide) hc5.1 hc5.2.1 hc5.2.2.1 hx22_5 hx21_5
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_mat0_addr regions hpc6 (by decide) dec_240 dec_241 dec_242 dec_243
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hu6.get_ne (by decide), hc5.1]) (by rw [hu6.get_ne (by decide), hc5.2.1])
      (by rw [hu6.get_ne (by decide), hc5.2.2.1]) (by rw [hu6.get_ne (by decide), hx20_5])
      (by rw [hu6.get_ne (by decide), hx21_5])
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_jal (regions := regions) (tgtIdx := 542) hpc7 (by decide) dec_244 (by decide)
    obtain ⟨s9, rcp2, hpc9, hregs9, hmem9, _, hval9⟩ :=
      copy20_spec (dstSlot := 12 * (m - 1) + t) (srcSlot := 12 * m + t) hv hsm0 hsm1 (by decide) hpc8 (hu8.get_eq (by decide))
        (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hc5.1])
        (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_eq (by decide)])
        (by rw [hu8.get_ne (by decide), hu7.get_eq (by decide)])
    have hmem8_5 : ∀ a, s8.getMem a = s5.getMem a := fun a => by rw [hu8.2, hu7.2, hu6.2]
    have hBm0_9 : readS20 s9.getMem (slotAddr s0 (12 * (m - 1) + t)) = st.B m1 tf := by
      rw [hval9, readS20_congr (fun _ _ => hmem8_5 _), hmem5.readS20_other hv.inMem (by decide) hsm1 (by omega),
          readS20_congr (fun _ _ => hmem4 _)]
      have := hB m1 tf; simp only [m1, tf, lt_irrefl, and_false, ↓reduceIte] at this; exact this
    have hc9 : CoreRegs s0 k outBase inBase s9 :=
      (((hc5.of_regUpdate hu6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs9
    have hx20_9 : s9.getReg .x20 = word m := by
      rw [hregs9.2.2.2.2.2.2.1, hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hx20_5]
    have hx21_9 : s9.getReg .x21 = word t := by
      rw [hregs9.2.2.2.2.2.2.2.1, hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hx21_5]
    have hx22_9 : s9.getReg .x22 = word (m - 1) := by
      rw [hregs9.2.2.2.2.2.2.2.2.1, hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hx22_5]
    -- copy20(B[m][t], 301)
    obtain ⟨s10, r10, hpc10, hu10⟩ := exec_mat0_addr regions hpc9 (by decide) dec_245 dec_246 dec_247 dec_248
      (by decide) (by decide) (by decide) (by decide) hc9.1 hc9.2.1 hc9.2.2.1 hx20_9 hx21_9
    obtain ⟨s11, r11, hpc11, hu11⟩ := exec_slot_addr regions 301 hpc10 (by decide) dec_249 dec_250 dec_251 (by decide)
      (by rw [hu10.get_ne (by decide), hc9.1]) (by rw [hu10.get_ne (by decide), hc9.2.2.1]) (by decide) (by decide) (by decide)
    obtain ⟨s12, r12, hpc12, hu12⟩ := exec_jal (regions := regions) (tgtIdx := 542) hpc11 (by decide) dec_252 (by decide)
    obtain ⟨s13, rcp3, hpc13, hregs13, hmem13, _, hval13⟩ :=
      copy20_spec (dstSlot := 12 * m + t) (srcSlot := 301) hv hsm1 (by decide) (by decide) hpc12 (hu12.get_eq (by decide))
        (by rw [hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide), hc9.1])
        (by rw [hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_eq (by decide)])
        (by rw [hu12.get_ne (by decide), hu11.get_eq (by decide)])
    have hmem12_9 : ∀ a, s12.getMem a = s9.getMem a := fun a => by rw [hu12.2, hu11.2, hu10.2]
    have hBm1_13 : readS20 s13.getMem (slotAddr s0 (12 * m + t)) = st.B m0 tf := by
      rw [hval13, readS20_congr (fun _ _ => hmem12_9 _), hmem9.readS20_other hv.inMem hsm0 (by decide) (by omega),
          readS20_congr (fun _ _ => hmem8_5 _), hT0_5]
    obtain ⟨s14, r14, hpc14, hu14⟩ := exec_addi (regions := regions) hpc13 (by decide) dec_253
    obtain ⟨s15, r15, hpc15, hu15⟩ := exec_jal (regions := regions) (tgtIdx := 227) hpc14 (by decide) dec_254 (by decide)
    have hmem_s_s15 : MemOnlySlots s0 [301, 12 * (m - 1) + t, 12 * m + t] s s15 :=
      ((((MemOnlySlots.of_eq hmem4).trans (MemOnlySlots.of_slot (by simp) hmem5))
        |>.of_memEq hmem8_5 |>.trans (MemOnlySlots.of_slot (by simp) hmem9))
        |>.of_memEq hmem12_9 |>.trans (MemOnlySlots.of_slot (by simp) hmem13)).of_memEq (fun a => by rw [hu15.2, hu14.2])
    have hc15 : CoreRegs s0 k outBase inBase s15 :=
      (((((hc9.of_regUpdate hu10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs13)
        |>.of_regUpdate hu14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hx20_15 : s15.getReg .x20 = word m := by
      rw [hu15.get_ne (by decide), hu14.get_ne (by decide), hregs13.2.2.2.2.2.2.1,
          hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide), hx20_9]
    have hx21_15 : s15.getReg .x21 = word (t + 1) := by
      rw [hu15.get_ne (by decide), hu14.get_eq (by decide), hregs13.2.2.2.2.2.2.2.1,
          hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide), hx21_9, word_add_sext_one]
    have hx22_15 : s15.getReg .x22 = word (m - 1) := by
      rw [hu15.get_ne (by decide), hu14.get_ne (by decide), hregs13.2.2.2.2.2.2.2.2.1,
          hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide), hx22_9]
    have hdisj : ∀ sl < NUM_SLOTS, sl ≠ 301 → sl ≠ 12 * (m - 1) + t → sl ≠ 12 * m + t →
        ∀ x ∈ [301, 12 * (m - 1) + t, 12 * m + t], x < NUM_SLOTS ∧ x ≠ sl := by
      intro sl hsl h1 h2 h3 x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨by decide, h1.symm⟩
      · exact ⟨hsm0, h2.symm⟩
      · exact ⟨hsm1, h3.symm⟩
    have hB15 : ∀ u v : Fin k, readS20 s15.getMem (slotAddr s0 (12 * u.val + v.val)) =
        if u = m0 ∧ v.val < t + 1 then st.B m1 v else if u = m1 ∧ v.val < t + 1 then st.B m0 v else st.B u v := by
      intro u v
      by_cases h0 : u = m0 ∧ v.val = t
      · rcases h0 with ⟨rfl, hvt⟩
        have hv_eq : v = tf := Fin.ext hvt
        rw [hv_eq, if_pos ⟨rfl, by dsimp only [tf]; omega⟩, readS20_congr (fun _ _ => by rw [hu15.2, hu14.2]),
            hmem13.readS20_other hv.inMem hsm1 hsm0 (by omega), readS20_congr (fun _ _ => hmem12_9 _)]
        exact hBm0_9
      · by_cases h1 : u = m1 ∧ v.val = t
        · rcases h1 with ⟨rfl, hvt⟩
          have hv_eq : v = tf := Fin.ext hvt
          rw [hv_eq, if_neg (fun h => hm0_ne_m1.symm h.1), if_pos ⟨rfl, by dsimp only [tf]; omega⟩,
              readS20_congr (fun _ _ => by rw [hu15.2, hu14.2])]
          exact hBm1_13
        · have hne0 : 12 * u.val + v.val ≠ 12 * (m - 1) + t := by
            intro heq; apply h0
            have hu : u.val = m - 1 := by have := v.isLt; omega
            exact ⟨Fin.ext hu, by omega⟩
          have hne1 : 12 * u.val + v.val ≠ 12 * m + t := by
            intro heq; apply h1
            have hu : u.val = m := by have := v.isLt; omega
            exact ⟨Fin.ext hu, by omega⟩
          rw [hmem_s_s15.readS20_not_mem hv.inMem (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
              (hdisj _ (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega) (by have := u.isLt; have := v.isLt; omega) hne0 hne1),
              hB u v]
          by_cases hu0 : u = m0
          · subst hu0; have hvt : v.val ≠ t := fun h => h0 ⟨rfl, h⟩
            by_cases hlt' : v.val < t
            · simp [hlt', show v.val < t + 1 by omega]
            · simp [hlt', show ¬(v.val < t + 1) by omega, hm0_ne_m1]
          · by_cases hu1 : u = m1
            · subst hu1; have hvt : v.val ≠ t := fun h => h1 ⟨rfl, h⟩
              by_cases hlt' : v.val < t
              · simp [hm0_ne_m1.symm, hlt', show v.val < t + 1 by omega]
              · simp [hm0_ne_m1.symm, hlt', show ¬(v.val < t + 1) by omega]
            · simp [hu0, hu1]
    have hL15 : ∀ u v : Fin k, v < u → readS20 s15.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) = st.lam u v := fun u v hvu =>
      (hmem_s_s15.readS20_not_mem hv.inMem (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
        (hdisj _ (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
          (by have := u.isLt; have := v.isLt; omega) (by omega) (by omega))).trans (hL u v hvu)
    have hD15 : ∀ r ≤ k, readS20 s15.getMem (slotAddr s0 (288 + r)) = st.d r := fun r hr =>
      (hmem_s_s15.readS20_not_mem hv.inMem (by unfold NUM_SLOTS; omega)
        (hdisj _ (by unfold NUM_SLOTS; omega) (by omega) (by omega) (by omega))).trans (hD r hr)
    have hT3_15 : readS20 s15.getMem (slotAddr s0 304) = st.d (m - 1) * st.d (m + 1) + (st.lam m1 m0) ^ 2 :=
      (hmem_s_s15.readS20_not_mem hv.inMem (by decide) (hdisj 304 (by decide) (by decide) (by omega) (by omega))).trans hT3
    obtain ⟨fin, rrest, hpcF, hcF, hx20F, hx22F, hmemF, hBF, hLF, hDF, hT3F⟩ :=
      ih (t := t + 1) (by omega) hpc15 hc15 hx20_15 hx22_15 hx21_15 hB15 hL15 hD15 hT3_15
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo rcp1
      |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo rcp2
      |>.thenDo r10 |>.thenDo r11 |>.thenDo r12 |>.thenDo rcp3 |>.thenDo r14 |>.thenDo r15
    exact ⟨fin, (rstep.thenDo rrest).mono (by omega) (by omega), hpcF, hcF, hx20F, hx22F,
      (MemOnlyScratch.of_slots (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · decide
        · exact hsm0
        · exact hsm1) hmem_s_s15).trans hmemF,
      hBF, hLF, hDF, hT3F⟩

private theorem swap_lam_pre_loop {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {st : LLLState k} (hv : ScratchValid s0 regions) (hk12 : k ≤ 12)
    (m : Nat) (hm1 : 1 ≤ m) (hmk : m < k) (rem : Nat) :
    let m0 : Fin k := ⟨m - 1, by omega⟩
    let m1 : Fin k := ⟨m, hmk⟩
    ∀ {r : Nat} {s : State}, r + rem = m - 1 →
      s.pc = pcAt 256 → CoreRegs s0 k outBase inBase s →
      s.getReg .x20 = word m → s.getReg .x22 = word (m - 1) → s.getReg .x21 = word r →
      (∀ u v : Fin k, readS20 s.getMem (slotAddr s0 (12 * u.val + v.val)) =
        if u = m0 then st.B m1 v else if u = m1 then st.B m0 v else st.B u v) →
      (∀ u v : Fin k, v < u → readS20 s.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) =
        if u = m0 ∧ v.val < r then st.lam m1 v else if u = m1 ∧ v.val < r then st.lam m0 v else st.lam u v) →
      (∀ l ≤ k, readS20 s.getMem (slotAddr s0 (288 + l)) = st.d l) →
      readS20 s.getMem (slotAddr s0 304) = st.d (m - 1) * st.d (m + 1) + (st.lam m1 m0) ^ 2 →
      ∃ s', BoundedRuns regions RiscvArtifact.image s s' (460 * rem + 1) (460 * rem + 1) ∧
        s'.pc = pcAt 288 ∧ CoreRegs s0 k outBase inBase s' ∧
        s'.getReg .x20 = word m ∧ s'.getReg .x22 = word (m - 1) ∧
        MemOnlyScratch s0 s s' ∧
        (∀ u v : Fin k, readS20 s'.getMem (slotAddr s0 (12 * u.val + v.val)) =
          if u = m0 then st.B m1 v else if u = m1 then st.B m0 v else st.B u v) ∧
        (∀ u v : Fin k, v < u → readS20 s'.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) =
          if u = m0 ∧ v < m0 then st.lam m1 v else if u = m1 ∧ v < m0 then st.lam m0 v else st.lam u v) ∧
        (∀ l ≤ k, readS20 s'.getMem (slotAddr s0 (288 + l)) = st.d l) ∧
        readS20 s'.getMem (slotAddr s0 304) = st.d (m - 1) * st.d (m + 1) + (st.lam m1 m0) ^ 2 := by
  dsimp only
  set m0 : Fin k := ⟨m - 1, by omega⟩
  set m1 : Fin k := ⟨m, hmk⟩
  have hm0_ne_m1 : m0 ≠ m1 := fun h => by have := congrArg Fin.val h; dsimp only [m0, m1] at this; omega
  induction rem with
  | zero =>
    intro r s hrr hpc hc hx20 hx22 hx21 hB hL hD hT3
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 288) hpc (by decide) dec_256 (by decide)
    have hge : BitVec.slt (s.getReg .x21) (s.getReg .x22) = false := by
      rw [hx21, hx22, bv64_slt_word_iff (by omega) (by omega)]; simp; omega
    rw [if_pos hge] at hpc1
    have hrm : r = m - 1 := by omega
    refine ⟨s1, r1.mono (by omega) (by omega), hpc1, hc.of_regEq hrg1,
      (hrg1 .x20).trans hx20, (hrg1 .x22).trans hx22, MemOnlyScratch.of_memEq hme1,
      fun u v => (readS20_congr (fun _ _ => hme1 _)).trans (hB u v), ?_,
      fun l hl => (readS20_congr (fun _ _ => hme1 _)).trans (hD l hl),
      (readS20_congr (fun _ _ => hme1 _)).trans hT3⟩
    intro u v hvu; rw [readS20_congr (fun _ _ => hme1 _), hL u v hvu, hrm]; rfl
  | succ rem ih =>
    intro r s hrr hpc hc hx20 hx22 hx21 hB hL hD hT3
    have hrm : r < m - 1 := by omega
    let rf : Fin k := ⟨r, by omega⟩
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 288) hpc (by decide) dec_256 (by decide)
    have hlt : BitVec.slt (s.getReg .x21) (s.getReg .x22) = true := by
      rw [hx21, hx22, bv64_slt_word_iff (by omega) (by omega)]; simp [hrm]
    rw [if_neg (by rw [hlt]; decide)] at hpc1
    have hc1 := hc.of_regEq hrg1
    have hx20_1 : s1.getReg .x20 = word m := (hrg1 .x20).trans hx20
    have hx21_1 : s1.getReg .x21 = word r := (hrg1 .x21).trans hx21
    have hx22_1 : s1.getReg .x22 = word (m - 1) := (hrg1 .x22).trans hx22
    have hsm0 : 144 + 12 * (m - 1) + r < NUM_SLOTS := by unfold NUM_SLOTS; omega
    have hsm1 : 144 + 12 * m + r < NUM_SLOTS := by unfold NUM_SLOTS; omega
    -- copy20(301, lam[m-1][r])
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_slot_addr regions 301 hpc1 (by decide) dec_257 dec_258 dec_259 (by decide)
      hc1.1 hc1.2.2.1 (by decide) (by decide) (by decide)
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_mat144_addr regions hpc2 (by decide) dec_260 dec_261 dec_262 dec_263 dec_264
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hu2.get_ne (by decide), hc1.1]) (by rw [hu2.get_ne (by decide), hc1.2.1])
      (by rw [hu2.get_ne (by decide), hc1.2.2.1]) (by rw [hu2.get_ne (by decide), hx22_1])
      (by rw [hu2.get_ne (by decide), hx21_1])
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_jal (regions := regions) (tgtIdx := 542) hpc3 (by decide) dec_265 (by decide)
    obtain ⟨s5, rcp1, hpc5, hregs5, hmem5, _, hval5⟩ :=
      copy20_spec (dstSlot := 301) (srcSlot := 144 + 12 * (m - 1) + r) hv (by decide) hsm0 (by decide) hpc4 (hu4.get_eq (by decide))
        (by rw [hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.1])
        (by rw [hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_eq (by decide)])
        (by rw [hu4.get_ne (by decide), hu3.get_eq (by decide)])
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => by rw [hu4.2, hu3.2, hu2.2, hme1]
    have hT0_5 : readS20 s5.getMem (slotAddr s0 301) = st.lam m0 rf := by
      rw [hval5, readS20_congr (fun _ _ => hmem4 _)]
      have := hL m0 rf hrm; simp only [m0, rf, lt_irrefl, and_false, ↓reduceIte] at this; exact this
    have hc5 : CoreRegs s0 k outBase inBase s5 :=
      (((hc1.of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs5
    have hx20_5 : s5.getReg .x20 = word m := by
      rw [hregs5.2.2.2.2.2.2.1, hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hx20_1]
    have hx21_5 : s5.getReg .x21 = word r := by
      rw [hregs5.2.2.2.2.2.2.2.1, hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hx21_1]
    have hx22_5 : s5.getReg .x22 = word (m - 1) := by
      rw [hregs5.2.2.2.2.2.2.2.2.1, hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hx22_1]
    -- copy20(lam[m-1][r], lam[m][r])
    obtain ⟨s6, r6, hpc6, hu6⟩ := exec_mat144_addr regions hpc5 (by decide) dec_266 dec_267 dec_268 dec_269 dec_270
      (by decide) (by decide) (by decide) (by decide) hc5.1 hc5.2.1 hc5.2.2.1 hx22_5 hx21_5
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_mat144_addr regions hpc6 (by decide) dec_271 dec_272 dec_273 dec_274 dec_275
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hu6.get_ne (by decide), hc5.1]) (by rw [hu6.get_ne (by decide), hc5.2.1])
      (by rw [hu6.get_ne (by decide), hc5.2.2.1]) (by rw [hu6.get_ne (by decide), hx20_5])
      (by rw [hu6.get_ne (by decide), hx21_5])
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_jal (regions := regions) (tgtIdx := 542) hpc7 (by decide) dec_276 (by decide)
    obtain ⟨s9, rcp2, hpc9, hregs9, hmem9, _, hval9⟩ :=
      copy20_spec (dstSlot := 144 + 12 * (m - 1) + r) (srcSlot := 144 + 12 * m + r) hv hsm0 hsm1 (by decide) hpc8 (hu8.get_eq (by decide))
        (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hc5.1])
        (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_eq (by decide)])
        (by rw [hu8.get_ne (by decide), hu7.get_eq (by decide)])
    have hmem8_5 : ∀ a, s8.getMem a = s5.getMem a := fun a => by rw [hu8.2, hu7.2, hu6.2]
    have hLm0_9 : readS20 s9.getMem (slotAddr s0 (144 + 12 * (m - 1) + r)) = st.lam m1 rf := by
      rw [hval9, readS20_congr (fun _ _ => hmem8_5 _), hmem5.readS20_other hv.inMem (by decide) hsm1 (by omega),
          readS20_congr (fun _ _ => hmem4 _)]
      have := hL m1 rf (by change r < m; omega); simp only [m1, rf, lt_irrefl, and_false, ↓reduceIte] at this; exact this
    have hc9 : CoreRegs s0 k outBase inBase s9 :=
      (((hc5.of_regUpdate hu6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs9
    have hx20_9 : s9.getReg .x20 = word m := by
      rw [hregs9.2.2.2.2.2.2.1, hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hx20_5]
    have hx21_9 : s9.getReg .x21 = word r := by
      rw [hregs9.2.2.2.2.2.2.2.1, hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hx21_5]
    have hx22_9 : s9.getReg .x22 = word (m - 1) := by
      rw [hregs9.2.2.2.2.2.2.2.2.1, hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hx22_5]
    -- copy20(lam[m][r], 301)
    obtain ⟨s10, r10, hpc10, hu10⟩ := exec_mat144_addr regions hpc9 (by decide) dec_277 dec_278 dec_279 dec_280 dec_281
      (by decide) (by decide) (by decide) (by decide) hc9.1 hc9.2.1 hc9.2.2.1 hx20_9 hx21_9
    obtain ⟨s11, r11, hpc11, hu11⟩ := exec_slot_addr regions 301 hpc10 (by decide) dec_282 dec_283 dec_284 (by decide)
      (by rw [hu10.get_ne (by decide), hc9.1]) (by rw [hu10.get_ne (by decide), hc9.2.2.1]) (by decide) (by decide) (by decide)
    obtain ⟨s12, r12, hpc12, hu12⟩ := exec_jal (regions := regions) (tgtIdx := 542) hpc11 (by decide) dec_285 (by decide)
    obtain ⟨s13, rcp3, hpc13, hregs13, hmem13, _, hval13⟩ :=
      copy20_spec (dstSlot := 144 + 12 * m + r) (srcSlot := 301) hv hsm1 (by decide) (by decide) hpc12 (hu12.get_eq (by decide))
        (by rw [hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide), hc9.1])
        (by rw [hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_eq (by decide)])
        (by rw [hu12.get_ne (by decide), hu11.get_eq (by decide)])
    have hmem12_9 : ∀ a, s12.getMem a = s9.getMem a := fun a => by rw [hu12.2, hu11.2, hu10.2]
    have hLm1_13 : readS20 s13.getMem (slotAddr s0 (144 + 12 * m + r)) = st.lam m0 rf := by
      rw [hval13, readS20_congr (fun _ _ => hmem12_9 _), hmem9.readS20_other hv.inMem hsm0 (by decide) (by omega),
          readS20_congr (fun _ _ => hmem8_5 _), hT0_5]
    obtain ⟨s14, r14, hpc14, hu14⟩ := exec_addi (regions := regions) hpc13 (by decide) dec_286
    obtain ⟨s15, r15, hpc15, hu15⟩ := exec_jal (regions := regions) (tgtIdx := 256) hpc14 (by decide) dec_287 (by decide)
    have hmem_s_s15 : MemOnlySlots s0 [301, 144 + 12 * (m - 1) + r, 144 + 12 * m + r] s s15 :=
      ((((MemOnlySlots.of_eq hmem4).trans (MemOnlySlots.of_slot (by simp) hmem5))
        |>.of_memEq hmem8_5 |>.trans (MemOnlySlots.of_slot (by simp) hmem9))
        |>.of_memEq hmem12_9 |>.trans (MemOnlySlots.of_slot (by simp) hmem13)).of_memEq (fun a => by rw [hu15.2, hu14.2])
    have hc15 : CoreRegs s0 k outBase inBase s15 :=
      (((((hc9.of_regUpdate hu10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs13)
        |>.of_regUpdate hu14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hx20_15 : s15.getReg .x20 = word m := by
      rw [hu15.get_ne (by decide), hu14.get_ne (by decide), hregs13.2.2.2.2.2.2.1,
          hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide), hx20_9]
    have hx21_15 : s15.getReg .x21 = word (r + 1) := by
      rw [hu15.get_ne (by decide), hu14.get_eq (by decide), hregs13.2.2.2.2.2.2.2.1,
          hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide), hx21_9, word_add_sext_one]
    have hx22_15 : s15.getReg .x22 = word (m - 1) := by
      rw [hu15.get_ne (by decide), hu14.get_ne (by decide), hregs13.2.2.2.2.2.2.2.2.1,
          hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide), hx22_9]
    have hdisj : ∀ sl < NUM_SLOTS, sl ≠ 301 → sl ≠ 144 + 12 * (m - 1) + r → sl ≠ 144 + 12 * m + r →
        ∀ x ∈ [301, 144 + 12 * (m - 1) + r, 144 + 12 * m + r], x < NUM_SLOTS ∧ x ≠ sl := by
      intro sl hsl h1 h2 h3 x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨by decide, h1.symm⟩
      · exact ⟨hsm0, h2.symm⟩
      · exact ⟨hsm1, h3.symm⟩
    have hB15 : ∀ u v : Fin k, readS20 s15.getMem (slotAddr s0 (12 * u.val + v.val)) =
        if u = m0 then st.B m1 v else if u = m1 then st.B m0 v else st.B u v := fun u v =>
      (hmem_s_s15.readS20_not_mem hv.inMem (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
        (hdisj _ (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
          (by have := u.isLt; have := v.isLt; omega) (by have := u.isLt; have := v.isLt; omega)
          (by have := u.isLt; have := v.isLt; omega))).trans (hB u v)
    have hL15 : ∀ u v : Fin k, v < u → readS20 s15.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) =
        if u = m0 ∧ v.val < r + 1 then st.lam m1 v else if u = m1 ∧ v.val < r + 1 then st.lam m0 v else st.lam u v := by
      intro u v hvu
      by_cases h0 : u = m0 ∧ v.val = r
      · rcases h0 with ⟨rfl, hvr⟩
        have hv_eq : v = rf := Fin.ext hvr
        rw [hv_eq, if_pos ⟨rfl, by dsimp only [rf]; omega⟩, readS20_congr (fun _ _ => by rw [hu15.2, hu14.2]),
            hmem13.readS20_other hv.inMem hsm1 hsm0 (by omega), readS20_congr (fun _ _ => hmem12_9 _)]
        exact hLm0_9
      · by_cases h1 : u = m1 ∧ v.val = r
        · rcases h1 with ⟨rfl, hvr⟩
          have hv_eq : v = rf := Fin.ext hvr
          rw [hv_eq, if_neg (fun h => hm0_ne_m1.symm h.1), if_pos ⟨rfl, by dsimp only [rf]; omega⟩,
              readS20_congr (fun _ _ => by rw [hu15.2, hu14.2])]
          exact hLm1_13
        · have hne0 : 144 + 12 * u.val + v.val ≠ 144 + 12 * (m - 1) + r := by
            intro heq; apply h0
            have hu : u.val = m - 1 := by have := v.isLt; omega
            exact ⟨Fin.ext hu, by omega⟩
          have hne1 : 144 + 12 * u.val + v.val ≠ 144 + 12 * m + r := by
            intro heq; apply h1
            have hu : u.val = m := by have := v.isLt; omega
            exact ⟨Fin.ext hu, by omega⟩
          rw [hmem_s_s15.readS20_not_mem hv.inMem (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
              (hdisj _ (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega) (by have := u.isLt; have := v.isLt; omega) hne0 hne1),
              hL u v hvu]
          by_cases hu0 : u = m0
          · subst hu0; have hvr : v.val ≠ r := fun h => h0 ⟨rfl, h⟩
            by_cases hlt' : v.val < r
            · simp [hlt', show v.val < r + 1 by omega]
            · simp [hlt', show ¬(v.val < r + 1) by omega, hm0_ne_m1]
          · by_cases hu1 : u = m1
            · subst hu1; have hvr : v.val ≠ r := fun h => h1 ⟨rfl, h⟩
              by_cases hlt' : v.val < r
              · simp [hm0_ne_m1.symm, hlt', show v.val < r + 1 by omega]
              · simp [hm0_ne_m1.symm, hlt', show ¬(v.val < r + 1) by omega]
            · simp [hu0, hu1]
    have hD15 : ∀ l ≤ k, readS20 s15.getMem (slotAddr s0 (288 + l)) = st.d l := fun l hl =>
      (hmem_s_s15.readS20_not_mem hv.inMem (by unfold NUM_SLOTS; omega)
        (hdisj _ (by unfold NUM_SLOTS; omega) (by omega) (by omega) (by omega))).trans (hD l hl)
    have hT3_15 : readS20 s15.getMem (slotAddr s0 304) = st.d (m - 1) * st.d (m + 1) + (st.lam m1 m0) ^ 2 :=
      (hmem_s_s15.readS20_not_mem hv.inMem (by decide) (hdisj 304 (by decide) (by decide) (by omega) (by omega))).trans hT3
    obtain ⟨fin, rrest, hpcF, hcF, hx20F, hx22F, hmemF, hBF, hLF, hDF, hT3F⟩ :=
      ih (r := r + 1) (by omega) hpc15 hc15 hx20_15 hx22_15 hx21_15 hB15 hL15 hD15 hT3_15
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo rcp1
      |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo rcp2
      |>.thenDo r10 |>.thenDo r11 |>.thenDo r12 |>.thenDo rcp3 |>.thenDo r14 |>.thenDo r15
    exact ⟨fin, (rstep.thenDo rrest).mono (by omega) (by omega), hpcF, hcF, hx20F, hx22F,
      (MemOnlyScratch.of_slots (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · decide
        · exact hsm0
        · exact hsm1) hmem_s_s15).trans hmemF,
      hBF, hLF, hDF, hT3F⟩

private theorem swap_lam_post_loop {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {st : LLLState k} (hv : ScratchValid s0 regions) (hk12 : k ≤ 12)
    (m : Nat) (hm1 : 1 ≤ m) (hmk : m < k)
    (hdm_pos : 0 < st.d m)
    (hpost : ∀ i : Fin k, (⟨m, hmk⟩ : Fin k) < i →
      let m0 : Fin k := ⟨m - 1, by omega⟩
      let m1 : Fin k := ⟨m, hmk⟩
      let T2 := st.lam m1 m0 * st.lam i m0 + st.d (m - 1) * st.lam i m1
      let T4 := st.d (m + 1) * st.lam i m0 - st.lam m1 m0 * st.lam i m1
      st.d m ∣ T2 ∧ st.d m ∣ T4 ∧
      |st.lam m1 m0 * st.lam i m0| ≤ (2 : Int) ^ 1220 ∧
      |st.d (m - 1) * st.lam i m1| ≤ (2 : Int) ^ 1220 ∧
      |T2| ≤ (2 : Int) ^ 1221 ∧
      |st.d (m + 1) * st.lam i m0| ≤ (2 : Int) ^ 1262 ∧
      |st.lam m1 m0 * st.lam i m1| ≤ (2 : Int) ^ 1220 ∧
      |T4| ≤ (2 : Int) ^ 1263)
    (rem : Nat) :
    let m0 : Fin k := ⟨m - 1, by omega⟩
    let m1 : Fin k := ⟨m, hmk⟩
    ∀ {i : Nat} {s : State}, m + 1 ≤ i → i + rem = k →
      s.pc = pcAt 289 → CoreRegs s0 k outBase inBase s →
      s.getReg .x20 = word m → s.getReg .x22 = word (m - 1) → s.getReg .x21 = word i →
      (∀ u v : Fin k, readS20 s.getMem (slotAddr s0 (12 * u.val + v.val)) =
        if u = m0 then st.B m1 v else if u = m1 then st.B m0 v else st.B u v) →
      (∀ u v : Fin k, v < u → readS20 s.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) =
        if u = m0 ∧ v < m0 then st.lam m1 v
        else if u = m1 ∧ v < m0 then st.lam m0 v
        else if m1 < u ∧ u.val < i ∧ v = m0 then (st.lam m1 m0 * st.lam u m0 + st.d (m - 1) * st.lam u m1) / st.d m
        else if m1 < u ∧ u.val < i ∧ v = m1 then (st.d (m + 1) * st.lam u m0 - st.lam m1 m0 * st.lam u m1) / st.d m
        else st.lam u v) →
      (∀ l ≤ k, readS20 s.getMem (slotAddr s0 (288 + l)) = st.d l) →
      readS20 s.getMem (slotAddr s0 304) = st.d (m - 1) * st.d (m + 1) + (st.lam m1 m0) ^ 2 →
      ∃ s', BoundedRuns regions RiscvArtifact.image s s' (2200000 * rem + 1) (2200000 * rem + 1) ∧
        s'.pc = pcAt 389 ∧ CoreRegs s0 k outBase inBase s' ∧
        s'.getReg .x20 = word m ∧
        MemOnlyScratch s0 s s' ∧
        (∀ u v : Fin k, readS20 s'.getMem (slotAddr s0 (12 * u.val + v.val)) =
          if u = m0 then st.B m1 v else if u = m1 then st.B m0 v else st.B u v) ∧
        (∀ u v : Fin k, v < u → readS20 s'.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) =
          if u = m0 ∧ v < m0 then st.lam m1 v
          else if u = m1 ∧ v < m0 then st.lam m0 v
          else if m1 < u ∧ v = m0 then (st.lam m1 m0 * st.lam u m0 + st.d (m - 1) * st.lam u m1) / st.d m
          else if m1 < u ∧ v = m1 then (st.d (m + 1) * st.lam u m0 - st.lam m1 m0 * st.lam u m1) / st.d m
          else st.lam u v) ∧
        (∀ l ≤ k, readS20 s'.getMem (slotAddr s0 (288 + l)) = st.d l) ∧
        readS20 s'.getMem (slotAddr s0 304) = st.d (m - 1) * st.d (m + 1) + (st.lam m1 m0) ^ 2 := by
  dsimp only
  set m0 : Fin k := ⟨m - 1, by omega⟩
  set m1 : Fin k := ⟨m, hmk⟩
  have hm0_ne_m1 : m0 ≠ m1 := fun h => by have := congrArg Fin.val h; dsimp only [m0, m1] at this; omega
  induction rem with
  | zero =>
    intro i s him hir hpc hc hx20 hx22 hx21 hB hL hD hT3
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 389) hpc (by decide) dec_289 (by decide)
    have hge : BitVec.slt (s.getReg .x21) (s.getReg .x9) = false := by
      rw [hx21, hc.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp; omega
    rw [if_pos hge] at hpc1
    refine ⟨s1, r1.mono (by omega) (by omega), hpc1, hc.of_regEq hrg1, (hrg1 .x20).trans hx20,
      MemOnlyScratch.of_memEq hme1,
      fun u v => (readS20_congr (fun _ _ => hme1 _)).trans (hB u v), ?_,
      fun l hl => (readS20_congr (fun _ _ => hme1 _)).trans (hD l hl),
      (readS20_congr (fun _ _ => hme1 _)).trans hT3⟩
    intro u v hvu; rw [readS20_congr (fun _ _ => hme1 _), hL u v hvu]
    have hult : u.val < i := by have := u.isLt; omega
    simp [hult]
  | succ rem ih =>
    intro i s him hir hpc hc hx20 hx22 hx21 hB hL hD hT3
    have hik : i < k := by omega
    let ifin : Fin k := ⟨i, hik⟩
    have hm1_lt_i : m1 < ifin := by change m < i; omega
    have ⟨hdvd2, hdvd4, hp1, hp2, hT2_b, hp3, hp4, hT4_b⟩ := hpost ifin hm1_lt_i
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 389) hpc (by decide) dec_289 (by decide)
    have hlt : BitVec.slt (s.getReg .x21) (s.getReg .x9) = true := by
      rw [hx21, hc.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp [hik]
    rw [if_neg (by rw [hlt]; decide)] at hpc1
    have hc1 := hc.of_regEq hrg1
    have hx20_1 : s1.getReg .x20 = word m := (hrg1 .x20).trans hx20
    have hx21_1 : s1.getReg .x21 = word i := (hrg1 .x21).trans hx21
    have hx22_1 : s1.getReg .x22 = word (m - 1) := (hrg1 .x22).trans hx22
    have hsl_m1m0 : 144 + 12 * m + (m - 1) < NUM_SLOTS := by unfold NUM_SLOTS; omega
    have hsl_im0 : 144 + 12 * i + (m - 1) < NUM_SLOTS := by unfold NUM_SLOTS; omega
    have hsl_im1 : 144 + 12 * i + m < NUM_SLOTS := by unfold NUM_SLOTS; omega
    have hdm0_N : 288 + (m - 1) < NUM_SLOTS := by unfold NUM_SLOTS; omega
    have hdm1_N : 288 + (m + 1) < NUM_SLOTS := by unfold NUM_SLOTS; omega
    -- Values at state `s`
    have hL_m1m0 : readS20 s.getMem (slotAddr s0 (144 + 12 * m + (m - 1))) = st.lam m1 m0 := by
      have := hL m1 m0 (by change m - 1 < m; omega)
      simp only [m0, m1, lt_irrefl, and_false, false_and, ↓reduceIte] at this; exact this
    have hL_im0 : readS20 s.getMem (slotAddr s0 (144 + 12 * i + (m - 1))) = st.lam ifin m0 := by
      have := hL ifin m0 (by change m - 1 < i; omega)
      have hne0 : ifin ≠ m0 := fun h => by have := congrArg Fin.val h; dsimp only [ifin, m0] at this; omega
      have hne1 : ifin ≠ m1 := fun h => by have := congrArg Fin.val h; dsimp only [ifin, m1] at this; omega
      simp only [hne0, hne1, ifin, lt_irrefl, false_and, and_false, ↓reduceIte] at this; exact this
    have hL_im1 : readS20 s.getMem (slotAddr s0 (144 + 12 * i + m)) = st.lam ifin m1 := by
      have := hL ifin m1 hm1_lt_i
      have hne0 : ifin ≠ m0 := fun h => by have := congrArg Fin.val h; dsimp only [ifin, m0] at this; omega
      have hne1 : ifin ≠ m1 := fun h => by have := congrArg Fin.val h; dsimp only [ifin, m1] at this; omega
      simp only [hne0, hne1, ifin, lt_irrefl, false_and, and_false, ↓reduceIte] at this; exact this
    -- Block 1 (290..325): T0 = lam[m][m-1]*lam[i][m-1], T1 = d[m-1]*lam[i][m], T2 = T0 + T1
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_slot_addr regions 301 hpc1 (by decide) dec_290 dec_291 dec_292 (by decide)
      hc1.1 hc1.2.2.1 (by decide) (by decide) (by decide)
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_mat144_addr regions hpc2 (by decide) dec_293 dec_294 dec_295 dec_296 dec_297
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hu2.get_ne (by decide), hc1.1]) (by rw [hu2.get_ne (by decide), hc1.2.1])
      (by rw [hu2.get_ne (by decide), hc1.2.2.1]) (by rw [hu2.get_ne (by decide), hx20_1]) (by rw [hu2.get_ne (by decide), hx22_1])
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_mat144_addr regions hpc3 (by decide) dec_298 dec_299 dec_300 dec_301 dec_302
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.1])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.2.1])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.2.2.1])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hx21_1])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hx22_1])
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_jal (regions := regions) (tgtIdx := 614) hpc4 (by decide) dec_303 (by decide)
    obtain ⟨s6, rm1, hpc6, hregs6, hmem6, hmul6⟩ :=
      mul20_spec (dstSlot := 301) (aSlot := 144 + 12 * m + (m - 1)) (bSlot := 144 + 12 * i + (m - 1))
        hv (by decide) hsl_m1m0 hsl_im0 (by omega) (by omega) (by decide) hpc5 (hu5.get_eq (by decide))
        (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.1])
        (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_eq (by decide)])
        (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_eq (by decide)])
        (by rw [hu5.get_ne (by decide), hu4.get_eq (by decide)])
    have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => by rw [hu5.2, hu4.2, hu3.2, hu2.2, hme1]
    have hT0_6 : readS20 s6.getMem (slotAddr s0 301) = st.lam m1 m0 * st.lam ifin m0 := by
      have ha : readS20 s5.getMem (slotAddr s0 (144 + 12 * m + (m - 1))) = st.lam m1 m0 :=
        (readS20_congr (fun _ _ => hmem5 _)).trans hL_m1m0
      have hb : readS20 s5.getMem (slotAddr s0 (144 + 12 * i + (m - 1))) = st.lam ifin m0 :=
        (readS20_congr (fun _ _ => hmem5 _)).trans hL_im0
      have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hp1
      exact (readS20_mul_of_modEq hmul6 (by rw [ha, hb]; exact le_of_lt hlo) (by rw [ha, hb]; exact hhi)).trans (by rw [ha, hb])
    have hc6 : CoreRegs s0 k outBase inBase s6 :=
      ((((hc1.of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs6
    have hx20_6 : s6.getReg .x20 = word m := by
      rw [hregs6.2.2.2.2.2.2.1, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hx20_1]
    have hx21_6 : s6.getReg .x21 = word i := by
      rw [hregs6.2.2.2.2.2.2.2.1, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hx21_1]
    have hx22_6 : s6.getReg .x22 = word (m - 1) := by
      rw [hregs6.2.2.2.2.2.2.2.2.1, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hx22_1]
    -- T1 = d[m-1] * lam[i][m]
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_slot_addr regions 302 hpc6 (by decide) dec_304 dec_305 dec_306 (by decide)
      hc6.1 hc6.2.2.1 (by decide) (by decide) (by decide)
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_d_addr regions hpc7 (by decide) dec_307 dec_308 dec_309 (by decide) (by decide) (by decide)
      (by rw [hu7.get_ne (by decide), hc6.1]) (by rw [hu7.get_ne (by decide), hc6.2.2.1]) (by rw [hu7.get_ne (by decide), hx22_6])
    obtain ⟨s9, r9, hpc9, hu9⟩ := exec_mat144_addr regions hpc8 (by decide) dec_310 dec_311 dec_312 dec_313 dec_314
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hc6.1])
      (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hc6.2.1])
      (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hc6.2.2.1])
      (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hx21_6])
      (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hx20_6])
    obtain ⟨s10, r10, hpc10, hu10⟩ := exec_jal (regions := regions) (tgtIdx := 614) hpc9 (by decide) dec_315 (by decide)
    obtain ⟨s11, rm2, hpc11, hregs11, hmem11, hmul11⟩ :=
      mul20_spec (dstSlot := 302) (aSlot := 288 + (m - 1)) (bSlot := 144 + 12 * i + m)
        hv (by decide) hdm0_N hsl_im1 (by omega) (by omega) (by decide) hpc10 (hu10.get_eq (by decide))
        (by rw [hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hc6.1])
        (by rw [hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_eq (by decide)])
        (by rw [hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_eq (by decide)])
        (by rw [hu10.get_ne (by decide), hu9.get_eq (by decide)])
    have hmem10_6 : ∀ a, s10.getMem a = s6.getMem a := fun a => by rw [hu10.2, hu9.2, hu8.2, hu7.2]
    have hT1_11 : readS20 s11.getMem (slotAddr s0 302) = st.d (m - 1) * st.lam ifin m1 := by
      have ha : readS20 s10.getMem (slotAddr s0 (288 + (m - 1))) = st.d (m - 1) := by
        rw [readS20_congr (fun _ _ => hmem10_6 _), hmem6.readS20_other hv.inMem (by decide) hdm0_N (by omega),
            readS20_congr (fun _ _ => hmem5 _)]
        exact hD (m - 1) (by omega)
      have hb : readS20 s10.getMem (slotAddr s0 (144 + 12 * i + m)) = st.lam ifin m1 := by
        rw [readS20_congr (fun _ _ => hmem10_6 _), hmem6.readS20_other hv.inMem (by decide) hsl_im1 (by omega),
            readS20_congr (fun _ _ => hmem5 _)]
        exact hL_im1
      have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hp2
      exact (readS20_mul_of_modEq hmul11 (by rw [ha, hb]; exact le_of_lt hlo) (by rw [ha, hb]; exact hhi)).trans (by rw [ha, hb])
    have hc11 : CoreRegs s0 k outBase inBase s11 :=
      ((((hc6.of_regUpdate hu7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs11
    have hx20_11 : s11.getReg .x20 = word m := by
      rw [hregs11.2.2.2.2.2.2.1, hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hx20_6]
    have hx21_11 : s11.getReg .x21 = word i := by
      rw [hregs11.2.2.2.2.2.2.2.1, hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hx21_6]
    have hx22_11 : s11.getReg .x22 = word (m - 1) := by
      rw [hregs11.2.2.2.2.2.2.2.2.1, hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hx22_6]
    -- T2 = T0 + T1 (316..325)
    obtain ⟨s12, r12, hpc12, hu12⟩ := exec_slot_addr regions 303 hpc11 (by decide) dec_316 dec_317 dec_318 (by decide)
      hc11.1 hc11.2.2.1 (by decide) (by decide) (by decide)
    obtain ⟨s13, r13, hpc13, hu13⟩ := exec_slot_addr regions 301 hpc12 (by decide) dec_319 dec_320 dec_321 (by decide)
      (by rw [hu12.get_ne (by decide), hc11.1]) (by rw [hu12.get_ne (by decide), hc11.2.2.1]) (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hu14⟩ := exec_slot_addr regions 302 hpc13 (by decide) dec_322 dec_323 dec_324 (by decide)
      (by rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hc11.1])
      (by rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hc11.2.2.1]) (by decide) (by decide) (by decide)
    obtain ⟨s15, r15, hpc15, hu15⟩ := exec_jal (regions := regions) (tgtIdx := 550) hpc14 (by decide) dec_325 (by decide)
    obtain ⟨s16, c16, _, radd, hpc16, hregs16, hmem16, hadd16⟩ :=
      add20_spec (dstSlot := 303) (aSlot := 301) (bSlot := 302)
        hv (by decide) (by decide) (by decide) (by decide) hpc15 (hu15.get_eq (by decide))
        (by rw [hu15.get_ne (by decide), hu14.get_ne (by decide), hu13.get_ne (by decide), hu12.get_ne (by decide), hc11.1])
        (by rw [hu15.get_ne (by decide), hu14.get_ne (by decide), hu13.get_ne (by decide), hu12.get_eq (by decide)])
        (by rw [hu15.get_ne (by decide), hu14.get_ne (by decide), hu13.get_eq (by decide)])
        (by rw [hu15.get_ne (by decide), hu14.get_eq (by decide)])
    have hmem15_11 : ∀ a, s15.getMem a = s11.getMem a := fun a => by rw [hu15.2, hu14.2, hu13.2, hu12.2]
    have hT2_16 : readS20 s16.getMem (slotAddr s0 303) = st.lam m1 m0 * st.lam ifin m0 + st.d (m - 1) * st.lam ifin m1 := by
      have ha : readS20 s15.getMem (slotAddr s0 301) = st.lam m1 m0 * st.lam ifin m0 := by
        rw [readS20_congr (fun _ _ => hmem15_11 _), hmem11.readS20_other hv.inMem (by decide) (by decide) (by decide),
            readS20_congr (fun _ _ => hmem10_6 _), hT0_6]
      have hb : readS20 s15.getMem (slotAddr s0 302) = st.d (m - 1) * st.lam ifin m1 :=
        (readS20_congr (fun _ _ => hmem15_11 _)).trans hT1_11
      have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hT2_b
      exact (readS20_add_of_u hadd16 (by rw [ha, hb]; exact le_of_lt hlo) (by rw [ha, hb]; exact hhi)).trans (by rw [ha, hb])
    have hc16 : CoreRegs s0 k outBase inBase s16 :=
      ((((hc11.of_regUpdate hu12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs16
    have hx20_16 : s16.getReg .x20 = word m := by
      rw [hregs16.2.2.2.2.2.2.1, hu15.get_ne (by decide), hu14.get_ne (by decide), hu13.get_ne (by decide), hu12.get_ne (by decide), hx20_11]
    have hx21_16 : s16.getReg .x21 = word i := by
      rw [hregs16.2.2.2.2.2.2.2.1, hu15.get_ne (by decide), hu14.get_ne (by decide), hu13.get_ne (by decide), hu12.get_ne (by decide), hx21_11]
    have hx22_16 : s16.getReg .x22 = word (m - 1) := by
      rw [hregs16.2.2.2.2.2.2.2.2.1, hu15.get_ne (by decide), hu14.get_ne (by decide), hu13.get_ne (by decide), hu12.get_ne (by decide), hx22_11]
    have hmem_s_s16 : MemOnlySlots s0 [301, 302, 303] s s16 :=
      (((MemOnlySlots.of_eq hmem5).trans (MemOnlySlots.of_slot (by simp) hmem6))
        |>.of_memEq hmem10_6 |>.trans (MemOnlySlots.of_slot (by simp) hmem11))
        |>.of_memEq hmem15_11 |>.trans (MemOnlySlots.of_slot (by simp) hmem16)
    have hdisj3 : ∀ sl < 301, ∀ x ∈ [301, 302, 303], x < NUM_SLOTS ∧ x ≠ sl := by
      intro sl hsl x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> exact ⟨by decide, by omega⟩
    -- Block 2 (326..362): T0 = d[m+1]*lam[i][m-1], T1 = lam[m][m-1]*lam[i][m], T4 = T0 - T1
    obtain ⟨s17, r17, hpc17, hu17⟩ := exec_slot_addr regions 301 hpc16 (by decide) dec_326 dec_327 dec_328 (by decide)
      hc16.1 hc16.2.2.1 (by decide) (by decide) (by decide)
    obtain ⟨s18, r18, hpc18, hu18⟩ := exec_addi (regions := regions) hpc17 (by decide) dec_329
    obtain ⟨s19, r19, hpc19, hu19⟩ := exec_d_addr regions hpc18 (by decide) dec_330 dec_331 dec_332 (by decide) (by decide) (by decide)
      (by rw [hu18.get_ne (by decide), hu17.get_ne (by decide), hc16.1])
      (by rw [hu18.get_ne (by decide), hu17.get_ne (by decide), hc16.2.2.1])
      (by rw [hu18.get_eq (by decide), hu17.get_ne (by decide), hx20_16, word_add_sext_one])
    obtain ⟨s20, r20, hpc20, hu20⟩ := exec_mat144_addr regions hpc19 (by decide) dec_333 dec_334 dec_335 dec_336 dec_337
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hu19.get_ne (by decide), hu18.get_ne (by decide), hu17.get_ne (by decide), hc16.1])
      (by rw [hu19.get_ne (by decide), hu18.get_ne (by decide), hu17.get_ne (by decide), hc16.2.1])
      (by rw [hu19.get_ne (by decide), hu18.get_ne (by decide), hu17.get_ne (by decide), hc16.2.2.1])
      (by rw [hu19.get_ne (by decide), hu18.get_ne (by decide), hu17.get_ne (by decide), hx21_16])
      (by rw [hu19.get_ne (by decide), hu18.get_ne (by decide), hu17.get_ne (by decide), hx22_16])
    obtain ⟨s21, r21, hpc21, hu21⟩ := exec_jal (regions := regions) (tgtIdx := 614) hpc20 (by decide) dec_338 (by decide)
    obtain ⟨s22, rm3, hpc22, hregs22, hmem22, hmul22⟩ :=
      mul20_spec (dstSlot := 301) (aSlot := 288 + (m + 1)) (bSlot := 144 + 12 * i + (m - 1))
        hv (by decide) hdm1_N hsl_im0 (by omega) (by omega) (by decide) hpc21 (hu21.get_eq (by decide))
        (by rw [hu21.get_ne (by decide), hu20.get_ne (by decide), hu19.get_ne (by decide), hu18.get_ne (by decide), hu17.get_ne (by decide), hc16.1])
        (by rw [hu21.get_ne (by decide), hu20.get_ne (by decide), hu19.get_ne (by decide), hu18.get_ne (by decide), hu17.get_eq (by decide)])
        (by rw [hu21.get_ne (by decide), hu20.get_ne (by decide), hu19.get_eq (by decide)])
        (by rw [hu21.get_ne (by decide), hu20.get_eq (by decide)])
    have hmem21_16 : ∀ a, s21.getMem a = s16.getMem a := fun a => by rw [hu21.2, hu20.2, hu19.2, hu18.2, hu17.2]
    have hT0_22 : readS20 s22.getMem (slotAddr s0 301) = st.d (m + 1) * st.lam ifin m0 := by
      have ha : readS20 s21.getMem (slotAddr s0 (288 + (m + 1))) = st.d (m + 1) :=
        (readS20_congr (fun _ _ => hmem21_16 _)).trans ((hmem_s_s16.readS20_not_mem hv.inMem hdm1_N (hdisj3 _ (by omega))).trans (hD (m + 1) (by omega)))
      have hb : readS20 s21.getMem (slotAddr s0 (144 + 12 * i + (m - 1))) = st.lam ifin m0 :=
        (readS20_congr (fun _ _ => hmem21_16 _)).trans ((hmem_s_s16.readS20_not_mem hv.inMem hsl_im0 (hdisj3 _ (by omega))).trans hL_im0)
      have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hp3
      exact (readS20_mul_of_modEq hmul22 (by rw [ha, hb]; exact le_of_lt hlo) (by rw [ha, hb]; exact hhi)).trans (by rw [ha, hb])
    have hc22 : CoreRegs s0 k outBase inBase s22 :=
      (((((hc16.of_regUpdate hu17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs22
    have hx20_22 : s22.getReg .x20 = word m := by
      rw [hregs22.2.2.2.2.2.2.1, hu21.get_ne (by decide), hu20.get_ne (by decide), hu19.get_ne (by decide), hu18.get_ne (by decide), hu17.get_ne (by decide), hx20_16]
    have hx21_22 : s22.getReg .x21 = word i := by
      rw [hregs22.2.2.2.2.2.2.2.1, hu21.get_ne (by decide), hu20.get_ne (by decide), hu19.get_ne (by decide), hu18.get_ne (by decide), hu17.get_ne (by decide), hx21_16]
    have hx22_22 : s22.getReg .x22 = word (m - 1) := by
      rw [hregs22.2.2.2.2.2.2.2.2.1, hu21.get_ne (by decide), hu20.get_ne (by decide), hu19.get_ne (by decide), hu18.get_ne (by decide), hu17.get_ne (by decide), hx22_16]
    -- T1 = lam[m][m-1]*lam[i][m]
    obtain ⟨s23, r23, hpc23, hu23⟩ := exec_slot_addr regions 302 hpc22 (by decide) dec_339 dec_340 dec_341 (by decide)
      hc22.1 hc22.2.2.1 (by decide) (by decide) (by decide)
    obtain ⟨s24, r24, hpc24, hu24⟩ := exec_mat144_addr regions hpc23 (by decide) dec_342 dec_343 dec_344 dec_345 dec_346
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hu23.get_ne (by decide), hc22.1]) (by rw [hu23.get_ne (by decide), hc22.2.1])
      (by rw [hu23.get_ne (by decide), hc22.2.2.1]) (by rw [hu23.get_ne (by decide), hx20_22]) (by rw [hu23.get_ne (by decide), hx22_22])
    obtain ⟨s25, r25, hpc25, hu25⟩ := exec_mat144_addr regions hpc24 (by decide) dec_347 dec_348 dec_349 dec_350 dec_351
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hu24.get_ne (by decide), hu23.get_ne (by decide), hc22.1])
      (by rw [hu24.get_ne (by decide), hu23.get_ne (by decide), hc22.2.1])
      (by rw [hu24.get_ne (by decide), hu23.get_ne (by decide), hc22.2.2.1])
      (by rw [hu24.get_ne (by decide), hu23.get_ne (by decide), hx21_22])
      (by rw [hu24.get_ne (by decide), hu23.get_ne (by decide), hx20_22])
    obtain ⟨s26, r26, hpc26, hu26⟩ := exec_jal (regions := regions) (tgtIdx := 614) hpc25 (by decide) dec_352 (by decide)
    obtain ⟨s27, rm4, hpc27, hregs27, hmem27, hmul27⟩ :=
      mul20_spec (dstSlot := 302) (aSlot := 144 + 12 * m + (m - 1)) (bSlot := 144 + 12 * i + m)
        hv (by decide) hsl_m1m0 hsl_im1 (by omega) (by omega) (by decide) hpc26 (hu26.get_eq (by decide))
        (by rw [hu26.get_ne (by decide), hu25.get_ne (by decide), hu24.get_ne (by decide), hu23.get_ne (by decide), hc22.1])
        (by rw [hu26.get_ne (by decide), hu25.get_ne (by decide), hu24.get_ne (by decide), hu23.get_eq (by decide)])
        (by rw [hu26.get_ne (by decide), hu25.get_ne (by decide), hu24.get_eq (by decide)])
        (by rw [hu26.get_ne (by decide), hu25.get_eq (by decide)])
    have hmem26_22 : ∀ a, s26.getMem a = s22.getMem a := fun a => by rw [hu26.2, hu25.2, hu24.2, hu23.2]
    have hT1_27 : readS20 s27.getMem (slotAddr s0 302) = st.lam m1 m0 * st.lam ifin m1 := by
      have ha : readS20 s26.getMem (slotAddr s0 (144 + 12 * m + (m - 1))) = st.lam m1 m0 := by
        rw [readS20_congr (fun _ _ => hmem26_22 _), hmem22.readS20_other hv.inMem (by decide) hsl_m1m0 (by omega),
            readS20_congr (fun _ _ => hmem21_16 _)]
        exact (hmem_s_s16.readS20_not_mem hv.inMem hsl_m1m0 (hdisj3 _ (by omega))).trans hL_m1m0
      have hb : readS20 s26.getMem (slotAddr s0 (144 + 12 * i + m)) = st.lam ifin m1 := by
        rw [readS20_congr (fun _ _ => hmem26_22 _), hmem22.readS20_other hv.inMem (by decide) hsl_im1 (by omega),
            readS20_congr (fun _ _ => hmem21_16 _)]
        exact (hmem_s_s16.readS20_not_mem hv.inMem hsl_im1 (hdisj3 _ (by omega))).trans hL_im1
      have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hp4
      exact (readS20_mul_of_modEq hmul27 (by rw [ha, hb]; exact le_of_lt hlo) (by rw [ha, hb]; exact hhi)).trans (by rw [ha, hb])
    have hc27 : CoreRegs s0 k outBase inBase s27 :=
      ((((hc22.of_regUpdate hu23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs27
    have hx20_27 : s27.getReg .x20 = word m := by
      rw [hregs27.2.2.2.2.2.2.1, hu26.get_ne (by decide), hu25.get_ne (by decide), hu24.get_ne (by decide), hu23.get_ne (by decide), hx20_22]
    have hx21_27 : s27.getReg .x21 = word i := by
      rw [hregs27.2.2.2.2.2.2.2.1, hu26.get_ne (by decide), hu25.get_ne (by decide), hu24.get_ne (by decide), hu23.get_ne (by decide), hx21_22]
    have hx22_27 : s27.getReg .x22 = word (m - 1) := by
      rw [hregs27.2.2.2.2.2.2.2.2.1, hu26.get_ne (by decide), hu25.get_ne (by decide), hu24.get_ne (by decide), hu23.get_ne (by decide), hx22_22]
    -- T4 = T0 - T1 (353..362)
    obtain ⟨s28, r28, hpc28, hu28⟩ := exec_slot_addr regions 305 hpc27 (by decide) dec_353 dec_354 dec_355 (by decide)
      hc27.1 hc27.2.2.1 (by decide) (by decide) (by decide)
    obtain ⟨s29, r29, hpc29, hu29⟩ := exec_slot_addr regions 301 hpc28 (by decide) dec_356 dec_357 dec_358 (by decide)
      (by rw [hu28.get_ne (by decide), hc27.1]) (by rw [hu28.get_ne (by decide), hc27.2.2.1]) (by decide) (by decide) (by decide)
    obtain ⟨s30, r30, hpc30, hu30⟩ := exec_slot_addr regions 302 hpc29 (by decide) dec_359 dec_360 dec_361 (by decide)
      (by rw [hu29.get_ne (by decide), hu28.get_ne (by decide), hc27.1])
      (by rw [hu29.get_ne (by decide), hu28.get_ne (by decide), hc27.2.2.1]) (by decide) (by decide) (by decide)
    obtain ⟨s31, r31, hpc31, hu31⟩ := exec_jal (regions := regions) (tgtIdx := 566) hpc30 (by decide) dec_362 (by decide)
    obtain ⟨s32, b32, _, rsub, hpc32, hregs32, hmem32, hsub32⟩ :=
      sub20_spec (dstSlot := 305) (aSlot := 301) (bSlot := 302)
        hv (by decide) (by decide) (by decide) (by decide) hpc31 (hu31.get_eq (by decide))
        (by rw [hu31.get_ne (by decide), hu30.get_ne (by decide), hu29.get_ne (by decide), hu28.get_ne (by decide), hc27.1])
        (by rw [hu31.get_ne (by decide), hu30.get_ne (by decide), hu29.get_ne (by decide), hu28.get_eq (by decide)])
        (by rw [hu31.get_ne (by decide), hu30.get_ne (by decide), hu29.get_eq (by decide)])
        (by rw [hu31.get_ne (by decide), hu30.get_eq (by decide)])
    have hmem31_27 : ∀ a, s31.getMem a = s27.getMem a := fun a => by rw [hu31.2, hu30.2, hu29.2, hu28.2]
    have hT4_32 : readS20 s32.getMem (slotAddr s0 305) = st.d (m + 1) * st.lam ifin m0 - st.lam m1 m0 * st.lam ifin m1 := by
      have ha : readS20 s31.getMem (slotAddr s0 301) = st.d (m + 1) * st.lam ifin m0 := by
        rw [readS20_congr (fun _ _ => hmem31_27 _), hmem27.readS20_other hv.inMem (by decide) (by decide) (by decide),
            readS20_congr (fun _ _ => hmem26_22 _), hT0_22]
      have hb : readS20 s31.getMem (slotAddr s0 302) = st.lam m1 m0 * st.lam ifin m1 :=
        (readS20_congr (fun _ _ => hmem31_27 _)).trans hT1_27
      have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hT4_b
      exact (readS20_sub_of_u hsub32 (by rw [ha, hb]; exact le_of_lt hlo) (by rw [ha, hb]; exact hhi)).trans (by rw [ha, hb])
    have hc32 : CoreRegs s0 k outBase inBase s32 :=
      ((((hc27.of_regUpdate hu28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs32
    have hx20_32 : s32.getReg .x20 = word m := by
      rw [hregs32.2.2.2.2.2.2.1, hu31.get_ne (by decide), hu30.get_ne (by decide), hu29.get_ne (by decide), hu28.get_ne (by decide), hx20_27]
    have hx21_32 : s32.getReg .x21 = word i := by
      rw [hregs32.2.2.2.2.2.2.2.1, hu31.get_ne (by decide), hu30.get_ne (by decide), hu29.get_ne (by decide), hu28.get_ne (by decide), hx21_27]
    have hx22_32 : s32.getReg .x22 = word (m - 1) := by
      rw [hregs32.2.2.2.2.2.2.2.2.1, hu31.get_ne (by decide), hu30.get_ne (by decide), hu29.get_ne (by decide), hu28.get_ne (by decide), hx22_27]
    have hmem_s16_s32 : MemOnlySlots s0 [301, 302, 305] s16 s32 :=
      (((MemOnlySlots.of_eq hmem21_16).trans (MemOnlySlots.of_slot (by simp) hmem22))
        |>.of_memEq hmem26_22 |>.trans (MemOnlySlots.of_slot (by simp) hmem27))
        |>.of_memEq hmem31_27 |>.trans (MemOnlySlots.of_slot (by simp) hmem32)
    have hmem_s_s32 : MemOnlySlots s0 [301, 302, 303, 305] s s32 :=
      (hmem_s_s16.subset (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)).trans
        (hmem_s16_s32.subset (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp))
    -- Block 3 (363..388): lam[i][m-1] = sdiv20(T2, d[m]); lam[i][m] = sdiv20(T4, d[m])
    obtain ⟨s33, r33, hpc33, hu33⟩ := exec_mat144_addr regions hpc32 (by decide) dec_363 dec_364 dec_365 dec_366 dec_367
      (by decide) (by decide) (by decide) (by decide) hc32.1 hc32.2.1 hc32.2.2.1 hx21_32 hx22_32
    obtain ⟨s34, r34, hpc34, hu34⟩ := exec_slot_addr regions 303 hpc33 (by decide) dec_368 dec_369 dec_370 (by decide)
      (by rw [hu33.get_ne (by decide), hc32.1]) (by rw [hu33.get_ne (by decide), hc32.2.2.1]) (by decide) (by decide) (by decide)
    obtain ⟨s35, r35, hpc35, hu35⟩ := exec_d_addr regions hpc34 (by decide) dec_371 dec_372 dec_373 (by decide) (by decide) (by decide)
      (by rw [hu34.get_ne (by decide), hu33.get_ne (by decide), hc32.1])
      (by rw [hu34.get_ne (by decide), hu33.get_ne (by decide), hc32.2.2.1])
      (by rw [hu34.get_ne (by decide), hu33.get_ne (by decide), hx20_32])
    obtain ⟨s36, r36, hpc36, hu36⟩ := exec_jal (regions := regions) (tgtIdx := 714) hpc35 (by decide) dec_374 (by decide)
    have hmem36_32 : ∀ a, s36.getMem a = s32.getMem a := fun a => by rw [hu36.2, hu35.2, hu34.2, hu33.2]
    have hT2_36 : readS20 s36.getMem (slotAddr s0 303) = st.lam m1 m0 * st.lam ifin m0 + st.d (m - 1) * st.lam ifin m1 := by
      rw [readS20_congr (fun _ _ => hmem36_32 _)]
      exact (hmem_s16_s32.readS20_not_mem hv.inMem (by decide) (by
        intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩)).trans hT2_16
    have hdm_36 : readS20 s36.getMem (slotAddr s0 (288 + m)) = st.d m := by
      rw [readS20_congr (fun _ _ => hmem36_32 _)]
      exact (hmem_s_s32.readS20_not_mem hv.inMem (by unfold NUM_SLOTS; omega) (by
        intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by omega⟩)).trans (hD m (by omega))
    have ⟨hT2_lo, _⟩ := abs_le_pow_imp_half20 (by decide) hT2_b
    obtain ⟨s37, rsdiv1, hpc37, hregs37, hmem37, hLim0_37⟩ :=
      sdiv20_spec (dstSlot := 144 + 12 * i + (m - 1)) (aSlot := 303) (bSlot := 288 + m)
        hv (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
        (by rw [hdm_36]; exact hdm_pos)
        (by rw [hT2_36]; exact hT2_lo)
        (by rw [hT2_36, hdm_36]; exact hdvd2)
        hpc36 (hu36.get_eq (by decide))
        (by rw [hu36.get_ne (by decide), hu35.get_ne (by decide), hu34.get_ne (by decide), hu33.get_ne (by decide), hc32.1])
        (by rw [hu36.get_ne (by decide), hu35.get_ne (by decide), hu34.get_ne (by decide), hu33.get_ne (by decide), hc32.2.2.1])
        (by rw [hu36.get_ne (by decide), hu35.get_ne (by decide), hu34.get_ne (by decide), hu33.get_eq (by decide)])
        (by rw [hu36.get_ne (by decide), hu35.get_ne (by decide), hu34.get_eq (by decide)])
        (by rw [hu36.get_ne (by decide), hu35.get_eq (by decide)])
    rw [hT2_36, hdm_36] at hLim0_37
    have hc37 : CoreRegs s0 k outBase inBase s37 :=
      ((((hc32.of_regUpdate hu33 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_sdiv hregs37
    have hx20_37 : s37.getReg .x20 = word m := by
      rw [hregs37.2.2.2.2.2.2.1, hu36.get_ne (by decide), hu35.get_ne (by decide), hu34.get_ne (by decide), hu33.get_ne (by decide), hx20_32]
    have hx21_37 : s37.getReg .x21 = word i := by
      rw [hregs37.2.2.2.2.2.2.2.1, hu36.get_ne (by decide), hu35.get_ne (by decide), hu34.get_ne (by decide), hu33.get_ne (by decide), hx21_32]
    have hx22_37 : s37.getReg .x22 = word (m - 1) := by
      rw [hregs37.2.2.2.2.2.2.2.2.1, hu36.get_ne (by decide), hu35.get_ne (by decide), hu34.get_ne (by decide), hu33.get_ne (by decide), hx22_32]
    -- lam[i][m] = sdiv20(T4, d[m])
    obtain ⟨s38, r38, hpc38, hu38⟩ := exec_mat144_addr regions hpc37 (by decide) dec_375 dec_376 dec_377 dec_378 dec_379
      (by decide) (by decide) (by decide) (by decide) hc37.1 hc37.2.1 hc37.2.2.1 hx21_37 hx20_37
    obtain ⟨s39, r39, hpc39, hu39⟩ := exec_slot_addr regions 305 hpc38 (by decide) dec_380 dec_381 dec_382 (by decide)
      (by rw [hu38.get_ne (by decide), hc37.1]) (by rw [hu38.get_ne (by decide), hc37.2.2.1]) (by decide) (by decide) (by decide)
    obtain ⟨s40, r40, hpc40, hu40⟩ := exec_d_addr regions hpc39 (by decide) dec_383 dec_384 dec_385 (by decide) (by decide) (by decide)
      (by rw [hu39.get_ne (by decide), hu38.get_ne (by decide), hc37.1])
      (by rw [hu39.get_ne (by decide), hu38.get_ne (by decide), hc37.2.2.1])
      (by rw [hu39.get_ne (by decide), hu38.get_ne (by decide), hx20_37])
    obtain ⟨s41, r41, hpc41, hu41⟩ := exec_jal (regions := regions) (tgtIdx := 714) hpc40 (by decide) dec_386 (by decide)
    have hmem41_37 : ∀ a, s41.getMem a = s37.getMem a := fun a => by rw [hu41.2, hu40.2, hu39.2, hu38.2]
    have hT4_41 : readS20 s41.getMem (slotAddr s0 305) = st.d (m + 1) * st.lam ifin m0 - st.lam m1 m0 * st.lam ifin m1 := by
      rw [readS20_congr (fun _ _ => hmem41_37 _)]
      exact (hmem37.readS20_not_mem hv.inMem (by decide) (by
        intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
        · exact ⟨hsl_im0, by omega⟩
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩)).trans ((readS20_congr (fun _ _ => hmem36_32 _)).trans hT4_32)
    have hdm_41 : readS20 s41.getMem (slotAddr s0 (288 + m)) = st.d m := by
      rw [readS20_congr (fun _ _ => hmem41_37 _)]
      exact (hmem37.readS20_not_mem hv.inMem (by unfold NUM_SLOTS; omega) (by
        intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
        · exact ⟨hsl_im0, by omega⟩
        · exact ⟨by decide, by omega⟩
        · exact ⟨by decide, by omega⟩)).trans hdm_36
    have ⟨hT4_lo, _⟩ := abs_le_pow_imp_half20 (by decide) hT4_b
    obtain ⟨s42, rsdiv2, hpc42, hregs42, hmem42, hLim1_42⟩ :=
      sdiv20_spec (dstSlot := 144 + 12 * i + m) (aSlot := 305) (bSlot := 288 + m)
        hv (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
        (by rw [hdm_41]; exact hdm_pos)
        (by rw [hT4_41]; exact hT4_lo)
        (by rw [hT4_41, hdm_41]; exact hdvd4)
        hpc41 (hu41.get_eq (by decide))
        (by rw [hu41.get_ne (by decide), hu40.get_ne (by decide), hu39.get_ne (by decide), hu38.get_ne (by decide), hc37.1])
        (by rw [hu41.get_ne (by decide), hu40.get_ne (by decide), hu39.get_ne (by decide), hu38.get_ne (by decide), hc37.2.2.1])
        (by rw [hu41.get_ne (by decide), hu40.get_ne (by decide), hu39.get_ne (by decide), hu38.get_eq (by decide)])
        (by rw [hu41.get_ne (by decide), hu40.get_ne (by decide), hu39.get_eq (by decide)])
        (by rw [hu41.get_ne (by decide), hu40.get_eq (by decide)])
    rw [hT4_41, hdm_41] at hLim1_42
    obtain ⟨s43, r43, hpc43, hu43⟩ := exec_addi (regions := regions) hpc42 (by decide) dec_387
    obtain ⟨s44, r44, hpc44, hu44⟩ := exec_jal (regions := regions) (tgtIdx := 289) hpc43 (by decide) dec_388 (by decide)
    have hmem_s_s44 : MemOnlySlots s0 [301, 302, 303, 305, 309, 311, 144 + 12 * i + (m - 1), 144 + 12 * i + m] s s44 :=
      ((((hmem_s_s32.subset (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp)).of_memEq hmem36_32).trans
        (hmem37.subset (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp))).of_memEq hmem41_37 |>.trans
        (hmem42.subset (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp))).of_memEq (fun a => by rw [hu44.2, hu43.2])
    have hc44 : CoreRegs s0 k outBase inBase s44 :=
      ((((((hc37.of_regUpdate hu38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_sdiv hregs42)
        |>.of_regUpdate hu43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hx20_44 : s44.getReg .x20 = word m := by
      rw [hu44.get_ne (by decide), hu43.get_ne (by decide), hregs42.2.2.2.2.2.2.1,
          hu41.get_ne (by decide), hu40.get_ne (by decide), hu39.get_ne (by decide), hu38.get_ne (by decide), hx20_37]
    have hx21_44 : s44.getReg .x21 = word (i + 1) := by
      rw [hu44.get_ne (by decide), hu43.get_eq (by decide), hregs42.2.2.2.2.2.2.2.1,
          hu41.get_ne (by decide), hu40.get_ne (by decide), hu39.get_ne (by decide), hu38.get_ne (by decide), hx21_37, word_add_sext_one]
    have hx22_44 : s44.getReg .x22 = word (m - 1) := by
      rw [hu44.get_ne (by decide), hu43.get_ne (by decide), hregs42.2.2.2.2.2.2.2.2.1,
          hu41.get_ne (by decide), hu40.get_ne (by decide), hu39.get_ne (by decide), hu38.get_ne (by decide), hx22_37]
    have hdisj8 : ∀ sl < NUM_SLOTS,
        sl ≠ 301 → sl ≠ 302 → sl ≠ 303 → sl ≠ 305 → sl ≠ 309 → sl ≠ 311 →
        sl ≠ 144 + 12 * i + (m - 1) → sl ≠ 144 + 12 * i + m →
        ∀ x ∈ [301, 302, 303, 305, 309, 311, 144 + 12 * i + (m - 1), 144 + 12 * i + m], x < NUM_SLOTS ∧ x ≠ sl := by
      intro sl hsl h1 h2 h3 h4 h5 h6 h7 h8 x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, h1.symm⟩
      · exact ⟨by decide, h2.symm⟩
      · exact ⟨by decide, h3.symm⟩
      · exact ⟨by decide, h4.symm⟩
      · exact ⟨by decide, h5.symm⟩
      · exact ⟨by decide, h6.symm⟩
      · exact ⟨hsl_im0, h7.symm⟩
      · exact ⟨hsl_im1, h8.symm⟩
    have hB44 : ∀ u v : Fin k, readS20 s44.getMem (slotAddr s0 (12 * u.val + v.val)) =
        if u = m0 then st.B m1 v else if u = m1 then st.B m0 v else st.B u v := fun u v =>
      (hmem_s_s44.readS20_not_mem hv.inMem (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
        (hdisj8 _ (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
          (by have := u.isLt; have := v.isLt; omega) (by have := u.isLt; have := v.isLt; omega)
          (by have := u.isLt; have := v.isLt; omega) (by have := u.isLt; have := v.isLt; omega)
          (by have := u.isLt; have := v.isLt; omega) (by have := u.isLt; have := v.isLt; omega)
          (by have := u.isLt; have := v.isLt; omega) (by have := u.isLt; have := v.isLt; omega))).trans (hB u v)
    have hD44 : ∀ l ≤ k, readS20 s44.getMem (slotAddr s0 (288 + l)) = st.d l := fun l hl =>
      (hmem_s_s44.readS20_not_mem hv.inMem (by unfold NUM_SLOTS; omega)
        (hdisj8 _ (by unfold NUM_SLOTS; omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega))).trans (hD l hl)
    have hT3_44 : readS20 s44.getMem (slotAddr s0 304) = st.d (m - 1) * st.d (m + 1) + (st.lam m1 m0) ^ 2 :=
      (hmem_s_s44.readS20_not_mem hv.inMem (by decide)
        (hdisj8 304 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by omega) (by omega))).trans hT3
    have hL44 : ∀ u v : Fin k, v < u → readS20 s44.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) =
        if u = m0 ∧ v < m0 then st.lam m1 v
        else if u = m1 ∧ v < m0 then st.lam m0 v
        else if m1 < u ∧ u.val < i + 1 ∧ v = m0 then (st.lam m1 m0 * st.lam u m0 + st.d (m - 1) * st.lam u m1) / st.d m
        else if m1 < u ∧ u.val < i + 1 ∧ v = m1 then (st.d (m + 1) * st.lam u m0 - st.lam m1 m0 * st.lam u m1) / st.d m
        else st.lam u v := by
      intro u v hvu
      by_cases hhit0 : u = ifin ∧ v = m0
      · rcases hhit0 with ⟨rfl, rfl⟩
        have hne0 : ifin ≠ m0 := fun h => by have := congrArg Fin.val h; dsimp only [ifin, m0] at this; omega
        have hne1 : ifin ≠ m1 := fun h => by have := congrArg Fin.val h; dsimp only [ifin, m1] at this; omega
        rw [if_neg (fun h => hne0 h.1), if_neg (fun h => hne1 h.1), if_pos ⟨hm1_lt_i, by dsimp only [ifin]; omega, rfl⟩]
        rw [readS20_congr (fun _ _ => by rw [hu44.2, hu43.2])]
        exact (hmem42.readS20_not_mem hv.inMem hsl_im0 (by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨hsl_im1, by omega⟩
          · exact ⟨by decide, by omega⟩
          · exact ⟨by decide, by omega⟩)).trans ((readS20_congr (fun _ _ => hmem41_37 _)).trans hLim0_37)
      · by_cases hhit1 : u = ifin ∧ v = m1
        · rcases hhit1 with ⟨rfl, rfl⟩
          have hne0 : ifin ≠ m0 := fun h => by have := congrArg Fin.val h; dsimp only [ifin, m0] at this; omega
          have hne1 : ifin ≠ m1 := fun h => by have := congrArg Fin.val h; dsimp only [ifin, m1] at this; omega
          rw [if_neg (fun h => hne0 h.1), if_neg (fun h => hne1 h.1),
              if_neg (fun h => hm0_ne_m1.symm h.2.2), if_pos ⟨hm1_lt_i, by dsimp only [ifin]; omega, rfl⟩]
          rw [readS20_congr (fun _ _ => by rw [hu44.2, hu43.2])]
          exact hLim1_42
        · have hne_im0 : 144 + 12 * u.val + v.val ≠ 144 + 12 * i + (m - 1) := by
            intro heq; apply hhit0
            have hu : u.val = i := by have := v.isLt; omega
            exact ⟨Fin.ext hu, Fin.ext (by dsimp only [m0]; omega)⟩
          have hne_im1 : 144 + 12 * u.val + v.val ≠ 144 + 12 * i + m := by
            intro heq; apply hhit1
            have hu : u.val = i := by have := v.isLt; omega
            exact ⟨Fin.ext hu, Fin.ext (by dsimp only [m1]; omega)⟩
          rw [hmem_s_s44.readS20_not_mem hv.inMem (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
              (hdisj8 _ (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
                (by have := u.isLt; have := v.isLt; omega) (by have := u.isLt; have := v.isLt; omega)
                (by have := u.isLt; have := v.isLt; omega) (by have := u.isLt; have := v.isLt; omega)
                (by have := u.isLt; have := v.isLt; omega) (by have := u.isLt; have := v.isLt; omega)
                hne_im0 hne_im1), hL u v hvu]
          by_cases h1 : u = m0 ∧ v < m0
          · rw [if_pos h1, if_pos h1]
          · rw [if_neg h1, if_neg h1]
            by_cases h2 : u = m1 ∧ v < m0
            · rw [if_pos h2, if_pos h2]
            · rw [if_neg h2, if_neg h2]
              by_cases hu_eq : u = ifin
              · subst hu_eq
                have hv0 : v ≠ m0 := fun h => hhit0 ⟨rfl, h⟩
                have hv1 : v ≠ m1 := fun h => hhit1 ⟨rfl, h⟩
                simp [hv0, hv1]
              · have hui : u.val ≠ i := fun h => hu_eq (Fin.ext h)
                have hiff : (u.val < i) ↔ (u.val < i + 1) := by omega
                simp [hiff]
    obtain ⟨fin, rrest, hpcF, hcF, hx20F, hmemF, hBF, hLF, hDF, hT3F⟩ :=
      ih (i := i + 1) (by omega) (by omega) hpc44 hc44 hx20_44 hx22_44 hx21_44 hB44 hL44 hD44 hT3_44
    have rp1 := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo rm1
      |>.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo rm2
      |>.thenDo r12 |>.thenDo r13 |>.thenDo r14 |>.thenDo r15 |>.thenDo radd
    have rp2 := r17.thenDo r18 |>.thenDo r19 |>.thenDo r20 |>.thenDo r21 |>.thenDo rm3
      |>.thenDo r23 |>.thenDo r24 |>.thenDo r25 |>.thenDo r26 |>.thenDo rm4
      |>.thenDo r28 |>.thenDo r29 |>.thenDo r30 |>.thenDo r31 |>.thenDo rsub
    have rp3 := r33.thenDo r34 |>.thenDo r35 |>.thenDo r36 |>.thenDo rsdiv1
      |>.thenDo r38 |>.thenDo r39 |>.thenDo r40 |>.thenDo r41 |>.thenDo rsdiv2 |>.thenDo r43 |>.thenDo r44
    exact ⟨fin, ((rp1.thenDo rp2 |>.thenDo rp3).thenDo rrest).mono (by omega) (by omega),
      hpcF, hcF, hx20F,
      (MemOnlyScratch.of_slots (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact hsl_im0
        · exact hsl_im1) hmem_s_s44).trans hmemF,
      hBF, hLF, hDF, hT3F⟩

theorem swap_exec_spec {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {basis0 : Basis k} {st : LLLState k} {bstar mu}
    (hv : ScratchValid s0 regions) (hk12 : k ≤ 12)
    (gs : GSWitness basis0 st bstar mu)
    (m : Nat) (hm1 : 1 ≤ m) (hmk : m < k)
    (hred_lt : ∀ i : Fin k, i.val < m → ∀ j : Fin k, j < i → 2 * |st.lam i j| ≤ st.d (j.val + 1))
    (hlov_lt : ∀ i : Fin k, (hi : i.val + 1 < m) →
      DELTA_NUM * (st.d (i.val + 1)) ^ 2 ≤
        DELTA_DEN * (st.d i.val * st.d (i.val + 2) + (st.lam ⟨i.val + 1, by omega⟩ i) ^ 2))
    (hnorm_ne : ∀ i : Fin k, i.val ≠ m → normSqZ (st.B i) ≤ (2 : Int) ^ 506)
    (hred_m : 2 * |st.lam ⟨m, hmk⟩ ⟨m - 1, by omega⟩| ≤ st.d m)
    (hmu_m : ∀ j : Fin k, j.val < m → |mu ⟨m, hmk⟩ j| ≤ (2 : ℚ) ^ (506 + (k - 1 - m)))
    (hfail : DELTA_DEN * (st.d (m - 1) * st.d (m + 1) + (st.lam ⟨m, hmk⟩ ⟨m - 1, by omega⟩) ^ 2) <
             DELTA_NUM * (st.d m) ^ 2)
    {s : State} (hpc : s.pc = pcAt 225) (hc : CoreRegs s0 k outBase inBase s)
    (hx20 : s.getReg .x20 = word m)
    (hmat : StateMatchesLLL s0 k s st)
    (hT3 : readS20 s.getMem (slotAddr s0 304) = st.d (m - 1) * st.d (m + 1) + (st.lam ⟨m, hmk⟩ ⟨m - 1, by omega⟩) ^ 2) :
    ∃ (st' : LLLState k) (s' : State),
      BoundedRuns regions RiscvArtifact.image s s' 23200000 23200000 ∧
      s'.pc = pcAt 137 ∧
      CoreRegs s0 k outBase inBase s' ∧
      s'.getReg .x20 = word (if m = 1 then 1 else m - 1) ∧
      MemOnlyScratch s0 s s' ∧
      StateMatchesLLL s0 k s' st' ∧
      1000 * pot st' < 999 * pot st ∧
      LLLInv basis0 (if m = 1 then 1 else m - 1) st' := by
  have ⟨⟨hdvd_T3, hpost⟩, hpot_shrink, hinv'⟩ :=
    swap_step hk12 gs m hm1 hmk hred_lt hlov_lt hnorm_ne hred_m hmu_m hfail
  have hlovb := lovasz_bounds hk12 gs m hm1 hmk hred_m
  set m0 : Fin k := ⟨m - 1, by omega⟩
  set m1 : Fin k := ⟨m, hmk⟩
  set T3 : Int := st.d (m - 1) * st.d (m + 1) + (st.lam m1 m0) ^ 2
  set st' : LLLState k :=
    { B := fun i t => if i = m0 then st.B m1 t else if i = m1 then st.B m0 t else st.B i t
      lam := fun i j =>
        if i = m0 ∧ j < m0 then st.lam m1 j
        else if i = m1 ∧ j < m0 then st.lam m0 j
        else if m1 < i ∧ j = m0 then (st.lam m1 m0 * st.lam i m0 + st.d (m - 1) * st.lam i m1) / st.d m
        else if m1 < i ∧ j = m1 then (st.d (m + 1) * st.lam i m0 - st.lam m1 m0 * st.lam i m1) / st.d m
        else st.lam i j
      d := fun j => if j = m then T3 / st.d m else st.d j }
  -- 225..226: x21 = 0, x22 = m - 1
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_addi (regions := regions) hpc (by decide) dec_225
  obtain ⟨s2, r2, hpc2, hu2⟩ := exec_addi (regions := regions) hpc1 (by decide) dec_226
  have hc2 : CoreRegs s0 k outBase inBase s2 :=
    (hc.of_regUpdate hu1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hx20_2 : s2.getReg .x20 = word m := by rw [hu2.get_ne (by decide), hu1.get_ne (by decide), hx20]
  have hx21_2 : s2.getReg .x21 = word 0 := by rw [hu2.get_ne (by decide), hu1.get_eq (by decide), show s.getReg .x0 = 0#64 from rfl]; decide
  have hx22_2 : s2.getReg .x22 = word (m - 1) := by rw [hu2.get_eq (by decide), hu1.get_ne (by decide), hx20, show (4095#12 : BitVec 12) = BitVec.ofInt 12 (-1) from rfl, word_add_sext_neg_one hm1]
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by rw [hu2.2, hu1.2]
  -- swap_b
  obtain ⟨s3, rsb, hpc3, hc3, hx20_3, hx22_3, hmem3, hB3, hL3, hD3, hT3_3⟩ :=
    swap_b_loop hv hk12 m hm1 hmk k (t := 0) (by omega) hpc2 hc2 hx20_2 hx22_2 hx21_2
      (fun u v => by simp [(hmat.of_memEq hmem2).match_B u v])
      (hmat.of_memEq hmem2).match_lam (hmat.of_memEq hmem2).match_d ((readS20_congr (fun _ _ => hmem2 _)).trans hT3)
  -- 255: x21 = 0; swap_lam_pre
  obtain ⟨s4, r4, hpc4, hu4⟩ := exec_addi (regions := regions) hpc3 (by decide) dec_255
  have hc4 := hc3.of_regUpdate hu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s5, rslp, hpc5, hc5, hx20_5, hx22_5, hmem5, hB5, hL5, hD5, hT3_5⟩ :=
    swap_lam_pre_loop hv hk12 m hm1 hmk (m - 1) (r := 0) (by omega) hpc4 hc4
      (by rw [hu4.get_ne (by decide), hx20_3]) (by rw [hu4.get_ne (by decide), hx22_3])
      (by rw [hu4.get_eq (by decide), show s3.getReg .x0 = 0#64 from rfl]; decide)
      (fun u v => (readS20_congr (fun _ _ => hu4.2 _)).trans (hB3 u v))
      (fun u v hvu => by simp [(readS20_congr (fun _ _ => hu4.2 _)).trans (hL3 u v hvu)])
      (fun l hl => (readS20_congr (fun _ _ => hu4.2 _)).trans (hD3 l hl))
      ((readS20_congr (fun _ _ => hu4.2 _)).trans hT3_3)
  -- 288: x21 = m + 1; swap_lam_post
  obtain ⟨s6, r6, hpc6, hu6⟩ := exec_addi (regions := regions) hpc5 (by decide) dec_288
  have hc6 := hc5.of_regUpdate hu6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s7, rslq, hpc7, hc7, hx20_7, hmem7, hB7, hL7, hD7, hT3_7⟩ :=
    swap_lam_post_loop hv hk12 m hm1 hmk hlovb.2.2.1 hpost (k - (m + 1)) (i := m + 1) le_rfl (by omega) hpc6 hc6
      (by rw [hu6.get_ne (by decide), hx20_5]) (by rw [hu6.get_ne (by decide), hx22_5])
      (by rw [hu6.get_eq (by decide), hx20_5, word_add_sext_one])
      (fun u v => (readS20_congr (fun _ _ => hu6.2 _)).trans (hB5 u v))
      (fun u v hvu => by
        rw [readS20_congr (fun _ _ => hu6.2 _), hL5 u v hvu]
        by_cases h1 : u = m0 ∧ v < m0
        · rw [if_pos h1, if_pos h1]
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : u = m1 ∧ v < m0
          · rw [if_pos h2, if_pos h2]
          · rw [if_neg h2, if_neg h2, if_neg (by rintro ⟨h1', h2', _⟩; change m < u.val at h1'; omega),
                if_neg (by rintro ⟨h1', h2', _⟩; change m < u.val at h1'; omega)])
      (fun l hl => (readS20_congr (fun _ _ => hu6.2 _)).trans (hD5 l hl))
      ((readS20_congr (fun _ _ => hu6.2 _)).trans hT3_5)
  -- 389..405: T0 = sdiv20(T3, d[m]); d[m] = copy20(T0)
  obtain ⟨s8, r8, hpc8, hu8⟩ := exec_slot_addr regions 301 hpc7 (by decide) dec_389 dec_390 dec_391 (by decide)
    hc7.1 hc7.2.2.1 (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hu9⟩ := exec_slot_addr regions 304 hpc8 (by decide) dec_392 dec_393 dec_394 (by decide)
    (by rw [hu8.get_ne (by decide), hc7.1]) (by rw [hu8.get_ne (by decide), hc7.2.2.1]) (by decide) (by decide) (by decide)
  obtain ⟨s10, r10, hpc10, hu10⟩ := exec_d_addr regions hpc9 (by decide) dec_395 dec_396 dec_397 (by decide) (by decide) (by decide)
    (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hc7.1])
    (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hc7.2.2.1])
    (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hx20_7])
  obtain ⟨s11, r11, hpc11, hu11⟩ := exec_jal (regions := regions) (tgtIdx := 714) hpc10 (by decide) dec_398 (by decide)
  have hmem11_7 : ∀ a, s11.getMem a = s7.getMem a := fun a => by rw [hu11.2, hu10.2, hu9.2, hu8.2]
  have hT3_11 : readS20 s11.getMem (slotAddr s0 304) = T3 := (readS20_congr (fun _ _ => hmem11_7 _)).trans hT3_7
  have hdm_11 : readS20 s11.getMem (slotAddr s0 (288 + m)) = st.d m :=
    (readS20_congr (fun _ _ => hmem11_7 _)).trans (hD7 m (by omega))
  have hT3_lo : -(HALF20 : Int) < T3 :=
    (abs_le_pow_imp_half20 (x := T3) (e := 967) (by decide)
      (by dsimp only [T3]; rw [sq]; exact hlovb.2.2.2.2.2.2.2.2.2.2.2.1)).1
  obtain ⟨s12, rsdiv, hpc12, hregs12, hmem12, hT0_12⟩ :=
    sdiv20_spec (dstSlot := 301) (aSlot := 304) (bSlot := 288 + m)
      hv (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
      (by rw [hdm_11]; exact hlovb.2.2.1)
      (by rw [hT3_11]; exact hT3_lo)
      (by rw [hT3_11, hdm_11]; exact hdvd_T3)
      hpc11 (hu11.get_eq (by decide))
      (by rw [hu11.get_ne (by decide), hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hc7.1])
      (by rw [hu11.get_ne (by decide), hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hc7.2.2.1])
      (by rw [hu11.get_ne (by decide), hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_eq (by decide)])
      (by rw [hu11.get_ne (by decide), hu10.get_ne (by decide), hu9.get_eq (by decide)])
      (by rw [hu11.get_ne (by decide), hu10.get_eq (by decide)])
  rw [hT3_11, hdm_11] at hT0_12
  have hc12 : CoreRegs s0 k outBase inBase s12 :=
    ((((hc7.of_regUpdate hu8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_sdiv hregs12
  have hx20_12 : s12.getReg .x20 = word m := by
    rw [hregs12.2.2.2.2.2.2.1, hu11.get_ne (by decide), hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hx20_7]
  obtain ⟨s13, r13, hpc13, hu13⟩ := exec_d_addr regions hpc12 (by decide) dec_399 dec_400 dec_401 (by decide) (by decide) (by decide)
    hc12.1 hc12.2.2.1 hx20_12
  obtain ⟨s14, r14, hpc14, hu14⟩ := exec_slot_addr regions 301 hpc13 (by decide) dec_402 dec_403 dec_404 (by decide)
    (by rw [hu13.get_ne (by decide), hc12.1]) (by rw [hu13.get_ne (by decide), hc12.2.2.1]) (by decide) (by decide) (by decide)
  obtain ⟨s15, r15, hpc15, hu15⟩ := exec_jal (regions := regions) (tgtIdx := 542) hpc14 (by decide) dec_405 (by decide)
  have hdm_N : 288 + m < NUM_SLOTS := by unfold NUM_SLOTS; omega
  obtain ⟨s16, rcp, hpc16, hregs16, hmem16, _, hdm_16⟩ :=
    copy20_spec (dstSlot := 288 + m) (srcSlot := 301) hv hdm_N (by decide) (by decide) hpc15 (hu15.get_eq (by decide))
      (by rw [hu15.get_ne (by decide), hu14.get_ne (by decide), hu13.get_ne (by decide), hc12.1])
      (by rw [hu15.get_ne (by decide), hu14.get_ne (by decide), hu13.get_eq (by decide)])
      (by rw [hu15.get_ne (by decide), hu14.get_eq (by decide)])
  have hmem15_12 : ∀ a, s15.getMem a = s12.getMem a := fun a => by rw [hu15.2, hu14.2, hu13.2]
  have hdm_new : readS20 s16.getMem (slotAddr s0 (288 + m)) = T3 / st.d m :=
    hdm_16.trans ((readS20_congr (fun _ _ => hmem15_12 _)).trans hT0_12)
  have hc16 : CoreRegs s0 k outBase inBase s16 :=
    (((hc12.of_regUpdate hu13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_leaf hregs16
  have hx20_16 : s16.getReg .x20 = word m := by
    rw [hregs16.2.2.2.2.2.2.1, hu15.get_ne (by decide), hu14.get_ne (by decide), hu13.get_ne (by decide), hx20_12]
  have hmem_s7_s16 : MemOnlySlots s0 [301, 309, 311, 288 + m] s7 s16 :=
    (((MemOnlySlots.of_eq hmem11_7).trans (hmem12.subset (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp))).of_memEq hmem15_12).trans
      (MemOnlySlots.of_slot (by simp) hmem16)
  have hmat16 : StateMatchesLLL s0 k s16 st' :=
    { match_B := fun u v =>
        (hmem_s7_s16.readS20_not_mem hv.inMem (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega) (by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨by decide, by have := u.isLt; have := v.isLt; omega⟩
          · exact ⟨by decide, by have := u.isLt; have := v.isLt; omega⟩
          · exact ⟨by decide, by have := u.isLt; have := v.isLt; omega⟩
          · exact ⟨hdm_N, by have := u.isLt; have := v.isLt; omega⟩)).trans (hB7 u v)
      match_lam := fun u v hvu =>
        (hmem_s7_s16.readS20_not_mem hv.inMem (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega) (by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨by decide, by have := u.isLt; have := v.isLt; omega⟩
          · exact ⟨by decide, by have := u.isLt; have := v.isLt; omega⟩
          · exact ⟨by decide, by have := u.isLt; have := v.isLt; omega⟩
          · exact ⟨hdm_N, by have := u.isLt; have := v.isLt; omega⟩)).trans (hL7 u v hvu)
      match_d := fun l hl => by
        dsimp only [st']
        by_cases hlm : l = m
        · rw [hlm, if_pos rfl]; exact hdm_new
        · rw [if_neg hlm]
          exact (hmem_s7_s16.readS20_not_mem hv.inMem (by unfold NUM_SLOTS; omega) (by
            intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
            · exact ⟨by decide, by omega⟩
            · exact ⟨by decide, by omega⟩
            · exact ⟨by decide, by omega⟩
            · exact ⟨hdm_N, by omega⟩)).trans (hD7 l hl) }
  -- 406..409: if m = 1 then goto 137 else (x20 := m - 1; goto 137)
  obtain ⟨s17, r17, hpc17, hu17⟩ := exec_addi (regions := regions) hpc16 (by decide) dec_406
  obtain ⟨s18, r18, hpc18, hrg18, hme18⟩ := exec_beq (regions := regions) (tgtIdx := 137) hpc17 (by decide) dec_407 (by decide)
  have hx5_17 : s17.getReg .x5 = word 1 := by rw [hu17.get_eq (by decide), show s16.getReg .x0 = 0#64 from rfl]; decide
  have hx20_17 : s17.getReg .x20 = word m := by rw [hu17.get_ne (by decide), hx20_16]
  have hc18 := (hc16.of_regUpdate hu17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).of_regEq hrg18
  have hmem_s_s16 : MemOnlyScratch s0 s s16 :=
    ((((((MemOnlyScratch.of_memEq hmem2).trans hmem3).trans (MemOnlyScratch.of_memEq hu4.2)).trans hmem5).trans
      (MemOnlyScratch.of_memEq hu6.2)).trans hmem7).trans
      (MemOnlyScratch.of_slots (by
        intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · exact hdm_N) hmem_s7_s16)
  have rp_main := r1.thenDo r2 |>.thenDo rsb |>.thenDo r4 |>.thenDo rslp |>.thenDo r6 |>.thenDo rslq
    |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11 |>.thenDo rsdiv
    |>.thenDo r13 |>.thenDo r14 |>.thenDo r15 |>.thenDo rcp |>.thenDo r17 |>.thenDo r18
  by_cases hm_eq1 : m = 1
  · have hbeq : s17.getReg .x20 = s17.getReg .x5 := by rw [hx20_17, hx5_17, hm_eq1]
    rw [if_pos hbeq] at hpc18
    exact ⟨st', s18, rp_main.mono (by omega) (by omega), hpc18, hc18,
      by rw [if_pos hm_eq1, hrg18 .x20, hx20_17, hm_eq1],
      hmem_s_s16.trans (MemOnlyScratch.of_memEq (fun a => by rw [hme18, hu17.2])),
      hmat16.of_memEq (fun a => by rw [hme18, hu17.2]), hpot_shrink, hinv'⟩
  · have hbne : s17.getReg .x20 ≠ s17.getReg .x5 := by
      rw [hx20_17, hx5_17]; intro h; apply hm_eq1
      have := congrArg BitVec.toNat h
      unfold word at this; simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)] at this
      exact this
    rw [if_neg hbne] at hpc18
    obtain ⟨s19, r19, hpc19, hu19⟩ := exec_addi (regions := regions) hpc18 (by decide) dec_408
    obtain ⟨s20, r20, hpc20, hu20⟩ := exec_jal (regions := regions) (tgtIdx := 137) hpc19 (by decide) dec_409 (by decide)
    exact ⟨st', s20, (rp_main.thenDo r19 |>.thenDo r20).mono (by omega) (by omega), hpc20,
      (hc18.of_regUpdate hu19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [if_neg hm_eq1, hu20.get_ne (by decide), hu19.get_eq (by decide), hrg18 .x20, hx20_17, show (4095#12 : BitVec 12) = BitVec.ofInt 12 (-1) from rfl, word_add_sext_neg_one hm1],
      hmem_s_s16.trans (MemOnlyScratch.of_memEq (fun a => by rw [hu20.2, hu19.2, hme18, hu17.2])),
      hmat16.of_memEq (fun a => by rw [hu20.2, hu19.2, hme18, hu17.2]), hpot_shrink, hinv'⟩

end HermiteSVP.LLL12
