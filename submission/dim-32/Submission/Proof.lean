import Submission.Code

namespace HermiteSVP.Dim32

open Riscv RiscvCandidate RiscvZkvm.Rv64
set_option linter.unusedTactic false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem step_row_1_1 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 32)
    (hiw : inputLimbs p = 1) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 1)
    (B : Basis k) (input : RiscvDimensionInput p B)
    {idx st cy done outOff : Nat} {rf : RF} {m : Word → Word}
    (hidx : idx + 3 < 2 ^ 40)
    (hd0 : (image.code[idx + 0]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 0)))))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)))
    (h : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) idx st cy rf m)
    (hdone : done < k) (hoff_lt : outOff + 0 < 2048) (hoff_eq : outOff % 8 = 0)
    (hr1 : rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * done))
    (hr2 : rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 1) - outOff))
    (hr2_ge : outOff ≤ 8 * (done * 1))
    (hr4 : rf.r4 = BitVec.ofNat 64 (8 * k * 1))
    (hok : OutOk 1 1 hk B m done) :
    ∃ rf' m',
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 1 1 hk B m' (done + 1) ∧
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 3) (st + 3) (cy + 3) rf' m' := by
  have hkk : k * k * 1 ≤ 32 * 32 * 1 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hkow : k * 1 ≤ 32 * 1 := Nat.mul_le_mul (by omega) (by omega)
  have h8kow : 8 * k * 1 = 8 * (k * 1) := by ring
  have hkd : k * done * 1 ≤ k * k * 1 := Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left k (by omega))
  have h8kd : 8 * k * 1 * done = 8 * (k * done * 1) := by ring
  have hdow : done * 1 + 1 ≤ k * 1 := by have := Nat.mul_le_mul_right 1 (show done + 1 ≤ k by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hbits : riscvDimensionEntryBits p + 1 ≤ 64 * 1 := by have := entryBits_le_limbs (p := p); omega
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ (64 * 1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbi := input.2 ⟨done, hdone⟩ ⟨0, hk⟩
  have hbx_lo : -((2 : Int) ^ (64 * 1 - 1)) ≤ B ⟨done, hdone⟩ ⟨0, hk⟩ := by omega
  have hbx_hi : B ⟨done, hdone⟩ ⟨0, hk⟩ < (2 : Int) ^ (64 * 1 - 1) := by omega
  have hok_0 := hok
  have hs_0 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 1) (st + 1) (cy + 1) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 0#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * done + 8 * 0)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) h (by omega) (by simpa [Nat.add_assoc] using hd0) (by change rf.r1 + signExtend12 (0#12) = _; rw [hr1, show signExtend12 (0#12) = BitVec.ofNat 64 (8 * 0) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 0 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_0.2 done hdone 0 (by omega))) (fun r => by cases r <;> rfl)
  have hs_1 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 0)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 1 + 0))) hs_0 (by omega) (by simpa [Nat.add_assoc] using hd1) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 0)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 1 + 0)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_1 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 0) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) hok_0
  have hs_2 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 3) (st + 3) (cy + 3) { rf with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1)), r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0 } _ := reaches_rebind (step_ADD (rd := .x1) (rs1 := .x1) (rs2 := .x4) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1))) hs_1 (by omega) (by simpa [Nat.add_assoc] using hd2) (by change rf.r1 + rf.r4 = _; rw [hr1, hr4, ← BitVec.ofNat_add]; congr 1; ring)) (fun r => by cases r <;> rfl)
  suffices ∃ rf' m',
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 3) (st + 3) (cy + 3) rf' m' ∧
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 1 1 hk B m' (done + 1) by
    obtain ⟨rf', m', hre, h1, h2, h3, h4, h6, ho⟩ := this
    exact ⟨rf', m', h1, h2, h3, h4, h6, ho, hre⟩
  refine ⟨_, _, hs_2, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨fun j hj hjk l hl => ?_, hok_1.2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact hok_1.1 j hlt hjk l hl
  · have hne_l (a b : Nat) (ha : a < 1) (hb : b < 1) (hab : a ≠ b) :
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (j * 1 + a)) ≠
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (j * 1 + b)) :=
      bv_ne_of_lt (by unfold DIMENSION_INPUT_BASE; omega) (by unfold DIMENSION_INPUT_BASE; omega) (by omega)
    interval_cases l
    · simp only [↓reduceIte]; rfl

theorem top_fast_loop {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 32)
    (hiw : inputLimbs p = 1) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 1)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    ∀ q done rem st cy rf m,
      done + rem = k → rem = 8 * q + rem % 8 → 0 < q →
      rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * done) →
      rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 1)) →
      rf.r3 = BitVec.ofNat 64 rem →
      rf.r4 = BitVec.ofNat 64 (8 * k * 1) →
      rf.r6 = 8#64 →
      OutOk 1 1 hk B m done →
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 8 st cy rf m →
      ∃ rf' m',
        rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 8 * q)) ∧
        rf'.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * ((done + 8 * q) * 1)) ∧
        rf'.r3 = BitVec.ofNat 64 (rem % 8) ∧
        rf'.r4 = BitVec.ofNat 64 (8 * k * 1) ∧
        OutOk 1 1 hk B m' (done + 8 * q) ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 35 (st + 27 * q) (cy + 27 * q) rf' m' := by
  intro q; induction q with
  | zero => intro _ _ _ _ _ _ _ _ hq; omega
  | succ q ih =>
    intro done rem st cy rf m hsum hrem _ hr1 hr2 hr3 hr4 hr6 hok h
    obtain ⟨rf_0, m_0, r1_0, r2_0, r3_0, r4_0, r6_0, ok_0, hu_0⟩ := step_row_1_1 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_8 dec_9 dec_10 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    obtain ⟨rf_1, m_1, r1_1, r2_1, r3_1, r4_1, r6_1, ok_1, hu_1⟩ := step_row_1_1 hk hkp hpn hiw how B input (outOff := 8) (by decide) dec_11 dec_12 dec_13 hu_0 (by omega) (by omega) (by omega) r1_0 (by rw [r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_0, hr4]) ok_0
    obtain ⟨rf_2, m_2, r1_2, r2_2, r3_2, r4_2, r6_2, ok_2, hu_2⟩ := step_row_1_1 hk hkp hpn hiw how B input (outOff := 16) (by decide) dec_14 dec_15 dec_16 hu_1 (by omega) (by omega) (by omega) r1_1 (by rw [r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_1, r4_0, hr4]) ok_1
    obtain ⟨rf_3, m_3, r1_3, r2_3, r3_3, r4_3, r6_3, ok_3, hu_3⟩ := step_row_1_1 hk hkp hpn hiw how B input (outOff := 24) (by decide) dec_17 dec_18 dec_19 hu_2 (by omega) (by omega) (by omega) r1_2 (by rw [r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_2, r4_1, r4_0, hr4]) ok_2
    obtain ⟨rf_4, m_4, r1_4, r2_4, r3_4, r4_4, r6_4, ok_4, hu_4⟩ := step_row_1_1 hk hkp hpn hiw how B input (outOff := 32) (by decide) dec_20 dec_21 dec_22 hu_3 (by omega) (by omega) (by omega) r1_3 (by rw [r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_3, r4_2, r4_1, r4_0, hr4]) ok_3
    obtain ⟨rf_5, m_5, r1_5, r2_5, r3_5, r4_5, r6_5, ok_5, hu_5⟩ := step_row_1_1 hk hkp hpn hiw how B input (outOff := 40) (by decide) dec_23 dec_24 dec_25 hu_4 (by omega) (by omega) (by omega) r1_4 (by rw [r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_4
    obtain ⟨rf_6, m_6, r1_6, r2_6, r3_6, r4_6, r6_6, ok_6, hu_6⟩ := step_row_1_1 hk hkp hpn hiw how B input (outOff := 48) (by decide) dec_26 dec_27 dec_28 hu_5 (by omega) (by omega) (by omega) r1_5 (by rw [r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_5
    obtain ⟨rf_7, m_7, r1_7, r2_7, r3_7, r4_7, r6_7, ok_7, hu_7⟩ := step_row_1_1 hk hkp hpn hiw how B input (outOff := 56) (by decide) dec_29 dec_30 dec_31 hu_6 (by omega) (by omega) (by omega) r1_6 (by rw [r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_6
    have hr2_f : rf_7.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 1)) := by rw [r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]
    have hr3_f : rf_7.r3 = BitVec.ofNat 64 rem := by rw [r3_7, r3_6, r3_5, r3_4, r3_3, r3_2, r3_1, r3_0, hr3]
    have hr4_f : rf_7.r4 = BitVec.ofNat 64 (8 * k * 1) := by rw [r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]
    have hr6_f : rf_7.r6 = 8#64 := by rw [r6_7, r6_6, r6_5, r6_4, r6_3, r6_2, r6_1, r6_0, hr6]
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 64#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * ((done + 8) * 1))) hu_7 (by decide) dec_32 (by change rf_7.r2 + signExtend12 (64#12) = _; rw [hr2_f, show signExtend12 (64#12) = BitVec.ofNat 64 64 by decide, ← BitVec.ofNat_add]; try (congr 1; try omega))
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4088#12) (v := BitVec.ofNat 64 (rem - 8)) had2 (by decide) dec_33 (by change rf_7.r3 + signExtend12 (4088#12) = _; rw [hr3_f, signExtend12_negU]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf_7 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * ((done + 8) * 1)), r3 := BitVec.ofNat 64 (rem - 8) }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 34 (st + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 1 + 1) (cy + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 1 + 1) rf_f m_7 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases q with
    | zero =>
      have hlt : BitVec.ult (BitVec.ofNat 64 (rem - 8)) (8#64) = true := by simp [BitVec.ult, BitVec.toNat_ofNat]; omega
      have hbr := step_BGEU_not_taken (rs1 := .x3) (rs2 := .x6) had3' (by decide) dec_34 (by change BitVec.ult _ rf_7.r6 = true; rw [hr6_f]; exact hlt)
      refine ⟨rf_f, m_7, ?_, ?_, ?_, hr4_f, ?_, ?_⟩
      · change rf_7.r1 = _; rw [r1_7]; try (congr 1; try ring)
      · change BitVec.ofNat 64 _ = _; try (congr 1; try ring)
      · change BitVec.ofNat 64 (rem - 8) = _; try (congr 1; try omega)
      · exact outOk_congr (by omega) ok_7
      · rw [show st + 27 * (0 + 1) = st + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 1 + 1 + 1 by omega, show cy + 27 * (0 + 1) = cy + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 1 + 1 + 1 by omega]; exact hbr
    | succ q' =>
      have hge : ¬ BitVec.ult (BitVec.ofNat 64 (rem - 8)) (8#64) = true := by simp [BitVec.ult, BitVec.toNat_ofNat]; omega
      have hbr := step_BGEU_taken (rs1 := .x3) (rs2 := .x6) (target := 8) had3' (by decide) dec_34 (by change ¬ BitVec.ult _ rf_7.r6 = true; rw [hr6_f]; exact hge) (by decide)
      obtain ⟨rf', m', o1, o2, o3, o4, ook, hfin⟩ := ih (done + 8) (rem - 8) _ _ rf_f m_7 (by omega) (by omega) (by omega) (by change rf_7.r1 = _; rw [r1_7]; try (congr 1; try ring)) rfl rfl hr4_f hr6_f (outOk_congr (by omega) ok_7) hbr
      refine ⟨rf', m', ?_, ?_, ?_, o4, ?_, ?_⟩
      · rw [o1]; try (congr 1; try ring)
      · rw [o2]; try (congr 1; try ring)
      · rw [o3]; try (congr 1; try omega)
      · exact outOk_congr (by omega) ook
      · rw [show st + 27 * (q' + 1 + 1) = st + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 1 + 1 + 1 + 27 * (q' + 1) by omega, show cy + 27 * (q' + 1 + 1) = cy + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 1 + 1 + 1 + 27 * (q' + 1) by omega]; exact hfin

theorem loop_reg_0 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 32)
    (hiw : inputLimbs p = 1) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 1)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    ∀ rem done st cy rf m,
      done + rem = k → 0 < rem →
      rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * done) →
      rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 1)) →
      rf.r3 = BitVec.ofNat 64 rem →
      rf.r4 = BitVec.ofNat 64 (8 * k * 1) →
      OutOk 1 1 hk B m done →
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 36 st cy rf m →
      ∃ rf' m', OutOk 1 1 hk B m' k ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 42 (st + 6 * rem) (cy + 6 * rem) rf' m' := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ r ih =>
    intro done st cy rf m hsum _ hr1 hr2 hr3 hr4 hok h
    obtain ⟨rf0, m0, r1_0, r2_0, r3_0, r4_0, _, ok0, h0⟩ := step_row_1_1 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_36 dec_37 dec_38 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 8#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * ((done + 1) * 1))) h0 (by decide) dec_39 (by change rf0.r2 + signExtend12 (8#12) = _; rw [r2_0, hr2, show signExtend12 (8#12) = BitVec.ofNat 64 8 by decide, ← BitVec.ofNat_add]; try (congr 1; try omega))
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4095#12) (v := BitVec.ofNat 64 r) had2 (by decide) dec_40 (by change rf0.r3 + signExtend12 (4095#12) = _; rw [r3_0, hr3, signExtend12_neg1]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf0 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * ((done + 1) * 1)), r3 := BitVec.ofNat 64 r }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 41 (st + 3 + 1 + 1) (cy + 3 + 1 + 1) rf_f m0 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases r with
    | zero =>
      have hbr := step_BNE_not_taken (rs1 := .x3) (rs2 := .x0) had3' (by decide) dec_41 rfl
      refine ⟨rf_f, m0, ?_, ?_⟩
      · exact outOk_congr (by omega) ok0
      · rw [show st + 6 * (0 + 1) = st + 3 + 1 + 1 + 1 by omega, show cy + 6 * (0 + 1) = cy + 3 + 1 + 1 + 1 by omega]; exact hbr
    | succ r' =>
      have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbr := step_BNE_taken (rs1 := .x3) (rs2 := .x0) (target := 36) had3' (by decide) dec_41 hne (by decide)
      obtain ⟨rf', m', ook, hfin⟩ := ih (done + 1) _ _ rf_f m0 (by omega) (by omega) r1_0 rfl rfl (r4_0.trans hr4) ok0 hbr
      refine ⟨rf', m', ook, ?_⟩
      rw [show st + 6 * (r' + 1 + 1) = st + 3 + 1 + 1 + 1 + 6 * (r' + 1) by omega, show cy + 6 * (r' + 1 + 1) = cy + 3 + 1 + 1 + 1 + 6 * (r' + 1) by omega]; exact hfin

theorem run_all {p k : Nat} (hp0 : 0 < p) (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 32)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    let res := execute image W_CLAIM (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN)
                 (some (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN))
    res.exit = .success ∧
      HermiteShortVector GAMMA_NUM GAMMA_DEN B (riscvDimensionOutput p k GAMMA_NUM GAMMA_DEN res.state) ∧
      res.cycles ≤ W_CLAIM := by
  let s0 := riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN
  let reg := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
  have h10 : s0.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := rfl
  have h11 : s0.getReg .x11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) := by
    change BitVec.ofNat 64 (riscvDimensionOutputBase p k) = _
    unfold riscvDimensionOutputBase inputBytes; congr 1
  have h12 : s0.getReg .x12 = BitVec.ofNat 64 k := rfl
  have h13 : s0.getReg .x13 = BitVec.ofNat 64 (inputLimbs p) := rfl
  have h14 : s0.getReg .x14 = BitVec.ofNat 64 (outputLimbs p GAMMA_NUM GAMMA_DEN) := rfl
  have hiw_le := inputLimbs_le_max hpn; have how_le := outputLimbs_le_max hpn
  have h0_ex : ∃ rf0 : RF, rf0.r10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE ∧ rf0.r11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) ∧ rf0.r12 = BitVec.ofNat 64 k ∧ rf0.r13 = BitVec.ofNat 64 (inputLimbs p) ∧ rf0.r14 = BitVec.ofNat 64 (outputLimbs p GAMMA_NUM GAMMA_DEN) ∧ Reaches reg image s0 0 0 0 rf0 s0.getMem :=
    ⟨RF.ofState s0, h10, h11, h12, h13, h14, reaches_init reg image s0 rfl⟩
  obtain ⟨rf0, hr10, hr11, hr12, hr13, hr14, h0⟩ := h0_ex
  have h1 : Reaches reg image s0 1 1 1 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) } s0.getMem := reaches_rebind (step_ADDI (rd := .x1) (rs1 := .x10) (imm := 8#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8)) h0 (by decide) dec_0 (by change rf0.r10 + signExtend12 8#12 = _; rw [hr10, show signExtend12 8#12 = 8#64 by decide, ← BitVec.ofNat_add])) (fun r => by cases r <;> rfl)
  have h2 : Reaches reg image s0 2 2 2 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) } s0.getMem := reaches_rebind (step_ADDI (rd := .x2) (rs1 := .x11) (imm := 0#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p))) h1 (by decide) dec_1 (by change rf0.r11 + 0#64 = _; rw [hr11, BitVec.add_zero])) (fun r => by cases r <;> rfl)
  have h3 : Reaches reg image s0 3 3 3 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k } s0.getMem := reaches_rebind (step_ADDI (rd := .x3) (rs1 := .x12) (imm := 0#12) (v := BitVec.ofNat 64 k) h2 (by decide) dec_2 (by change rf0.r12 + 0#64 = _; rw [hr12, BitVec.add_zero])) (fun r => by cases r <;> rfl)
  have h4 : Reaches reg image s0 4 4 5 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (k * inputLimbs p) } s0.getMem := reaches_rebind (step_MUL (rd := .x4) (rs1 := .x12) (rs2 := .x13) (v := BitVec.ofNat 64 (k * inputLimbs p)) h3 (by decide) dec_3 (by change rf0.r12 * rf0.r13 = _; rw [hr12, hr13, ← BitVec.ofNat_mul])) (fun r => by cases r <;> rfl)
  have h5 : Reaches reg image s0 5 5 6 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p) } s0.getMem := reaches_rebind (step_SLLI (rd := .x4) (rs1 := .x4) (shamt := 3#6) (v := BitVec.ofNat 64 (8 * k * inputLimbs p)) h4 (by decide) dec_4 (by change BitVec.ofNat 64 (k * inputLimbs p) <<< 3 = BitVec.ofNat 64 (8 * k * inputLimbs p); have hki : k * inputLimbs p ≤ 32 * 1 := Nat.mul_le_mul (by omega) hiw_le; exact (bv_slli3 (x := k * inputLimbs p) (by omega)).trans (by congr 1; ring))) (fun r => by cases r <;> rfl)
  have h6 : Reaches reg image s0 6 6 7 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) } s0.getMem := reaches_rebind (step_ADD (rd := .x9) (rs1 := .x13) (rs2 := .x14) (v := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN)) h5 (by decide) dec_5 (by change rf0.r13 + rf0.r14 = _; rw [hr13, hr14, ← BitVec.ofNat_add])) (fun r => by cases r <;> rfl)
  obtain ⟨hiw, how⟩ := regime_0_limbs (p := p) (by omega) (by omega)
  have hok0 := outOk_init (ow := 1) hk hkp hpn hiw B
  have hu_set : Reaches reg image s0 7 7 8 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r6 := 8#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x6) (rs1 := .x0) (imm := 8#12) (v := 8#64) h6 (by decide) dec_6 rfl) (fun r => by cases r <;> rfl)
  by_cases hltU : k < 8
  · have hult : BitVec.ult (BitVec.ofNat 64 k) (8#64) = true := by simp [BitVec.ult, BitVec.toNat_ofNat]; omega
    have hblt := step_BLTU_taken (rs1 := .x3) (rs2 := .x6) (target := 35) hu_set (by decide) dec_7 hult (by decide)
    have hne0 : BitVec.ofNat 64 k ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
    have hbeq := step_BEQ_not_taken (rs1 := .x3) (rs2 := .x0) hblt (by decide) dec_35 hne0
    obtain ⟨rf', m', ook, hfin⟩ := loop_reg_0 hk hkp hpn hiw how B input k 0 _ _ _ _ (by omega) hk (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) hok0 hbeq
    exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hfin
  · have hgeU : ¬ BitVec.ult (BitVec.ofNat 64 k) (8#64) = true := by simp [BitVec.ult, BitVec.toNat_ofNat]; omega
    have hblt := step_BLTU_not_taken (rs1 := .x3) (rs2 := .x6) hu_set (by decide) dec_7 hgeU
    obtain ⟨rf1, m1, r1_1, r2_1, r3_1, r4_1, ok1, ht⟩ := top_fast_loop hk hkp hpn hiw how B input (k / 8) 0 k _ _ _ _ (by omega) (by omega) (by omega) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) rfl hok0 hblt
    by_cases hrem : k % 8 = 0
    · have hbeq := step_BEQ_taken (rs1 := .x3) (rs2 := .x0) (target := 42) ht (by decide) dec_35 (by change rf1.r3 = 0#64; rw [r3_1, hrem]) (by decide)
      have ook : OutOk 1 1 hk B m1 k := outOk_congr (by omega) ok1
      exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hbeq
    · have hne0 : rf1.r3 ≠ 0#64 := by rw [r3_1]; exact bv_ne_of_lt (by omega) (by decide) hrem
      have hbeq := step_BEQ_not_taken (rs1 := .x3) (rs2 := .x0) ht (by decide) dec_35 hne0
      obtain ⟨rf2, m2, ook, hfin⟩ := loop_reg_0 hk hkp hpn hiw how B input (k % 8) (0 + 8 * (k / 8)) _ _ rf1 m1 (by omega) (by omega) r1_1 r2_1 r3_1 r4_1 ok1 hbeq
      exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hfin

end HermiteSVP.Dim32
