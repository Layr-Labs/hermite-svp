import Submission.Code

namespace HermiteSVP.Dim300

open Riscv RiscvCandidate RiscvZkvm.Rv64
set_option linter.unusedTactic false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem step_row_1_2 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 300)
    (hiw : inputLimbs p = 1) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 2)
    (B : Basis k) (input : RiscvDimensionInput p B)
    {idx st cy done outOff : Nat} {rf : RF} {m : Word → Word}
    (hidx : idx + 5 < 2 ^ 40)
    (hd0 : (image.code[idx + 0]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 0)))))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 63#6)))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 8)))))
    (hd4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)))
    (h : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) idx st cy rf m)
    (hdone : done < k) (hoff_lt : outOff + 8 < 2048) (hoff_eq : outOff % 8 = 0)
    (hr1 : rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * done))
    (hr2 : rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 2) - outOff))
    (hr2_ge : outOff ≤ 8 * (done * 2))
    (hr4 : rf.r4 = BitVec.ofNat 64 (8 * k * 1))
    (hok : OutOk 1 2 hk B m done) :
    ∃ rf' m',
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 1 2 hk B m' (done + 1) ∧
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 5) (st + 5) (cy + 5) rf' m' := by
  have hkk : k * k * 1 ≤ 300 * 300 * 2 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hkow : k * 2 ≤ 300 * 4 := Nat.mul_le_mul (by omega) (by omega)
  have h8kow : 8 * k * 2 = 8 * (k * 2) := by ring
  have hkd : k * done * 1 ≤ k * k * 1 := Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left k (by omega))
  have h8kd : 8 * k * 1 * done = 8 * (k * done * 1) := by ring
  have hdow : done * 2 + 2 ≤ k * 2 := by have := Nat.mul_le_mul_right 2 (show done + 1 ≤ k by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hbits : riscvDimensionEntryBits p + 1 ≤ 64 * 1 := by have := entryBits_le_limbs (p := p); omega
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ (64 * 1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbi := input.2 ⟨done, hdone⟩ ⟨0, hk⟩
  have hbx_lo : -((2 : Int) ^ (64 * 1 - 1)) ≤ B ⟨done, hdone⟩ ⟨0, hk⟩ := by omega
  have hbx_hi : B ⟨done, hdone⟩ ⟨0, hk⟩ < (2 : Int) ^ (64 * 1 - 1) := by omega
  have hok_0 := hok
  have hs_0 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 1) (st + 1) (cy + 1) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 0#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * done + 8 * 0)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) h (by omega) (by simpa [Nat.add_assoc] using hd0) (by change rf.r1 + signExtend12 (0#12) = _; rw [hr1, show signExtend12 (0#12) = BitVec.ofNat 64 (8 * 0) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 0 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_0.2 done hdone 0 (by omega))) (fun r => by cases r <;> rfl)
  have hs_1 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 0)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 2 + 0))) hs_0 (by omega) (by simpa [Nat.add_assoc] using hd1) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 0)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 2 + 0)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_1 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 0) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) hok_0
  have hs_2 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 3) (st + 3) (cy + 3) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63 } _ := reaches_rebind (step_SRAI (rd := .x8) (rs1 := .x7) (shamt := 63#6) (v := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63) hs_1 (by omega) (by simpa [Nat.add_assoc] using hd2) rfl) (fun r => by cases r <;> rfl)
  have hs_3 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 8)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 2 + 1))) hs_2 (by omega) (by simpa [Nat.add_assoc] using hd3) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 8)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 2 + 1)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_2 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 1) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63) hok_1
  have hs_4 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 5) (st + 5) (cy + 5) { rf with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1)), r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63 } _ := reaches_rebind (step_ADD (rd := .x1) (rs1 := .x1) (rs2 := .x4) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1))) hs_3 (by omega) (by simpa [Nat.add_assoc] using hd4) (by change rf.r1 + rf.r4 = _; rw [hr1, hr4, ← BitVec.ofNat_add]; congr 1; ring)) (fun r => by cases r <;> rfl)
  suffices ∃ rf' m',
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 5) (st + 5) (cy + 5) rf' m' ∧
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 1 2 hk B m' (done + 1) by
    obtain ⟨rf', m', hre, h1, h2, h3, h4, h6, ho⟩ := this
    exact ⟨rf', m', h1, h2, h3, h4, h6, ho, hre⟩
  refine ⟨_, _, hs_4, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨fun j hj hjk l hl => ?_, hok_2.2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact hok_2.1 j hlt hjk l hl
  · have hne_l (a b : Nat) (ha : a < 2) (hb : b < 2) (hab : a ≠ b) :
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (j * 2 + a)) ≠
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (j * 2 + b)) :=
      bv_ne_of_lt (by unfold DIMENSION_INPUT_BASE; omega) (by unfold DIMENSION_INPUT_BASE; omega) (by omega)
    interval_cases l
    · simp only [hne_l 0 1 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 1) (l := 1) (by omega) (by omega) hbx_lo hbx_hi

theorem step_row_1_3 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 300)
    (hiw : inputLimbs p = 1) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 3)
    (B : Basis k) (input : RiscvDimensionInput p B)
    {idx st cy done outOff : Nat} {rf : RF} {m : Word → Word}
    (hidx : idx + 6 < 2 ^ 40)
    (hd0 : (image.code[idx + 0]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 0)))))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 63#6)))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 8)))))
    (hd4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 16)))))
    (hd5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)))
    (h : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) idx st cy rf m)
    (hdone : done < k) (hoff_lt : outOff + 16 < 2048) (hoff_eq : outOff % 8 = 0)
    (hr1 : rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * done))
    (hr2 : rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 3) - outOff))
    (hr2_ge : outOff ≤ 8 * (done * 3))
    (hr4 : rf.r4 = BitVec.ofNat 64 (8 * k * 1))
    (hok : OutOk 1 3 hk B m done) :
    ∃ rf' m',
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 1 3 hk B m' (done + 1) ∧
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 6) (st + 6) (cy + 6) rf' m' := by
  have hkk : k * k * 1 ≤ 300 * 300 * 2 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hkow : k * 3 ≤ 300 * 4 := Nat.mul_le_mul (by omega) (by omega)
  have h8kow : 8 * k * 3 = 8 * (k * 3) := by ring
  have hkd : k * done * 1 ≤ k * k * 1 := Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left k (by omega))
  have h8kd : 8 * k * 1 * done = 8 * (k * done * 1) := by ring
  have hdow : done * 3 + 3 ≤ k * 3 := by have := Nat.mul_le_mul_right 3 (show done + 1 ≤ k by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hbits : riscvDimensionEntryBits p + 1 ≤ 64 * 1 := by have := entryBits_le_limbs (p := p); omega
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ (64 * 1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbi := input.2 ⟨done, hdone⟩ ⟨0, hk⟩
  have hbx_lo : -((2 : Int) ^ (64 * 1 - 1)) ≤ B ⟨done, hdone⟩ ⟨0, hk⟩ := by omega
  have hbx_hi : B ⟨done, hdone⟩ ⟨0, hk⟩ < (2 : Int) ^ (64 * 1 - 1) := by omega
  have hok_0 := hok
  have hs_0 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 1) (st + 1) (cy + 1) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 0#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * done + 8 * 0)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) h (by omega) (by simpa [Nat.add_assoc] using hd0) (by change rf.r1 + signExtend12 (0#12) = _; rw [hr1, show signExtend12 (0#12) = BitVec.ofNat 64 (8 * 0) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 0 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_0.2 done hdone 0 (by omega))) (fun r => by cases r <;> rfl)
  have hs_1 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 0)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 3 + 0))) hs_0 (by omega) (by simpa [Nat.add_assoc] using hd1) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 0)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 3 + 0)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_1 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 0) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) hok_0
  have hs_2 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 3) (st + 3) (cy + 3) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63 } _ := reaches_rebind (step_SRAI (rd := .x8) (rs1 := .x7) (shamt := 63#6) (v := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63) hs_1 (by omega) (by simpa [Nat.add_assoc] using hd2) rfl) (fun r => by cases r <;> rfl)
  have hs_3 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 8)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 3 + 1))) hs_2 (by omega) (by simpa [Nat.add_assoc] using hd3) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 8)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 3 + 1)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_2 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 1) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63) hok_1
  have hs_4 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 16)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 3 + 2))) hs_3 (by omega) (by simpa [Nat.add_assoc] using hd4) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 16)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 3 + 2)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_3 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 2) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63) hok_2
  have hs_5 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 6) (st + 6) (cy + 6) { rf with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1)), r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63 } _ := reaches_rebind (step_ADD (rd := .x1) (rs1 := .x1) (rs2 := .x4) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1))) hs_4 (by omega) (by simpa [Nat.add_assoc] using hd5) (by change rf.r1 + rf.r4 = _; rw [hr1, hr4, ← BitVec.ofNat_add]; congr 1; ring)) (fun r => by cases r <;> rfl)
  suffices ∃ rf' m',
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 6) (st + 6) (cy + 6) rf' m' ∧
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 1 3 hk B m' (done + 1) by
    obtain ⟨rf', m', hre, h1, h2, h3, h4, h6, ho⟩ := this
    exact ⟨rf', m', h1, h2, h3, h4, h6, ho, hre⟩
  refine ⟨_, _, hs_5, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨fun j hj hjk l hl => ?_, hok_3.2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact hok_3.1 j hlt hjk l hl
  · have hne_l (a b : Nat) (ha : a < 3) (hb : b < 3) (hab : a ≠ b) :
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (j * 3 + a)) ≠
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (j * 3 + b)) :=
      bv_ne_of_lt (by unfold DIMENSION_INPUT_BASE; omega) (by unfold DIMENSION_INPUT_BASE; omega) (by omega)
    interval_cases l
    · simp only [hne_l 0 2 (by omega) (by omega) (by decide), hne_l 0 1 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 1 2 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 1) (l := 1) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 1) (l := 2) (by omega) (by omega) hbx_lo hbx_hi

theorem step_row_2_3 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 300)
    (hiw : inputLimbs p = 2) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 3)
    (B : Basis k) (input : RiscvDimensionInput p B)
    {idx st cy done outOff : Nat} {rf : RF} {m : Word → Word}
    (hidx : idx + 7 < 2 ^ 40)
    (hd0 : (image.code[idx + 0]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 0)))))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (8#12))))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 8)))))
    (hd4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 63#6)))
    (hd5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 16)))))
    (hd6 : (image.code[idx + 6]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)))
    (h : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) idx st cy rf m)
    (hdone : done < k) (hoff_lt : outOff + 16 < 2048) (hoff_eq : outOff % 8 = 0)
    (hr1 : rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * done))
    (hr2 : rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 3) - outOff))
    (hr2_ge : outOff ≤ 8 * (done * 3))
    (hr4 : rf.r4 = BitVec.ofNat 64 (8 * k * 2))
    (hok : OutOk 2 3 hk B m done) :
    ∃ rf' m',
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 2 3 hk B m' (done + 1) ∧
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 7) (st + 7) (cy + 7) rf' m' := by
  have hkk : k * k * 2 ≤ 300 * 300 * 2 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hkow : k * 3 ≤ 300 * 4 := Nat.mul_le_mul (by omega) (by omega)
  have h8kow : 8 * k * 3 = 8 * (k * 3) := by ring
  have hkd : k * done * 2 ≤ k * k * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left k (by omega))
  have h8kd : 8 * k * 2 * done = 8 * (k * done * 2) := by ring
  have hdow : done * 3 + 3 ≤ k * 3 := by have := Nat.mul_le_mul_right 3 (show done + 1 ≤ k by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hbits : riscvDimensionEntryBits p + 1 ≤ 64 * 2 := by have := entryBits_le_limbs (p := p); omega
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ (64 * 2 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbi := input.2 ⟨done, hdone⟩ ⟨0, hk⟩
  have hbx_lo : -((2 : Int) ^ (64 * 2 - 1)) ≤ B ⟨done, hdone⟩ ⟨0, hk⟩ := by omega
  have hbx_hi : B ⟨done, hdone⟩ ⟨0, hk⟩ < (2 : Int) ^ (64 * 2 - 1) := by omega
  have hok_0 := hok
  have hs_0 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 1) (st + 1) (cy + 1) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 0#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * done + 8 * 0)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) h (by omega) (by simpa [Nat.add_assoc] using hd0) (by change rf.r1 + signExtend12 (0#12) = _; rw [hr1, show signExtend12 (0#12) = BitVec.ofNat 64 (8 * 0) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 0 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_0.2 done hdone 0 (by omega))) (fun r => by cases r <;> rfl)
  have hs_1 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 0)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 3 + 0))) hs_0 (by omega) (by simpa [Nat.add_assoc] using hd1) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 0)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 3 + 0)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_1 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 0) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) hok_0
  have hs_2 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 3) (st + 3) (cy + 3) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * done + 8 * 1)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) hs_1 (by omega) (by simpa [Nat.add_assoc] using hd2) (by change rf.r1 + signExtend12 (8#12) = _; rw [hr1, show signExtend12 (8#12) = BitVec.ofNat 64 (8 * 1) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 1 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_1.2 done hdone 1 (by omega))) (fun r => by cases r <;> rfl)
  have hs_3 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 8)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 3 + 1))) hs_2 (by omega) (by simpa [Nat.add_assoc] using hd3) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 8)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 3 + 1)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_2 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 1) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) hok_1
  have hs_4 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 5) (st + 5) (cy + 5) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63 } _ := reaches_rebind (step_SRAI (rd := .x8) (rs1 := .x7) (shamt := 63#6) (v := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63) hs_3 (by omega) (by simpa [Nat.add_assoc] using hd4) rfl) (fun r => by cases r <;> rfl)
  have hs_5 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 16)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 3 + 2))) hs_4 (by omega) (by simpa [Nat.add_assoc] using hd5) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 16)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 3 + 2)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_3 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 2) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63) hok_2
  have hs_6 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 7) (st + 7) (cy + 7) { rf with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * (done + 1)), r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63 } _ := reaches_rebind (step_ADD (rd := .x1) (rs1 := .x1) (rs2 := .x4) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * (done + 1))) hs_5 (by omega) (by simpa [Nat.add_assoc] using hd6) (by change rf.r1 + rf.r4 = _; rw [hr1, hr4, ← BitVec.ofNat_add]; congr 1; ring)) (fun r => by cases r <;> rfl)
  suffices ∃ rf' m',
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 7) (st + 7) (cy + 7) rf' m' ∧
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 2 3 hk B m' (done + 1) by
    obtain ⟨rf', m', hre, h1, h2, h3, h4, h6, ho⟩ := this
    exact ⟨rf', m', h1, h2, h3, h4, h6, ho, hre⟩
  refine ⟨_, _, hs_6, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨fun j hj hjk l hl => ?_, hok_3.2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact hok_3.1 j hlt hjk l hl
  · have hne_l (a b : Nat) (ha : a < 3) (hb : b < 3) (hab : a ≠ b) :
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (j * 3 + a)) ≠
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (j * 3 + b)) :=
      bv_ne_of_lt (by unfold DIMENSION_INPUT_BASE; omega) (by unfold DIMENSION_INPUT_BASE; omega) (by omega)
    interval_cases l
    · simp only [hne_l 0 2 (by omega) (by omega) (by decide), hne_l 0 1 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 1 2 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 2) (l := 2) (by omega) (by omega) hbx_lo hbx_hi

theorem step_row_2_4 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 300)
    (hiw : inputLimbs p = 2) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 4)
    (B : Basis k) (input : RiscvDimensionInput p B)
    {idx st cy done outOff : Nat} {rf : RF} {m : Word → Word}
    (hidx : idx + 8 < 2 ^ 40)
    (hd0 : (image.code[idx + 0]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 0)))))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (8#12))))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 8)))))
    (hd4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 63#6)))
    (hd5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 16)))))
    (hd6 : (image.code[idx + 6]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 24)))))
    (hd7 : (image.code[idx + 7]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)))
    (h : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) idx st cy rf m)
    (hdone : done < k) (hoff_lt : outOff + 24 < 2048) (hoff_eq : outOff % 8 = 0)
    (hr1 : rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * done))
    (hr2 : rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 4) - outOff))
    (hr2_ge : outOff ≤ 8 * (done * 4))
    (hr4 : rf.r4 = BitVec.ofNat 64 (8 * k * 2))
    (hok : OutOk 2 4 hk B m done) :
    ∃ rf' m',
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 2 4 hk B m' (done + 1) ∧
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 8) (st + 8) (cy + 8) rf' m' := by
  have hkk : k * k * 2 ≤ 300 * 300 * 2 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hkow : k * 4 ≤ 300 * 4 := Nat.mul_le_mul (by omega) (by omega)
  have h8kow : 8 * k * 4 = 8 * (k * 4) := by ring
  have hkd : k * done * 2 ≤ k * k * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left k (by omega))
  have h8kd : 8 * k * 2 * done = 8 * (k * done * 2) := by ring
  have hdow : done * 4 + 4 ≤ k * 4 := by have := Nat.mul_le_mul_right 4 (show done + 1 ≤ k by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hbits : riscvDimensionEntryBits p + 1 ≤ 64 * 2 := by have := entryBits_le_limbs (p := p); omega
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ (64 * 2 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbi := input.2 ⟨done, hdone⟩ ⟨0, hk⟩
  have hbx_lo : -((2 : Int) ^ (64 * 2 - 1)) ≤ B ⟨done, hdone⟩ ⟨0, hk⟩ := by omega
  have hbx_hi : B ⟨done, hdone⟩ ⟨0, hk⟩ < (2 : Int) ^ (64 * 2 - 1) := by omega
  have hok_0 := hok
  have hs_0 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 1) (st + 1) (cy + 1) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 0#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * done + 8 * 0)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) h (by omega) (by simpa [Nat.add_assoc] using hd0) (by change rf.r1 + signExtend12 (0#12) = _; rw [hr1, show signExtend12 (0#12) = BitVec.ofNat 64 (8 * 0) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 0 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_0.2 done hdone 0 (by omega))) (fun r => by cases r <;> rfl)
  have hs_1 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 0)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 4 + 0))) hs_0 (by omega) (by simpa [Nat.add_assoc] using hd1) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 0)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 4 + 0)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_1 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 0) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) hok_0
  have hs_2 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 3) (st + 3) (cy + 3) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * done + 8 * 1)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) hs_1 (by omega) (by simpa [Nat.add_assoc] using hd2) (by change rf.r1 + signExtend12 (8#12) = _; rw [hr1, show signExtend12 (8#12) = BitVec.ofNat 64 (8 * 1) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 1 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_1.2 done hdone 1 (by omega))) (fun r => by cases r <;> rfl)
  have hs_3 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 8)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 4 + 1))) hs_2 (by omega) (by simpa [Nat.add_assoc] using hd3) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 8)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 4 + 1)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_2 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 1) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) hok_1
  have hs_4 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 5) (st + 5) (cy + 5) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63 } _ := reaches_rebind (step_SRAI (rd := .x8) (rs1 := .x7) (shamt := 63#6) (v := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63) hs_3 (by omega) (by simpa [Nat.add_assoc] using hd4) rfl) (fun r => by cases r <;> rfl)
  have hs_5 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 16)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 4 + 2))) hs_4 (by omega) (by simpa [Nat.add_assoc] using hd5) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 16)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 4 + 2)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_3 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 2) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63) hok_2
  have hs_6 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 24)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 4 + 3))) hs_5 (by omega) (by simpa [Nat.add_assoc] using hd6) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 24)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 4 + 3)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_4 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 3) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63) hok_3
  have hs_7 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 8) (st + 8) (cy + 8) { rf with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * (done + 1)), r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63 } _ := reaches_rebind (step_ADD (rd := .x1) (rs1 := .x1) (rs2 := .x4) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * (done + 1))) hs_6 (by omega) (by simpa [Nat.add_assoc] using hd7) (by change rf.r1 + rf.r4 = _; rw [hr1, hr4, ← BitVec.ofNat_add]; congr 1; ring)) (fun r => by cases r <;> rfl)
  suffices ∃ rf' m',
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 8) (st + 8) (cy + 8) rf' m' ∧
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 2 4 hk B m' (done + 1) by
    obtain ⟨rf', m', hre, h1, h2, h3, h4, h6, ho⟩ := this
    exact ⟨rf', m', h1, h2, h3, h4, h6, ho, hre⟩
  refine ⟨_, _, hs_7, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨fun j hj hjk l hl => ?_, hok_4.2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact hok_4.1 j hlt hjk l hl
  · have hne_l (a b : Nat) (ha : a < 4) (hb : b < 4) (hab : a ≠ b) :
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (j * 4 + a)) ≠
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (j * 4 + b)) :=
      bv_ne_of_lt (by unfold DIMENSION_INPUT_BASE; omega) (by unfold DIMENSION_INPUT_BASE; omega) (by omega)
    interval_cases l
    · simp only [hne_l 0 3 (by omega) (by omega) (by decide), hne_l 0 2 (by omega) (by omega) (by decide), hne_l 0 1 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 1 3 (by omega) (by omega) (by decide), hne_l 1 2 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 2 3 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 2) (l := 2) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 2) (l := 3) (by omega) (by omega) hbx_lo hbx_hi

theorem top_fast_loop {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 300)
    (hiw : inputLimbs p = 2) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 4)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    ∀ q done rem st cy rf m,
      done + rem = k → rem = 16 * q + rem % 16 → 0 < q →
      rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * done) →
      rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 4)) →
      rf.r3 = BitVec.ofNat 64 rem →
      rf.r4 = BitVec.ofNat 64 (8 * k * 2) →
      rf.r6 = 16#64 →
      OutOk 2 4 hk B m done →
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 10 st cy rf m →
      ∃ rf' m',
        rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * (done + 16 * q)) ∧
        rf'.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * ((done + 16 * q) * 4)) ∧
        rf'.r3 = BitVec.ofNat 64 (rem % 16) ∧
        rf'.r4 = BitVec.ofNat 64 (8 * k * 2) ∧
        OutOk 2 4 hk B m' (done + 16 * q) ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 141 (st + 131 * q) (cy + 131 * q) rf' m' := by
  intro q; induction q with
  | zero => intro _ _ _ _ _ _ _ _ hq; omega
  | succ q ih =>
    intro done rem st cy rf m hsum hrem _ hr1 hr2 hr3 hr4 hr6 hok h
    obtain ⟨rf_0, m_0, r1_0, r2_0, r3_0, r4_0, r6_0, ok_0, hu_0⟩ := step_row_2_4 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_10 dec_11 dec_12 dec_13 dec_14 dec_15 dec_16 dec_17 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    obtain ⟨rf_1, m_1, r1_1, r2_1, r3_1, r4_1, r6_1, ok_1, hu_1⟩ := step_row_2_4 hk hkp hpn hiw how B input (outOff := 32) (by decide) dec_18 dec_19 dec_20 dec_21 dec_22 dec_23 dec_24 dec_25 hu_0 (by omega) (by omega) (by omega) r1_0 (by rw [r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_0, hr4]) ok_0
    obtain ⟨rf_2, m_2, r1_2, r2_2, r3_2, r4_2, r6_2, ok_2, hu_2⟩ := step_row_2_4 hk hkp hpn hiw how B input (outOff := 64) (by decide) dec_26 dec_27 dec_28 dec_29 dec_30 dec_31 dec_32 dec_33 hu_1 (by omega) (by omega) (by omega) r1_1 (by rw [r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_1, r4_0, hr4]) ok_1
    obtain ⟨rf_3, m_3, r1_3, r2_3, r3_3, r4_3, r6_3, ok_3, hu_3⟩ := step_row_2_4 hk hkp hpn hiw how B input (outOff := 96) (by decide) dec_34 dec_35 dec_36 dec_37 dec_38 dec_39 dec_40 dec_41 hu_2 (by omega) (by omega) (by omega) r1_2 (by rw [r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_2, r4_1, r4_0, hr4]) ok_2
    obtain ⟨rf_4, m_4, r1_4, r2_4, r3_4, r4_4, r6_4, ok_4, hu_4⟩ := step_row_2_4 hk hkp hpn hiw how B input (outOff := 128) (by decide) dec_42 dec_43 dec_44 dec_45 dec_46 dec_47 dec_48 dec_49 hu_3 (by omega) (by omega) (by omega) r1_3 (by rw [r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_3, r4_2, r4_1, r4_0, hr4]) ok_3
    obtain ⟨rf_5, m_5, r1_5, r2_5, r3_5, r4_5, r6_5, ok_5, hu_5⟩ := step_row_2_4 hk hkp hpn hiw how B input (outOff := 160) (by decide) dec_50 dec_51 dec_52 dec_53 dec_54 dec_55 dec_56 dec_57 hu_4 (by omega) (by omega) (by omega) r1_4 (by rw [r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_4
    obtain ⟨rf_6, m_6, r1_6, r2_6, r3_6, r4_6, r6_6, ok_6, hu_6⟩ := step_row_2_4 hk hkp hpn hiw how B input (outOff := 192) (by decide) dec_58 dec_59 dec_60 dec_61 dec_62 dec_63 dec_64 dec_65 hu_5 (by omega) (by omega) (by omega) r1_5 (by rw [r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_5
    obtain ⟨rf_7, m_7, r1_7, r2_7, r3_7, r4_7, r6_7, ok_7, hu_7⟩ := step_row_2_4 hk hkp hpn hiw how B input (outOff := 224) (by decide) dec_66 dec_67 dec_68 dec_69 dec_70 dec_71 dec_72 dec_73 hu_6 (by omega) (by omega) (by omega) r1_6 (by rw [r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_6
    obtain ⟨rf_8, m_8, r1_8, r2_8, r3_8, r4_8, r6_8, ok_8, hu_8⟩ := step_row_2_4 hk hkp hpn hiw how B input (outOff := 256) (by decide) dec_74 dec_75 dec_76 dec_77 dec_78 dec_79 dec_80 dec_81 hu_7 (by omega) (by omega) (by omega) r1_7 (by rw [r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_7
    obtain ⟨rf_9, m_9, r1_9, r2_9, r3_9, r4_9, r6_9, ok_9, hu_9⟩ := step_row_2_4 hk hkp hpn hiw how B input (outOff := 288) (by decide) dec_82 dec_83 dec_84 dec_85 dec_86 dec_87 dec_88 dec_89 hu_8 (by omega) (by omega) (by omega) r1_8 (by rw [r2_8, r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_8, r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_8
    obtain ⟨rf_10, m_10, r1_10, r2_10, r3_10, r4_10, r6_10, ok_10, hu_10⟩ := step_row_2_4 hk hkp hpn hiw how B input (outOff := 320) (by decide) dec_90 dec_91 dec_92 dec_93 dec_94 dec_95 dec_96 dec_97 hu_9 (by omega) (by omega) (by omega) r1_9 (by rw [r2_9, r2_8, r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_9, r4_8, r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_9
    obtain ⟨rf_11, m_11, r1_11, r2_11, r3_11, r4_11, r6_11, ok_11, hu_11⟩ := step_row_2_4 hk hkp hpn hiw how B input (outOff := 352) (by decide) dec_98 dec_99 dec_100 dec_101 dec_102 dec_103 dec_104 dec_105 hu_10 (by omega) (by omega) (by omega) r1_10 (by rw [r2_10, r2_9, r2_8, r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_10, r4_9, r4_8, r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_10
    obtain ⟨rf_12, m_12, r1_12, r2_12, r3_12, r4_12, r6_12, ok_12, hu_12⟩ := step_row_2_4 hk hkp hpn hiw how B input (outOff := 384) (by decide) dec_106 dec_107 dec_108 dec_109 dec_110 dec_111 dec_112 dec_113 hu_11 (by omega) (by omega) (by omega) r1_11 (by rw [r2_11, r2_10, r2_9, r2_8, r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_11, r4_10, r4_9, r4_8, r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_11
    obtain ⟨rf_13, m_13, r1_13, r2_13, r3_13, r4_13, r6_13, ok_13, hu_13⟩ := step_row_2_4 hk hkp hpn hiw how B input (outOff := 416) (by decide) dec_114 dec_115 dec_116 dec_117 dec_118 dec_119 dec_120 dec_121 hu_12 (by omega) (by omega) (by omega) r1_12 (by rw [r2_12, r2_11, r2_10, r2_9, r2_8, r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_12, r4_11, r4_10, r4_9, r4_8, r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_12
    obtain ⟨rf_14, m_14, r1_14, r2_14, r3_14, r4_14, r6_14, ok_14, hu_14⟩ := step_row_2_4 hk hkp hpn hiw how B input (outOff := 448) (by decide) dec_122 dec_123 dec_124 dec_125 dec_126 dec_127 dec_128 dec_129 hu_13 (by omega) (by omega) (by omega) r1_13 (by rw [r2_13, r2_12, r2_11, r2_10, r2_9, r2_8, r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_13, r4_12, r4_11, r4_10, r4_9, r4_8, r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_13
    obtain ⟨rf_15, m_15, r1_15, r2_15, r3_15, r4_15, r6_15, ok_15, hu_15⟩ := step_row_2_4 hk hkp hpn hiw how B input (outOff := 480) (by decide) dec_130 dec_131 dec_132 dec_133 dec_134 dec_135 dec_136 dec_137 hu_14 (by omega) (by omega) (by omega) r1_14 (by rw [r2_14, r2_13, r2_12, r2_11, r2_10, r2_9, r2_8, r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_14, r4_13, r4_12, r4_11, r4_10, r4_9, r4_8, r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_14
    have hr2_f : rf_15.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 4)) := by rw [r2_15, r2_14, r2_13, r2_12, r2_11, r2_10, r2_9, r2_8, r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]
    have hr3_f : rf_15.r3 = BitVec.ofNat 64 rem := by rw [r3_15, r3_14, r3_13, r3_12, r3_11, r3_10, r3_9, r3_8, r3_7, r3_6, r3_5, r3_4, r3_3, r3_2, r3_1, r3_0, hr3]
    have hr4_f : rf_15.r4 = BitVec.ofNat 64 (8 * k * 2) := by rw [r4_15, r4_14, r4_13, r4_12, r4_11, r4_10, r4_9, r4_8, r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]
    have hr6_f : rf_15.r6 = 16#64 := by rw [r6_15, r6_14, r6_13, r6_12, r6_11, r6_10, r6_9, r6_8, r6_7, r6_6, r6_5, r6_4, r6_3, r6_2, r6_1, r6_0, hr6]
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 512#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * ((done + 16) * 4))) hu_15 (by decide) dec_138 (by change rf_15.r2 + signExtend12 (512#12) = _; rw [hr2_f, show signExtend12 (512#12) = BitVec.ofNat 64 512 by decide, ← BitVec.ofNat_add]; try (congr 1; try omega))
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4080#12) (v := BitVec.ofNat 64 (rem - 16)) had2 (by decide) dec_139 (by change rf_15.r3 + signExtend12 (4080#12) = _; rw [hr3_f, signExtend12_negU]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf_15 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * ((done + 16) * 4)), r3 := BitVec.ofNat 64 (rem - 16) }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 140 (st + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 1 + 1) (cy + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 1 + 1) rf_f m_15 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases q with
    | zero =>
      have hlt : BitVec.ult (BitVec.ofNat 64 (rem - 16)) (16#64) = true := by simp [BitVec.ult, BitVec.toNat_ofNat]; omega
      have hbr := step_BGEU_not_taken (rs1 := .x3) (rs2 := .x6) had3' (by decide) dec_140 (by change BitVec.ult _ rf_15.r6 = true; rw [hr6_f]; exact hlt)
      refine ⟨rf_f, m_15, ?_, ?_, ?_, hr4_f, ?_, ?_⟩
      · change rf_15.r1 = _; rw [r1_15]; try (congr 1; try ring)
      · change BitVec.ofNat 64 _ = _; try (congr 1; try ring)
      · change BitVec.ofNat 64 (rem - 16) = _; try (congr 1; try omega)
      · exact outOk_congr (by omega) ok_15
      · rw [show st + 131 * (0 + 1) = st + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 1 + 1 + 1 by omega, show cy + 131 * (0 + 1) = cy + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 1 + 1 + 1 by omega]; exact hbr
    | succ q' =>
      have hge : ¬ BitVec.ult (BitVec.ofNat 64 (rem - 16)) (16#64) = true := by simp [BitVec.ult, BitVec.toNat_ofNat]; omega
      have hbr := step_BGEU_taken (rs1 := .x3) (rs2 := .x6) (target := 10) had3' (by decide) dec_140 (by change ¬ BitVec.ult _ rf_15.r6 = true; rw [hr6_f]; exact hge) (by decide)
      obtain ⟨rf', m', o1, o2, o3, o4, ook, hfin⟩ := ih (done + 16) (rem - 16) _ _ rf_f m_15 (by omega) (by omega) (by omega) (by change rf_15.r1 = _; rw [r1_15]; try (congr 1; try ring)) rfl rfl hr4_f hr6_f (outOk_congr (by omega) ok_15) hbr
      refine ⟨rf', m', ?_, ?_, ?_, o4, ?_, ?_⟩
      · rw [o1]; try (congr 1; try ring)
      · rw [o2]; try (congr 1; try ring)
      · rw [o3]; try (congr 1; try omega)
      · exact outOk_congr (by omega) ook
      · rw [show st + 131 * (q' + 1 + 1) = st + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 1 + 1 + 1 + 131 * (q' + 1) by omega, show cy + 131 * (q' + 1 + 1) = cy + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 1 + 1 + 1 + 131 * (q' + 1) by omega]; exact hfin

theorem loop_reg_0 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 300)
    (hiw : inputLimbs p = 1) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 2)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    ∀ rem done st cy rf m,
      done + rem = k → 0 < rem →
      rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * done) →
      rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 2)) →
      rf.r3 = BitVec.ofNat 64 rem →
      rf.r4 = BitVec.ofNat 64 (8 * k * 1) →
      OutOk 1 2 hk B m done →
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 181 st cy rf m →
      ∃ rf' m', OutOk 1 2 hk B m' k ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 189 (st + 8 * rem) (cy + 8 * rem) rf' m' := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ r ih =>
    intro done st cy rf m hsum _ hr1 hr2 hr3 hr4 hok h
    obtain ⟨rf0, m0, r1_0, r2_0, r3_0, r4_0, _, ok0, h0⟩ := step_row_1_2 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_181 dec_182 dec_183 dec_184 dec_185 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 16#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * ((done + 1) * 2))) h0 (by decide) dec_186 (by change rf0.r2 + signExtend12 (16#12) = _; rw [r2_0, hr2, show signExtend12 (16#12) = BitVec.ofNat 64 16 by decide, ← BitVec.ofNat_add]; try (congr 1; try omega))
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4095#12) (v := BitVec.ofNat 64 r) had2 (by decide) dec_187 (by change rf0.r3 + signExtend12 (4095#12) = _; rw [r3_0, hr3, signExtend12_neg1]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf0 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * ((done + 1) * 2)), r3 := BitVec.ofNat 64 r }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 188 (st + 5 + 1 + 1) (cy + 5 + 1 + 1) rf_f m0 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases r with
    | zero =>
      have hbr := step_BNE_not_taken (rs1 := .x3) (rs2 := .x0) had3' (by decide) dec_188 rfl
      refine ⟨rf_f, m0, ?_, ?_⟩
      · exact outOk_congr (by omega) ok0
      · rw [show st + 8 * (0 + 1) = st + 5 + 1 + 1 + 1 by omega, show cy + 8 * (0 + 1) = cy + 5 + 1 + 1 + 1 by omega]; exact hbr
    | succ r' =>
      have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbr := step_BNE_taken (rs1 := .x3) (rs2 := .x0) (target := 181) had3' (by decide) dec_188 hne (by decide)
      obtain ⟨rf', m', ook, hfin⟩ := ih (done + 1) _ _ rf_f m0 (by omega) (by omega) r1_0 rfl rfl (r4_0.trans hr4) ok0 hbr
      refine ⟨rf', m', ook, ?_⟩
      rw [show st + 8 * (r' + 1 + 1) = st + 5 + 1 + 1 + 1 + 8 * (r' + 1) by omega, show cy + 8 * (r' + 1 + 1) = cy + 5 + 1 + 1 + 1 + 8 * (r' + 1) by omega]; exact hfin

theorem loop_reg_1 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 300)
    (hiw : inputLimbs p = 1) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 3)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    ∀ rem done st cy rf m,
      done + rem = k → 0 < rem →
      rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * done) →
      rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 3)) →
      rf.r3 = BitVec.ofNat 64 rem →
      rf.r4 = BitVec.ofNat 64 (8 * k * 1) →
      OutOk 1 3 hk B m done →
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 171 st cy rf m →
      ∃ rf' m', OutOk 1 3 hk B m' k ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 180 (st + 9 * rem) (cy + 9 * rem) rf' m' := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ r ih =>
    intro done st cy rf m hsum _ hr1 hr2 hr3 hr4 hok h
    obtain ⟨rf0, m0, r1_0, r2_0, r3_0, r4_0, _, ok0, h0⟩ := step_row_1_3 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_171 dec_172 dec_173 dec_174 dec_175 dec_176 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 24#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * ((done + 1) * 3))) h0 (by decide) dec_177 (by change rf0.r2 + signExtend12 (24#12) = _; rw [r2_0, hr2, show signExtend12 (24#12) = BitVec.ofNat 64 24 by decide, ← BitVec.ofNat_add]; try (congr 1; try omega))
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4095#12) (v := BitVec.ofNat 64 r) had2 (by decide) dec_178 (by change rf0.r3 + signExtend12 (4095#12) = _; rw [r3_0, hr3, signExtend12_neg1]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf0 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * ((done + 1) * 3)), r3 := BitVec.ofNat 64 r }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 179 (st + 6 + 1 + 1) (cy + 6 + 1 + 1) rf_f m0 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases r with
    | zero =>
      have hbr := step_BNE_not_taken (rs1 := .x3) (rs2 := .x0) had3' (by decide) dec_179 rfl
      refine ⟨rf_f, m0, ?_, ?_⟩
      · exact outOk_congr (by omega) ok0
      · rw [show st + 9 * (0 + 1) = st + 6 + 1 + 1 + 1 by omega, show cy + 9 * (0 + 1) = cy + 6 + 1 + 1 + 1 by omega]; exact hbr
    | succ r' =>
      have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbr := step_BNE_taken (rs1 := .x3) (rs2 := .x0) (target := 171) had3' (by decide) dec_179 hne (by decide)
      obtain ⟨rf', m', ook, hfin⟩ := ih (done + 1) _ _ rf_f m0 (by omega) (by omega) r1_0 rfl rfl (r4_0.trans hr4) ok0 hbr
      refine ⟨rf', m', ook, ?_⟩
      rw [show st + 9 * (r' + 1 + 1) = st + 6 + 1 + 1 + 1 + 9 * (r' + 1) by omega, show cy + 9 * (r' + 1 + 1) = cy + 6 + 1 + 1 + 1 + 9 * (r' + 1) by omega]; exact hfin

theorem loop_reg_2 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 300)
    (hiw : inputLimbs p = 2) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 3)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    ∀ rem done st cy rf m,
      done + rem = k → 0 < rem →
      rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * done) →
      rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 3)) →
      rf.r3 = BitVec.ofNat 64 rem →
      rf.r4 = BitVec.ofNat 64 (8 * k * 2) →
      OutOk 2 3 hk B m done →
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 158 st cy rf m →
      ∃ rf' m', OutOk 2 3 hk B m' k ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 168 (st + 10 * rem) (cy + 10 * rem) rf' m' := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ r ih =>
    intro done st cy rf m hsum _ hr1 hr2 hr3 hr4 hok h
    obtain ⟨rf0, m0, r1_0, r2_0, r3_0, r4_0, _, ok0, h0⟩ := step_row_2_3 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_158 dec_159 dec_160 dec_161 dec_162 dec_163 dec_164 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 24#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * ((done + 1) * 3))) h0 (by decide) dec_165 (by change rf0.r2 + signExtend12 (24#12) = _; rw [r2_0, hr2, show signExtend12 (24#12) = BitVec.ofNat 64 24 by decide, ← BitVec.ofNat_add]; try (congr 1; try omega))
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4095#12) (v := BitVec.ofNat 64 r) had2 (by decide) dec_166 (by change rf0.r3 + signExtend12 (4095#12) = _; rw [r3_0, hr3, signExtend12_neg1]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf0 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * ((done + 1) * 3)), r3 := BitVec.ofNat 64 r }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 167 (st + 7 + 1 + 1) (cy + 7 + 1 + 1) rf_f m0 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases r with
    | zero =>
      have hbr := step_BNE_not_taken (rs1 := .x3) (rs2 := .x0) had3' (by decide) dec_167 rfl
      refine ⟨rf_f, m0, ?_, ?_⟩
      · exact outOk_congr (by omega) ok0
      · rw [show st + 10 * (0 + 1) = st + 7 + 1 + 1 + 1 by omega, show cy + 10 * (0 + 1) = cy + 7 + 1 + 1 + 1 by omega]; exact hbr
    | succ r' =>
      have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbr := step_BNE_taken (rs1 := .x3) (rs2 := .x0) (target := 158) had3' (by decide) dec_167 hne (by decide)
      obtain ⟨rf', m', ook, hfin⟩ := ih (done + 1) _ _ rf_f m0 (by omega) (by omega) r1_0 rfl rfl (r4_0.trans hr4) ok0 hbr
      refine ⟨rf', m', ook, ?_⟩
      rw [show st + 10 * (r' + 1 + 1) = st + 7 + 1 + 1 + 1 + 10 * (r' + 1) by omega, show cy + 10 * (r' + 1 + 1) = cy + 7 + 1 + 1 + 1 + 10 * (r' + 1) by omega]; exact hfin

theorem loop_reg_3 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 300)
    (hiw : inputLimbs p = 2) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 4)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    ∀ rem done st cy rf m,
      done + rem = k → 0 < rem →
      rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * done) →
      rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 4)) →
      rf.r3 = BitVec.ofNat 64 rem →
      rf.r4 = BitVec.ofNat 64 (8 * k * 2) →
      OutOk 2 4 hk B m done →
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 142 st cy rf m →
      ∃ rf' m', OutOk 2 4 hk B m' k ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 153 (st + 11 * rem) (cy + 11 * rem) rf' m' := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ r ih =>
    intro done st cy rf m hsum _ hr1 hr2 hr3 hr4 hok h
    obtain ⟨rf0, m0, r1_0, r2_0, r3_0, r4_0, _, ok0, h0⟩ := step_row_2_4 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_142 dec_143 dec_144 dec_145 dec_146 dec_147 dec_148 dec_149 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 32#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * ((done + 1) * 4))) h0 (by decide) dec_150 (by change rf0.r2 + signExtend12 (32#12) = _; rw [r2_0, hr2, show signExtend12 (32#12) = BitVec.ofNat 64 32 by decide, ← BitVec.ofNat_add]; try (congr 1; try omega))
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4095#12) (v := BitVec.ofNat 64 r) had2 (by decide) dec_151 (by change rf0.r3 + signExtend12 (4095#12) = _; rw [r3_0, hr3, signExtend12_neg1]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf0 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * ((done + 1) * 4)), r3 := BitVec.ofNat 64 r }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 152 (st + 8 + 1 + 1) (cy + 8 + 1 + 1) rf_f m0 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases r with
    | zero =>
      have hbr := step_BNE_not_taken (rs1 := .x3) (rs2 := .x0) had3' (by decide) dec_152 rfl
      refine ⟨rf_f, m0, ?_, ?_⟩
      · exact outOk_congr (by omega) ok0
      · rw [show st + 11 * (0 + 1) = st + 8 + 1 + 1 + 1 by omega, show cy + 11 * (0 + 1) = cy + 8 + 1 + 1 + 1 by omega]; exact hbr
    | succ r' =>
      have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbr := step_BNE_taken (rs1 := .x3) (rs2 := .x0) (target := 142) had3' (by decide) dec_152 hne (by decide)
      obtain ⟨rf', m', ook, hfin⟩ := ih (done + 1) _ _ rf_f m0 (by omega) (by omega) r1_0 rfl rfl (r4_0.trans hr4) ok0 hbr
      refine ⟨rf', m', ook, ?_⟩
      rw [show st + 11 * (r' + 1 + 1) = st + 8 + 1 + 1 + 1 + 11 * (r' + 1) by omega, show cy + 11 * (r' + 1 + 1) = cy + 8 + 1 + 1 + 1 + 11 * (r' + 1) by omega]; exact hfin

theorem run_all {p k : Nat} (hp0 : 0 < p) (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 300)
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
  have h5 : Reaches reg image s0 5 5 6 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p) } s0.getMem := reaches_rebind (step_SLLI (rd := .x4) (rs1 := .x4) (shamt := 3#6) (v := BitVec.ofNat 64 (8 * k * inputLimbs p)) h4 (by decide) dec_4 (by change BitVec.ofNat 64 (k * inputLimbs p) <<< 3 = BitVec.ofNat 64 (8 * k * inputLimbs p); have hki : k * inputLimbs p ≤ 300 * 2 := Nat.mul_le_mul (by omega) hiw_le; exact (bv_slli3 (x := k * inputLimbs p) (by omega)).trans (by congr 1; ring))) (fun r => by cases r <;> rfl)
  have h6 : Reaches reg image s0 6 6 7 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) } s0.getMem := reaches_rebind (step_ADD (rd := .x9) (rs1 := .x13) (rs2 := .x14) (v := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN)) h5 (by decide) dec_5 (by change rf0.r13 + rf0.r14 = _; rw [hr13, hr14, ← BitVec.ofNat_add])) (fun r => by cases r <;> rfl)
  by_cases hreg_3 : 277 ≤ p
  · obtain ⟨hiw, how⟩ := regime_3_limbs (p := p) hreg_3 (by omega)
    have hd_t1 : Reaches reg image s0 7 7 8 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 0#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4090#12) (v := 0#64) h6 (by decide) dec_6 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4090#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
    have hd_t2 := step_BNE_not_taken (rs1 := .x7) (rs2 := .x0) hd_t1 (by decide) dec_7 rfl
    have hok0 := outOk_init (ow := 4) hk hkp hpn hiw B
    have hu_set : Reaches reg image s0 9 9 10 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 0#64, r6 := 16#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x6) (rs1 := .x0) (imm := 16#12) (v := 16#64) hd_t2 (by decide) dec_8 rfl) (fun r => by cases r <;> rfl)
    by_cases hltU : k < 16
    · have hult : BitVec.ult (BitVec.ofNat 64 k) (16#64) = true := by simp [BitVec.ult, BitVec.toNat_ofNat]; omega
      have hblt := step_BLTU_taken (rs1 := .x3) (rs2 := .x6) (target := 141) hu_set (by decide) dec_9 hult (by decide)
      have hne0 : BitVec.ofNat 64 k ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbeq := step_BEQ_not_taken (rs1 := .x3) (rs2 := .x0) hblt (by decide) dec_141 hne0
      obtain ⟨rf', m', ook, hfin⟩ := loop_reg_3 hk hkp hpn hiw how B input k 0 _ _ _ _ (by omega) hk (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) hok0 hbeq
      exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hfin
    · have hgeU : ¬ BitVec.ult (BitVec.ofNat 64 k) (16#64) = true := by simp [BitVec.ult, BitVec.toNat_ofNat]; omega
      have hblt := step_BLTU_not_taken (rs1 := .x3) (rs2 := .x6) hu_set (by decide) dec_9 hgeU
      obtain ⟨rf1, m1, r1_1, r2_1, r3_1, r4_1, ok1, ht⟩ := top_fast_loop hk hkp hpn hiw how B input (k / 16) 0 k _ _ _ _ (by omega) (by omega) (by omega) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) rfl hok0 hblt
      by_cases hrem : k % 16 = 0
      · have hbeq := step_BEQ_taken (rs1 := .x3) (rs2 := .x0) (target := 153) ht (by decide) dec_141 (by change rf1.r3 = 0#64; rw [r3_1, hrem]) (by decide)
        have ook : OutOk 2 4 hk B m1 k := outOk_congr (by omega) ok1
        exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hbeq
      · have hne0 : rf1.r3 ≠ 0#64 := by rw [r3_1]; exact bv_ne_of_lt (by omega) (by decide) hrem
        have hbeq := step_BEQ_not_taken (rs1 := .x3) (rs2 := .x0) ht (by decide) dec_141 hne0
        obtain ⟨rf2, m2, ook, hfin⟩ := loop_reg_3 hk hkp hpn hiw how B input (k % 16) (0 + 16 * (k / 16)) _ _ rf1 m1 (by omega) (by omega) r1_1 r2_1 r3_1 r4_1 ok1 hbeq
        exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hfin
  · push_neg at hreg_3
    by_cases hreg_2 : 189 ≤ p
    · obtain ⟨hiw, how⟩ := regime_2_limbs (p := p) hreg_2 (by omega)
      have hd_t1 : Reaches reg image s0 7 7 8 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551615#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4090#12) (v := 18446744073709551615#64) h6 (by decide) dec_6 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4090#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
      have hd_t2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 156) hd_t1 (by decide) dec_7 (by change 18446744073709551615#64 ≠ 0#64; decide) (by decide)
      have hd_ok1 : Reaches reg image s0 157 9 10 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 0#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4091#12) (v := 0#64) hd_t2 (by decide) dec_156 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4091#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
      have hd_ok2 := step_BNE_not_taken (rs1 := .x7) (rs2 := .x0) hd_ok1 (by decide) dec_157 rfl
      have hok0 := outOk_init (ow := 3) hk hkp hpn hiw B
      obtain ⟨rf', m', ook, hfin⟩ := loop_reg_2 hk hkp hpn hiw how B input k 0 _ _ _ _ (by omega) hk (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) hok0 hd_ok2
      have hjal := step_JAL_x0 (target := 153) hfin (by decide) dec_168 (by decide)
      exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hjal
    · push_neg at hreg_2
      by_cases hreg_1 : 21 ≤ p
      · obtain ⟨hiw, how⟩ := regime_1_limbs (p := p) hreg_1 (by omega)
        have hd_t1 : Reaches reg image s0 7 7 8 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551614#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4090#12) (v := 18446744073709551614#64) h6 (by decide) dec_6 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4090#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
        have hd_t2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 156) hd_t1 (by decide) dec_7 (by change 18446744073709551614#64 ≠ 0#64; decide) (by decide)
        have hd_c2_1 : Reaches reg image s0 157 9 10 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551615#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4091#12) (v := 18446744073709551615#64) hd_t2 (by decide) dec_156 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4091#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
        have hd_c2_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 169) hd_c2_1 (by decide) dec_157 (by change 18446744073709551615#64 ≠ 0#64; decide) (by decide)
        have hd_ok1 : Reaches reg image s0 170 11 12 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 0#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4092#12) (v := 0#64) hd_c2_2 (by decide) dec_169 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4092#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
        have hd_ok2 := step_BNE_not_taken (rs1 := .x7) (rs2 := .x0) hd_ok1 (by decide) dec_170 rfl
        have hok0 := outOk_init (ow := 3) hk hkp hpn hiw B
        obtain ⟨rf', m', ook, hfin⟩ := loop_reg_1 hk hkp hpn hiw how B input k 0 _ _ _ _ (by omega) hk (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) hok0 hd_ok2
        have hjal := step_JAL_x0 (target := 153) hfin (by decide) dec_180 (by decide)
        exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hjal
      · push_neg at hreg_1
        obtain ⟨hiw, how⟩ := regime_0_limbs (p := p) (by omega) (by omega)
        have hd_t1 : Reaches reg image s0 7 7 8 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551613#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4090#12) (v := 18446744073709551613#64) h6 (by decide) dec_6 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4090#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
        have hd_t2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 156) hd_t1 (by decide) dec_7 (by change 18446744073709551613#64 ≠ 0#64; decide) (by decide)
        have hd_c2_1 : Reaches reg image s0 157 9 10 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551614#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4091#12) (v := 18446744073709551614#64) hd_t2 (by decide) dec_156 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4091#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
        have hd_c2_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 169) hd_c2_1 (by decide) dec_157 (by change 18446744073709551614#64 ≠ 0#64; decide) (by decide)
        have hd_c1_1 : Reaches reg image s0 170 11 12 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551615#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4092#12) (v := 18446744073709551615#64) hd_c2_2 (by decide) dec_169 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4092#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
        have hd_c1_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 181) hd_c1_1 (by decide) dec_170 (by change 18446744073709551615#64 ≠ 0#64; decide) (by decide)
        have hok0 := outOk_init (ow := 2) hk hkp hpn hiw B
        obtain ⟨rf', m', ook, hfin⟩ := loop_reg_0 hk hkp hpn hiw how B input k 0 _ _ _ _ (by omega) hk (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) hok0 hd_c1_2
        have hjal := step_JAL_x0 (target := 153) hfin (by decide) dec_189 (by decide)
        exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hjal

end HermiteSVP.Dim300
