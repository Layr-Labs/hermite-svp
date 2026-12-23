import Submission.Code

namespace HermiteSVP.Dim256

open Riscv RiscvCandidate RiscvZkvm.Rv64
set_option linter.unusedTactic false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem step_row_1_2 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 256)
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
  have hkk : k * k * 1 ≤ 256 * 256 * 2 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hkow : k * 2 ≤ 256 * 3 := Nat.mul_le_mul (by omega) (by omega)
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

theorem step_row_1_3 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 256)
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
  have hkk : k * k * 1 ≤ 256 * 256 * 2 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hkow : k * 3 ≤ 256 * 3 := Nat.mul_le_mul (by omega) (by omega)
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

theorem step_row_2_3 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 256)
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
  have hkk : k * k * 2 ≤ 256 * 256 * 2 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hkow : k * 3 ≤ 256 * 3 := Nat.mul_le_mul (by omega) (by omega)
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

theorem top_fast_loop {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 256)
    (hiw : inputLimbs p = 2) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 3)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    ∀ q done rem st cy rf m,
      done + rem = k → rem = 8 * q + rem % 8 → 0 < q →
      rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * done) →
      rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 3)) →
      rf.r3 = BitVec.ofNat 64 rem →
      rf.r4 = BitVec.ofNat 64 (8 * k * 2) →
      rf.r6 = 8#64 →
      OutOk 2 3 hk B m done →
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 10 st cy rf m →
      ∃ rf' m',
        rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * (done + 8 * q)) ∧
        rf'.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * ((done + 8 * q) * 3)) ∧
        rf'.r3 = BitVec.ofNat 64 (rem % 8) ∧
        rf'.r4 = BitVec.ofNat 64 (8 * k * 2) ∧
        OutOk 2 3 hk B m' (done + 8 * q) ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 69 (st + 59 * q) (cy + 59 * q) rf' m' := by
  intro q; induction q with
  | zero => intro _ _ _ _ _ _ _ _ hq; omega
  | succ q ih =>
    intro done rem st cy rf m hsum hrem _ hr1 hr2 hr3 hr4 hr6 hok h
    obtain ⟨rf_0, m_0, r1_0, r2_0, r3_0, r4_0, r6_0, ok_0, hu_0⟩ := step_row_2_3 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_10 dec_11 dec_12 dec_13 dec_14 dec_15 dec_16 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    obtain ⟨rf_1, m_1, r1_1, r2_1, r3_1, r4_1, r6_1, ok_1, hu_1⟩ := step_row_2_3 hk hkp hpn hiw how B input (outOff := 24) (by decide) dec_17 dec_18 dec_19 dec_20 dec_21 dec_22 dec_23 hu_0 (by omega) (by omega) (by omega) r1_0 (by rw [r2_0, hr2]; congr 1; omega) (by omega) (by rw [r4_0, hr4]) ok_0
    obtain ⟨rf_2, m_2, r1_2, r2_2, r3_2, r4_2, r6_2, ok_2, hu_2⟩ := step_row_2_3 hk hkp hpn hiw how B input (outOff := 48) (by decide) dec_24 dec_25 dec_26 dec_27 dec_28 dec_29 dec_30 hu_1 (by omega) (by omega) (by omega) r1_1 (by rw [r2_1, r2_0, hr2]; congr 1; omega) (by omega) (by rw [r4_1, r4_0, hr4]) ok_1
    obtain ⟨rf_3, m_3, r1_3, r2_3, r3_3, r4_3, r6_3, ok_3, hu_3⟩ := step_row_2_3 hk hkp hpn hiw how B input (outOff := 72) (by decide) dec_31 dec_32 dec_33 dec_34 dec_35 dec_36 dec_37 hu_2 (by omega) (by omega) (by omega) r1_2 (by rw [r2_2, r2_1, r2_0, hr2]; congr 1; omega) (by omega) (by rw [r4_2, r4_1, r4_0, hr4]) ok_2
    obtain ⟨rf_4, m_4, r1_4, r2_4, r3_4, r4_4, r6_4, ok_4, hu_4⟩ := step_row_2_3 hk hkp hpn hiw how B input (outOff := 96) (by decide) dec_38 dec_39 dec_40 dec_41 dec_42 dec_43 dec_44 hu_3 (by omega) (by omega) (by omega) r1_3 (by rw [r2_3, r2_2, r2_1, r2_0, hr2]; congr 1; omega) (by omega) (by rw [r4_3, r4_2, r4_1, r4_0, hr4]) ok_3
    obtain ⟨rf_5, m_5, r1_5, r2_5, r3_5, r4_5, r6_5, ok_5, hu_5⟩ := step_row_2_3 hk hkp hpn hiw how B input (outOff := 120) (by decide) dec_45 dec_46 dec_47 dec_48 dec_49 dec_50 dec_51 hu_4 (by omega) (by omega) (by omega) r1_4 (by rw [r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; congr 1; omega) (by omega) (by rw [r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_4
    obtain ⟨rf_6, m_6, r1_6, r2_6, r3_6, r4_6, r6_6, ok_6, hu_6⟩ := step_row_2_3 hk hkp hpn hiw how B input (outOff := 144) (by decide) dec_52 dec_53 dec_54 dec_55 dec_56 dec_57 dec_58 hu_5 (by omega) (by omega) (by omega) r1_5 (by rw [r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; congr 1; omega) (by omega) (by rw [r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_5
    obtain ⟨rf_7, m_7, r1_7, r2_7, r3_7, r4_7, r6_7, ok_7, hu_7⟩ := step_row_2_3 hk hkp hpn hiw how B input (outOff := 168) (by decide) dec_59 dec_60 dec_61 dec_62 dec_63 dec_64 dec_65 hu_6 (by omega) (by omega) (by omega) r1_6 (by rw [r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; congr 1; omega) (by omega) (by rw [r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_6
    have hr2_f : rf_7.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 3)) := by rw [r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]
    have hr3_f : rf_7.r3 = BitVec.ofNat 64 rem := by rw [r3_7, r3_6, r3_5, r3_4, r3_3, r3_2, r3_1, r3_0, hr3]
    have hr4_f : rf_7.r4 = BitVec.ofNat 64 (8 * k * 2) := by rw [r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]
    have hr6_f : rf_7.r6 = 8#64 := by rw [r6_7, r6_6, r6_5, r6_4, r6_3, r6_2, r6_1, r6_0, hr6]
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 192#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * ((done + 8) * 3))) hu_7 (by decide) dec_66 (by change rf_7.r2 + signExtend12 (192#12) = _; rw [hr2_f, show signExtend12 (192#12) = BitVec.ofNat 64 192 by decide, ← BitVec.ofNat_add]; congr 1; omega)
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4088#12) (v := BitVec.ofNat 64 (rem - 8)) had2 (by decide) dec_67 (by change rf_7.r3 + signExtend12 (4088#12) = _; rw [hr3_f, signExtend12_negU]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf_7 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * ((done + 8) * 3)), r3 := BitVec.ofNat 64 (rem - 8) }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 68 (st + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 1 + 1) (cy + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 1 + 1) rf_f m_7 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases q with
    | zero =>
      have hlt : BitVec.ult (BitVec.ofNat 64 (rem - 8)) (8#64) = true := by simp [BitVec.ult, BitVec.toNat_ofNat]; omega
      have hbr := step_BGEU_not_taken (rs1 := .x3) (rs2 := .x6) had3' (by decide) dec_68 (by change BitVec.ult _ rf_7.r6 = true; rw [hr6_f]; exact hlt)
      refine ⟨rf_f, m_7, ?_, ?_, ?_, hr4_f, ?_, ?_⟩
      · change rf_7.r1 = _; rw [r1_7]; try (congr 1; try ring)
      · change BitVec.ofNat 64 _ = _; try (congr 1; try ring)
      · change BitVec.ofNat 64 (rem - 8) = _; try (congr 1; try omega)
      · exact outOk_congr (by omega) ok_7
      · rw [show st + 59 * (0 + 1) = st + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 1 + 1 + 1 by omega, show cy + 59 * (0 + 1) = cy + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 1 + 1 + 1 by omega]; exact hbr
    | succ q' =>
      have hge : ¬ BitVec.ult (BitVec.ofNat 64 (rem - 8)) (8#64) = true := by simp [BitVec.ult, BitVec.toNat_ofNat]; omega
      have hbr := step_BGEU_taken (rs1 := .x3) (rs2 := .x6) (target := 10) had3' (by decide) dec_68 (by change ¬ BitVec.ult _ rf_7.r6 = true; rw [hr6_f]; exact hge) (by decide)
      obtain ⟨rf', m', o1, o2, o3, o4, ook, hfin⟩ := ih (done + 8) (rem - 8) _ _ rf_f m_7 (by omega) (by omega) (by omega) (by change rf_7.r1 = _; rw [r1_7]; try (congr 1; try ring)) rfl rfl hr4_f hr6_f (outOk_congr (by omega) ok_7) hbr
      refine ⟨rf', m', ?_, ?_, ?_, o4, ?_, ?_⟩
      · rw [o1]; try (congr 1; try ring)
      · rw [o2]; try (congr 1; try ring)
      · rw [o3]; try (congr 1; try omega)
      · exact outOk_congr (by omega) ook
      · rw [show st + 59 * (q' + 1 + 1) = st + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 1 + 1 + 1 + 59 * (q' + 1) by omega, show cy + 59 * (q' + 1 + 1) = cy + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 1 + 1 + 1 + 59 * (q' + 1) by omega]; exact hfin

theorem loop_reg_0 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 256)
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
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 95 st cy rf m →
      ∃ rf' m', OutOk 1 2 hk B m' k ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 103 (st + 8 * rem) (cy + 8 * rem) rf' m' := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ r ih =>
    intro done st cy rf m hsum _ hr1 hr2 hr3 hr4 hok h
    obtain ⟨rf0, m0, r1_0, r2_0, r3_0, r4_0, _, ok0, h0⟩ := step_row_1_2 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_95 dec_96 dec_97 dec_98 dec_99 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 16#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * ((done + 1) * 2))) h0 (by decide) dec_100 (by change rf0.r2 + signExtend12 (16#12) = _; rw [r2_0, hr2, show signExtend12 (16#12) = BitVec.ofNat 64 16 by decide, ← BitVec.ofNat_add]; congr 1; omega)
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4095#12) (v := BitVec.ofNat 64 r) had2 (by decide) dec_101 (by change rf0.r3 + signExtend12 (4095#12) = _; rw [r3_0, hr3, signExtend12_neg1]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf0 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * ((done + 1) * 2)), r3 := BitVec.ofNat 64 r }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 102 (st + 5 + 1 + 1) (cy + 5 + 1 + 1) rf_f m0 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases r with
    | zero =>
      have hbr := step_BNE_not_taken (rs1 := .x3) (rs2 := .x0) had3' (by decide) dec_102 rfl
      refine ⟨rf_f, m0, ?_, ?_⟩
      · exact outOk_congr (by omega) ok0
      · rw [show st + 8 * (0 + 1) = st + 5 + 1 + 1 + 1 by omega, show cy + 8 * (0 + 1) = cy + 5 + 1 + 1 + 1 by omega]; exact hbr
    | succ r' =>
      have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbr := step_BNE_taken (rs1 := .x3) (rs2 := .x0) (target := 95) had3' (by decide) dec_102 hne (by decide)
      obtain ⟨rf', m', ook, hfin⟩ := ih (done + 1) _ _ rf_f m0 (by omega) (by omega) r1_0 rfl rfl (r4_0.trans hr4) ok0 hbr
      refine ⟨rf', m', ook, ?_⟩
      rw [show st + 8 * (r' + 1 + 1) = st + 5 + 1 + 1 + 1 + 8 * (r' + 1) by omega, show cy + 8 * (r' + 1 + 1) = cy + 5 + 1 + 1 + 1 + 8 * (r' + 1) by omega]; exact hfin

theorem loop_reg_1 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 256)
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
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 85 st cy rf m →
      ∃ rf' m', OutOk 1 3 hk B m' k ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 94 (st + 9 * rem) (cy + 9 * rem) rf' m' := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ r ih =>
    intro done st cy rf m hsum _ hr1 hr2 hr3 hr4 hok h
    obtain ⟨rf0, m0, r1_0, r2_0, r3_0, r4_0, _, ok0, h0⟩ := step_row_1_3 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_85 dec_86 dec_87 dec_88 dec_89 dec_90 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 24#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * ((done + 1) * 3))) h0 (by decide) dec_91 (by change rf0.r2 + signExtend12 (24#12) = _; rw [r2_0, hr2, show signExtend12 (24#12) = BitVec.ofNat 64 24 by decide, ← BitVec.ofNat_add]; congr 1; omega)
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4095#12) (v := BitVec.ofNat 64 r) had2 (by decide) dec_92 (by change rf0.r3 + signExtend12 (4095#12) = _; rw [r3_0, hr3, signExtend12_neg1]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf0 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * ((done + 1) * 3)), r3 := BitVec.ofNat 64 r }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 93 (st + 6 + 1 + 1) (cy + 6 + 1 + 1) rf_f m0 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases r with
    | zero =>
      have hbr := step_BNE_not_taken (rs1 := .x3) (rs2 := .x0) had3' (by decide) dec_93 rfl
      refine ⟨rf_f, m0, ?_, ?_⟩
      · exact outOk_congr (by omega) ok0
      · rw [show st + 9 * (0 + 1) = st + 6 + 1 + 1 + 1 by omega, show cy + 9 * (0 + 1) = cy + 6 + 1 + 1 + 1 by omega]; exact hbr
    | succ r' =>
      have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbr := step_BNE_taken (rs1 := .x3) (rs2 := .x0) (target := 85) had3' (by decide) dec_93 hne (by decide)
      obtain ⟨rf', m', ook, hfin⟩ := ih (done + 1) _ _ rf_f m0 (by omega) (by omega) r1_0 rfl rfl (r4_0.trans hr4) ok0 hbr
      refine ⟨rf', m', ook, ?_⟩
      rw [show st + 9 * (r' + 1 + 1) = st + 6 + 1 + 1 + 1 + 9 * (r' + 1) by omega, show cy + 9 * (r' + 1 + 1) = cy + 6 + 1 + 1 + 1 + 9 * (r' + 1) by omega]; exact hfin

theorem loop_reg_2 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 256)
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
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 70 st cy rf m →
      ∃ rf' m', OutOk 2 3 hk B m' k ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 80 (st + 10 * rem) (cy + 10 * rem) rf' m' := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ r ih =>
    intro done st cy rf m hsum _ hr1 hr2 hr3 hr4 hok h
    obtain ⟨rf0, m0, r1_0, r2_0, r3_0, r4_0, _, ok0, h0⟩ := step_row_2_3 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_70 dec_71 dec_72 dec_73 dec_74 dec_75 dec_76 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 24#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * ((done + 1) * 3))) h0 (by decide) dec_77 (by change rf0.r2 + signExtend12 (24#12) = _; rw [r2_0, hr2, show signExtend12 (24#12) = BitVec.ofNat 64 24 by decide, ← BitVec.ofNat_add]; congr 1; omega)
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4095#12) (v := BitVec.ofNat 64 r) had2 (by decide) dec_78 (by change rf0.r3 + signExtend12 (4095#12) = _; rw [r3_0, hr3, signExtend12_neg1]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf0 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * ((done + 1) * 3)), r3 := BitVec.ofNat 64 r }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 79 (st + 7 + 1 + 1) (cy + 7 + 1 + 1) rf_f m0 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases r with
    | zero =>
      have hbr := step_BNE_not_taken (rs1 := .x3) (rs2 := .x0) had3' (by decide) dec_79 rfl
      refine ⟨rf_f, m0, ?_, ?_⟩
      · exact outOk_congr (by omega) ok0
      · rw [show st + 10 * (0 + 1) = st + 7 + 1 + 1 + 1 by omega, show cy + 10 * (0 + 1) = cy + 7 + 1 + 1 + 1 by omega]; exact hbr
    | succ r' =>
      have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbr := step_BNE_taken (rs1 := .x3) (rs2 := .x0) (target := 70) had3' (by decide) dec_79 hne (by decide)
      obtain ⟨rf', m', ook, hfin⟩ := ih (done + 1) _ _ rf_f m0 (by omega) (by omega) r1_0 rfl rfl (r4_0.trans hr4) ok0 hbr
      refine ⟨rf', m', ook, ?_⟩
      rw [show st + 10 * (r' + 1 + 1) = st + 7 + 1 + 1 + 1 + 10 * (r' + 1) by omega, show cy + 10 * (r' + 1 + 1) = cy + 7 + 1 + 1 + 1 + 10 * (r' + 1) by omega]; exact hfin

theorem run_all {p k : Nat} (hp0 : 0 < p) (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 256)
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
  have h5 : Reaches reg image s0 5 5 6 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p) } s0.getMem := reaches_rebind (step_SLLI (rd := .x4) (rs1 := .x4) (shamt := 3#6) (v := BitVec.ofNat 64 (8 * k * inputLimbs p)) h4 (by decide) dec_4 (by change BitVec.ofNat 64 (k * inputLimbs p) <<< 3 = BitVec.ofNat 64 (8 * k * inputLimbs p); have hki : k * inputLimbs p ≤ 256 * 2 := Nat.mul_le_mul (by omega) hiw_le; exact (bv_slli3 (x := k * inputLimbs p) (by omega)).trans (by congr 1; ring))) (fun r => by cases r <;> rfl)
  have h6 : Reaches reg image s0 6 6 7 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) } s0.getMem := reaches_rebind (step_ADD (rd := .x9) (rs1 := .x13) (rs2 := .x14) (v := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN)) h5 (by decide) dec_5 (by change rf0.r13 + rf0.r14 = _; rw [hr13, hr14, ← BitVec.ofNat_add])) (fun r => by cases r <;> rfl)
  by_cases hreg_2 : 189 ≤ p
  · obtain ⟨hiw, how⟩ := regime_2_limbs (p := p) hreg_2 (by omega)
    have hd_t1 : Reaches reg image s0 7 7 8 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 0#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4091#12) (v := 0#64) h6 (by decide) dec_6 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4091#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
    have hd_t2 := step_BNE_not_taken (rs1 := .x7) (rs2 := .x0) hd_t1 (by decide) dec_7 rfl
    have hok0 := outOk_init (ow := 3) hk hkp hpn hiw B
    have hu_set : Reaches reg image s0 9 9 10 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 0#64, r6 := 8#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x6) (rs1 := .x0) (imm := 8#12) (v := 8#64) hd_t2 (by decide) dec_8 rfl) (fun r => by cases r <;> rfl)
    by_cases hltU : k < 8
    · have hult : BitVec.ult (BitVec.ofNat 64 k) (8#64) = true := by simp [BitVec.ult, BitVec.toNat_ofNat]; omega
      have hblt := step_BLTU_taken (rs1 := .x3) (rs2 := .x6) (target := 69) hu_set (by decide) dec_9 hult (by decide)
      have hne0 : BitVec.ofNat 64 k ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbeq := step_BEQ_not_taken (rs1 := .x3) (rs2 := .x0) hblt (by decide) dec_69 hne0
      obtain ⟨rf', m', ook, hfin⟩ := loop_reg_2 hk hkp hpn hiw how B input k 0 _ _ _ _ (by omega) hk (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) hok0 hbeq
      exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hfin
    · have hgeU : ¬ BitVec.ult (BitVec.ofNat 64 k) (8#64) = true := by simp [BitVec.ult, BitVec.toNat_ofNat]; omega
      have hblt := step_BLTU_not_taken (rs1 := .x3) (rs2 := .x6) hu_set (by decide) dec_9 hgeU
      obtain ⟨rf1, m1, r1_1, r2_1, r3_1, r4_1, ok1, ht⟩ := top_fast_loop hk hkp hpn hiw how B input (k / 8) 0 k _ _ _ _ (by omega) (by omega) (by omega) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) rfl hok0 hblt
      by_cases hrem : k % 8 = 0
      · have hbeq := step_BEQ_taken (rs1 := .x3) (rs2 := .x0) (target := 80) ht (by decide) dec_69 (by change rf1.r3 = 0#64; rw [r3_1, hrem]) (by decide)
        have ook : OutOk 2 3 hk B m1 k := outOk_congr (by omega) ok1
        exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hbeq
      · have hne0 : rf1.r3 ≠ 0#64 := by rw [r3_1]; exact bv_ne_of_lt (by omega) (by decide) hrem
        have hbeq := step_BEQ_not_taken (rs1 := .x3) (rs2 := .x0) ht (by decide) dec_69 hne0
        obtain ⟨rf2, m2, ook, hfin⟩ := loop_reg_2 hk hkp hpn hiw how B input (k % 8) (0 + 8 * (k / 8)) _ _ rf1 m1 (by omega) (by omega) r1_1 r2_1 r3_1 r4_1 ok1 hbeq
        exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hfin
  · push_neg at hreg_2
    by_cases hreg_1 : 69 ≤ p
    · obtain ⟨hiw, how⟩ := regime_1_limbs (p := p) hreg_1 (by omega)
      have hd_t1 : Reaches reg image s0 7 7 8 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551615#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4091#12) (v := 18446744073709551615#64) h6 (by decide) dec_6 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4091#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
      have hd_t2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 83) hd_t1 (by decide) dec_7 (by change 18446744073709551615#64 ≠ 0#64; decide) (by decide)
      have hd_ok1 : Reaches reg image s0 84 9 10 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 0#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4092#12) (v := 0#64) hd_t2 (by decide) dec_83 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4092#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
      have hd_ok2 := step_BNE_not_taken (rs1 := .x7) (rs2 := .x0) hd_ok1 (by decide) dec_84 rfl
      have hok0 := outOk_init (ow := 3) hk hkp hpn hiw B
      obtain ⟨rf', m', ook, hfin⟩ := loop_reg_1 hk hkp hpn hiw how B input k 0 _ _ _ _ (by omega) hk (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) hok0 hd_ok2
      have hjal := step_JAL_x0 (target := 80) hfin (by decide) dec_94 (by decide)
      exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hjal
    · push_neg at hreg_1
      obtain ⟨hiw, how⟩ := regime_0_limbs (p := p) (by omega) (by omega)
      have hd_t1 : Reaches reg image s0 7 7 8 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551614#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4091#12) (v := 18446744073709551614#64) h6 (by decide) dec_6 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4091#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
      have hd_t2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 83) hd_t1 (by decide) dec_7 (by change 18446744073709551614#64 ≠ 0#64; decide) (by decide)
      have hd_c1_1 : Reaches reg image s0 84 9 10 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551615#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4092#12) (v := 18446744073709551615#64) hd_t2 (by decide) dec_83 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4092#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
      have hd_c1_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 95) hd_c1_1 (by decide) dec_84 (by change 18446744073709551615#64 ≠ 0#64; decide) (by decide)
      have hok0 := outOk_init (ow := 2) hk hkp hpn hiw B
      obtain ⟨rf', m', ook, hfin⟩ := loop_reg_0 hk hkp hpn hiw how B input k 0 _ _ _ _ (by omega) hk (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) hok0 hd_c1_2
      have hjal := step_JAL_x0 (target := 80) hfin (by decide) dec_103 (by decide)
      exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hjal

end HermiteSVP.Dim256
