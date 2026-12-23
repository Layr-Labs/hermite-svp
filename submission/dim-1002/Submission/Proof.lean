import Submission.Code

namespace HermiteSVP.Dim1002

open Riscv RiscvCandidate RiscvZkvm.Rv64
set_option linter.unusedTactic false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem step_row_1_5 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 1) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 5)
    (B : Basis k) (input : RiscvDimensionInput p B)
    {idx st cy done outOff : Nat} {rf : RF} {m : Word → Word}
    (hidx : idx + 8 < 2 ^ 40)
    (hd0 : (image.code[idx + 0]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 0)))))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 63#6)))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 8)))))
    (hd4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 16)))))
    (hd5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 24)))))
    (hd6 : (image.code[idx + 6]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 32)))))
    (hd7 : (image.code[idx + 7]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)))
    (h : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) idx st cy rf m)
    (hdone : done < k) (hoff_lt : outOff + 32 < 2048) (hoff_eq : outOff % 8 = 0)
    (hr1 : rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * done))
    (hr2 : rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 5) - outOff))
    (hr2_ge : outOff ≤ 8 * (done * 5))
    (hr4 : rf.r4 = BitVec.ofNat 64 (8 * k * 1))
    (hok : OutOk 1 5 hk B m done) :
    ∃ rf' m',
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 1 5 hk B m' (done + 1) ∧
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 8) (st + 8) (cy + 8) rf' m' := by
  have hkk : k * k * 1 ≤ 1002 * 1002 * 5 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hkow : k * 5 ≤ 1002 * 9 := Nat.mul_le_mul (by omega) (by omega)
  have h8kow : 8 * k * 5 = 8 * (k * 5) := by ring
  have hkd : k * done * 1 ≤ k * k * 1 := Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left k (by omega))
  have h8kd : 8 * k * 1 * done = 8 * (k * done * 1) := by ring
  have hdow : done * 5 + 5 ≤ k * 5 := by have := Nat.mul_le_mul_right 5 (show done + 1 ≤ k by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hbits : riscvDimensionEntryBits p + 1 ≤ 64 * 1 := by have := entryBits_le_limbs (p := p); omega
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ (64 * 1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbi := input.2 ⟨done, hdone⟩ ⟨0, hk⟩
  have hbx_lo : -((2 : Int) ^ (64 * 1 - 1)) ≤ B ⟨done, hdone⟩ ⟨0, hk⟩ := by omega
  have hbx_hi : B ⟨done, hdone⟩ ⟨0, hk⟩ < (2 : Int) ^ (64 * 1 - 1) := by omega
  have hok_0 := hok
  have hs_0 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 1) (st + 1) (cy + 1) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 0#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * done + 8 * 0)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) h (by omega) (by simpa [Nat.add_assoc] using hd0) (by change rf.r1 + signExtend12 (0#12) = _; rw [hr1, show signExtend12 (0#12) = BitVec.ofNat 64 (8 * 0) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 0 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_0.2 done hdone 0 (by omega))) (fun r => by cases r <;> rfl)
  have hs_1 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 0)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 5 + 0))) hs_0 (by omega) (by simpa [Nat.add_assoc] using hd1) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 0)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 5 + 0)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_1 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 0) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) hok_0
  have hs_2 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 3) (st + 3) (cy + 3) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63 } _ := reaches_rebind (step_SRAI (rd := .x8) (rs1 := .x7) (shamt := 63#6) (v := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63) hs_1 (by omega) (by simpa [Nat.add_assoc] using hd2) rfl) (fun r => by cases r <;> rfl)
  have hs_3 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 8)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 5 + 1))) hs_2 (by omega) (by simpa [Nat.add_assoc] using hd3) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 8)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 5 + 1)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_2 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 1) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63) hok_1
  have hs_4 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 16)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 5 + 2))) hs_3 (by omega) (by simpa [Nat.add_assoc] using hd4) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 16)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 5 + 2)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_3 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 2) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63) hok_2
  have hs_5 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 24)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 5 + 3))) hs_4 (by omega) (by simpa [Nat.add_assoc] using hd5) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 24)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 5 + 3)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_4 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 3) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63) hok_3
  have hs_6 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 32)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 5 + 4))) hs_5 (by omega) (by simpa [Nat.add_assoc] using hd6) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 32)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 5 + 4)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_5 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 4) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63) hok_4
  have hs_7 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 8) (st + 8) (cy + 8) { rf with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1)), r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63 } _ := reaches_rebind (step_ADD (rd := .x1) (rs1 := .x1) (rs2 := .x4) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1))) hs_6 (by omega) (by simpa [Nat.add_assoc] using hd7) (by change rf.r1 + rf.r4 = _; rw [hr1, hr4, ← BitVec.ofNat_add]; congr 1; ring)) (fun r => by cases r <;> rfl)
  suffices ∃ rf' m',
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 8) (st + 8) (cy + 8) rf' m' ∧
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 1 5 hk B m' (done + 1) by
    obtain ⟨rf', m', hre, h1, h2, h3, h4, h6, ho⟩ := this
    exact ⟨rf', m', h1, h2, h3, h4, h6, ho, hre⟩
  refine ⟨_, _, hs_7, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨fun j hj hjk l hl => ?_, hok_5.2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact hok_5.1 j hlt hjk l hl
  · have hne_l (a b : Nat) (ha : a < 5) (hb : b < 5) (hab : a ≠ b) :
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (j * 5 + a)) ≠
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (j * 5 + b)) :=
      bv_ne_of_lt (by unfold DIMENSION_INPUT_BASE; omega) (by unfold DIMENSION_INPUT_BASE; omega) (by omega)
    interval_cases l
    · simp only [hne_l 0 4 (by omega) (by omega) (by decide), hne_l 0 3 (by omega) (by omega) (by decide), hne_l 0 2 (by omega) (by omega) (by decide), hne_l 0 1 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 1 4 (by omega) (by omega) (by decide), hne_l 1 3 (by omega) (by omega) (by decide), hne_l 1 2 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 1) (l := 1) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 2 4 (by omega) (by omega) (by decide), hne_l 2 3 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 1) (l := 2) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 3 4 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 1) (l := 3) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 1) (l := 4) (by omega) (by omega) hbx_lo hbx_hi

theorem step_row_1_6 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 1) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 6)
    (B : Basis k) (input : RiscvDimensionInput p B)
    {idx st cy done outOff : Nat} {rf : RF} {m : Word → Word}
    (hidx : idx + 9 < 2 ^ 40)
    (hd0 : (image.code[idx + 0]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 0)))))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 63#6)))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 8)))))
    (hd4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 16)))))
    (hd5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 24)))))
    (hd6 : (image.code[idx + 6]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 32)))))
    (hd7 : (image.code[idx + 7]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 40)))))
    (hd8 : (image.code[idx + 8]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)))
    (h : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) idx st cy rf m)
    (hdone : done < k) (hoff_lt : outOff + 40 < 2048) (hoff_eq : outOff % 8 = 0)
    (hr1 : rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * done))
    (hr2 : rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 6) - outOff))
    (hr2_ge : outOff ≤ 8 * (done * 6))
    (hr4 : rf.r4 = BitVec.ofNat 64 (8 * k * 1))
    (hok : OutOk 1 6 hk B m done) :
    ∃ rf' m',
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 1 6 hk B m' (done + 1) ∧
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 9) (st + 9) (cy + 9) rf' m' := by
  have hkk : k * k * 1 ≤ 1002 * 1002 * 5 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hkow : k * 6 ≤ 1002 * 9 := Nat.mul_le_mul (by omega) (by omega)
  have h8kow : 8 * k * 6 = 8 * (k * 6) := by ring
  have hkd : k * done * 1 ≤ k * k * 1 := Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left k (by omega))
  have h8kd : 8 * k * 1 * done = 8 * (k * done * 1) := by ring
  have hdow : done * 6 + 6 ≤ k * 6 := by have := Nat.mul_le_mul_right 6 (show done + 1 ≤ k by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hbits : riscvDimensionEntryBits p + 1 ≤ 64 * 1 := by have := entryBits_le_limbs (p := p); omega
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ (64 * 1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbi := input.2 ⟨done, hdone⟩ ⟨0, hk⟩
  have hbx_lo : -((2 : Int) ^ (64 * 1 - 1)) ≤ B ⟨done, hdone⟩ ⟨0, hk⟩ := by omega
  have hbx_hi : B ⟨done, hdone⟩ ⟨0, hk⟩ < (2 : Int) ^ (64 * 1 - 1) := by omega
  have hok_0 := hok
  have hs_0 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 1) (st + 1) (cy + 1) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 0#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * done + 8 * 0)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) h (by omega) (by simpa [Nat.add_assoc] using hd0) (by change rf.r1 + signExtend12 (0#12) = _; rw [hr1, show signExtend12 (0#12) = BitVec.ofNat 64 (8 * 0) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 0 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_0.2 done hdone 0 (by omega))) (fun r => by cases r <;> rfl)
  have hs_1 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 0)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 6 + 0))) hs_0 (by omega) (by simpa [Nat.add_assoc] using hd1) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 0)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 6 + 0)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_1 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 0) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) hok_0
  have hs_2 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 3) (st + 3) (cy + 3) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63 } _ := reaches_rebind (step_SRAI (rd := .x8) (rs1 := .x7) (shamt := 63#6) (v := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63) hs_1 (by omega) (by simpa [Nat.add_assoc] using hd2) rfl) (fun r => by cases r <;> rfl)
  have hs_3 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 8)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 6 + 1))) hs_2 (by omega) (by simpa [Nat.add_assoc] using hd3) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 8)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 6 + 1)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_2 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 1) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63) hok_1
  have hs_4 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 16)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 6 + 2))) hs_3 (by omega) (by simpa [Nat.add_assoc] using hd4) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 16)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 6 + 2)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_3 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 2) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63) hok_2
  have hs_5 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 24)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 6 + 3))) hs_4 (by omega) (by simpa [Nat.add_assoc] using hd5) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 24)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 6 + 3)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_4 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 3) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63) hok_3
  have hs_6 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 32)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 6 + 4))) hs_5 (by omega) (by simpa [Nat.add_assoc] using hd6) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 32)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 6 + 4)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_5 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 4) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63) hok_4
  have hs_7 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 40)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 6 + 5))) hs_6 (by omega) (by simpa [Nat.add_assoc] using hd7) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 40)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 6 + 5)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_6 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 5) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63) hok_5
  have hs_8 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 9) (st + 9) (cy + 9) { rf with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1)), r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) 63 } _ := reaches_rebind (step_ADD (rd := .x1) (rs1 := .x1) (rs2 := .x4) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1))) hs_7 (by omega) (by simpa [Nat.add_assoc] using hd8) (by change rf.r1 + rf.r4 = _; rw [hr1, hr4, ← BitVec.ofNat_add]; congr 1; ring)) (fun r => by cases r <;> rfl)
  suffices ∃ rf' m',
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 9) (st + 9) (cy + 9) rf' m' ∧
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 1 6 hk B m' (done + 1) by
    obtain ⟨rf', m', hre, h1, h2, h3, h4, h6, ho⟩ := this
    exact ⟨rf', m', h1, h2, h3, h4, h6, ho, hre⟩
  refine ⟨_, _, hs_8, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨fun j hj hjk l hl => ?_, hok_6.2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact hok_6.1 j hlt hjk l hl
  · have hne_l (a b : Nat) (ha : a < 6) (hb : b < 6) (hab : a ≠ b) :
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (j * 6 + a)) ≠
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (j * 6 + b)) :=
      bv_ne_of_lt (by unfold DIMENSION_INPUT_BASE; omega) (by unfold DIMENSION_INPUT_BASE; omega) (by omega)
    interval_cases l
    · simp only [hne_l 0 5 (by omega) (by omega) (by decide), hne_l 0 4 (by omega) (by omega) (by decide), hne_l 0 3 (by omega) (by omega) (by decide), hne_l 0 2 (by omega) (by omega) (by decide), hne_l 0 1 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 1 5 (by omega) (by omega) (by decide), hne_l 1 4 (by omega) (by omega) (by decide), hne_l 1 3 (by omega) (by omega) (by decide), hne_l 1 2 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 1) (l := 1) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 2 5 (by omega) (by omega) (by decide), hne_l 2 4 (by omega) (by omega) (by decide), hne_l 2 3 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 1) (l := 2) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 3 5 (by omega) (by omega) (by decide), hne_l 3 4 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 1) (l := 3) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 4 5 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 1) (l := 4) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 1) (l := 5) (by omega) (by omega) hbx_lo hbx_hi

theorem step_row_2_6 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 2) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 6)
    (B : Basis k) (input : RiscvDimensionInput p B)
    {idx st cy done outOff : Nat} {rf : RF} {m : Word → Word}
    (hidx : idx + 10 < 2 ^ 40)
    (hd0 : (image.code[idx + 0]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 0)))))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (8#12))))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 8)))))
    (hd4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 63#6)))
    (hd5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 16)))))
    (hd6 : (image.code[idx + 6]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 24)))))
    (hd7 : (image.code[idx + 7]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 32)))))
    (hd8 : (image.code[idx + 8]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 40)))))
    (hd9 : (image.code[idx + 9]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)))
    (h : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) idx st cy rf m)
    (hdone : done < k) (hoff_lt : outOff + 40 < 2048) (hoff_eq : outOff % 8 = 0)
    (hr1 : rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * done))
    (hr2 : rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 6) - outOff))
    (hr2_ge : outOff ≤ 8 * (done * 6))
    (hr4 : rf.r4 = BitVec.ofNat 64 (8 * k * 2))
    (hok : OutOk 2 6 hk B m done) :
    ∃ rf' m',
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 2 6 hk B m' (done + 1) ∧
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 10) (st + 10) (cy + 10) rf' m' := by
  have hkk : k * k * 2 ≤ 1002 * 1002 * 5 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hkow : k * 6 ≤ 1002 * 9 := Nat.mul_le_mul (by omega) (by omega)
  have h8kow : 8 * k * 6 = 8 * (k * 6) := by ring
  have hkd : k * done * 2 ≤ k * k * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left k (by omega))
  have h8kd : 8 * k * 2 * done = 8 * (k * done * 2) := by ring
  have hdow : done * 6 + 6 ≤ k * 6 := by have := Nat.mul_le_mul_right 6 (show done + 1 ≤ k by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hbits : riscvDimensionEntryBits p + 1 ≤ 64 * 2 := by have := entryBits_le_limbs (p := p); omega
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ (64 * 2 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbi := input.2 ⟨done, hdone⟩ ⟨0, hk⟩
  have hbx_lo : -((2 : Int) ^ (64 * 2 - 1)) ≤ B ⟨done, hdone⟩ ⟨0, hk⟩ := by omega
  have hbx_hi : B ⟨done, hdone⟩ ⟨0, hk⟩ < (2 : Int) ^ (64 * 2 - 1) := by omega
  have hok_0 := hok
  have hs_0 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 1) (st + 1) (cy + 1) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 0#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * done + 8 * 0)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) h (by omega) (by simpa [Nat.add_assoc] using hd0) (by change rf.r1 + signExtend12 (0#12) = _; rw [hr1, show signExtend12 (0#12) = BitVec.ofNat 64 (8 * 0) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 0 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_0.2 done hdone 0 (by omega))) (fun r => by cases r <;> rfl)
  have hs_1 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 0)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 6 + 0))) hs_0 (by omega) (by simpa [Nat.add_assoc] using hd1) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 0)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 6 + 0)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_1 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 0) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) hok_0
  have hs_2 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 3) (st + 3) (cy + 3) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * done + 8 * 1)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) hs_1 (by omega) (by simpa [Nat.add_assoc] using hd2) (by change rf.r1 + signExtend12 (8#12) = _; rw [hr1, show signExtend12 (8#12) = BitVec.ofNat 64 (8 * 1) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 1 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_1.2 done hdone 1 (by omega))) (fun r => by cases r <;> rfl)
  have hs_3 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 8)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 6 + 1))) hs_2 (by omega) (by simpa [Nat.add_assoc] using hd3) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 8)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 6 + 1)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_2 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 1) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) hok_1
  have hs_4 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 5) (st + 5) (cy + 5) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63 } _ := reaches_rebind (step_SRAI (rd := .x8) (rs1 := .x7) (shamt := 63#6) (v := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63) hs_3 (by omega) (by simpa [Nat.add_assoc] using hd4) rfl) (fun r => by cases r <;> rfl)
  have hs_5 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 16)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 6 + 2))) hs_4 (by omega) (by simpa [Nat.add_assoc] using hd5) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 16)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 6 + 2)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_3 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 2) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63) hok_2
  have hs_6 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 24)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 6 + 3))) hs_5 (by omega) (by simpa [Nat.add_assoc] using hd6) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 24)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 6 + 3)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_4 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 3) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63) hok_3
  have hs_7 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 32)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 6 + 4))) hs_6 (by omega) (by simpa [Nat.add_assoc] using hd7) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 32)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 6 + 4)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_5 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 4) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63) hok_4
  have hs_8 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 40)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 6 + 5))) hs_7 (by omega) (by simpa [Nat.add_assoc] using hd8) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 40)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 6 + 5)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_6 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 5) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63) hok_5
  have hs_9 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 10) (st + 10) (cy + 10) { rf with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * (done + 1)), r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63 } _ := reaches_rebind (step_ADD (rd := .x1) (rs1 := .x1) (rs2 := .x4) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * (done + 1))) hs_8 (by omega) (by simpa [Nat.add_assoc] using hd9) (by change rf.r1 + rf.r4 = _; rw [hr1, hr4, ← BitVec.ofNat_add]; congr 1; ring)) (fun r => by cases r <;> rfl)
  suffices ∃ rf' m',
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 10) (st + 10) (cy + 10) rf' m' ∧
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 2 6 hk B m' (done + 1) by
    obtain ⟨rf', m', hre, h1, h2, h3, h4, h6, ho⟩ := this
    exact ⟨rf', m', h1, h2, h3, h4, h6, ho, hre⟩
  refine ⟨_, _, hs_9, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨fun j hj hjk l hl => ?_, hok_6.2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact hok_6.1 j hlt hjk l hl
  · have hne_l (a b : Nat) (ha : a < 6) (hb : b < 6) (hab : a ≠ b) :
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (j * 6 + a)) ≠
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (j * 6 + b)) :=
      bv_ne_of_lt (by unfold DIMENSION_INPUT_BASE; omega) (by unfold DIMENSION_INPUT_BASE; omega) (by omega)
    interval_cases l
    · simp only [hne_l 0 5 (by omega) (by omega) (by decide), hne_l 0 4 (by omega) (by omega) (by decide), hne_l 0 3 (by omega) (by omega) (by decide), hne_l 0 2 (by omega) (by omega) (by decide), hne_l 0 1 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 1 5 (by omega) (by omega) (by decide), hne_l 1 4 (by omega) (by omega) (by decide), hne_l 1 3 (by omega) (by omega) (by decide), hne_l 1 2 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 2 5 (by omega) (by omega) (by decide), hne_l 2 4 (by omega) (by omega) (by decide), hne_l 2 3 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 2) (l := 2) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 3 5 (by omega) (by omega) (by decide), hne_l 3 4 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 2) (l := 3) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 4 5 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 2) (l := 4) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 2) (l := 5) (by omega) (by omega) hbx_lo hbx_hi

theorem step_row_2_7 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 2) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 7)
    (B : Basis k) (input : RiscvDimensionInput p B)
    {idx st cy done outOff : Nat} {rf : RF} {m : Word → Word}
    (hidx : idx + 11 < 2 ^ 40)
    (hd0 : (image.code[idx + 0]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 0)))))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (8#12))))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 8)))))
    (hd4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 63#6)))
    (hd5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 16)))))
    (hd6 : (image.code[idx + 6]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 24)))))
    (hd7 : (image.code[idx + 7]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 32)))))
    (hd8 : (image.code[idx + 8]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 40)))))
    (hd9 : (image.code[idx + 9]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 48)))))
    (hd10 : (image.code[idx + 10]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)))
    (h : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) idx st cy rf m)
    (hdone : done < k) (hoff_lt : outOff + 48 < 2048) (hoff_eq : outOff % 8 = 0)
    (hr1 : rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * done))
    (hr2 : rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 7) - outOff))
    (hr2_ge : outOff ≤ 8 * (done * 7))
    (hr4 : rf.r4 = BitVec.ofNat 64 (8 * k * 2))
    (hok : OutOk 2 7 hk B m done) :
    ∃ rf' m',
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 2 7 hk B m' (done + 1) ∧
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 11) (st + 11) (cy + 11) rf' m' := by
  have hkk : k * k * 2 ≤ 1002 * 1002 * 5 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hkow : k * 7 ≤ 1002 * 9 := Nat.mul_le_mul (by omega) (by omega)
  have h8kow : 8 * k * 7 = 8 * (k * 7) := by ring
  have hkd : k * done * 2 ≤ k * k * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left k (by omega))
  have h8kd : 8 * k * 2 * done = 8 * (k * done * 2) := by ring
  have hdow : done * 7 + 7 ≤ k * 7 := by have := Nat.mul_le_mul_right 7 (show done + 1 ≤ k by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hbits : riscvDimensionEntryBits p + 1 ≤ 64 * 2 := by have := entryBits_le_limbs (p := p); omega
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ (64 * 2 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbi := input.2 ⟨done, hdone⟩ ⟨0, hk⟩
  have hbx_lo : -((2 : Int) ^ (64 * 2 - 1)) ≤ B ⟨done, hdone⟩ ⟨0, hk⟩ := by omega
  have hbx_hi : B ⟨done, hdone⟩ ⟨0, hk⟩ < (2 : Int) ^ (64 * 2 - 1) := by omega
  have hok_0 := hok
  have hs_0 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 1) (st + 1) (cy + 1) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 0#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * done + 8 * 0)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) h (by omega) (by simpa [Nat.add_assoc] using hd0) (by change rf.r1 + signExtend12 (0#12) = _; rw [hr1, show signExtend12 (0#12) = BitVec.ofNat 64 (8 * 0) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 0 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_0.2 done hdone 0 (by omega))) (fun r => by cases r <;> rfl)
  have hs_1 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 0)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 7 + 0))) hs_0 (by omega) (by simpa [Nat.add_assoc] using hd1) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 0)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 7 + 0)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_1 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 0) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) hok_0
  have hs_2 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 3) (st + 3) (cy + 3) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * done + 8 * 1)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) hs_1 (by omega) (by simpa [Nat.add_assoc] using hd2) (by change rf.r1 + signExtend12 (8#12) = _; rw [hr1, show signExtend12 (8#12) = BitVec.ofNat 64 (8 * 1) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 1 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_1.2 done hdone 1 (by omega))) (fun r => by cases r <;> rfl)
  have hs_3 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 8)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 7 + 1))) hs_2 (by omega) (by simpa [Nat.add_assoc] using hd3) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 8)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 7 + 1)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_2 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 1) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) hok_1
  have hs_4 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 5) (st + 5) (cy + 5) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63 } _ := reaches_rebind (step_SRAI (rd := .x8) (rs1 := .x7) (shamt := 63#6) (v := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63) hs_3 (by omega) (by simpa [Nat.add_assoc] using hd4) rfl) (fun r => by cases r <;> rfl)
  have hs_5 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 16)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 7 + 2))) hs_4 (by omega) (by simpa [Nat.add_assoc] using hd5) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 16)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 7 + 2)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_3 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 2) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63) hok_2
  have hs_6 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 24)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 7 + 3))) hs_5 (by omega) (by simpa [Nat.add_assoc] using hd6) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 24)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 7 + 3)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_4 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 3) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63) hok_3
  have hs_7 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 32)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 7 + 4))) hs_6 (by omega) (by simpa [Nat.add_assoc] using hd7) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 32)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 7 + 4)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_5 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 4) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63) hok_4
  have hs_8 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 40)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 7 + 5))) hs_7 (by omega) (by simpa [Nat.add_assoc] using hd8) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 40)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 7 + 5)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_6 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 5) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63) hok_5
  have hs_9 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 48)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 7 + 6))) hs_8 (by omega) (by simpa [Nat.add_assoc] using hd9) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 48)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 7 + 6)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_7 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 6) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63) hok_6
  have hs_10 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 11) (st + 11) (cy + 11) { rf with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * (done + 1)), r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) 63 } _ := reaches_rebind (step_ADD (rd := .x1) (rs1 := .x1) (rs2 := .x4) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * (done + 1))) hs_9 (by omega) (by simpa [Nat.add_assoc] using hd10) (by change rf.r1 + rf.r4 = _; rw [hr1, hr4, ← BitVec.ofNat_add]; congr 1; ring)) (fun r => by cases r <;> rfl)
  suffices ∃ rf' m',
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 11) (st + 11) (cy + 11) rf' m' ∧
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 2 7 hk B m' (done + 1) by
    obtain ⟨rf', m', hre, h1, h2, h3, h4, h6, ho⟩ := this
    exact ⟨rf', m', h1, h2, h3, h4, h6, ho, hre⟩
  refine ⟨_, _, hs_10, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨fun j hj hjk l hl => ?_, hok_7.2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact hok_7.1 j hlt hjk l hl
  · have hne_l (a b : Nat) (ha : a < 7) (hb : b < 7) (hab : a ≠ b) :
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (j * 7 + a)) ≠
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (j * 7 + b)) :=
      bv_ne_of_lt (by unfold DIMENSION_INPUT_BASE; omega) (by unfold DIMENSION_INPUT_BASE; omega) (by omega)
    interval_cases l
    · simp only [hne_l 0 6 (by omega) (by omega) (by decide), hne_l 0 5 (by omega) (by omega) (by decide), hne_l 0 4 (by omega) (by omega) (by decide), hne_l 0 3 (by omega) (by omega) (by decide), hne_l 0 2 (by omega) (by omega) (by decide), hne_l 0 1 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 1 6 (by omega) (by omega) (by decide), hne_l 1 5 (by omega) (by omega) (by decide), hne_l 1 4 (by omega) (by omega) (by decide), hne_l 1 3 (by omega) (by omega) (by decide), hne_l 1 2 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 2 6 (by omega) (by omega) (by decide), hne_l 2 5 (by omega) (by omega) (by decide), hne_l 2 4 (by omega) (by omega) (by decide), hne_l 2 3 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 2) (l := 2) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 3 6 (by omega) (by omega) (by decide), hne_l 3 5 (by omega) (by omega) (by decide), hne_l 3 4 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 2) (l := 3) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 4 6 (by omega) (by omega) (by decide), hne_l 4 5 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 2) (l := 4) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 5 6 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 2) (l := 5) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 2) (l := 6) (by omega) (by omega) hbx_lo hbx_hi

theorem step_row_3_7 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 3) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 7)
    (B : Basis k) (input : RiscvDimensionInput p B)
    {idx st cy done outOff : Nat} {rf : RF} {m : Word → Word}
    (hidx : idx + 12 < 2 ^ 40)
    (hd0 : (image.code[idx + 0]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 0)))))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (8#12))))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 8)))))
    (hd4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (16#12))))
    (hd5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 16)))))
    (hd6 : (image.code[idx + 6]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 63#6)))
    (hd7 : (image.code[idx + 7]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 24)))))
    (hd8 : (image.code[idx + 8]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 32)))))
    (hd9 : (image.code[idx + 9]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 40)))))
    (hd10 : (image.code[idx + 10]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 48)))))
    (hd11 : (image.code[idx + 11]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)))
    (h : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) idx st cy rf m)
    (hdone : done < k) (hoff_lt : outOff + 48 < 2048) (hoff_eq : outOff % 8 = 0)
    (hr1 : rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 3 * done))
    (hr2 : rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 7) - outOff))
    (hr2_ge : outOff ≤ 8 * (done * 7))
    (hr4 : rf.r4 = BitVec.ofNat 64 (8 * k * 3))
    (hok : OutOk 3 7 hk B m done) :
    ∃ rf' m',
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 3 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 3 7 hk B m' (done + 1) ∧
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 12) (st + 12) (cy + 12) rf' m' := by
  have hkk : k * k * 3 ≤ 1002 * 1002 * 5 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hkow : k * 7 ≤ 1002 * 9 := Nat.mul_le_mul (by omega) (by omega)
  have h8kow : 8 * k * 7 = 8 * (k * 7) := by ring
  have hkd : k * done * 3 ≤ k * k * 3 := Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left k (by omega))
  have h8kd : 8 * k * 3 * done = 8 * (k * done * 3) := by ring
  have hdow : done * 7 + 7 ≤ k * 7 := by have := Nat.mul_le_mul_right 7 (show done + 1 ≤ k by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hbits : riscvDimensionEntryBits p + 1 ≤ 64 * 3 := by have := entryBits_le_limbs (p := p); omega
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ (64 * 3 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbi := input.2 ⟨done, hdone⟩ ⟨0, hk⟩
  have hbx_lo : -((2 : Int) ^ (64 * 3 - 1)) ≤ B ⟨done, hdone⟩ ⟨0, hk⟩ := by omega
  have hbx_hi : B ⟨done, hdone⟩ ⟨0, hk⟩ < (2 : Int) ^ (64 * 3 - 1) := by omega
  have hok_0 := hok
  have hs_0 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 1) (st + 1) (cy + 1) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 0#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 3 * done + 8 * 0)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) h (by omega) (by simpa [Nat.add_assoc] using hd0) (by change rf.r1 + signExtend12 (0#12) = _; rw [hr1, show signExtend12 (0#12) = BitVec.ofNat 64 (8 * 0) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 0 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_0.2 done hdone 0 (by omega))) (fun r => by cases r <;> rfl)
  have hs_1 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 0)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 7 + 0))) hs_0 (by omega) (by simpa [Nat.add_assoc] using hd1) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 0)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 7 + 0)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_1 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 0) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) hok_0
  have hs_2 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 3) (st + 3) (cy + 3) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 3 * done + 8 * 1)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) hs_1 (by omega) (by simpa [Nat.add_assoc] using hd2) (by change rf.r1 + signExtend12 (8#12) = _; rw [hr1, show signExtend12 (8#12) = BitVec.ofNat 64 (8 * 1) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 1 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_1.2 done hdone 1 (by omega))) (fun r => by cases r <;> rfl)
  have hs_3 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 8)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 7 + 1))) hs_2 (by omega) (by simpa [Nat.add_assoc] using hd3) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 8)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 7 + 1)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_2 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 1) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) hok_1
  have hs_4 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 5) (st + 5) (cy + 5) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 16#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 3 * done + 8 * 2)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) hs_3 (by omega) (by simpa [Nat.add_assoc] using hd4) (by change rf.r1 + signExtend12 (16#12) = _; rw [hr1, show signExtend12 (16#12) = BitVec.ofNat 64 (8 * 2) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 2 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_2.2 done hdone 2 (by omega))) (fun r => by cases r <;> rfl)
  have hs_5 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 16)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 7 + 2))) hs_4 (by omega) (by simpa [Nat.add_assoc] using hd5) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 16)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 7 + 2)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_3 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 2) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) hok_2
  have hs_6 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 7) (st + 7) (cy + 7) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) 63 } _ := reaches_rebind (step_SRAI (rd := .x8) (rs1 := .x7) (shamt := 63#6) (v := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) 63) hs_5 (by omega) (by simpa [Nat.add_assoc] using hd6) rfl) (fun r => by cases r <;> rfl)
  have hs_7 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 24)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 7 + 3))) hs_6 (by omega) (by simpa [Nat.add_assoc] using hd7) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 24)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 7 + 3)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_4 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 3) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) 63) hok_3
  have hs_8 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 32)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 7 + 4))) hs_7 (by omega) (by simpa [Nat.add_assoc] using hd8) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 32)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 7 + 4)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_5 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 4) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) 63) hok_4
  have hs_9 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 40)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 7 + 5))) hs_8 (by omega) (by simpa [Nat.add_assoc] using hd9) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 40)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 7 + 5)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_6 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 5) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) 63) hok_5
  have hs_10 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 48)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 7 + 6))) hs_9 (by omega) (by simpa [Nat.add_assoc] using hd10) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 48)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 7 + 6)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_7 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 6) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) 63) hok_6
  have hs_11 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 12) (st + 12) (cy + 12) { rf with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 3 * (done + 1)), r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) 63 } _ := reaches_rebind (step_ADD (rd := .x1) (rs1 := .x1) (rs2 := .x4) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 3 * (done + 1))) hs_10 (by omega) (by simpa [Nat.add_assoc] using hd11) (by change rf.r1 + rf.r4 = _; rw [hr1, hr4, ← BitVec.ofNat_add]; congr 1; ring)) (fun r => by cases r <;> rfl)
  suffices ∃ rf' m',
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 12) (st + 12) (cy + 12) rf' m' ∧
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 3 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 3 7 hk B m' (done + 1) by
    obtain ⟨rf', m', hre, h1, h2, h3, h4, h6, ho⟩ := this
    exact ⟨rf', m', h1, h2, h3, h4, h6, ho, hre⟩
  refine ⟨_, _, hs_11, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨fun j hj hjk l hl => ?_, hok_7.2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact hok_7.1 j hlt hjk l hl
  · have hne_l (a b : Nat) (ha : a < 7) (hb : b < 7) (hab : a ≠ b) :
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (j * 7 + a)) ≠
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (j * 7 + b)) :=
      bv_ne_of_lt (by unfold DIMENSION_INPUT_BASE; omega) (by unfold DIMENSION_INPUT_BASE; omega) (by omega)
    interval_cases l
    · simp only [hne_l 0 6 (by omega) (by omega) (by decide), hne_l 0 5 (by omega) (by omega) (by decide), hne_l 0 4 (by omega) (by omega) (by decide), hne_l 0 3 (by omega) (by omega) (by decide), hne_l 0 2 (by omega) (by omega) (by decide), hne_l 0 1 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 1 6 (by omega) (by omega) (by decide), hne_l 1 5 (by omega) (by omega) (by decide), hne_l 1 4 (by omega) (by omega) (by decide), hne_l 1 3 (by omega) (by omega) (by decide), hne_l 1 2 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 2 6 (by omega) (by omega) (by decide), hne_l 2 5 (by omega) (by omega) (by decide), hne_l 2 4 (by omega) (by omega) (by decide), hne_l 2 3 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 3 6 (by omega) (by omega) (by decide), hne_l 3 5 (by omega) (by omega) (by decide), hne_l 3 4 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 3) (l := 3) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 4 6 (by omega) (by omega) (by decide), hne_l 4 5 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 3) (l := 4) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 5 6 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 3) (l := 5) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 3) (l := 6) (by omega) (by omega) hbx_lo hbx_hi

theorem step_row_3_8 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 3) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 8)
    (B : Basis k) (input : RiscvDimensionInput p B)
    {idx st cy done outOff : Nat} {rf : RF} {m : Word → Word}
    (hidx : idx + 13 < 2 ^ 40)
    (hd0 : (image.code[idx + 0]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 0)))))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (8#12))))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 8)))))
    (hd4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (16#12))))
    (hd5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 16)))))
    (hd6 : (image.code[idx + 6]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 63#6)))
    (hd7 : (image.code[idx + 7]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 24)))))
    (hd8 : (image.code[idx + 8]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 32)))))
    (hd9 : (image.code[idx + 9]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 40)))))
    (hd10 : (image.code[idx + 10]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 48)))))
    (hd11 : (image.code[idx + 11]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 56)))))
    (hd12 : (image.code[idx + 12]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)))
    (h : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) idx st cy rf m)
    (hdone : done < k) (hoff_lt : outOff + 56 < 2048) (hoff_eq : outOff % 8 = 0)
    (hr1 : rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 3 * done))
    (hr2 : rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 8) - outOff))
    (hr2_ge : outOff ≤ 8 * (done * 8))
    (hr4 : rf.r4 = BitVec.ofNat 64 (8 * k * 3))
    (hok : OutOk 3 8 hk B m done) :
    ∃ rf' m',
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 3 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 3 8 hk B m' (done + 1) ∧
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 13) (st + 13) (cy + 13) rf' m' := by
  have hkk : k * k * 3 ≤ 1002 * 1002 * 5 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hkow : k * 8 ≤ 1002 * 9 := Nat.mul_le_mul (by omega) (by omega)
  have h8kow : 8 * k * 8 = 8 * (k * 8) := by ring
  have hkd : k * done * 3 ≤ k * k * 3 := Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left k (by omega))
  have h8kd : 8 * k * 3 * done = 8 * (k * done * 3) := by ring
  have hdow : done * 8 + 8 ≤ k * 8 := by have := Nat.mul_le_mul_right 8 (show done + 1 ≤ k by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hbits : riscvDimensionEntryBits p + 1 ≤ 64 * 3 := by have := entryBits_le_limbs (p := p); omega
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ (64 * 3 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbi := input.2 ⟨done, hdone⟩ ⟨0, hk⟩
  have hbx_lo : -((2 : Int) ^ (64 * 3 - 1)) ≤ B ⟨done, hdone⟩ ⟨0, hk⟩ := by omega
  have hbx_hi : B ⟨done, hdone⟩ ⟨0, hk⟩ < (2 : Int) ^ (64 * 3 - 1) := by omega
  have hok_0 := hok
  have hs_0 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 1) (st + 1) (cy + 1) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 0#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 3 * done + 8 * 0)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) h (by omega) (by simpa [Nat.add_assoc] using hd0) (by change rf.r1 + signExtend12 (0#12) = _; rw [hr1, show signExtend12 (0#12) = BitVec.ofNat 64 (8 * 0) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 0 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_0.2 done hdone 0 (by omega))) (fun r => by cases r <;> rfl)
  have hs_1 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 0)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 8 + 0))) hs_0 (by omega) (by simpa [Nat.add_assoc] using hd1) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 0)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 8 + 0)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_1 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 0) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) hok_0
  have hs_2 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 3) (st + 3) (cy + 3) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 3 * done + 8 * 1)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) hs_1 (by omega) (by simpa [Nat.add_assoc] using hd2) (by change rf.r1 + signExtend12 (8#12) = _; rw [hr1, show signExtend12 (8#12) = BitVec.ofNat 64 (8 * 1) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 1 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_1.2 done hdone 1 (by omega))) (fun r => by cases r <;> rfl)
  have hs_3 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 8)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 8 + 1))) hs_2 (by omega) (by simpa [Nat.add_assoc] using hd3) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 8)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 8 + 1)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_2 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 1) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) hok_1
  have hs_4 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 5) (st + 5) (cy + 5) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 16#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 3 * done + 8 * 2)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) hs_3 (by omega) (by simpa [Nat.add_assoc] using hd4) (by change rf.r1 + signExtend12 (16#12) = _; rw [hr1, show signExtend12 (16#12) = BitVec.ofNat 64 (8 * 2) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 2 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_2.2 done hdone 2 (by omega))) (fun r => by cases r <;> rfl)
  have hs_5 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 16)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 8 + 2))) hs_4 (by omega) (by simpa [Nat.add_assoc] using hd5) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 16)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 8 + 2)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_3 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 2) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) hok_2
  have hs_6 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 7) (st + 7) (cy + 7) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) 63 } _ := reaches_rebind (step_SRAI (rd := .x8) (rs1 := .x7) (shamt := 63#6) (v := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) 63) hs_5 (by omega) (by simpa [Nat.add_assoc] using hd6) rfl) (fun r => by cases r <;> rfl)
  have hs_7 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 24)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 8 + 3))) hs_6 (by omega) (by simpa [Nat.add_assoc] using hd7) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 24)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 8 + 3)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_4 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 3) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) 63) hok_3
  have hs_8 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 32)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 8 + 4))) hs_7 (by omega) (by simpa [Nat.add_assoc] using hd8) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 32)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 8 + 4)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_5 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 4) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) 63) hok_4
  have hs_9 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 40)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 8 + 5))) hs_8 (by omega) (by simpa [Nat.add_assoc] using hd9) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 40)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 8 + 5)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_6 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 5) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) 63) hok_5
  have hs_10 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 48)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 8 + 6))) hs_9 (by omega) (by simpa [Nat.add_assoc] using hd10) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 48)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 8 + 6)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_7 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 6) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) 63) hok_6
  have hs_11 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 56)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 8 + 7))) hs_10 (by omega) (by simpa [Nat.add_assoc] using hd11) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 56)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 8 + 7)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_8 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 7) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) 63) hok_7
  have hs_12 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 13) (st + 13) (cy + 13) { rf with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 3 * (done + 1)), r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) 63 } _ := reaches_rebind (step_ADD (rd := .x1) (rs1 := .x1) (rs2 := .x4) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 3 * (done + 1))) hs_11 (by omega) (by simpa [Nat.add_assoc] using hd12) (by change rf.r1 + rf.r4 = _; rw [hr1, hr4, ← BitVec.ofNat_add]; congr 1; ring)) (fun r => by cases r <;> rfl)
  suffices ∃ rf' m',
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 13) (st + 13) (cy + 13) rf' m' ∧
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 3 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 3 8 hk B m' (done + 1) by
    obtain ⟨rf', m', hre, h1, h2, h3, h4, h6, ho⟩ := this
    exact ⟨rf', m', h1, h2, h3, h4, h6, ho, hre⟩
  refine ⟨_, _, hs_12, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨fun j hj hjk l hl => ?_, hok_8.2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact hok_8.1 j hlt hjk l hl
  · have hne_l (a b : Nat) (ha : a < 8) (hb : b < 8) (hab : a ≠ b) :
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (j * 8 + a)) ≠
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (j * 8 + b)) :=
      bv_ne_of_lt (by unfold DIMENSION_INPUT_BASE; omega) (by unfold DIMENSION_INPUT_BASE; omega) (by omega)
    interval_cases l
    · simp only [hne_l 0 7 (by omega) (by omega) (by decide), hne_l 0 6 (by omega) (by omega) (by decide), hne_l 0 5 (by omega) (by omega) (by decide), hne_l 0 4 (by omega) (by omega) (by decide), hne_l 0 3 (by omega) (by omega) (by decide), hne_l 0 2 (by omega) (by omega) (by decide), hne_l 0 1 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 1 7 (by omega) (by omega) (by decide), hne_l 1 6 (by omega) (by omega) (by decide), hne_l 1 5 (by omega) (by omega) (by decide), hne_l 1 4 (by omega) (by omega) (by decide), hne_l 1 3 (by omega) (by omega) (by decide), hne_l 1 2 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 2 7 (by omega) (by omega) (by decide), hne_l 2 6 (by omega) (by omega) (by decide), hne_l 2 5 (by omega) (by omega) (by decide), hne_l 2 4 (by omega) (by omega) (by decide), hne_l 2 3 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 3 7 (by omega) (by omega) (by decide), hne_l 3 6 (by omega) (by omega) (by decide), hne_l 3 5 (by omega) (by omega) (by decide), hne_l 3 4 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 3) (l := 3) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 4 7 (by omega) (by omega) (by decide), hne_l 4 6 (by omega) (by omega) (by decide), hne_l 4 5 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 3) (l := 4) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 5 7 (by omega) (by omega) (by decide), hne_l 5 6 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 3) (l := 5) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 6 7 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 3) (l := 6) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 3) (l := 7) (by omega) (by omega) hbx_lo hbx_hi

theorem step_row_4_8 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 4) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 8)
    (B : Basis k) (input : RiscvDimensionInput p B)
    {idx st cy done outOff : Nat} {rf : RF} {m : Word → Word}
    (hidx : idx + 14 < 2 ^ 40)
    (hd0 : (image.code[idx + 0]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 0)))))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (8#12))))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 8)))))
    (hd4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (16#12))))
    (hd5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 16)))))
    (hd6 : (image.code[idx + 6]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (24#12))))
    (hd7 : (image.code[idx + 7]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 24)))))
    (hd8 : (image.code[idx + 8]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 63#6)))
    (hd9 : (image.code[idx + 9]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 32)))))
    (hd10 : (image.code[idx + 10]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 40)))))
    (hd11 : (image.code[idx + 11]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 48)))))
    (hd12 : (image.code[idx + 12]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 56)))))
    (hd13 : (image.code[idx + 13]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)))
    (h : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) idx st cy rf m)
    (hdone : done < k) (hoff_lt : outOff + 56 < 2048) (hoff_eq : outOff % 8 = 0)
    (hr1 : rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * done))
    (hr2 : rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 8) - outOff))
    (hr2_ge : outOff ≤ 8 * (done * 8))
    (hr4 : rf.r4 = BitVec.ofNat 64 (8 * k * 4))
    (hok : OutOk 4 8 hk B m done) :
    ∃ rf' m',
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 4 8 hk B m' (done + 1) ∧
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 14) (st + 14) (cy + 14) rf' m' := by
  have hkk : k * k * 4 ≤ 1002 * 1002 * 5 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hkow : k * 8 ≤ 1002 * 9 := Nat.mul_le_mul (by omega) (by omega)
  have h8kow : 8 * k * 8 = 8 * (k * 8) := by ring
  have hkd : k * done * 4 ≤ k * k * 4 := Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left k (by omega))
  have h8kd : 8 * k * 4 * done = 8 * (k * done * 4) := by ring
  have hdow : done * 8 + 8 ≤ k * 8 := by have := Nat.mul_le_mul_right 8 (show done + 1 ≤ k by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hbits : riscvDimensionEntryBits p + 1 ≤ 64 * 4 := by have := entryBits_le_limbs (p := p); omega
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ (64 * 4 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbi := input.2 ⟨done, hdone⟩ ⟨0, hk⟩
  have hbx_lo : -((2 : Int) ^ (64 * 4 - 1)) ≤ B ⟨done, hdone⟩ ⟨0, hk⟩ := by omega
  have hbx_hi : B ⟨done, hdone⟩ ⟨0, hk⟩ < (2 : Int) ^ (64 * 4 - 1) := by omega
  have hok_0 := hok
  have hs_0 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 1) (st + 1) (cy + 1) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 0#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * done + 8 * 0)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) h (by omega) (by simpa [Nat.add_assoc] using hd0) (by change rf.r1 + signExtend12 (0#12) = _; rw [hr1, show signExtend12 (0#12) = BitVec.ofNat 64 (8 * 0) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 0 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_0.2 done hdone 0 (by omega))) (fun r => by cases r <;> rfl)
  have hs_1 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 0)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 8 + 0))) hs_0 (by omega) (by simpa [Nat.add_assoc] using hd1) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 0)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 8 + 0)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_1 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 0) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) hok_0
  have hs_2 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 3) (st + 3) (cy + 3) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * done + 8 * 1)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) hs_1 (by omega) (by simpa [Nat.add_assoc] using hd2) (by change rf.r1 + signExtend12 (8#12) = _; rw [hr1, show signExtend12 (8#12) = BitVec.ofNat 64 (8 * 1) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 1 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_1.2 done hdone 1 (by omega))) (fun r => by cases r <;> rfl)
  have hs_3 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 8)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 8 + 1))) hs_2 (by omega) (by simpa [Nat.add_assoc] using hd3) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 8)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 8 + 1)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_2 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 1) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) hok_1
  have hs_4 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 5) (st + 5) (cy + 5) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 16#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * done + 8 * 2)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) hs_3 (by omega) (by simpa [Nat.add_assoc] using hd4) (by change rf.r1 + signExtend12 (16#12) = _; rw [hr1, show signExtend12 (16#12) = BitVec.ofNat 64 (8 * 2) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 2 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_2.2 done hdone 2 (by omega))) (fun r => by cases r <;> rfl)
  have hs_5 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 16)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 8 + 2))) hs_4 (by omega) (by simpa [Nat.add_assoc] using hd5) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 16)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 8 + 2)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_3 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 2) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) hok_2
  have hs_6 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 7) (st + 7) (cy + 7) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 24#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * done + 8 * 3)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) hs_5 (by omega) (by simpa [Nat.add_assoc] using hd6) (by change rf.r1 + signExtend12 (24#12) = _; rw [hr1, show signExtend12 (24#12) = BitVec.ofNat 64 (8 * 3) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 3 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_3.2 done hdone 3 (by omega))) (fun r => by cases r <;> rfl)
  have hs_7 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 24)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 8 + 3))) hs_6 (by omega) (by simpa [Nat.add_assoc] using hd7) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 24)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 8 + 3)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_4 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 3) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) hok_3
  have hs_8 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 9) (st + 9) (cy + 9) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) 63 } _ := reaches_rebind (step_SRAI (rd := .x8) (rs1 := .x7) (shamt := 63#6) (v := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) 63) hs_7 (by omega) (by simpa [Nat.add_assoc] using hd8) rfl) (fun r => by cases r <;> rfl)
  have hs_9 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 32)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 8 + 4))) hs_8 (by omega) (by simpa [Nat.add_assoc] using hd9) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 32)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 8 + 4)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_5 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 4) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) 63) hok_4
  have hs_10 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 40)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 8 + 5))) hs_9 (by omega) (by simpa [Nat.add_assoc] using hd10) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 40)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 8 + 5)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_6 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 5) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) 63) hok_5
  have hs_11 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 48)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 8 + 6))) hs_10 (by omega) (by simpa [Nat.add_assoc] using hd11) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 48)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 8 + 6)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_7 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 6) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) 63) hok_6
  have hs_12 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 56)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 8 + 7))) hs_11 (by omega) (by simpa [Nat.add_assoc] using hd12) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 56)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 8 + 7)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_8 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 7) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) 63) hok_7
  have hs_13 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 14) (st + 14) (cy + 14) { rf with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * (done + 1)), r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) 63 } _ := reaches_rebind (step_ADD (rd := .x1) (rs1 := .x1) (rs2 := .x4) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * (done + 1))) hs_12 (by omega) (by simpa [Nat.add_assoc] using hd13) (by change rf.r1 + rf.r4 = _; rw [hr1, hr4, ← BitVec.ofNat_add]; congr 1; ring)) (fun r => by cases r <;> rfl)
  suffices ∃ rf' m',
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 14) (st + 14) (cy + 14) rf' m' ∧
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 4 8 hk B m' (done + 1) by
    obtain ⟨rf', m', hre, h1, h2, h3, h4, h6, ho⟩ := this
    exact ⟨rf', m', h1, h2, h3, h4, h6, ho, hre⟩
  refine ⟨_, _, hs_13, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨fun j hj hjk l hl => ?_, hok_8.2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact hok_8.1 j hlt hjk l hl
  · have hne_l (a b : Nat) (ha : a < 8) (hb : b < 8) (hab : a ≠ b) :
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (j * 8 + a)) ≠
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (j * 8 + b)) :=
      bv_ne_of_lt (by unfold DIMENSION_INPUT_BASE; omega) (by unfold DIMENSION_INPUT_BASE; omega) (by omega)
    interval_cases l
    · simp only [hne_l 0 7 (by omega) (by omega) (by decide), hne_l 0 6 (by omega) (by omega) (by decide), hne_l 0 5 (by omega) (by omega) (by decide), hne_l 0 4 (by omega) (by omega) (by decide), hne_l 0 3 (by omega) (by omega) (by decide), hne_l 0 2 (by omega) (by omega) (by decide), hne_l 0 1 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 1 7 (by omega) (by omega) (by decide), hne_l 1 6 (by omega) (by omega) (by decide), hne_l 1 5 (by omega) (by omega) (by decide), hne_l 1 4 (by omega) (by omega) (by decide), hne_l 1 3 (by omega) (by omega) (by decide), hne_l 1 2 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 2 7 (by omega) (by omega) (by decide), hne_l 2 6 (by omega) (by omega) (by decide), hne_l 2 5 (by omega) (by omega) (by decide), hne_l 2 4 (by omega) (by omega) (by decide), hne_l 2 3 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 3 7 (by omega) (by omega) (by decide), hne_l 3 6 (by omega) (by omega) (by decide), hne_l 3 5 (by omega) (by omega) (by decide), hne_l 3 4 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 4 7 (by omega) (by omega) (by decide), hne_l 4 6 (by omega) (by omega) (by decide), hne_l 4 5 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 4) (l := 4) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 5 7 (by omega) (by omega) (by decide), hne_l 5 6 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 4) (l := 5) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 6 7 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 4) (l := 6) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 4) (l := 7) (by omega) (by omega) hbx_lo hbx_hi

theorem step_row_4_9 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 4) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 9)
    (B : Basis k) (input : RiscvDimensionInput p B)
    {idx st cy done outOff : Nat} {rf : RF} {m : Word → Word}
    (hidx : idx + 15 < 2 ^ 40)
    (hd0 : (image.code[idx + 0]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 0)))))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (8#12))))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 8)))))
    (hd4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (16#12))))
    (hd5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 16)))))
    (hd6 : (image.code[idx + 6]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (24#12))))
    (hd7 : (image.code[idx + 7]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 24)))))
    (hd8 : (image.code[idx + 8]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 63#6)))
    (hd9 : (image.code[idx + 9]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 32)))))
    (hd10 : (image.code[idx + 10]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 40)))))
    (hd11 : (image.code[idx + 11]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 48)))))
    (hd12 : (image.code[idx + 12]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 56)))))
    (hd13 : (image.code[idx + 13]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 64)))))
    (hd14 : (image.code[idx + 14]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)))
    (h : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) idx st cy rf m)
    (hdone : done < k) (hoff_lt : outOff + 64 < 2048) (hoff_eq : outOff % 8 = 0)
    (hr1 : rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * done))
    (hr2 : rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 9) - outOff))
    (hr2_ge : outOff ≤ 8 * (done * 9))
    (hr4 : rf.r4 = BitVec.ofNat 64 (8 * k * 4))
    (hok : OutOk 4 9 hk B m done) :
    ∃ rf' m',
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 4 9 hk B m' (done + 1) ∧
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 15) (st + 15) (cy + 15) rf' m' := by
  have hkk : k * k * 4 ≤ 1002 * 1002 * 5 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hkow : k * 9 ≤ 1002 * 9 := Nat.mul_le_mul (by omega) (by omega)
  have h8kow : 8 * k * 9 = 8 * (k * 9) := by ring
  have hkd : k * done * 4 ≤ k * k * 4 := Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left k (by omega))
  have h8kd : 8 * k * 4 * done = 8 * (k * done * 4) := by ring
  have hdow : done * 9 + 9 ≤ k * 9 := by have := Nat.mul_le_mul_right 9 (show done + 1 ≤ k by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hbits : riscvDimensionEntryBits p + 1 ≤ 64 * 4 := by have := entryBits_le_limbs (p := p); omega
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ (64 * 4 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbi := input.2 ⟨done, hdone⟩ ⟨0, hk⟩
  have hbx_lo : -((2 : Int) ^ (64 * 4 - 1)) ≤ B ⟨done, hdone⟩ ⟨0, hk⟩ := by omega
  have hbx_hi : B ⟨done, hdone⟩ ⟨0, hk⟩ < (2 : Int) ^ (64 * 4 - 1) := by omega
  have hok_0 := hok
  have hs_0 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 1) (st + 1) (cy + 1) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 0#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * done + 8 * 0)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) h (by omega) (by simpa [Nat.add_assoc] using hd0) (by change rf.r1 + signExtend12 (0#12) = _; rw [hr1, show signExtend12 (0#12) = BitVec.ofNat 64 (8 * 0) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 0 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_0.2 done hdone 0 (by omega))) (fun r => by cases r <;> rfl)
  have hs_1 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 0)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 9 + 0))) hs_0 (by omega) (by simpa [Nat.add_assoc] using hd1) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 0)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 9 + 0)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_1 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 0) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) hok_0
  have hs_2 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 3) (st + 3) (cy + 3) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * done + 8 * 1)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) hs_1 (by omega) (by simpa [Nat.add_assoc] using hd2) (by change rf.r1 + signExtend12 (8#12) = _; rw [hr1, show signExtend12 (8#12) = BitVec.ofNat 64 (8 * 1) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 1 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_1.2 done hdone 1 (by omega))) (fun r => by cases r <;> rfl)
  have hs_3 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 8)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 9 + 1))) hs_2 (by omega) (by simpa [Nat.add_assoc] using hd3) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 8)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 9 + 1)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_2 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 1) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) hok_1
  have hs_4 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 5) (st + 5) (cy + 5) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 16#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * done + 8 * 2)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) hs_3 (by omega) (by simpa [Nat.add_assoc] using hd4) (by change rf.r1 + signExtend12 (16#12) = _; rw [hr1, show signExtend12 (16#12) = BitVec.ofNat 64 (8 * 2) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 2 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_2.2 done hdone 2 (by omega))) (fun r => by cases r <;> rfl)
  have hs_5 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 16)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 9 + 2))) hs_4 (by omega) (by simpa [Nat.add_assoc] using hd5) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 16)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 9 + 2)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_3 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 2) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) hok_2
  have hs_6 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 7) (st + 7) (cy + 7) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 24#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * done + 8 * 3)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) hs_5 (by omega) (by simpa [Nat.add_assoc] using hd6) (by change rf.r1 + signExtend12 (24#12) = _; rw [hr1, show signExtend12 (24#12) = BitVec.ofNat 64 (8 * 3) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 3 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_3.2 done hdone 3 (by omega))) (fun r => by cases r <;> rfl)
  have hs_7 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 24)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 9 + 3))) hs_6 (by omega) (by simpa [Nat.add_assoc] using hd7) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 24)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 9 + 3)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_4 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 3) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) hok_3
  have hs_8 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 9) (st + 9) (cy + 9) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) 63 } _ := reaches_rebind (step_SRAI (rd := .x8) (rs1 := .x7) (shamt := 63#6) (v := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) 63) hs_7 (by omega) (by simpa [Nat.add_assoc] using hd8) rfl) (fun r => by cases r <;> rfl)
  have hs_9 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 32)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 9 + 4))) hs_8 (by omega) (by simpa [Nat.add_assoc] using hd9) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 32)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 9 + 4)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_5 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 4) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) 63) hok_4
  have hs_10 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 40)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 9 + 5))) hs_9 (by omega) (by simpa [Nat.add_assoc] using hd10) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 40)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 9 + 5)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_6 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 5) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) 63) hok_5
  have hs_11 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 48)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 9 + 6))) hs_10 (by omega) (by simpa [Nat.add_assoc] using hd11) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 48)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 9 + 6)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_7 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 6) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) 63) hok_6
  have hs_12 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 56)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 9 + 7))) hs_11 (by omega) (by simpa [Nat.add_assoc] using hd12) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 56)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 9 + 7)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_8 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 7) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) 63) hok_7
  have hs_13 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 64)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 9 + 8))) hs_12 (by omega) (by simpa [Nat.add_assoc] using hd13) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 64)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 9 + 8)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_9 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 8) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) 63) hok_8
  have hs_14 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 15) (st + 15) (cy + 15) { rf with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * (done + 1)), r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) 63 } _ := reaches_rebind (step_ADD (rd := .x1) (rs1 := .x1) (rs2 := .x4) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * (done + 1))) hs_13 (by omega) (by simpa [Nat.add_assoc] using hd14) (by change rf.r1 + rf.r4 = _; rw [hr1, hr4, ← BitVec.ofNat_add]; congr 1; ring)) (fun r => by cases r <;> rfl)
  suffices ∃ rf' m',
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 15) (st + 15) (cy + 15) rf' m' ∧
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 4 9 hk B m' (done + 1) by
    obtain ⟨rf', m', hre, h1, h2, h3, h4, h6, ho⟩ := this
    exact ⟨rf', m', h1, h2, h3, h4, h6, ho, hre⟩
  refine ⟨_, _, hs_14, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨fun j hj hjk l hl => ?_, hok_9.2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact hok_9.1 j hlt hjk l hl
  · have hne_l (a b : Nat) (ha : a < 9) (hb : b < 9) (hab : a ≠ b) :
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (j * 9 + a)) ≠
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (j * 9 + b)) :=
      bv_ne_of_lt (by unfold DIMENSION_INPUT_BASE; omega) (by unfold DIMENSION_INPUT_BASE; omega) (by omega)
    interval_cases l
    · simp only [hne_l 0 8 (by omega) (by omega) (by decide), hne_l 0 7 (by omega) (by omega) (by decide), hne_l 0 6 (by omega) (by omega) (by decide), hne_l 0 5 (by omega) (by omega) (by decide), hne_l 0 4 (by omega) (by omega) (by decide), hne_l 0 3 (by omega) (by omega) (by decide), hne_l 0 2 (by omega) (by omega) (by decide), hne_l 0 1 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 1 8 (by omega) (by omega) (by decide), hne_l 1 7 (by omega) (by omega) (by decide), hne_l 1 6 (by omega) (by omega) (by decide), hne_l 1 5 (by omega) (by omega) (by decide), hne_l 1 4 (by omega) (by omega) (by decide), hne_l 1 3 (by omega) (by omega) (by decide), hne_l 1 2 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 2 8 (by omega) (by omega) (by decide), hne_l 2 7 (by omega) (by omega) (by decide), hne_l 2 6 (by omega) (by omega) (by decide), hne_l 2 5 (by omega) (by omega) (by decide), hne_l 2 4 (by omega) (by omega) (by decide), hne_l 2 3 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 3 8 (by omega) (by omega) (by decide), hne_l 3 7 (by omega) (by omega) (by decide), hne_l 3 6 (by omega) (by omega) (by decide), hne_l 3 5 (by omega) (by omega) (by decide), hne_l 3 4 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 4 8 (by omega) (by omega) (by decide), hne_l 4 7 (by omega) (by omega) (by decide), hne_l 4 6 (by omega) (by omega) (by decide), hne_l 4 5 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 4) (l := 4) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 5 8 (by omega) (by omega) (by decide), hne_l 5 7 (by omega) (by omega) (by decide), hne_l 5 6 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 4) (l := 5) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 6 8 (by omega) (by omega) (by decide), hne_l 6 7 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 4) (l := 6) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 7 8 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 4) (l := 7) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 4) (l := 8) (by omega) (by omega) hbx_lo hbx_hi

theorem step_row_5_9 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 5) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 9)
    (B : Basis k) (input : RiscvDimensionInput p B)
    {idx st cy done outOff : Nat} {rf : RF} {m : Word → Word}
    (hidx : idx + 16 < 2 ^ 40)
    (hd0 : (image.code[idx + 0]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 0)))))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (8#12))))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 8)))))
    (hd4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (16#12))))
    (hd5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 16)))))
    (hd6 : (image.code[idx + 6]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (24#12))))
    (hd7 : (image.code[idx + 7]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 24)))))
    (hd8 : (image.code[idx + 8]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (32#12))))
    (hd9 : (image.code[idx + 9]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (BitVec.ofNat 12 (outOff + 32)))))
    (hd10 : (image.code[idx + 10]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 63#6)))
    (hd11 : (image.code[idx + 11]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 40)))))
    (hd12 : (image.code[idx + 12]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 48)))))
    (hd13 : (image.code[idx + 13]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 56)))))
    (hd14 : (image.code[idx + 14]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (BitVec.ofNat 12 (outOff + 64)))))
    (hd15 : (image.code[idx + 15]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)))
    (h : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) idx st cy rf m)
    (hdone : done < k) (hoff_lt : outOff + 64 < 2048) (hoff_eq : outOff % 8 = 0)
    (hr1 : rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 5 * done))
    (hr2 : rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * (done * 9) - outOff))
    (hr2_ge : outOff ≤ 8 * (done * 9))
    (hr4 : rf.r4 = BitVec.ofNat 64 (8 * k * 5))
    (hok : OutOk 5 9 hk B m done) :
    ∃ rf' m',
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 5 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 5 9 hk B m' (done + 1) ∧
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 16) (st + 16) (cy + 16) rf' m' := by
  have hkk : k * k * 5 ≤ 1002 * 1002 * 5 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hkow : k * 9 ≤ 1002 * 9 := Nat.mul_le_mul (by omega) (by omega)
  have h8kow : 8 * k * 9 = 8 * (k * 9) := by ring
  have hkd : k * done * 5 ≤ k * k * 5 := Nat.mul_le_mul_right 5 (Nat.mul_le_mul_left k (by omega))
  have h8kd : 8 * k * 5 * done = 8 * (k * done * 5) := by ring
  have hdow : done * 9 + 9 ≤ k * 9 := by have := Nat.mul_le_mul_right 9 (show done + 1 ≤ k by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hbits : riscvDimensionEntryBits p + 1 ≤ 64 * 5 := by have := entryBits_le_limbs (p := p); omega
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ (64 * 5 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbi := input.2 ⟨done, hdone⟩ ⟨0, hk⟩
  have hbx_lo : -((2 : Int) ^ (64 * 5 - 1)) ≤ B ⟨done, hdone⟩ ⟨0, hk⟩ := by omega
  have hbx_hi : B ⟨done, hdone⟩ ⟨0, hk⟩ < (2 : Int) ^ (64 * 5 - 1) := by omega
  have hok_0 := hok
  have hs_0 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 1) (st + 1) (cy + 1) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 0#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 5 * done + 8 * 0)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) h (by omega) (by simpa [Nat.add_assoc] using hd0) (by change rf.r1 + signExtend12 (0#12) = _; rw [hr1, show signExtend12 (0#12) = BitVec.ofNat 64 (8 * 0) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 0 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_0.2 done hdone 0 (by omega))) (fun r => by cases r <;> rfl)
  have hs_1 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 0)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * (done * 9 + 0))) hs_0 (by omega) (by simpa [Nat.add_assoc] using hd1) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 0)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 9 + 0)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_1 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 0) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 0) hok_0
  have hs_2 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 3) (st + 3) (cy + 3) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 5 * done + 8 * 1)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) hs_1 (by omega) (by simpa [Nat.add_assoc] using hd2) (by change rf.r1 + signExtend12 (8#12) = _; rw [hr1, show signExtend12 (8#12) = BitVec.ofNat 64 (8 * 1) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 1 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_1.2 done hdone 1 (by omega))) (fun r => by cases r <;> rfl)
  have hs_3 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 8)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * (done * 9 + 1))) hs_2 (by omega) (by simpa [Nat.add_assoc] using hd3) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 8)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 9 + 1)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_2 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 1) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 1) hok_1
  have hs_4 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 5) (st + 5) (cy + 5) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 16#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 5 * done + 8 * 2)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) hs_3 (by omega) (by simpa [Nat.add_assoc] using hd4) (by change rf.r1 + signExtend12 (16#12) = _; rw [hr1, show signExtend12 (16#12) = BitVec.ofNat 64 (8 * 2) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 2 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_2.2 done hdone 2 (by omega))) (fun r => by cases r <;> rfl)
  have hs_5 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 16)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * (done * 9 + 2))) hs_4 (by omega) (by simpa [Nat.add_assoc] using hd5) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 16)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 9 + 2)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_3 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 2) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 2) hok_2
  have hs_6 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 7) (st + 7) (cy + 7) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 24#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 5 * done + 8 * 3)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) hs_5 (by omega) (by simpa [Nat.add_assoc] using hd6) (by change rf.r1 + signExtend12 (24#12) = _; rw [hr1, show signExtend12 (24#12) = BitVec.ofNat 64 (8 * 3) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 3 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_3.2 done hdone 3 (by omega))) (fun r => by cases r <;> rfl)
  have hs_7 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 24)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * (done * 9 + 3))) hs_6 (by omega) (by simpa [Nat.add_assoc] using hd7) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 24)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 9 + 3)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_4 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 3) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 3) hok_3
  have hs_8 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 9) (st + 9) (cy + 9) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 4 } _ := reaches_rebind (step_LD (rd := .x7) (rs1 := .x1) (off := 32#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 5 * done + 8 * 4)) (v := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 4) hs_7 (by omega) (by simpa [Nat.add_assoc] using hd8) (by change rf.r1 + signExtend12 (32#12) = _; rw [hr1, show signExtend12 (32#12) = BitVec.ofNat 64 (8 * 4) by decide, ← BitVec.ofNat_add]) (permits_in hiw hkp hpn done 4 hdone (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (hok_4.2 done hdone 4 (by omega))) (fun r => by cases r <;> rfl)
  have hs_9 := step_SD (rs1 := .x2) (rs2 := .x7) (off := BitVec.ofNat 12 (outOff + 32)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * (done * 9 + 4))) hs_8 (by omega) (by simpa [Nat.add_assoc] using hd9) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 32)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 9 + 4)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_5 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 4) (by omega) (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 4) hok_4
  have hs_10 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 11) (st + 11) (cy + 11) { rf with r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 4, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 4) 63 } _ := reaches_rebind (step_SRAI (rd := .x8) (rs1 := .x7) (shamt := 63#6) (v := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 4) 63) hs_9 (by omega) (by simpa [Nat.add_assoc] using hd10) rfl) (fun r => by cases r <;> rfl)
  have hs_11 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 40)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * (done * 9 + 5))) hs_10 (by omega) (by simpa [Nat.add_assoc] using hd11) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 40)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 9 + 5)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_6 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 5) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 4) 63) hok_5
  have hs_12 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 48)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * (done * 9 + 6))) hs_11 (by omega) (by simpa [Nat.add_assoc] using hd12) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 48)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 9 + 6)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_7 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 6) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 4) 63) hok_6
  have hs_13 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 56)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * (done * 9 + 7))) hs_12 (by omega) (by simpa [Nat.add_assoc] using hd13) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 56)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 9 + 7)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_8 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 7) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 4) 63) hok_7
  have hs_14 := step_SD (rs1 := .x2) (rs2 := .x8) (off := BitVec.ofNat 12 (outOff + 64)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * (done * 9 + 8))) hs_13 (by omega) (by simpa [Nat.add_assoc] using hd14) (by change rf.r2 + signExtend12 (BitVec.ofNat 12 (outOff + 64)) = _; rw [hr2, signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]; congr 1; omega) (permits_out hiw how hkp hpn (8 * (done * 9 + 8)) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have hok_9 := outOk_write_out hk (by omega) (by omega) (by omega) B hdone (l0 := 8) (by omega) (BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 4) 63) hok_8
  have hs_15 : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 16) (st + 16) (cy + 16) { rf with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 5 * (done + 1)), r7 := signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 4, r8 := BitVec.sshiftRight (signedLimb (B ⟨done, hdone⟩ ⟨0, hk⟩) 4) 63 } _ := reaches_rebind (step_ADD (rd := .x1) (rs1 := .x1) (rs2 := .x4) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 5 * (done + 1))) hs_14 (by omega) (by simpa [Nat.add_assoc] using hd15) (by change rf.r1 + rf.r4 = _; rw [hr1, hr4, ← BitVec.ofNat_add]; congr 1; ring)) (fun r => by cases r <;> rfl)
  suffices ∃ rf' m',
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) (idx + 16) (st + 16) (cy + 16) rf' m' ∧
      rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 5 * (done + 1)) ∧
      rf'.r2 = rf.r2 ∧ rf'.r3 = rf.r3 ∧ rf'.r4 = rf.r4 ∧ rf'.r6 = rf.r6 ∧
      OutOk 5 9 hk B m' (done + 1) by
    obtain ⟨rf', m', hre, h1, h2, h3, h4, h6, ho⟩ := this
    exact ⟨rf', m', h1, h2, h3, h4, h6, ho, hre⟩
  refine ⟨_, _, hs_15, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨fun j hj hjk l hl => ?_, hok_9.2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact hok_9.1 j hlt hjk l hl
  · have hne_l (a b : Nat) (ha : a < 9) (hb : b < 9) (hab : a ≠ b) :
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * (j * 9 + a)) ≠
        BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * (j * 9 + b)) :=
      bv_ne_of_lt (by unfold DIMENSION_INPUT_BASE; omega) (by unfold DIMENSION_INPUT_BASE; omega) (by omega)
    interval_cases l
    · simp only [hne_l 0 8 (by omega) (by omega) (by decide), hne_l 0 7 (by omega) (by omega) (by decide), hne_l 0 6 (by omega) (by omega) (by decide), hne_l 0 5 (by omega) (by omega) (by decide), hne_l 0 4 (by omega) (by omega) (by decide), hne_l 0 3 (by omega) (by omega) (by decide), hne_l 0 2 (by omega) (by omega) (by decide), hne_l 0 1 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 1 8 (by omega) (by omega) (by decide), hne_l 1 7 (by omega) (by omega) (by decide), hne_l 1 6 (by omega) (by omega) (by decide), hne_l 1 5 (by omega) (by omega) (by decide), hne_l 1 4 (by omega) (by omega) (by decide), hne_l 1 3 (by omega) (by omega) (by decide), hne_l 1 2 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 2 8 (by omega) (by omega) (by decide), hne_l 2 7 (by omega) (by omega) (by decide), hne_l 2 6 (by omega) (by omega) (by decide), hne_l 2 5 (by omega) (by omega) (by decide), hne_l 2 4 (by omega) (by omega) (by decide), hne_l 2 3 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 3 8 (by omega) (by omega) (by decide), hne_l 3 7 (by omega) (by omega) (by decide), hne_l 3 6 (by omega) (by omega) (by decide), hne_l 3 5 (by omega) (by omega) (by decide), hne_l 3 4 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 4 8 (by omega) (by omega) (by decide), hne_l 4 7 (by omega) (by omega) (by decide), hne_l 4 6 (by omega) (by omega) (by decide), hne_l 4 5 (by omega) (by omega) (by decide), ↓reduceIte]; rfl
    · simp only [hne_l 5 8 (by omega) (by omega) (by decide), hne_l 5 7 (by omega) (by omega) (by decide), hne_l 5 6 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 5) (l := 5) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 6 8 (by omega) (by omega) (by decide), hne_l 6 7 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 5) (l := 6) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [hne_l 7 8 (by omega) (by omega) (by decide), ↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 5) (l := 7) (by omega) (by omega) hbx_lo hbx_hi
    · simp only [↓reduceIte]; exact sshiftRight63_signedLimb_eq (x := B ⟨j, hdone⟩ ⟨0, hk⟩) (iw := 5) (l := 8) (by omega) (by omega) hbx_lo hbx_hi

theorem top_fast_loop {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 5) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 9)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    ∀ q done rem st cy rf m,
      done + rem = k → rem = 16 * q + rem % 16 → 0 < q →
      rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 5 * done) →
      rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * (done * 9)) →
      rf.r3 = BitVec.ofNat 64 rem →
      rf.r4 = BitVec.ofNat 64 (8 * k * 5) →
      rf.r6 = 16#64 →
      OutOk 5 9 hk B m done →
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 10 st cy rf m →
      ∃ rf' m',
        rf'.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 5 * (done + 16 * q)) ∧
        rf'.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * ((done + 16 * q) * 9)) ∧
        rf'.r3 = BitVec.ofNat 64 (rem % 16) ∧
        rf'.r4 = BitVec.ofNat 64 (8 * k * 5) ∧
        OutOk 5 9 hk B m' (done + 16 * q) ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 269 (st + 259 * q) (cy + 259 * q) rf' m' := by
  intro q; induction q with
  | zero => intro _ _ _ _ _ _ _ _ hq; omega
  | succ q ih =>
    intro done rem st cy rf m hsum hrem _ hr1 hr2 hr3 hr4 hr6 hok h
    obtain ⟨rf_0, m_0, r1_0, r2_0, r3_0, r4_0, r6_0, ok_0, hu_0⟩ := step_row_5_9 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_10 dec_11 dec_12 dec_13 dec_14 dec_15 dec_16 dec_17 dec_18 dec_19 dec_20 dec_21 dec_22 dec_23 dec_24 dec_25 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    obtain ⟨rf_1, m_1, r1_1, r2_1, r3_1, r4_1, r6_1, ok_1, hu_1⟩ := step_row_5_9 hk hkp hpn hiw how B input (outOff := 72) (by decide) dec_26 dec_27 dec_28 dec_29 dec_30 dec_31 dec_32 dec_33 dec_34 dec_35 dec_36 dec_37 dec_38 dec_39 dec_40 dec_41 hu_0 (by omega) (by omega) (by omega) r1_0 (by rw [r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_0, hr4]) ok_0
    obtain ⟨rf_2, m_2, r1_2, r2_2, r3_2, r4_2, r6_2, ok_2, hu_2⟩ := step_row_5_9 hk hkp hpn hiw how B input (outOff := 144) (by decide) dec_42 dec_43 dec_44 dec_45 dec_46 dec_47 dec_48 dec_49 dec_50 dec_51 dec_52 dec_53 dec_54 dec_55 dec_56 dec_57 hu_1 (by omega) (by omega) (by omega) r1_1 (by rw [r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_1, r4_0, hr4]) ok_1
    obtain ⟨rf_3, m_3, r1_3, r2_3, r3_3, r4_3, r6_3, ok_3, hu_3⟩ := step_row_5_9 hk hkp hpn hiw how B input (outOff := 216) (by decide) dec_58 dec_59 dec_60 dec_61 dec_62 dec_63 dec_64 dec_65 dec_66 dec_67 dec_68 dec_69 dec_70 dec_71 dec_72 dec_73 hu_2 (by omega) (by omega) (by omega) r1_2 (by rw [r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_2, r4_1, r4_0, hr4]) ok_2
    obtain ⟨rf_4, m_4, r1_4, r2_4, r3_4, r4_4, r6_4, ok_4, hu_4⟩ := step_row_5_9 hk hkp hpn hiw how B input (outOff := 288) (by decide) dec_74 dec_75 dec_76 dec_77 dec_78 dec_79 dec_80 dec_81 dec_82 dec_83 dec_84 dec_85 dec_86 dec_87 dec_88 dec_89 hu_3 (by omega) (by omega) (by omega) r1_3 (by rw [r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_3, r4_2, r4_1, r4_0, hr4]) ok_3
    obtain ⟨rf_5, m_5, r1_5, r2_5, r3_5, r4_5, r6_5, ok_5, hu_5⟩ := step_row_5_9 hk hkp hpn hiw how B input (outOff := 360) (by decide) dec_90 dec_91 dec_92 dec_93 dec_94 dec_95 dec_96 dec_97 dec_98 dec_99 dec_100 dec_101 dec_102 dec_103 dec_104 dec_105 hu_4 (by omega) (by omega) (by omega) r1_4 (by rw [r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_4
    obtain ⟨rf_6, m_6, r1_6, r2_6, r3_6, r4_6, r6_6, ok_6, hu_6⟩ := step_row_5_9 hk hkp hpn hiw how B input (outOff := 432) (by decide) dec_106 dec_107 dec_108 dec_109 dec_110 dec_111 dec_112 dec_113 dec_114 dec_115 dec_116 dec_117 dec_118 dec_119 dec_120 dec_121 hu_5 (by omega) (by omega) (by omega) r1_5 (by rw [r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_5
    obtain ⟨rf_7, m_7, r1_7, r2_7, r3_7, r4_7, r6_7, ok_7, hu_7⟩ := step_row_5_9 hk hkp hpn hiw how B input (outOff := 504) (by decide) dec_122 dec_123 dec_124 dec_125 dec_126 dec_127 dec_128 dec_129 dec_130 dec_131 dec_132 dec_133 dec_134 dec_135 dec_136 dec_137 hu_6 (by omega) (by omega) (by omega) r1_6 (by rw [r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_6
    obtain ⟨rf_8, m_8, r1_8, r2_8, r3_8, r4_8, r6_8, ok_8, hu_8⟩ := step_row_5_9 hk hkp hpn hiw how B input (outOff := 576) (by decide) dec_138 dec_139 dec_140 dec_141 dec_142 dec_143 dec_144 dec_145 dec_146 dec_147 dec_148 dec_149 dec_150 dec_151 dec_152 dec_153 hu_7 (by omega) (by omega) (by omega) r1_7 (by rw [r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_7
    obtain ⟨rf_9, m_9, r1_9, r2_9, r3_9, r4_9, r6_9, ok_9, hu_9⟩ := step_row_5_9 hk hkp hpn hiw how B input (outOff := 648) (by decide) dec_154 dec_155 dec_156 dec_157 dec_158 dec_159 dec_160 dec_161 dec_162 dec_163 dec_164 dec_165 dec_166 dec_167 dec_168 dec_169 hu_8 (by omega) (by omega) (by omega) r1_8 (by rw [r2_8, r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_8, r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_8
    obtain ⟨rf_10, m_10, r1_10, r2_10, r3_10, r4_10, r6_10, ok_10, hu_10⟩ := step_row_5_9 hk hkp hpn hiw how B input (outOff := 720) (by decide) dec_170 dec_171 dec_172 dec_173 dec_174 dec_175 dec_176 dec_177 dec_178 dec_179 dec_180 dec_181 dec_182 dec_183 dec_184 dec_185 hu_9 (by omega) (by omega) (by omega) r1_9 (by rw [r2_9, r2_8, r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_9, r4_8, r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_9
    obtain ⟨rf_11, m_11, r1_11, r2_11, r3_11, r4_11, r6_11, ok_11, hu_11⟩ := step_row_5_9 hk hkp hpn hiw how B input (outOff := 792) (by decide) dec_186 dec_187 dec_188 dec_189 dec_190 dec_191 dec_192 dec_193 dec_194 dec_195 dec_196 dec_197 dec_198 dec_199 dec_200 dec_201 hu_10 (by omega) (by omega) (by omega) r1_10 (by rw [r2_10, r2_9, r2_8, r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_10, r4_9, r4_8, r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_10
    obtain ⟨rf_12, m_12, r1_12, r2_12, r3_12, r4_12, r6_12, ok_12, hu_12⟩ := step_row_5_9 hk hkp hpn hiw how B input (outOff := 864) (by decide) dec_202 dec_203 dec_204 dec_205 dec_206 dec_207 dec_208 dec_209 dec_210 dec_211 dec_212 dec_213 dec_214 dec_215 dec_216 dec_217 hu_11 (by omega) (by omega) (by omega) r1_11 (by rw [r2_11, r2_10, r2_9, r2_8, r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_11, r4_10, r4_9, r4_8, r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_11
    obtain ⟨rf_13, m_13, r1_13, r2_13, r3_13, r4_13, r6_13, ok_13, hu_13⟩ := step_row_5_9 hk hkp hpn hiw how B input (outOff := 936) (by decide) dec_218 dec_219 dec_220 dec_221 dec_222 dec_223 dec_224 dec_225 dec_226 dec_227 dec_228 dec_229 dec_230 dec_231 dec_232 dec_233 hu_12 (by omega) (by omega) (by omega) r1_12 (by rw [r2_12, r2_11, r2_10, r2_9, r2_8, r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_12, r4_11, r4_10, r4_9, r4_8, r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_12
    obtain ⟨rf_14, m_14, r1_14, r2_14, r3_14, r4_14, r6_14, ok_14, hu_14⟩ := step_row_5_9 hk hkp hpn hiw how B input (outOff := 1008) (by decide) dec_234 dec_235 dec_236 dec_237 dec_238 dec_239 dec_240 dec_241 dec_242 dec_243 dec_244 dec_245 dec_246 dec_247 dec_248 dec_249 hu_13 (by omega) (by omega) (by omega) r1_13 (by rw [r2_13, r2_12, r2_11, r2_10, r2_9, r2_8, r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_13, r4_12, r4_11, r4_10, r4_9, r4_8, r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_13
    obtain ⟨rf_15, m_15, r1_15, r2_15, r3_15, r4_15, r6_15, ok_15, hu_15⟩ := step_row_5_9 hk hkp hpn hiw how B input (outOff := 1080) (by decide) dec_250 dec_251 dec_252 dec_253 dec_254 dec_255 dec_256 dec_257 dec_258 dec_259 dec_260 dec_261 dec_262 dec_263 dec_264 dec_265 hu_14 (by omega) (by omega) (by omega) r1_14 (by rw [r2_14, r2_13, r2_12, r2_11, r2_10, r2_9, r2_8, r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]; try (congr 1; try omega)) (by omega) (by rw [r4_14, r4_13, r4_12, r4_11, r4_10, r4_9, r4_8, r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]) ok_14
    have hr2_f : rf_15.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * (done * 9)) := by rw [r2_15, r2_14, r2_13, r2_12, r2_11, r2_10, r2_9, r2_8, r2_7, r2_6, r2_5, r2_4, r2_3, r2_2, r2_1, r2_0, hr2]
    have hr3_f : rf_15.r3 = BitVec.ofNat 64 rem := by rw [r3_15, r3_14, r3_13, r3_12, r3_11, r3_10, r3_9, r3_8, r3_7, r3_6, r3_5, r3_4, r3_3, r3_2, r3_1, r3_0, hr3]
    have hr4_f : rf_15.r4 = BitVec.ofNat 64 (8 * k * 5) := by rw [r4_15, r4_14, r4_13, r4_12, r4_11, r4_10, r4_9, r4_8, r4_7, r4_6, r4_5, r4_4, r4_3, r4_2, r4_1, r4_0, hr4]
    have hr6_f : rf_15.r6 = 16#64 := by rw [r6_15, r6_14, r6_13, r6_12, r6_11, r6_10, r6_9, r6_8, r6_7, r6_6, r6_5, r6_4, r6_3, r6_2, r6_1, r6_0, hr6]
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 1152#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * ((done + 16) * 9))) hu_15 (by decide) dec_266 (by change rf_15.r2 + signExtend12 (1152#12) = _; rw [hr2_f, show signExtend12 (1152#12) = BitVec.ofNat 64 1152 by decide, ← BitVec.ofNat_add]; try (congr 1; try omega))
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4080#12) (v := BitVec.ofNat 64 (rem - 16)) had2 (by decide) dec_267 (by change rf_15.r3 + signExtend12 (4080#12) = _; rw [hr3_f, signExtend12_negU]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf_15 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * ((done + 16) * 9)), r3 := BitVec.ofNat 64 (rem - 16) }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 268 (st + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 1 + 1) (cy + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 1 + 1) rf_f m_15 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases q with
    | zero =>
      have hlt : BitVec.ult (BitVec.ofNat 64 (rem - 16)) (16#64) = true := by simp [BitVec.ult, BitVec.toNat_ofNat]; omega
      have hbr := step_BGEU_not_taken (rs1 := .x3) (rs2 := .x6) had3' (by decide) dec_268 (by change BitVec.ult _ rf_15.r6 = true; rw [hr6_f]; exact hlt)
      refine ⟨rf_f, m_15, ?_, ?_, ?_, hr4_f, ?_, ?_⟩
      · change rf_15.r1 = _; rw [r1_15]; try (congr 1; try ring)
      · change BitVec.ofNat 64 _ = _; try (congr 1; try ring)
      · change BitVec.ofNat 64 (rem - 16) = _; try (congr 1; try omega)
      · exact outOk_congr (by omega) ok_15
      · rw [show st + 259 * (0 + 1) = st + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 1 + 1 + 1 by omega, show cy + 259 * (0 + 1) = cy + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 1 + 1 + 1 by omega]; exact hbr
    | succ q' =>
      have hge : ¬ BitVec.ult (BitVec.ofNat 64 (rem - 16)) (16#64) = true := by simp [BitVec.ult, BitVec.toNat_ofNat]; omega
      have hbr := step_BGEU_taken (rs1 := .x3) (rs2 := .x6) (target := 10) had3' (by decide) dec_268 (by change ¬ BitVec.ult _ rf_15.r6 = true; rw [hr6_f]; exact hge) (by decide)
      obtain ⟨rf', m', o1, o2, o3, o4, ook, hfin⟩ := ih (done + 16) (rem - 16) _ _ rf_f m_15 (by omega) (by omega) (by omega) (by change rf_15.r1 = _; rw [r1_15]; try (congr 1; try ring)) rfl rfl hr4_f hr6_f (outOk_congr (by omega) ok_15) hbr
      refine ⟨rf', m', ?_, ?_, ?_, o4, ?_, ?_⟩
      · rw [o1]; try (congr 1; try ring)
      · rw [o2]; try (congr 1; try ring)
      · rw [o3]; try (congr 1; try omega)
      · exact outOk_congr (by omega) ook
      · rw [show st + 259 * (q' + 1 + 1) = st + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 1 + 1 + 1 + 259 * (q' + 1) by omega, show cy + 259 * (q' + 1 + 1) = cy + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 1 + 1 + 1 + 259 * (q' + 1) by omega]; exact hfin

theorem loop_reg_0 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 1) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 5)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    ∀ rem done st cy rf m,
      done + rem = k → 0 < rem →
      rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * done) →
      rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 5)) →
      rf.r3 = BitVec.ofNat 64 rem →
      rf.r4 = BitVec.ofNat 64 (8 * k * 1) →
      OutOk 1 5 hk B m done →
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 418 st cy rf m →
      ∃ rf' m', OutOk 1 5 hk B m' k ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 429 (st + 11 * rem) (cy + 11 * rem) rf' m' := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ r ih =>
    intro done st cy rf m hsum _ hr1 hr2 hr3 hr4 hok h
    obtain ⟨rf0, m0, r1_0, r2_0, r3_0, r4_0, _, ok0, h0⟩ := step_row_1_5 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_418 dec_419 dec_420 dec_421 dec_422 dec_423 dec_424 dec_425 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 40#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * ((done + 1) * 5))) h0 (by decide) dec_426 (by change rf0.r2 + signExtend12 (40#12) = _; rw [r2_0, hr2, show signExtend12 (40#12) = BitVec.ofNat 64 40 by decide, ← BitVec.ofNat_add]; try (congr 1; try omega))
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4095#12) (v := BitVec.ofNat 64 r) had2 (by decide) dec_427 (by change rf0.r3 + signExtend12 (4095#12) = _; rw [r3_0, hr3, signExtend12_neg1]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf0 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * ((done + 1) * 5)), r3 := BitVec.ofNat 64 r }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 428 (st + 8 + 1 + 1) (cy + 8 + 1 + 1) rf_f m0 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases r with
    | zero =>
      have hbr := step_BNE_not_taken (rs1 := .x3) (rs2 := .x0) had3' (by decide) dec_428 rfl
      refine ⟨rf_f, m0, ?_, ?_⟩
      · exact outOk_congr (by omega) ok0
      · rw [show st + 11 * (0 + 1) = st + 8 + 1 + 1 + 1 by omega, show cy + 11 * (0 + 1) = cy + 8 + 1 + 1 + 1 by omega]; exact hbr
    | succ r' =>
      have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbr := step_BNE_taken (rs1 := .x3) (rs2 := .x0) (target := 418) had3' (by decide) dec_428 hne (by decide)
      obtain ⟨rf', m', ook, hfin⟩ := ih (done + 1) _ _ rf_f m0 (by omega) (by omega) r1_0 rfl rfl (r4_0.trans hr4) ok0 hbr
      refine ⟨rf', m', ook, ?_⟩
      rw [show st + 11 * (r' + 1 + 1) = st + 8 + 1 + 1 + 1 + 11 * (r' + 1) by omega, show cy + 11 * (r' + 1 + 1) = cy + 8 + 1 + 1 + 1 + 11 * (r' + 1) by omega]; exact hfin

theorem loop_reg_1 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 1) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 6)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    ∀ rem done st cy rf m,
      done + rem = k → 0 < rem →
      rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 1 * done) →
      rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * (done * 6)) →
      rf.r3 = BitVec.ofNat 64 rem →
      rf.r4 = BitVec.ofNat 64 (8 * k * 1) →
      OutOk 1 6 hk B m done →
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 405 st cy rf m →
      ∃ rf' m', OutOk 1 6 hk B m' k ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 417 (st + 12 * rem) (cy + 12 * rem) rf' m' := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ r ih =>
    intro done st cy rf m hsum _ hr1 hr2 hr3 hr4 hok h
    obtain ⟨rf0, m0, r1_0, r2_0, r3_0, r4_0, _, ok0, h0⟩ := step_row_1_6 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_405 dec_406 dec_407 dec_408 dec_409 dec_410 dec_411 dec_412 dec_413 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 48#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * ((done + 1) * 6))) h0 (by decide) dec_414 (by change rf0.r2 + signExtend12 (48#12) = _; rw [r2_0, hr2, show signExtend12 (48#12) = BitVec.ofNat 64 48 by decide, ← BitVec.ofNat_add]; try (congr 1; try omega))
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4095#12) (v := BitVec.ofNat 64 r) had2 (by decide) dec_415 (by change rf0.r3 + signExtend12 (4095#12) = _; rw [r3_0, hr3, signExtend12_neg1]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf0 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * ((done + 1) * 6)), r3 := BitVec.ofNat 64 r }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 416 (st + 9 + 1 + 1) (cy + 9 + 1 + 1) rf_f m0 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases r with
    | zero =>
      have hbr := step_BNE_not_taken (rs1 := .x3) (rs2 := .x0) had3' (by decide) dec_416 rfl
      refine ⟨rf_f, m0, ?_, ?_⟩
      · exact outOk_congr (by omega) ok0
      · rw [show st + 12 * (0 + 1) = st + 9 + 1 + 1 + 1 by omega, show cy + 12 * (0 + 1) = cy + 9 + 1 + 1 + 1 by omega]; exact hbr
    | succ r' =>
      have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbr := step_BNE_taken (rs1 := .x3) (rs2 := .x0) (target := 405) had3' (by decide) dec_416 hne (by decide)
      obtain ⟨rf', m', ook, hfin⟩ := ih (done + 1) _ _ rf_f m0 (by omega) (by omega) r1_0 rfl rfl (r4_0.trans hr4) ok0 hbr
      refine ⟨rf', m', ook, ?_⟩
      rw [show st + 12 * (r' + 1 + 1) = st + 9 + 1 + 1 + 1 + 12 * (r' + 1) by omega, show cy + 12 * (r' + 1 + 1) = cy + 9 + 1 + 1 + 1 + 12 * (r' + 1) by omega]; exact hfin

theorem loop_reg_2 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 2) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 6)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    ∀ rem done st cy rf m,
      done + rem = k → 0 < rem →
      rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * done) →
      rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 6)) →
      rf.r3 = BitVec.ofNat 64 rem →
      rf.r4 = BitVec.ofNat 64 (8 * k * 2) →
      OutOk 2 6 hk B m done →
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 389 st cy rf m →
      ∃ rf' m', OutOk 2 6 hk B m' k ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 402 (st + 13 * rem) (cy + 13 * rem) rf' m' := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ r ih =>
    intro done st cy rf m hsum _ hr1 hr2 hr3 hr4 hok h
    obtain ⟨rf0, m0, r1_0, r2_0, r3_0, r4_0, _, ok0, h0⟩ := step_row_2_6 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_389 dec_390 dec_391 dec_392 dec_393 dec_394 dec_395 dec_396 dec_397 dec_398 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 48#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * ((done + 1) * 6))) h0 (by decide) dec_399 (by change rf0.r2 + signExtend12 (48#12) = _; rw [r2_0, hr2, show signExtend12 (48#12) = BitVec.ofNat 64 48 by decide, ← BitVec.ofNat_add]; try (congr 1; try omega))
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4095#12) (v := BitVec.ofNat 64 r) had2 (by decide) dec_400 (by change rf0.r3 + signExtend12 (4095#12) = _; rw [r3_0, hr3, signExtend12_neg1]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf0 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * ((done + 1) * 6)), r3 := BitVec.ofNat 64 r }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 401 (st + 10 + 1 + 1) (cy + 10 + 1 + 1) rf_f m0 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases r with
    | zero =>
      have hbr := step_BNE_not_taken (rs1 := .x3) (rs2 := .x0) had3' (by decide) dec_401 rfl
      refine ⟨rf_f, m0, ?_, ?_⟩
      · exact outOk_congr (by omega) ok0
      · rw [show st + 13 * (0 + 1) = st + 10 + 1 + 1 + 1 by omega, show cy + 13 * (0 + 1) = cy + 10 + 1 + 1 + 1 by omega]; exact hbr
    | succ r' =>
      have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbr := step_BNE_taken (rs1 := .x3) (rs2 := .x0) (target := 389) had3' (by decide) dec_401 hne (by decide)
      obtain ⟨rf', m', ook, hfin⟩ := ih (done + 1) _ _ rf_f m0 (by omega) (by omega) r1_0 rfl rfl (r4_0.trans hr4) ok0 hbr
      refine ⟨rf', m', ook, ?_⟩
      rw [show st + 13 * (r' + 1 + 1) = st + 10 + 1 + 1 + 1 + 13 * (r' + 1) by omega, show cy + 13 * (r' + 1 + 1) = cy + 10 + 1 + 1 + 1 + 13 * (r' + 1) by omega]; exact hfin

theorem loop_reg_3 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 2) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 7)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    ∀ rem done st cy rf m,
      done + rem = k → 0 < rem →
      rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 2 * done) →
      rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * (done * 7)) →
      rf.r3 = BitVec.ofNat 64 rem →
      rf.r4 = BitVec.ofNat 64 (8 * k * 2) →
      OutOk 2 7 hk B m done →
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 372 st cy rf m →
      ∃ rf' m', OutOk 2 7 hk B m' k ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 386 (st + 14 * rem) (cy + 14 * rem) rf' m' := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ r ih =>
    intro done st cy rf m hsum _ hr1 hr2 hr3 hr4 hok h
    obtain ⟨rf0, m0, r1_0, r2_0, r3_0, r4_0, _, ok0, h0⟩ := step_row_2_7 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_372 dec_373 dec_374 dec_375 dec_376 dec_377 dec_378 dec_379 dec_380 dec_381 dec_382 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 56#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * ((done + 1) * 7))) h0 (by decide) dec_383 (by change rf0.r2 + signExtend12 (56#12) = _; rw [r2_0, hr2, show signExtend12 (56#12) = BitVec.ofNat 64 56 by decide, ← BitVec.ofNat_add]; try (congr 1; try omega))
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4095#12) (v := BitVec.ofNat 64 r) had2 (by decide) dec_384 (by change rf0.r3 + signExtend12 (4095#12) = _; rw [r3_0, hr3, signExtend12_neg1]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf0 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * ((done + 1) * 7)), r3 := BitVec.ofNat 64 r }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 385 (st + 11 + 1 + 1) (cy + 11 + 1 + 1) rf_f m0 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases r with
    | zero =>
      have hbr := step_BNE_not_taken (rs1 := .x3) (rs2 := .x0) had3' (by decide) dec_385 rfl
      refine ⟨rf_f, m0, ?_, ?_⟩
      · exact outOk_congr (by omega) ok0
      · rw [show st + 14 * (0 + 1) = st + 11 + 1 + 1 + 1 by omega, show cy + 14 * (0 + 1) = cy + 11 + 1 + 1 + 1 by omega]; exact hbr
    | succ r' =>
      have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbr := step_BNE_taken (rs1 := .x3) (rs2 := .x0) (target := 372) had3' (by decide) dec_385 hne (by decide)
      obtain ⟨rf', m', ook, hfin⟩ := ih (done + 1) _ _ rf_f m0 (by omega) (by omega) r1_0 rfl rfl (r4_0.trans hr4) ok0 hbr
      refine ⟨rf', m', ook, ?_⟩
      rw [show st + 14 * (r' + 1 + 1) = st + 11 + 1 + 1 + 1 + 14 * (r' + 1) by omega, show cy + 14 * (r' + 1 + 1) = cy + 11 + 1 + 1 + 1 + 14 * (r' + 1) by omega]; exact hfin

theorem loop_reg_4 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 3) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 7)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    ∀ rem done st cy rf m,
      done + rem = k → 0 < rem →
      rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 3 * done) →
      rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 7)) →
      rf.r3 = BitVec.ofNat 64 rem →
      rf.r4 = BitVec.ofNat 64 (8 * k * 3) →
      OutOk 3 7 hk B m done →
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 354 st cy rf m →
      ∃ rf' m', OutOk 3 7 hk B m' k ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 369 (st + 15 * rem) (cy + 15 * rem) rf' m' := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ r ih =>
    intro done st cy rf m hsum _ hr1 hr2 hr3 hr4 hok h
    obtain ⟨rf0, m0, r1_0, r2_0, r3_0, r4_0, _, ok0, h0⟩ := step_row_3_7 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_354 dec_355 dec_356 dec_357 dec_358 dec_359 dec_360 dec_361 dec_362 dec_363 dec_364 dec_365 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 56#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * ((done + 1) * 7))) h0 (by decide) dec_366 (by change rf0.r2 + signExtend12 (56#12) = _; rw [r2_0, hr2, show signExtend12 (56#12) = BitVec.ofNat 64 56 by decide, ← BitVec.ofNat_add]; try (congr 1; try omega))
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4095#12) (v := BitVec.ofNat 64 r) had2 (by decide) dec_367 (by change rf0.r3 + signExtend12 (4095#12) = _; rw [r3_0, hr3, signExtend12_neg1]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf0 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * ((done + 1) * 7)), r3 := BitVec.ofNat 64 r }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 368 (st + 12 + 1 + 1) (cy + 12 + 1 + 1) rf_f m0 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases r with
    | zero =>
      have hbr := step_BNE_not_taken (rs1 := .x3) (rs2 := .x0) had3' (by decide) dec_368 rfl
      refine ⟨rf_f, m0, ?_, ?_⟩
      · exact outOk_congr (by omega) ok0
      · rw [show st + 15 * (0 + 1) = st + 12 + 1 + 1 + 1 by omega, show cy + 15 * (0 + 1) = cy + 12 + 1 + 1 + 1 by omega]; exact hbr
    | succ r' =>
      have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbr := step_BNE_taken (rs1 := .x3) (rs2 := .x0) (target := 354) had3' (by decide) dec_368 hne (by decide)
      obtain ⟨rf', m', ook, hfin⟩ := ih (done + 1) _ _ rf_f m0 (by omega) (by omega) r1_0 rfl rfl (r4_0.trans hr4) ok0 hbr
      refine ⟨rf', m', ook, ?_⟩
      rw [show st + 15 * (r' + 1 + 1) = st + 12 + 1 + 1 + 1 + 15 * (r' + 1) by omega, show cy + 15 * (r' + 1 + 1) = cy + 12 + 1 + 1 + 1 + 15 * (r' + 1) by omega]; exact hfin

theorem loop_reg_5 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 3) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 8)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    ∀ rem done st cy rf m,
      done + rem = k → 0 < rem →
      rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 3 * done) →
      rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * (done * 8)) →
      rf.r3 = BitVec.ofNat 64 rem →
      rf.r4 = BitVec.ofNat 64 (8 * k * 3) →
      OutOk 3 8 hk B m done →
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 335 st cy rf m →
      ∃ rf' m', OutOk 3 8 hk B m' k ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 351 (st + 16 * rem) (cy + 16 * rem) rf' m' := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ r ih =>
    intro done st cy rf m hsum _ hr1 hr2 hr3 hr4 hok h
    obtain ⟨rf0, m0, r1_0, r2_0, r3_0, r4_0, _, ok0, h0⟩ := step_row_3_8 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_335 dec_336 dec_337 dec_338 dec_339 dec_340 dec_341 dec_342 dec_343 dec_344 dec_345 dec_346 dec_347 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 64#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * ((done + 1) * 8))) h0 (by decide) dec_348 (by change rf0.r2 + signExtend12 (64#12) = _; rw [r2_0, hr2, show signExtend12 (64#12) = BitVec.ofNat 64 64 by decide, ← BitVec.ofNat_add]; try (congr 1; try omega))
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4095#12) (v := BitVec.ofNat 64 r) had2 (by decide) dec_349 (by change rf0.r3 + signExtend12 (4095#12) = _; rw [r3_0, hr3, signExtend12_neg1]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf0 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 3) + 8 * ((done + 1) * 8)), r3 := BitVec.ofNat 64 r }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 350 (st + 13 + 1 + 1) (cy + 13 + 1 + 1) rf_f m0 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases r with
    | zero =>
      have hbr := step_BNE_not_taken (rs1 := .x3) (rs2 := .x0) had3' (by decide) dec_350 rfl
      refine ⟨rf_f, m0, ?_, ?_⟩
      · exact outOk_congr (by omega) ok0
      · rw [show st + 16 * (0 + 1) = st + 13 + 1 + 1 + 1 by omega, show cy + 16 * (0 + 1) = cy + 13 + 1 + 1 + 1 by omega]; exact hbr
    | succ r' =>
      have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbr := step_BNE_taken (rs1 := .x3) (rs2 := .x0) (target := 335) had3' (by decide) dec_350 hne (by decide)
      obtain ⟨rf', m', ook, hfin⟩ := ih (done + 1) _ _ rf_f m0 (by omega) (by omega) r1_0 rfl rfl (r4_0.trans hr4) ok0 hbr
      refine ⟨rf', m', ook, ?_⟩
      rw [show st + 16 * (r' + 1 + 1) = st + 13 + 1 + 1 + 1 + 16 * (r' + 1) by omega, show cy + 16 * (r' + 1 + 1) = cy + 13 + 1 + 1 + 1 + 16 * (r' + 1) by omega]; exact hfin

theorem loop_reg_6 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 4) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 8)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    ∀ rem done st cy rf m,
      done + rem = k → 0 < rem →
      rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * done) →
      rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 8)) →
      rf.r3 = BitVec.ofNat 64 rem →
      rf.r4 = BitVec.ofNat 64 (8 * k * 4) →
      OutOk 4 8 hk B m done →
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 315 st cy rf m →
      ∃ rf' m', OutOk 4 8 hk B m' k ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 332 (st + 17 * rem) (cy + 17 * rem) rf' m' := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ r ih =>
    intro done st cy rf m hsum _ hr1 hr2 hr3 hr4 hok h
    obtain ⟨rf0, m0, r1_0, r2_0, r3_0, r4_0, _, ok0, h0⟩ := step_row_4_8 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_315 dec_316 dec_317 dec_318 dec_319 dec_320 dec_321 dec_322 dec_323 dec_324 dec_325 dec_326 dec_327 dec_328 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 64#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * ((done + 1) * 8))) h0 (by decide) dec_329 (by change rf0.r2 + signExtend12 (64#12) = _; rw [r2_0, hr2, show signExtend12 (64#12) = BitVec.ofNat 64 64 by decide, ← BitVec.ofNat_add]; try (congr 1; try omega))
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4095#12) (v := BitVec.ofNat 64 r) had2 (by decide) dec_330 (by change rf0.r3 + signExtend12 (4095#12) = _; rw [r3_0, hr3, signExtend12_neg1]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf0 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * ((done + 1) * 8)), r3 := BitVec.ofNat 64 r }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 331 (st + 14 + 1 + 1) (cy + 14 + 1 + 1) rf_f m0 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases r with
    | zero =>
      have hbr := step_BNE_not_taken (rs1 := .x3) (rs2 := .x0) had3' (by decide) dec_331 rfl
      refine ⟨rf_f, m0, ?_, ?_⟩
      · exact outOk_congr (by omega) ok0
      · rw [show st + 17 * (0 + 1) = st + 14 + 1 + 1 + 1 by omega, show cy + 17 * (0 + 1) = cy + 14 + 1 + 1 + 1 by omega]; exact hbr
    | succ r' =>
      have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbr := step_BNE_taken (rs1 := .x3) (rs2 := .x0) (target := 315) had3' (by decide) dec_331 hne (by decide)
      obtain ⟨rf', m', ook, hfin⟩ := ih (done + 1) _ _ rf_f m0 (by omega) (by omega) r1_0 rfl rfl (r4_0.trans hr4) ok0 hbr
      refine ⟨rf', m', ook, ?_⟩
      rw [show st + 17 * (r' + 1 + 1) = st + 14 + 1 + 1 + 1 + 17 * (r' + 1) by omega, show cy + 17 * (r' + 1 + 1) = cy + 14 + 1 + 1 + 1 + 17 * (r' + 1) by omega]; exact hfin

theorem loop_reg_7 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 4) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 9)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    ∀ rem done st cy rf m,
      done + rem = k → 0 < rem →
      rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 4 * done) →
      rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * (done * 9)) →
      rf.r3 = BitVec.ofNat 64 rem →
      rf.r4 = BitVec.ofNat 64 (8 * k * 4) →
      OutOk 4 9 hk B m done →
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 294 st cy rf m →
      ∃ rf' m', OutOk 4 9 hk B m' k ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 312 (st + 18 * rem) (cy + 18 * rem) rf' m' := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ r ih =>
    intro done st cy rf m hsum _ hr1 hr2 hr3 hr4 hok h
    obtain ⟨rf0, m0, r1_0, r2_0, r3_0, r4_0, _, ok0, h0⟩ := step_row_4_9 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_294 dec_295 dec_296 dec_297 dec_298 dec_299 dec_300 dec_301 dec_302 dec_303 dec_304 dec_305 dec_306 dec_307 dec_308 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 72#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * ((done + 1) * 9))) h0 (by decide) dec_309 (by change rf0.r2 + signExtend12 (72#12) = _; rw [r2_0, hr2, show signExtend12 (72#12) = BitVec.ofNat 64 72 by decide, ← BitVec.ofNat_add]; try (congr 1; try omega))
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4095#12) (v := BitVec.ofNat 64 r) had2 (by decide) dec_310 (by change rf0.r3 + signExtend12 (4095#12) = _; rw [r3_0, hr3, signExtend12_neg1]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf0 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 4) + 8 * ((done + 1) * 9)), r3 := BitVec.ofNat 64 r }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 311 (st + 15 + 1 + 1) (cy + 15 + 1 + 1) rf_f m0 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases r with
    | zero =>
      have hbr := step_BNE_not_taken (rs1 := .x3) (rs2 := .x0) had3' (by decide) dec_311 rfl
      refine ⟨rf_f, m0, ?_, ?_⟩
      · exact outOk_congr (by omega) ok0
      · rw [show st + 18 * (0 + 1) = st + 15 + 1 + 1 + 1 by omega, show cy + 18 * (0 + 1) = cy + 15 + 1 + 1 + 1 by omega]; exact hbr
    | succ r' =>
      have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbr := step_BNE_taken (rs1 := .x3) (rs2 := .x0) (target := 294) had3' (by decide) dec_311 hne (by decide)
      obtain ⟨rf', m', ook, hfin⟩ := ih (done + 1) _ _ rf_f m0 (by omega) (by omega) r1_0 rfl rfl (r4_0.trans hr4) ok0 hbr
      refine ⟨rf', m', ook, ?_⟩
      rw [show st + 18 * (r' + 1 + 1) = st + 15 + 1 + 1 + 1 + 18 * (r' + 1) by omega, show cy + 18 * (r' + 1 + 1) = cy + 15 + 1 + 1 + 1 + 18 * (r' + 1) by omega]; exact hfin

theorem loop_reg_8 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
    (hiw : inputLimbs p = 5) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = 9)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    ∀ rem done st cy rf m,
      done + rem = k → 0 < rem →
      rf.r1 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * 5 * done) →
      rf.r2 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * (done * 9)) →
      rf.r3 = BitVec.ofNat 64 rem →
      rf.r4 = BitVec.ofNat 64 (8 * k * 5) →
      OutOk 5 9 hk B m done →
      Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
        (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 270 st cy rf m →
      ∃ rf' m', OutOk 5 9 hk B m' k ∧
        Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
          (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 289 (st + 19 * rem) (cy + 19 * rem) rf' m' := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ r ih =>
    intro done st cy rf m hsum _ hr1 hr2 hr3 hr4 hok h
    obtain ⟨rf0, m0, r1_0, r2_0, r3_0, r4_0, _, ok0, h0⟩ := step_row_5_9 hk hkp hpn hiw how B input (outOff := 0) (by decide) dec_270 dec_271 dec_272 dec_273 dec_274 dec_275 dec_276 dec_277 dec_278 dec_279 dec_280 dec_281 dec_282 dec_283 dec_284 dec_285 h (by omega) (by omega) (by omega) hr1 (by simpa using hr2) (by omega) hr4 hok
    have had2 := step_ADDI (rd := .x2) (rs1 := .x2) (imm := 72#12) (v := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * ((done + 1) * 9))) h0 (by decide) dec_286 (by change rf0.r2 + signExtend12 (72#12) = _; rw [r2_0, hr2, show signExtend12 (72#12) = BitVec.ofNat 64 72 by decide, ← BitVec.ofNat_add]; try (congr 1; try omega))
    have had3 := step_ADDI (rd := .x3) (rs1 := .x3) (imm := 4095#12) (v := BitVec.ofNat 64 r) had2 (by decide) dec_287 (by change rf0.r3 + signExtend12 (4095#12) = _; rw [r3_0, hr3, signExtend12_neg1]; exact bv_sub_ofNat (by omega) (by omega))
    let rf_f : RF := { rf0 with r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * 5) + 8 * ((done + 1) * 9)), r3 := BitVec.ofNat 64 r }
    have had3' : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 288 (st + 16 + 1 + 1) (cy + 16 + 1 + 1) rf_f m0 := reaches_rebind had3 (fun r => by cases r <;> rfl)
    cases r with
    | zero =>
      have hbr := step_BNE_not_taken (rs1 := .x3) (rs2 := .x0) had3' (by decide) dec_288 rfl
      refine ⟨rf_f, m0, ?_, ?_⟩
      · exact outOk_congr (by omega) ok0
      · rw [show st + 19 * (0 + 1) = st + 16 + 1 + 1 + 1 by omega, show cy + 19 * (0 + 1) = cy + 16 + 1 + 1 + 1 by omega]; exact hbr
    | succ r' =>
      have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbr := step_BNE_taken (rs1 := .x3) (rs2 := .x0) (target := 270) had3' (by decide) dec_288 hne (by decide)
      obtain ⟨rf', m', ook, hfin⟩ := ih (done + 1) _ _ rf_f m0 (by omega) (by omega) r1_0 rfl rfl (r4_0.trans hr4) ok0 hbr
      refine ⟨rf', m', ook, ?_⟩
      rw [show st + 19 * (r' + 1 + 1) = st + 16 + 1 + 1 + 1 + 19 * (r' + 1) by omega, show cy + 19 * (r' + 1 + 1) = cy + 16 + 1 + 1 + 1 + 19 * (r' + 1) by omega]; exact hfin

theorem run_all {p k : Nat} (hp0 : 0 < p) (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 1002)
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
  have h5 : Reaches reg image s0 5 5 6 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p) } s0.getMem := reaches_rebind (step_SLLI (rd := .x4) (rs1 := .x4) (shamt := 3#6) (v := BitVec.ofNat 64 (8 * k * inputLimbs p)) h4 (by decide) dec_4 (by change BitVec.ofNat 64 (k * inputLimbs p) <<< 3 = BitVec.ofNat 64 (8 * k * inputLimbs p); have hki : k * inputLimbs p ≤ 1002 * 5 := Nat.mul_le_mul (by omega) hiw_le; exact (bv_slli3 (x := k * inputLimbs p) (by omega)).trans (by congr 1; ring))) (fun r => by cases r <;> rfl)
  have h6 : Reaches reg image s0 6 6 7 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) } s0.getMem := reaches_rebind (step_ADD (rd := .x9) (rs1 := .x13) (rs2 := .x14) (v := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN)) h5 (by decide) dec_5 (by change rf0.r13 + rf0.r14 = _; rw [hr13, hr14, ← BitVec.ofNat_add])) (fun r => by cases r <;> rfl)
  by_cases hreg_8 : 957 ≤ p
  · obtain ⟨hiw, how⟩ := regime_8_limbs (p := p) hreg_8 (by omega)
    have hd_t1 : Reaches reg image s0 7 7 8 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 0#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4082#12) (v := 0#64) h6 (by decide) dec_6 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4082#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
    have hd_t2 := step_BNE_not_taken (rs1 := .x7) (rs2 := .x0) hd_t1 (by decide) dec_7 rfl
    have hok0 := outOk_init (ow := 9) hk hkp hpn hiw B
    have hu_set : Reaches reg image s0 9 9 10 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 0#64, r6 := 16#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x6) (rs1 := .x0) (imm := 16#12) (v := 16#64) hd_t2 (by decide) dec_8 rfl) (fun r => by cases r <;> rfl)
    by_cases hltU : k < 16
    · have hult : BitVec.ult (BitVec.ofNat 64 k) (16#64) = true := by simp [BitVec.ult, BitVec.toNat_ofNat]; omega
      have hblt := step_BLTU_taken (rs1 := .x3) (rs2 := .x6) (target := 269) hu_set (by decide) dec_9 hult (by decide)
      have hne0 : BitVec.ofNat 64 k ≠ 0#64 := bv_ne_of_lt (by omega) (by decide) (by omega)
      have hbeq := step_BEQ_not_taken (rs1 := .x3) (rs2 := .x0) hblt (by decide) dec_269 hne0
      obtain ⟨rf', m', ook, hfin⟩ := loop_reg_8 hk hkp hpn hiw how B input k 0 _ _ _ _ (by omega) hk (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) hok0 hbeq
      exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hfin
    · have hgeU : ¬ BitVec.ult (BitVec.ofNat 64 k) (16#64) = true := by simp [BitVec.ult, BitVec.toNat_ofNat]; omega
      have hblt := step_BLTU_not_taken (rs1 := .x3) (rs2 := .x6) hu_set (by decide) dec_9 hgeU
      obtain ⟨rf1, m1, r1_1, r2_1, r3_1, r4_1, ok1, ht⟩ := top_fast_loop hk hkp hpn hiw how B input (k / 16) 0 k _ _ _ _ (by omega) (by omega) (by omega) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) rfl hok0 hblt
      by_cases hrem : k % 16 = 0
      · have hbeq := step_BEQ_taken (rs1 := .x3) (rs2 := .x0) (target := 289) ht (by decide) dec_269 (by change rf1.r3 = 0#64; rw [r3_1, hrem]) (by decide)
        have ook : OutOk 5 9 hk B m1 k := outOk_congr (by omega) ok1
        exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hbeq
      · have hne0 : rf1.r3 ≠ 0#64 := by rw [r3_1]; exact bv_ne_of_lt (by omega) (by decide) hrem
        have hbeq := step_BEQ_not_taken (rs1 := .x3) (rs2 := .x0) ht (by decide) dec_269 hne0
        obtain ⟨rf2, m2, ook, hfin⟩ := loop_reg_8 hk hkp hpn hiw how B input (k % 16) (0 + 16 * (k / 16)) _ _ rf1 m1 (by omega) (by omega) r1_1 r2_1 r3_1 r4_1 ok1 hbeq
        exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hfin
  · push_neg at hreg_8
    by_cases hreg_7 : 853 ≤ p
    · obtain ⟨hiw, how⟩ := regime_7_limbs (p := p) hreg_7 (by omega)
      have hd_t1 : Reaches reg image s0 7 7 8 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551615#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4082#12) (v := 18446744073709551615#64) h6 (by decide) dec_6 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4082#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
      have hd_t2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 292) hd_t1 (by decide) dec_7 (by change 18446744073709551615#64 ≠ 0#64; decide) (by decide)
      have hd_ok1 : Reaches reg image s0 293 9 10 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 0#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4083#12) (v := 0#64) hd_t2 (by decide) dec_292 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4083#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
      have hd_ok2 := step_BNE_not_taken (rs1 := .x7) (rs2 := .x0) hd_ok1 (by decide) dec_293 rfl
      have hok0 := outOk_init (ow := 9) hk hkp hpn hiw B
      obtain ⟨rf', m', ook, hfin⟩ := loop_reg_7 hk hkp hpn hiw how B input k 0 _ _ _ _ (by omega) hk (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) hok0 hd_ok2
      have hjal := step_JAL_x0 (target := 289) hfin (by decide) dec_312 (by decide)
      exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hjal
    · push_neg at hreg_7
      by_cases hreg_6 : 701 ≤ p
      · obtain ⟨hiw, how⟩ := regime_6_limbs (p := p) hreg_6 (by omega)
        have hd_t1 : Reaches reg image s0 7 7 8 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551614#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4082#12) (v := 18446744073709551614#64) h6 (by decide) dec_6 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4082#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
        have hd_t2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 292) hd_t1 (by decide) dec_7 (by change 18446744073709551614#64 ≠ 0#64; decide) (by decide)
        have hd_c7_1 : Reaches reg image s0 293 9 10 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551615#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4083#12) (v := 18446744073709551615#64) hd_t2 (by decide) dec_292 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4083#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
        have hd_c7_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 313) hd_c7_1 (by decide) dec_293 (by change 18446744073709551615#64 ≠ 0#64; decide) (by decide)
        have hd_ok1 : Reaches reg image s0 314 11 12 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 0#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4084#12) (v := 0#64) hd_c7_2 (by decide) dec_313 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4084#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
        have hd_ok2 := step_BNE_not_taken (rs1 := .x7) (rs2 := .x0) hd_ok1 (by decide) dec_314 rfl
        have hok0 := outOk_init (ow := 8) hk hkp hpn hiw B
        obtain ⟨rf', m', ook, hfin⟩ := loop_reg_6 hk hkp hpn hiw how B input k 0 _ _ _ _ (by omega) hk (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) hok0 hd_ok2
        have hjal := step_JAL_x0 (target := 289) hfin (by decide) dec_332 (by decide)
        exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hjal
      · push_neg at hreg_6
        by_cases hreg_5 : 597 ≤ p
        · obtain ⟨hiw, how⟩ := regime_5_limbs (p := p) hreg_5 (by omega)
          have hd_t1 : Reaches reg image s0 7 7 8 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551613#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4082#12) (v := 18446744073709551613#64) h6 (by decide) dec_6 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4082#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
          have hd_t2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 292) hd_t1 (by decide) dec_7 (by change 18446744073709551613#64 ≠ 0#64; decide) (by decide)
          have hd_c7_1 : Reaches reg image s0 293 9 10 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551614#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4083#12) (v := 18446744073709551614#64) hd_t2 (by decide) dec_292 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4083#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
          have hd_c7_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 313) hd_c7_1 (by decide) dec_293 (by change 18446744073709551614#64 ≠ 0#64; decide) (by decide)
          have hd_c6_1 : Reaches reg image s0 314 11 12 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551615#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4084#12) (v := 18446744073709551615#64) hd_c7_2 (by decide) dec_313 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4084#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
          have hd_c6_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 333) hd_c6_1 (by decide) dec_314 (by change 18446744073709551615#64 ≠ 0#64; decide) (by decide)
          have hd_ok1 : Reaches reg image s0 334 13 14 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 0#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4085#12) (v := 0#64) hd_c6_2 (by decide) dec_333 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4085#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
          have hd_ok2 := step_BNE_not_taken (rs1 := .x7) (rs2 := .x0) hd_ok1 (by decide) dec_334 rfl
          have hok0 := outOk_init (ow := 8) hk hkp hpn hiw B
          obtain ⟨rf', m', ook, hfin⟩ := loop_reg_5 hk hkp hpn hiw how B input k 0 _ _ _ _ (by omega) hk (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) hok0 hd_ok2
          have hjal := step_JAL_x0 (target := 289) hfin (by decide) dec_351 (by decide)
          exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hjal
        · push_neg at hreg_5
          by_cases hreg_4 : 445 ≤ p
          · obtain ⟨hiw, how⟩ := regime_4_limbs (p := p) hreg_4 (by omega)
            have hd_t1 : Reaches reg image s0 7 7 8 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551612#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4082#12) (v := 18446744073709551612#64) h6 (by decide) dec_6 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4082#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
            have hd_t2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 292) hd_t1 (by decide) dec_7 (by change 18446744073709551612#64 ≠ 0#64; decide) (by decide)
            have hd_c7_1 : Reaches reg image s0 293 9 10 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551613#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4083#12) (v := 18446744073709551613#64) hd_t2 (by decide) dec_292 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4083#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
            have hd_c7_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 313) hd_c7_1 (by decide) dec_293 (by change 18446744073709551613#64 ≠ 0#64; decide) (by decide)
            have hd_c6_1 : Reaches reg image s0 314 11 12 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551614#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4084#12) (v := 18446744073709551614#64) hd_c7_2 (by decide) dec_313 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4084#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
            have hd_c6_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 333) hd_c6_1 (by decide) dec_314 (by change 18446744073709551614#64 ≠ 0#64; decide) (by decide)
            have hd_c5_1 : Reaches reg image s0 334 13 14 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551615#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4085#12) (v := 18446744073709551615#64) hd_c6_2 (by decide) dec_333 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4085#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
            have hd_c5_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 352) hd_c5_1 (by decide) dec_334 (by change 18446744073709551615#64 ≠ 0#64; decide) (by decide)
            have hd_ok1 : Reaches reg image s0 353 15 16 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 0#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4086#12) (v := 0#64) hd_c5_2 (by decide) dec_352 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4086#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
            have hd_ok2 := step_BNE_not_taken (rs1 := .x7) (rs2 := .x0) hd_ok1 (by decide) dec_353 rfl
            have hok0 := outOk_init (ow := 7) hk hkp hpn hiw B
            obtain ⟨rf', m', ook, hfin⟩ := loop_reg_4 hk hkp hpn hiw how B input k 0 _ _ _ _ (by omega) hk (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) hok0 hd_ok2
            have hjal := step_JAL_x0 (target := 289) hfin (by decide) dec_369 (by decide)
            exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hjal
          · push_neg at hreg_4
            by_cases hreg_3 : 341 ≤ p
            · obtain ⟨hiw, how⟩ := regime_3_limbs (p := p) hreg_3 (by omega)
              have hd_t1 : Reaches reg image s0 7 7 8 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551611#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4082#12) (v := 18446744073709551611#64) h6 (by decide) dec_6 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4082#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
              have hd_t2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 292) hd_t1 (by decide) dec_7 (by change 18446744073709551611#64 ≠ 0#64; decide) (by decide)
              have hd_c7_1 : Reaches reg image s0 293 9 10 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551612#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4083#12) (v := 18446744073709551612#64) hd_t2 (by decide) dec_292 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4083#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
              have hd_c7_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 313) hd_c7_1 (by decide) dec_293 (by change 18446744073709551612#64 ≠ 0#64; decide) (by decide)
              have hd_c6_1 : Reaches reg image s0 314 11 12 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551613#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4084#12) (v := 18446744073709551613#64) hd_c7_2 (by decide) dec_313 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4084#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
              have hd_c6_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 333) hd_c6_1 (by decide) dec_314 (by change 18446744073709551613#64 ≠ 0#64; decide) (by decide)
              have hd_c5_1 : Reaches reg image s0 334 13 14 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551614#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4085#12) (v := 18446744073709551614#64) hd_c6_2 (by decide) dec_333 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4085#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
              have hd_c5_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 352) hd_c5_1 (by decide) dec_334 (by change 18446744073709551614#64 ≠ 0#64; decide) (by decide)
              have hd_c4_1 : Reaches reg image s0 353 15 16 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551615#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4086#12) (v := 18446744073709551615#64) hd_c5_2 (by decide) dec_352 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4086#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
              have hd_c4_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 370) hd_c4_1 (by decide) dec_353 (by change 18446744073709551615#64 ≠ 0#64; decide) (by decide)
              have hd_ok1 : Reaches reg image s0 371 17 18 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 0#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4087#12) (v := 0#64) hd_c4_2 (by decide) dec_370 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4087#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
              have hd_ok2 := step_BNE_not_taken (rs1 := .x7) (rs2 := .x0) hd_ok1 (by decide) dec_371 rfl
              have hok0 := outOk_init (ow := 7) hk hkp hpn hiw B
              obtain ⟨rf', m', ook, hfin⟩ := loop_reg_3 hk hkp hpn hiw how B input k 0 _ _ _ _ (by omega) hk (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) hok0 hd_ok2
              have hjal := step_JAL_x0 (target := 289) hfin (by decide) dec_386 (by decide)
              exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hjal
            · push_neg at hreg_3
              by_cases hreg_2 : 189 ≤ p
              · obtain ⟨hiw, how⟩ := regime_2_limbs (p := p) hreg_2 (by omega)
                have hd_t1 : Reaches reg image s0 7 7 8 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551610#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4082#12) (v := 18446744073709551610#64) h6 (by decide) dec_6 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4082#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                have hd_t2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 292) hd_t1 (by decide) dec_7 (by change 18446744073709551610#64 ≠ 0#64; decide) (by decide)
                have hd_c7_1 : Reaches reg image s0 293 9 10 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551611#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4083#12) (v := 18446744073709551611#64) hd_t2 (by decide) dec_292 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4083#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                have hd_c7_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 313) hd_c7_1 (by decide) dec_293 (by change 18446744073709551611#64 ≠ 0#64; decide) (by decide)
                have hd_c6_1 : Reaches reg image s0 314 11 12 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551612#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4084#12) (v := 18446744073709551612#64) hd_c7_2 (by decide) dec_313 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4084#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                have hd_c6_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 333) hd_c6_1 (by decide) dec_314 (by change 18446744073709551612#64 ≠ 0#64; decide) (by decide)
                have hd_c5_1 : Reaches reg image s0 334 13 14 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551613#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4085#12) (v := 18446744073709551613#64) hd_c6_2 (by decide) dec_333 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4085#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                have hd_c5_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 352) hd_c5_1 (by decide) dec_334 (by change 18446744073709551613#64 ≠ 0#64; decide) (by decide)
                have hd_c4_1 : Reaches reg image s0 353 15 16 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551614#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4086#12) (v := 18446744073709551614#64) hd_c5_2 (by decide) dec_352 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4086#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                have hd_c4_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 370) hd_c4_1 (by decide) dec_353 (by change 18446744073709551614#64 ≠ 0#64; decide) (by decide)
                have hd_c3_1 : Reaches reg image s0 371 17 18 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551615#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4087#12) (v := 18446744073709551615#64) hd_c4_2 (by decide) dec_370 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4087#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                have hd_c3_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 387) hd_c3_1 (by decide) dec_371 (by change 18446744073709551615#64 ≠ 0#64; decide) (by decide)
                have hd_ok1 : Reaches reg image s0 388 19 20 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 0#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4088#12) (v := 0#64) hd_c3_2 (by decide) dec_387 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4088#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                have hd_ok2 := step_BNE_not_taken (rs1 := .x7) (rs2 := .x0) hd_ok1 (by decide) dec_388 rfl
                have hok0 := outOk_init (ow := 6) hk hkp hpn hiw B
                obtain ⟨rf', m', ook, hfin⟩ := loop_reg_2 hk hkp hpn hiw how B input k 0 _ _ _ _ (by omega) hk (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) hok0 hd_ok2
                have hjal := step_JAL_x0 (target := 289) hfin (by decide) dec_402 (by decide)
                exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hjal
              · push_neg at hreg_2
                by_cases hreg_1 : 85 ≤ p
                · obtain ⟨hiw, how⟩ := regime_1_limbs (p := p) hreg_1 (by omega)
                  have hd_t1 : Reaches reg image s0 7 7 8 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551609#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4082#12) (v := 18446744073709551609#64) h6 (by decide) dec_6 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4082#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                  have hd_t2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 292) hd_t1 (by decide) dec_7 (by change 18446744073709551609#64 ≠ 0#64; decide) (by decide)
                  have hd_c7_1 : Reaches reg image s0 293 9 10 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551610#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4083#12) (v := 18446744073709551610#64) hd_t2 (by decide) dec_292 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4083#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                  have hd_c7_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 313) hd_c7_1 (by decide) dec_293 (by change 18446744073709551610#64 ≠ 0#64; decide) (by decide)
                  have hd_c6_1 : Reaches reg image s0 314 11 12 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551611#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4084#12) (v := 18446744073709551611#64) hd_c7_2 (by decide) dec_313 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4084#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                  have hd_c6_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 333) hd_c6_1 (by decide) dec_314 (by change 18446744073709551611#64 ≠ 0#64; decide) (by decide)
                  have hd_c5_1 : Reaches reg image s0 334 13 14 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551612#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4085#12) (v := 18446744073709551612#64) hd_c6_2 (by decide) dec_333 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4085#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                  have hd_c5_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 352) hd_c5_1 (by decide) dec_334 (by change 18446744073709551612#64 ≠ 0#64; decide) (by decide)
                  have hd_c4_1 : Reaches reg image s0 353 15 16 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551613#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4086#12) (v := 18446744073709551613#64) hd_c5_2 (by decide) dec_352 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4086#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                  have hd_c4_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 370) hd_c4_1 (by decide) dec_353 (by change 18446744073709551613#64 ≠ 0#64; decide) (by decide)
                  have hd_c3_1 : Reaches reg image s0 371 17 18 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551614#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4087#12) (v := 18446744073709551614#64) hd_c4_2 (by decide) dec_370 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4087#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                  have hd_c3_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 387) hd_c3_1 (by decide) dec_371 (by change 18446744073709551614#64 ≠ 0#64; decide) (by decide)
                  have hd_c2_1 : Reaches reg image s0 388 19 20 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551615#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4088#12) (v := 18446744073709551615#64) hd_c3_2 (by decide) dec_387 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4088#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                  have hd_c2_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 403) hd_c2_1 (by decide) dec_388 (by change 18446744073709551615#64 ≠ 0#64; decide) (by decide)
                  have hd_ok1 : Reaches reg image s0 404 21 22 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 0#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4089#12) (v := 0#64) hd_c2_2 (by decide) dec_403 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4089#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                  have hd_ok2 := step_BNE_not_taken (rs1 := .x7) (rs2 := .x0) hd_ok1 (by decide) dec_404 rfl
                  have hok0 := outOk_init (ow := 6) hk hkp hpn hiw B
                  obtain ⟨rf', m', ook, hfin⟩ := loop_reg_1 hk hkp hpn hiw how B input k 0 _ _ _ _ (by omega) hk (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) hok0 hd_ok2
                  have hjal := step_JAL_x0 (target := 289) hfin (by decide) dec_417 (by decide)
                  exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hjal
                · push_neg at hreg_1
                  obtain ⟨hiw, how⟩ := regime_0_limbs (p := p) (by omega) (by omega)
                  have hd_t1 : Reaches reg image s0 7 7 8 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551608#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4082#12) (v := 18446744073709551608#64) h6 (by decide) dec_6 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4082#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                  have hd_t2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 292) hd_t1 (by decide) dec_7 (by change 18446744073709551608#64 ≠ 0#64; decide) (by decide)
                  have hd_c7_1 : Reaches reg image s0 293 9 10 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551609#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4083#12) (v := 18446744073709551609#64) hd_t2 (by decide) dec_292 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4083#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                  have hd_c7_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 313) hd_c7_1 (by decide) dec_293 (by change 18446744073709551609#64 ≠ 0#64; decide) (by decide)
                  have hd_c6_1 : Reaches reg image s0 314 11 12 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551610#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4084#12) (v := 18446744073709551610#64) hd_c7_2 (by decide) dec_313 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4084#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                  have hd_c6_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 333) hd_c6_1 (by decide) dec_314 (by change 18446744073709551610#64 ≠ 0#64; decide) (by decide)
                  have hd_c5_1 : Reaches reg image s0 334 13 14 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551611#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4085#12) (v := 18446744073709551611#64) hd_c6_2 (by decide) dec_333 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4085#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                  have hd_c5_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 352) hd_c5_1 (by decide) dec_334 (by change 18446744073709551611#64 ≠ 0#64; decide) (by decide)
                  have hd_c4_1 : Reaches reg image s0 353 15 16 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551612#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4086#12) (v := 18446744073709551612#64) hd_c5_2 (by decide) dec_352 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4086#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                  have hd_c4_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 370) hd_c4_1 (by decide) dec_353 (by change 18446744073709551612#64 ≠ 0#64; decide) (by decide)
                  have hd_c3_1 : Reaches reg image s0 371 17 18 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551613#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4087#12) (v := 18446744073709551613#64) hd_c4_2 (by decide) dec_370 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4087#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                  have hd_c3_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 387) hd_c3_1 (by decide) dec_371 (by change 18446744073709551613#64 ≠ 0#64; decide) (by decide)
                  have hd_c2_1 : Reaches reg image s0 388 19 20 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551614#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4088#12) (v := 18446744073709551614#64) hd_c3_2 (by decide) dec_387 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4088#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                  have hd_c2_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 403) hd_c2_1 (by decide) dec_388 (by change 18446744073709551614#64 ≠ 0#64; decide) (by decide)
                  have hd_c1_1 : Reaches reg image s0 404 21 22 { rf0 with r1 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8), r2 := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)), r3 := BitVec.ofNat 64 k, r4 := BitVec.ofNat 64 (8 * k * inputLimbs p), r9 := BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN), r7 := 18446744073709551615#64 } s0.getMem := reaches_rebind (step_ADDI (rd := .x7) (rs1 := .x9) (imm := 4089#12) (v := 18446744073709551615#64) hd_c2_2 (by decide) dec_403 (by change BitVec.ofNat 64 (inputLimbs p + outputLimbs p GAMMA_NUM GAMMA_DEN) + signExtend12 (4089#12) = _; rw [hiw, how]; decide)) (fun r => by cases r <;> rfl)
                  have hd_c1_2 := step_BNE_taken (rs1 := .x7) (rs2 := .x0) (target := 418) hd_c1_1 (by decide) dec_404 (by change 18446744073709551615#64 ≠ 0#64; decide) (by decide)
                  have hok0 := outOk_init (ow := 5) hk hkp hpn hiw B
                  obtain ⟨rf', m', ook, hfin⟩ := loop_reg_0 hk hkp hpn hiw how B input k 0 _ _ _ _ (by omega) hk (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = _; try (congr 1; try omega)) (by change BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * inputLimbs p)) = _; rw [hiw]; try (congr 1; try omega)) rfl (by change BitVec.ofNat 64 (8 * k * inputLimbs p) = _; rw [hiw]) hok0 hd_c1_2
                  have hjal := step_JAL_x0 (target := 289) hfin (by decide) dec_429 (by decide)
                  exact finish_halt hk hkp hpn hiw how B input (by unfold W_CLAIM; omega) (by unfold W_CLAIM; omega) ook hjal

end HermiteSVP.Dim1002
