import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxHeartbeats 4000000
set_option maxRecDepth 400000
-- BUG-E FIX (W16_O3): the `2^(64*ol-1)` bounds run past `norm_num`'s default
-- exponentiation threshold of 256, leaving goals such as `2^191 <= 2^319` open.
set_option exponentiation.threshold 100000

/-- `gamma = 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896` has `Nat.log2 gamma = 292`, so with `b(p) = ceil(p/4) + 16`

    inputLimbs p  = ceil((b(p) + 1) / 64)
    outputLimbs p gamma 1 = ceil((b(p) + 11 + 293) / 64)

take the 8 distinct values tabulated below over `1 <= p <= 1024`.  A two-level
dispatch selects the matching straight-line first-column copy loop: a ladder on
the ABI-supplied input-limb key `x13` (largest `il` first, so the most expensive
case is entered after only two cycles), then - inside an `il`-group carrying two
`ol` variants - one extra `addi x9, x0, ol; beq x14, x9, _` pair on the
output-limb key `x14`.  Each path ends in its own successful HALT.

    (1, 6)  for  1 <= p <= 188
    (2, 6)  for  189 <= p <= 256
    (2, 7)  for  257 <= p <= 444
    (3, 7)  for  445 <= p <= 512
    (3, 8)  for  513 <= p <= 700
    (4, 8)  for  701 <= p <= 768
    (4, 9)  for  769 <= p <= 956
    (5, 9)  for  957 <= p <= 1024 -/
def image : Image := ⟨[
  0x00500493,
  0x22968e63,
  0x00400493,
  0x18968463,
  0x00300493,
  0x0c968a63,
  0x00200493,
  0x04968063,
  0x00361313,
  0x00853803,
  0x43f85493,
  0x0105b023,
  0x0095b423,
  0x0095b823,
  0x0095bc23,
  0x0295b023,
  0x0295b423,
  0x00650533,
  0x03058593,
  0xfcf59ce3,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00700493,
  0x04970263,
  0x00461313,
  0x00853803,
  0x01053883,
  0x43f8d493,
  0x0105b023,
  0x0115b423,
  0x0095b823,
  0x0095bc23,
  0x0295b023,
  0x0295b423,
  0x00650533,
  0x03058593,
  0xfcf59ae3,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00461313,
  0x00853803,
  0x01053883,
  0x43f8d493,
  0x0105b023,
  0x0115b423,
  0x0095b823,
  0x0095bc23,
  0x0295b023,
  0x0295b423,
  0x0295b823,
  0x00650533,
  0x03858593,
  0xfcf598e3,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00800493,
  0x04970a63,
  0x00361313,
  0x00461393,
  0x00730333,
  0x00853803,
  0x01053883,
  0x01853903,
  0x43f95493,
  0x0105b023,
  0x0115b423,
  0x0125b823,
  0x0095bc23,
  0x0295b023,
  0x0295b423,
  0x0295b823,
  0x00650533,
  0x03858593,
  0xfcf596e3,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00361313,
  0x00461393,
  0x00730333,
  0x00853803,
  0x01053883,
  0x01853903,
  0x43f95493,
  0x0105b023,
  0x0115b423,
  0x0125b823,
  0x0095bc23,
  0x0295b023,
  0x0295b423,
  0x0295b823,
  0x0295bc23,
  0x00650533,
  0x04058593,
  0xfcf594e3,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00900493,
  0x04970a63,
  0x00561313,
  0x00853803,
  0x01053883,
  0x01853903,
  0x02053983,
  0x43f9d493,
  0x0105b023,
  0x0115b423,
  0x0125b823,
  0x0135bc23,
  0x0295b023,
  0x0295b423,
  0x0295b823,
  0x0295bc23,
  0x00650533,
  0x04058593,
  0xfcf592e3,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00561313,
  0x00853803,
  0x01053883,
  0x01853903,
  0x02053983,
  0x43f9d493,
  0x0105b023,
  0x0115b423,
  0x0125b823,
  0x0135bc23,
  0x0295b023,
  0x0295b423,
  0x0295b823,
  0x0295bc23,
  0x0495b023,
  0x00650533,
  0x04858593,
  0xfcf590e3,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00361313,
  0x00561393,
  0x00730333,
  0x00853803,
  0x01053883,
  0x01853903,
  0x02053983,
  0x02853a03,
  0x43fa5493,
  0x0105b023,
  0x0115b423,
  0x0125b823,
  0x0135bc23,
  0x0345b023,
  0x0295b423,
  0x0295b823,
  0x0295bc23,
  0x0495b023,
  0x00650533,
  0x04858593,
  0xfaf59ee3,
  0x00100293,
  0x00000513,
  0x00000073
], []⟩

private abbrev word := BitVec.ofNat 64

/-- The sign limb written by an arithmetic shift of the top input limb. -/
private abbrev signWord (v : Word) : Word := BitVec.sshiftRight v 63

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem shl3 (n : Nat) : word n <<< 3 = word (8 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 8 = word (8 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem shl4 (n : Nat) : word n <<< 4 = word (16 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 16 = word (16 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem shl5 (n : Nat) : word n <<< 5 = word (32 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 32 = word (32 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]


theorem inLimbs_c0 (p : Nat) (h1 : 1 ≤ p) (h2 : p ≤ 188) : inputLimbs p = 1 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem outLimbs_c0 (p : Nat) (h1 : 1 ≤ p) (h2 : p ≤ 188) : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 6 := by
  have hlog : Nat.log2 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 = 292 := by decide
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS OUTPUT_DIMENSION_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, hlog]
  omega

theorem entryBits_c0 (p : Nat) (h : p ≤ 188) :
    riscvDimensionEntryBits p ≤ 63 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem inLimbs_c1 (p : Nat) (h1 : 189 ≤ p) (h2 : p ≤ 256) : inputLimbs p = 2 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem outLimbs_c1 (p : Nat) (h1 : 189 ≤ p) (h2 : p ≤ 256) : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 6 := by
  have hlog : Nat.log2 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 = 292 := by decide
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS OUTPUT_DIMENSION_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, hlog]
  omega

theorem entryBits_c1 (p : Nat) (h : p ≤ 256) :
    riscvDimensionEntryBits p ≤ 127 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem inLimbs_c2 (p : Nat) (h1 : 257 ≤ p) (h2 : p ≤ 444) : inputLimbs p = 2 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem outLimbs_c2 (p : Nat) (h1 : 257 ≤ p) (h2 : p ≤ 444) : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 7 := by
  have hlog : Nat.log2 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 = 292 := by decide
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS OUTPUT_DIMENSION_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, hlog]
  omega

theorem entryBits_c2 (p : Nat) (h : p ≤ 444) :
    riscvDimensionEntryBits p ≤ 127 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem inLimbs_c3 (p : Nat) (h1 : 445 ≤ p) (h2 : p ≤ 512) : inputLimbs p = 3 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem outLimbs_c3 (p : Nat) (h1 : 445 ≤ p) (h2 : p ≤ 512) : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 7 := by
  have hlog : Nat.log2 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 = 292 := by decide
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS OUTPUT_DIMENSION_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, hlog]
  omega

theorem entryBits_c3 (p : Nat) (h : p ≤ 512) :
    riscvDimensionEntryBits p ≤ 191 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem inLimbs_c4 (p : Nat) (h1 : 513 ≤ p) (h2 : p ≤ 700) : inputLimbs p = 3 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem outLimbs_c4 (p : Nat) (h1 : 513 ≤ p) (h2 : p ≤ 700) : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 8 := by
  have hlog : Nat.log2 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 = 292 := by decide
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS OUTPUT_DIMENSION_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, hlog]
  omega

theorem entryBits_c4 (p : Nat) (h : p ≤ 700) :
    riscvDimensionEntryBits p ≤ 191 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem inLimbs_c5 (p : Nat) (h1 : 701 ≤ p) (h2 : p ≤ 768) : inputLimbs p = 4 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem outLimbs_c5 (p : Nat) (h1 : 701 ≤ p) (h2 : p ≤ 768) : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 8 := by
  have hlog : Nat.log2 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 = 292 := by decide
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS OUTPUT_DIMENSION_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, hlog]
  omega

theorem entryBits_c5 (p : Nat) (h : p ≤ 768) :
    riscvDimensionEntryBits p ≤ 255 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem inLimbs_c6 (p : Nat) (h1 : 769 ≤ p) (h2 : p ≤ 956) : inputLimbs p = 4 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem outLimbs_c6 (p : Nat) (h1 : 769 ≤ p) (h2 : p ≤ 956) : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 9 := by
  have hlog : Nat.log2 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 = 292 := by decide
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS OUTPUT_DIMENSION_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, hlog]
  omega

theorem entryBits_c6 (p : Nat) (h : p ≤ 956) :
    riscvDimensionEntryBits p ≤ 255 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem inLimbs_c7 (p : Nat) (h1 : 957 ≤ p) (h2 : p ≤ 1024) : inputLimbs p = 5 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem outLimbs_c7 (p : Nat) (h1 : 957 ≤ p) (h2 : p ≤ 1024) : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 9 := by
  have hlog : Nat.log2 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 = 292 := by decide
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS OUTPUT_DIMENSION_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, hlog]
  omega

theorem entryBits_c7 (p : Nat) (h : p ≤ 1024) :
    riscvDimensionEntryBits p ≤ 319 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem entryBits_le (p : Nat) (h : p ≤ 1024) : riscvDimensionEntryBits p ≤ 272 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

/-- `addi x9, x0, 5; beq x13, x9, 572` with the key different from `5`. -/
private theorem disp_ne_0 {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x1000) (hne : s.getReg .x13 ≠ (5 : Word)) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x1008 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x12 = s.getReg .x12 ∧
      f.getReg .x13 = s.getReg .x13 ∧
      f.getReg .x14 = s.getReg .x14 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let a0 := execInstrBr s (.ADDI .x9 .x0 5)
  let a1 := execInstrBr a0 (.BEQ .x13 .x9 572)
  have at0 : a0.pc = 0x1004 := by change s.pc + 4 = _; rw [hpc]; rfl
  have reg9 : a0.getReg .x9 = (5 : Word) := rfl
  have regK : a0.getReg .x13 = s.getReg .x13 := rfl
  have step0 : GuardedRuns regions image s a0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x9 .x0 5)) (by decide) hpc rfl) rfl rfl
  have step1 : GuardedRuns regions image a0 a1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a0 1 (.base (.BEQ .x13 .x9 572)) (by decide) at0 rfl) rfl rfl
  have a1Regs : ∀ r : Reg, a1.getReg r = a0.getReg r := by
    intro r; dsimp [a1, execInstrBr]; split <;> simp
  have a1Mem : ∀ x : Word, a1.getMem x = a0.getMem x := by
    intro x; dsimp [a1, execInstrBr]; split <;> simp
  have hne' : ¬ (a0.getReg .x13 = a0.getReg .x9) := by rw [regK, reg9]; exact hne
  have at1 : a1.pc = 0x1008 := by
    simp [a1, execInstrBr, hne', MachineState.setPC, at0]
  exact ⟨a1, step0.thenDo step1, at1, (a1Regs .x10).trans rfl, (a1Regs .x11).trans rfl, (a1Regs .x12).trans rfl, (a1Regs .x13).trans rfl, (a1Regs .x14).trans rfl, (a1Regs .x15).trans rfl, fun x => (a1Mem x).trans rfl⟩

/-- `addi x9, x0, 5; beq x13, x9, 572` with the key equal to `5`. -/
private theorem disp_eq_0 {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x1000) (heq : s.getReg .x13 = (5 : Word)) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x1240 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x12 = s.getReg .x12 ∧
      f.getReg .x13 = s.getReg .x13 ∧
      f.getReg .x14 = s.getReg .x14 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let a0 := execInstrBr s (.ADDI .x9 .x0 5)
  let a1 := execInstrBr a0 (.BEQ .x13 .x9 572)
  have at0 : a0.pc = 0x1004 := by change s.pc + 4 = _; rw [hpc]; rfl
  have reg9 : a0.getReg .x9 = (5 : Word) := rfl
  have regK : a0.getReg .x13 = s.getReg .x13 := rfl
  have step0 : GuardedRuns regions image s a0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x9 .x0 5)) (by decide) hpc rfl) rfl rfl
  have step1 : GuardedRuns regions image a0 a1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a0 1 (.base (.BEQ .x13 .x9 572)) (by decide) at0 rfl) rfl rfl
  have a1Regs : ∀ r : Reg, a1.getReg r = a0.getReg r := by
    intro r; dsimp [a1, execInstrBr]; split <;> simp
  have a1Mem : ∀ x : Word, a1.getMem x = a0.getMem x := by
    intro x; dsimp [a1, execInstrBr]; split <;> simp
  have heq' : a0.getReg .x13 = a0.getReg .x9 := by rw [regK, reg9]; exact heq
  have at1 : a1.pc = 0x1240 := by
    simp [a1, execInstrBr, heq', MachineState.setPC, at0, signExtend13]
  exact ⟨a1, step0.thenDo step1, at1, (a1Regs .x10).trans rfl, (a1Regs .x11).trans rfl, (a1Regs .x12).trans rfl, (a1Regs .x13).trans rfl, (a1Regs .x14).trans rfl, (a1Regs .x15).trans rfl, fun x => (a1Mem x).trans rfl⟩

/-- `addi x9, x0, 4; beq x13, x9, 392` with the key different from `4`. -/
private theorem disp_ne_2 {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x1008) (hne : s.getReg .x13 ≠ (4 : Word)) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x1010 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x12 = s.getReg .x12 ∧
      f.getReg .x13 = s.getReg .x13 ∧
      f.getReg .x14 = s.getReg .x14 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let a0 := execInstrBr s (.ADDI .x9 .x0 4)
  let a1 := execInstrBr a0 (.BEQ .x13 .x9 392)
  have at0 : a0.pc = 0x100c := by change s.pc + 4 = _; rw [hpc]; rfl
  have reg9 : a0.getReg .x9 = (4 : Word) := rfl
  have regK : a0.getReg .x13 = s.getReg .x13 := rfl
  have step0 : GuardedRuns regions image s a0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 2 (.base (.ADDI .x9 .x0 4)) (by decide) hpc rfl) rfl rfl
  have step1 : GuardedRuns regions image a0 a1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a0 3 (.base (.BEQ .x13 .x9 392)) (by decide) at0 rfl) rfl rfl
  have a1Regs : ∀ r : Reg, a1.getReg r = a0.getReg r := by
    intro r; dsimp [a1, execInstrBr]; split <;> simp
  have a1Mem : ∀ x : Word, a1.getMem x = a0.getMem x := by
    intro x; dsimp [a1, execInstrBr]; split <;> simp
  have hne' : ¬ (a0.getReg .x13 = a0.getReg .x9) := by rw [regK, reg9]; exact hne
  have at1 : a1.pc = 0x1010 := by
    simp [a1, execInstrBr, hne', MachineState.setPC, at0]
  exact ⟨a1, step0.thenDo step1, at1, (a1Regs .x10).trans rfl, (a1Regs .x11).trans rfl, (a1Regs .x12).trans rfl, (a1Regs .x13).trans rfl, (a1Regs .x14).trans rfl, (a1Regs .x15).trans rfl, fun x => (a1Mem x).trans rfl⟩

/-- `addi x9, x0, 4; beq x13, x9, 392` with the key equal to `4`. -/
private theorem disp_eq_2 {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x1008) (heq : s.getReg .x13 = (4 : Word)) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x1194 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x12 = s.getReg .x12 ∧
      f.getReg .x13 = s.getReg .x13 ∧
      f.getReg .x14 = s.getReg .x14 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let a0 := execInstrBr s (.ADDI .x9 .x0 4)
  let a1 := execInstrBr a0 (.BEQ .x13 .x9 392)
  have at0 : a0.pc = 0x100c := by change s.pc + 4 = _; rw [hpc]; rfl
  have reg9 : a0.getReg .x9 = (4 : Word) := rfl
  have regK : a0.getReg .x13 = s.getReg .x13 := rfl
  have step0 : GuardedRuns regions image s a0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 2 (.base (.ADDI .x9 .x0 4)) (by decide) hpc rfl) rfl rfl
  have step1 : GuardedRuns regions image a0 a1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a0 3 (.base (.BEQ .x13 .x9 392)) (by decide) at0 rfl) rfl rfl
  have a1Regs : ∀ r : Reg, a1.getReg r = a0.getReg r := by
    intro r; dsimp [a1, execInstrBr]; split <;> simp
  have a1Mem : ∀ x : Word, a1.getMem x = a0.getMem x := by
    intro x; dsimp [a1, execInstrBr]; split <;> simp
  have heq' : a0.getReg .x13 = a0.getReg .x9 := by rw [regK, reg9]; exact heq
  have at1 : a1.pc = 0x1194 := by
    simp [a1, execInstrBr, heq', MachineState.setPC, at0, signExtend13]
  exact ⟨a1, step0.thenDo step1, at1, (a1Regs .x10).trans rfl, (a1Regs .x11).trans rfl, (a1Regs .x12).trans rfl, (a1Regs .x13).trans rfl, (a1Regs .x14).trans rfl, (a1Regs .x15).trans rfl, fun x => (a1Mem x).trans rfl⟩

/-- `addi x9, x0, 3; beq x13, x9, 212` with the key different from `3`. -/
private theorem disp_ne_4 {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x1010) (hne : s.getReg .x13 ≠ (3 : Word)) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x1018 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x12 = s.getReg .x12 ∧
      f.getReg .x13 = s.getReg .x13 ∧
      f.getReg .x14 = s.getReg .x14 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let a0 := execInstrBr s (.ADDI .x9 .x0 3)
  let a1 := execInstrBr a0 (.BEQ .x13 .x9 212)
  have at0 : a0.pc = 0x1014 := by change s.pc + 4 = _; rw [hpc]; rfl
  have reg9 : a0.getReg .x9 = (3 : Word) := rfl
  have regK : a0.getReg .x13 = s.getReg .x13 := rfl
  have step0 : GuardedRuns regions image s a0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 4 (.base (.ADDI .x9 .x0 3)) (by decide) hpc rfl) rfl rfl
  have step1 : GuardedRuns regions image a0 a1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a0 5 (.base (.BEQ .x13 .x9 212)) (by decide) at0 rfl) rfl rfl
  have a1Regs : ∀ r : Reg, a1.getReg r = a0.getReg r := by
    intro r; dsimp [a1, execInstrBr]; split <;> simp
  have a1Mem : ∀ x : Word, a1.getMem x = a0.getMem x := by
    intro x; dsimp [a1, execInstrBr]; split <;> simp
  have hne' : ¬ (a0.getReg .x13 = a0.getReg .x9) := by rw [regK, reg9]; exact hne
  have at1 : a1.pc = 0x1018 := by
    simp [a1, execInstrBr, hne', MachineState.setPC, at0]
  exact ⟨a1, step0.thenDo step1, at1, (a1Regs .x10).trans rfl, (a1Regs .x11).trans rfl, (a1Regs .x12).trans rfl, (a1Regs .x13).trans rfl, (a1Regs .x14).trans rfl, (a1Regs .x15).trans rfl, fun x => (a1Mem x).trans rfl⟩

/-- `addi x9, x0, 3; beq x13, x9, 212` with the key equal to `3`. -/
private theorem disp_eq_4 {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x1010) (heq : s.getReg .x13 = (3 : Word)) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x10e8 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x12 = s.getReg .x12 ∧
      f.getReg .x13 = s.getReg .x13 ∧
      f.getReg .x14 = s.getReg .x14 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let a0 := execInstrBr s (.ADDI .x9 .x0 3)
  let a1 := execInstrBr a0 (.BEQ .x13 .x9 212)
  have at0 : a0.pc = 0x1014 := by change s.pc + 4 = _; rw [hpc]; rfl
  have reg9 : a0.getReg .x9 = (3 : Word) := rfl
  have regK : a0.getReg .x13 = s.getReg .x13 := rfl
  have step0 : GuardedRuns regions image s a0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 4 (.base (.ADDI .x9 .x0 3)) (by decide) hpc rfl) rfl rfl
  have step1 : GuardedRuns regions image a0 a1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a0 5 (.base (.BEQ .x13 .x9 212)) (by decide) at0 rfl) rfl rfl
  have a1Regs : ∀ r : Reg, a1.getReg r = a0.getReg r := by
    intro r; dsimp [a1, execInstrBr]; split <;> simp
  have a1Mem : ∀ x : Word, a1.getMem x = a0.getMem x := by
    intro x; dsimp [a1, execInstrBr]; split <;> simp
  have heq' : a0.getReg .x13 = a0.getReg .x9 := by rw [regK, reg9]; exact heq
  have at1 : a1.pc = 0x10e8 := by
    simp [a1, execInstrBr, heq', MachineState.setPC, at0, signExtend13]
  exact ⟨a1, step0.thenDo step1, at1, (a1Regs .x10).trans rfl, (a1Regs .x11).trans rfl, (a1Regs .x12).trans rfl, (a1Regs .x13).trans rfl, (a1Regs .x14).trans rfl, (a1Regs .x15).trans rfl, fun x => (a1Mem x).trans rfl⟩

/-- `addi x9, x0, 2; beq x13, x9, 64` with the key different from `2`. -/
private theorem disp_ne_6 {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x1018) (hne : s.getReg .x13 ≠ (2 : Word)) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x1020 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x12 = s.getReg .x12 ∧
      f.getReg .x13 = s.getReg .x13 ∧
      f.getReg .x14 = s.getReg .x14 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let a0 := execInstrBr s (.ADDI .x9 .x0 2)
  let a1 := execInstrBr a0 (.BEQ .x13 .x9 64)
  have at0 : a0.pc = 0x101c := by change s.pc + 4 = _; rw [hpc]; rfl
  have reg9 : a0.getReg .x9 = (2 : Word) := rfl
  have regK : a0.getReg .x13 = s.getReg .x13 := rfl
  have step0 : GuardedRuns regions image s a0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 6 (.base (.ADDI .x9 .x0 2)) (by decide) hpc rfl) rfl rfl
  have step1 : GuardedRuns regions image a0 a1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a0 7 (.base (.BEQ .x13 .x9 64)) (by decide) at0 rfl) rfl rfl
  have a1Regs : ∀ r : Reg, a1.getReg r = a0.getReg r := by
    intro r; dsimp [a1, execInstrBr]; split <;> simp
  have a1Mem : ∀ x : Word, a1.getMem x = a0.getMem x := by
    intro x; dsimp [a1, execInstrBr]; split <;> simp
  have hne' : ¬ (a0.getReg .x13 = a0.getReg .x9) := by rw [regK, reg9]; exact hne
  have at1 : a1.pc = 0x1020 := by
    simp [a1, execInstrBr, hne', MachineState.setPC, at0]
  exact ⟨a1, step0.thenDo step1, at1, (a1Regs .x10).trans rfl, (a1Regs .x11).trans rfl, (a1Regs .x12).trans rfl, (a1Regs .x13).trans rfl, (a1Regs .x14).trans rfl, (a1Regs .x15).trans rfl, fun x => (a1Mem x).trans rfl⟩

/-- `addi x9, x0, 2; beq x13, x9, 64` with the key equal to `2`. -/
private theorem disp_eq_6 {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x1018) (heq : s.getReg .x13 = (2 : Word)) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x105c ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x12 = s.getReg .x12 ∧
      f.getReg .x13 = s.getReg .x13 ∧
      f.getReg .x14 = s.getReg .x14 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let a0 := execInstrBr s (.ADDI .x9 .x0 2)
  let a1 := execInstrBr a0 (.BEQ .x13 .x9 64)
  have at0 : a0.pc = 0x101c := by change s.pc + 4 = _; rw [hpc]; rfl
  have reg9 : a0.getReg .x9 = (2 : Word) := rfl
  have regK : a0.getReg .x13 = s.getReg .x13 := rfl
  have step0 : GuardedRuns regions image s a0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 6 (.base (.ADDI .x9 .x0 2)) (by decide) hpc rfl) rfl rfl
  have step1 : GuardedRuns regions image a0 a1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a0 7 (.base (.BEQ .x13 .x9 64)) (by decide) at0 rfl) rfl rfl
  have a1Regs : ∀ r : Reg, a1.getReg r = a0.getReg r := by
    intro r; dsimp [a1, execInstrBr]; split <;> simp
  have a1Mem : ∀ x : Word, a1.getMem x = a0.getMem x := by
    intro x; dsimp [a1, execInstrBr]; split <;> simp
  have heq' : a0.getReg .x13 = a0.getReg .x9 := by rw [regK, reg9]; exact heq
  have at1 : a1.pc = 0x105c := by
    simp [a1, execInstrBr, heq', MachineState.setPC, at0, signExtend13]
  exact ⟨a1, step0.thenDo step1, at1, (a1Regs .x10).trans rfl, (a1Regs .x11).trans rfl, (a1Regs .x12).trans rfl, (a1Regs .x13).trans rfl, (a1Regs .x14).trans rfl, (a1Regs .x15).trans rfl, fun x => (a1Mem x).trans rfl⟩

/-- `addi x9, x0, 7; beq x14, x9, 68` with the key different from `7`. -/
private theorem disp_ne_23 {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x105c) (hne : s.getReg .x14 ≠ (7 : Word)) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x1064 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x12 = s.getReg .x12 ∧
      f.getReg .x13 = s.getReg .x13 ∧
      f.getReg .x14 = s.getReg .x14 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let a0 := execInstrBr s (.ADDI .x9 .x0 7)
  let a1 := execInstrBr a0 (.BEQ .x14 .x9 68)
  have at0 : a0.pc = 0x1060 := by change s.pc + 4 = _; rw [hpc]; rfl
  have reg9 : a0.getReg .x9 = (7 : Word) := rfl
  have regK : a0.getReg .x14 = s.getReg .x14 := rfl
  have step0 : GuardedRuns regions image s a0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 23 (.base (.ADDI .x9 .x0 7)) (by decide) hpc rfl) rfl rfl
  have step1 : GuardedRuns regions image a0 a1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a0 24 (.base (.BEQ .x14 .x9 68)) (by decide) at0 rfl) rfl rfl
  have a1Regs : ∀ r : Reg, a1.getReg r = a0.getReg r := by
    intro r; dsimp [a1, execInstrBr]; split <;> simp
  have a1Mem : ∀ x : Word, a1.getMem x = a0.getMem x := by
    intro x; dsimp [a1, execInstrBr]; split <;> simp
  have hne' : ¬ (a0.getReg .x14 = a0.getReg .x9) := by rw [regK, reg9]; exact hne
  have at1 : a1.pc = 0x1064 := by
    simp [a1, execInstrBr, hne', MachineState.setPC, at0]
  exact ⟨a1, step0.thenDo step1, at1, (a1Regs .x10).trans rfl, (a1Regs .x11).trans rfl, (a1Regs .x12).trans rfl, (a1Regs .x13).trans rfl, (a1Regs .x14).trans rfl, (a1Regs .x15).trans rfl, fun x => (a1Mem x).trans rfl⟩

/-- `addi x9, x0, 7; beq x14, x9, 68` with the key equal to `7`. -/
private theorem disp_eq_23 {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x105c) (heq : s.getReg .x14 = (7 : Word)) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x10a4 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x12 = s.getReg .x12 ∧
      f.getReg .x13 = s.getReg .x13 ∧
      f.getReg .x14 = s.getReg .x14 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let a0 := execInstrBr s (.ADDI .x9 .x0 7)
  let a1 := execInstrBr a0 (.BEQ .x14 .x9 68)
  have at0 : a0.pc = 0x1060 := by change s.pc + 4 = _; rw [hpc]; rfl
  have reg9 : a0.getReg .x9 = (7 : Word) := rfl
  have regK : a0.getReg .x14 = s.getReg .x14 := rfl
  have step0 : GuardedRuns regions image s a0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 23 (.base (.ADDI .x9 .x0 7)) (by decide) hpc rfl) rfl rfl
  have step1 : GuardedRuns regions image a0 a1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a0 24 (.base (.BEQ .x14 .x9 68)) (by decide) at0 rfl) rfl rfl
  have a1Regs : ∀ r : Reg, a1.getReg r = a0.getReg r := by
    intro r; dsimp [a1, execInstrBr]; split <;> simp
  have a1Mem : ∀ x : Word, a1.getMem x = a0.getMem x := by
    intro x; dsimp [a1, execInstrBr]; split <;> simp
  have heq' : a0.getReg .x14 = a0.getReg .x9 := by rw [regK, reg9]; exact heq
  have at1 : a1.pc = 0x10a4 := by
    simp [a1, execInstrBr, heq', MachineState.setPC, at0, signExtend13]
  exact ⟨a1, step0.thenDo step1, at1, (a1Regs .x10).trans rfl, (a1Regs .x11).trans rfl, (a1Regs .x12).trans rfl, (a1Regs .x13).trans rfl, (a1Regs .x14).trans rfl, (a1Regs .x15).trans rfl, fun x => (a1Mem x).trans rfl⟩

/-- `addi x9, x0, 8; beq x14, x9, 84` with the key different from `8`. -/
private theorem disp_ne_58 {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x10e8) (hne : s.getReg .x14 ≠ (8 : Word)) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x10f0 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x12 = s.getReg .x12 ∧
      f.getReg .x13 = s.getReg .x13 ∧
      f.getReg .x14 = s.getReg .x14 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let a0 := execInstrBr s (.ADDI .x9 .x0 8)
  let a1 := execInstrBr a0 (.BEQ .x14 .x9 84)
  have at0 : a0.pc = 0x10ec := by change s.pc + 4 = _; rw [hpc]; rfl
  have reg9 : a0.getReg .x9 = (8 : Word) := rfl
  have regK : a0.getReg .x14 = s.getReg .x14 := rfl
  have step0 : GuardedRuns regions image s a0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 58 (.base (.ADDI .x9 .x0 8)) (by decide) hpc rfl) rfl rfl
  have step1 : GuardedRuns regions image a0 a1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a0 59 (.base (.BEQ .x14 .x9 84)) (by decide) at0 rfl) rfl rfl
  have a1Regs : ∀ r : Reg, a1.getReg r = a0.getReg r := by
    intro r; dsimp [a1, execInstrBr]; split <;> simp
  have a1Mem : ∀ x : Word, a1.getMem x = a0.getMem x := by
    intro x; dsimp [a1, execInstrBr]; split <;> simp
  have hne' : ¬ (a0.getReg .x14 = a0.getReg .x9) := by rw [regK, reg9]; exact hne
  have at1 : a1.pc = 0x10f0 := by
    simp [a1, execInstrBr, hne', MachineState.setPC, at0]
  exact ⟨a1, step0.thenDo step1, at1, (a1Regs .x10).trans rfl, (a1Regs .x11).trans rfl, (a1Regs .x12).trans rfl, (a1Regs .x13).trans rfl, (a1Regs .x14).trans rfl, (a1Regs .x15).trans rfl, fun x => (a1Mem x).trans rfl⟩

/-- `addi x9, x0, 8; beq x14, x9, 84` with the key equal to `8`. -/
private theorem disp_eq_58 {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x10e8) (heq : s.getReg .x14 = (8 : Word)) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x1140 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x12 = s.getReg .x12 ∧
      f.getReg .x13 = s.getReg .x13 ∧
      f.getReg .x14 = s.getReg .x14 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let a0 := execInstrBr s (.ADDI .x9 .x0 8)
  let a1 := execInstrBr a0 (.BEQ .x14 .x9 84)
  have at0 : a0.pc = 0x10ec := by change s.pc + 4 = _; rw [hpc]; rfl
  have reg9 : a0.getReg .x9 = (8 : Word) := rfl
  have regK : a0.getReg .x14 = s.getReg .x14 := rfl
  have step0 : GuardedRuns regions image s a0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 58 (.base (.ADDI .x9 .x0 8)) (by decide) hpc rfl) rfl rfl
  have step1 : GuardedRuns regions image a0 a1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a0 59 (.base (.BEQ .x14 .x9 84)) (by decide) at0 rfl) rfl rfl
  have a1Regs : ∀ r : Reg, a1.getReg r = a0.getReg r := by
    intro r; dsimp [a1, execInstrBr]; split <;> simp
  have a1Mem : ∀ x : Word, a1.getMem x = a0.getMem x := by
    intro x; dsimp [a1, execInstrBr]; split <;> simp
  have heq' : a0.getReg .x14 = a0.getReg .x9 := by rw [regK, reg9]; exact heq
  have at1 : a1.pc = 0x1140 := by
    simp [a1, execInstrBr, heq', MachineState.setPC, at0, signExtend13]
  exact ⟨a1, step0.thenDo step1, at1, (a1Regs .x10).trans rfl, (a1Regs .x11).trans rfl, (a1Regs .x12).trans rfl, (a1Regs .x13).trans rfl, (a1Regs .x14).trans rfl, (a1Regs .x15).trans rfl, fun x => (a1Mem x).trans rfl⟩

/-- `addi x9, x0, 9; beq x14, x9, 84` with the key different from `9`. -/
private theorem disp_ne_101 {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x1194) (hne : s.getReg .x14 ≠ (9 : Word)) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x119c ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x12 = s.getReg .x12 ∧
      f.getReg .x13 = s.getReg .x13 ∧
      f.getReg .x14 = s.getReg .x14 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let a0 := execInstrBr s (.ADDI .x9 .x0 9)
  let a1 := execInstrBr a0 (.BEQ .x14 .x9 84)
  have at0 : a0.pc = 0x1198 := by change s.pc + 4 = _; rw [hpc]; rfl
  have reg9 : a0.getReg .x9 = (9 : Word) := rfl
  have regK : a0.getReg .x14 = s.getReg .x14 := rfl
  have step0 : GuardedRuns regions image s a0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 101 (.base (.ADDI .x9 .x0 9)) (by decide) hpc rfl) rfl rfl
  have step1 : GuardedRuns regions image a0 a1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a0 102 (.base (.BEQ .x14 .x9 84)) (by decide) at0 rfl) rfl rfl
  have a1Regs : ∀ r : Reg, a1.getReg r = a0.getReg r := by
    intro r; dsimp [a1, execInstrBr]; split <;> simp
  have a1Mem : ∀ x : Word, a1.getMem x = a0.getMem x := by
    intro x; dsimp [a1, execInstrBr]; split <;> simp
  have hne' : ¬ (a0.getReg .x14 = a0.getReg .x9) := by rw [regK, reg9]; exact hne
  have at1 : a1.pc = 0x119c := by
    simp [a1, execInstrBr, hne', MachineState.setPC, at0]
  exact ⟨a1, step0.thenDo step1, at1, (a1Regs .x10).trans rfl, (a1Regs .x11).trans rfl, (a1Regs .x12).trans rfl, (a1Regs .x13).trans rfl, (a1Regs .x14).trans rfl, (a1Regs .x15).trans rfl, fun x => (a1Mem x).trans rfl⟩

/-- `addi x9, x0, 9; beq x14, x9, 84` with the key equal to `9`. -/
private theorem disp_eq_101 {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x1194) (heq : s.getReg .x14 = (9 : Word)) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x11ec ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x12 = s.getReg .x12 ∧
      f.getReg .x13 = s.getReg .x13 ∧
      f.getReg .x14 = s.getReg .x14 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let a0 := execInstrBr s (.ADDI .x9 .x0 9)
  let a1 := execInstrBr a0 (.BEQ .x14 .x9 84)
  have at0 : a0.pc = 0x1198 := by change s.pc + 4 = _; rw [hpc]; rfl
  have reg9 : a0.getReg .x9 = (9 : Word) := rfl
  have regK : a0.getReg .x14 = s.getReg .x14 := rfl
  have step0 : GuardedRuns regions image s a0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 101 (.base (.ADDI .x9 .x0 9)) (by decide) hpc rfl) rfl rfl
  have step1 : GuardedRuns regions image a0 a1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a0 102 (.base (.BEQ .x14 .x9 84)) (by decide) at0 rfl) rfl rfl
  have a1Regs : ∀ r : Reg, a1.getReg r = a0.getReg r := by
    intro r; dsimp [a1, execInstrBr]; split <;> simp
  have a1Mem : ∀ x : Word, a1.getMem x = a0.getMem x := by
    intro x; dsimp [a1, execInstrBr]; split <;> simp
  have heq' : a0.getReg .x14 = a0.getReg .x9 := by rw [regK, reg9]; exact heq
  have at1 : a1.pc = 0x11ec := by
    simp [a1, execInstrBr, heq', MachineState.setPC, at0, signExtend13]
  exact ⟨a1, step0.thenDo step1, at1, (a1Regs .x10).trans rfl, (a1Regs .x11).trans rfl, (a1Regs .x12).trans rfl, (a1Regs .x13).trans rfl, (a1Regs .x14).trans rfl, (a1Regs .x15).trans rfl, fun x => (a1Mem x).trans rfl⟩

/-! ### `1 ≤ p ≤ 188`: 1 input limb(s) per entry, 6 output limbs -/
namespace C0

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n row : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 48 * row

private theorem row_offset {n i : Nat} (hi : i < n) :
    n * i + n ≤ n * n := by
  have hstep := Nat.mul_le_mul_left (n) (show i + 1 ≤ n by omega)
  rw [Nat.mul_succ] at hstep
  exact hstep

private theorem square_bound {n : Nat} (dims : n ≤ 1024) :
    n * n ≤ 1024 * 1024 := Nat.mul_le_mul (by omega) dims

private theorem swap_two (n : Nat) : n * n * 1 = n * n := by ring

private theorem address_bounds {n i j : Nat} (dims : n ≤ 1024) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n j ∧ destination n j + 48 ≤ MEMORY_BYTES := by
  have hrow := row_offset hi
  have hsize := square_bound dims
  have hj' : j < 1024 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem sentinel_bound {n j : Nat} (dims : n ≤ 1024) (hj : j ≤ n) :
    destination n j + 48 ≤ MEMORY_BYTES := by
  have hsize := square_bound dims
  have : j ≤ 1024 := by omega
  unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem dst_align0 (n row : Nat) : (destination n row) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align1 (n row : Nat) : (destination n row + 8) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align2 (n row : Nat) : (destination n row + 16) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align3 (n row : Nat) : (destination n row + 24) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align4 (n row : Nat) : (destination n row + 32) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align5 (n row : Nat) : (destination n row + 40) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem src_align0 (n row : Nat) : (source n row) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load0 : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  store0 : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  store1 : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true
  store2 : ∀ i < n, regions.permits image (word (destination n i + 16)).toNat 8 true = true
  store3 : ∀ i < n, regions.permits image (word (destination n i + 24)).toNat 8 true = true
  store4 : ∀ i < n, regions.permits image (word (destination n i + 32)).toNat 8 true = true
  store5 : ∀ i < n, regions.permits image (word (destination n i + 40)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hlo : 1 ≤ p)
    (hp : p ≤ 188) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1) := by
  have iw : inputLimbs p = 1 := inLimbs_c0 p hlo hp
  have ow : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 6 := outLimbs_c0 p hlo hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 8) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 16) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 24 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 24) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 32 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 32) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 40 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 40) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

/-- Reads land strictly below every write. -/
private theorem addr_ne {n i j a b : Nat} (dims : n ≤ 1024) (hi : i < n) (hj : j < n)
    (ha : a = source n i)
    (hb : b = destination n j ∨ b = destination n j + 8 ∨ b = destination n j + 16 ∨ b = destination n j + 24 ∨ b = destination n j + 32 ∨ b = destination n j + 40) :
    word a ≠ word b := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  rcases ha with rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact encoded_ne (by omega) (by omega) (by omega)

/-- Control and memory at the row boundary. -/
private structure AtRow (n index : Nat) (v0 : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1024 else 0x1050
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n index)
  limit : s.getReg .x15 = word (destination n n)
  inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i
  outputs0 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val)) = v0 i
  outputs1 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 8)) = signWord (v0 i)
  outputs2 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 16)) = signWord (v0 i)
  outputs3 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 24)) = signWord (v0 i)
  outputs4 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 32)) = signWord (v0 i)
  outputs5 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 40)) = signWord (v0 i)

/-- The stride prologue: `x6 := 8 * n`. -/
private theorem seg_prologue {n : Nat} {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x1020) (count : s.getReg .x12 = word n) :
    ∃ f : State, GuardedRuns regions image s f 1 1 ∧ f.pc = 0x1024 ∧
      f.getReg .x6 = word (8 * n) ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let q0 := execInstrBr s (.SLLI .x6 .x12 3)
  have at0 : q0.pc = 0x1024 := by change s.pc + 4 = _; rw [hpc]; rfl
  have st0 : GuardedRuns regions image s q0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 8 (.base (.SLLI .x6 .x12 3)) (by decide) hpc rfl) rfl rfl
  have strideEq : q0.getReg .x6 = word (8 * n) := by
    have e : q0.getReg .x6 = s.getReg .x12 <<< 3 := rfl
    rw [e, count, shl3]
  exact ⟨q0, st0, at0, strideEq, rfl, rfl, rfl, fun _ => rfl⟩

private theorem seg_load0 {n index : Nat} {w0 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x1024)
    (hsrc : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index)))
    (hm0 : s.getMem (word (source n index)) = w0) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x102c ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      f.getReg .x16 = w0 ∧
      f.getReg .x9 = signWord w0 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let t1 := execInstrBr s (.LD .x16 .x10 8)
  let t2 := execInstrBr t1 (.SRAI .x9 .x16 63)

  have at1 : t1.pc = 0x1028 := by change s.pc + 4 = _; rw [hpc]; rfl
  have at2 : t2.pc = 0x102c := by change t1.pc + 4 = _; rw [at1]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have sa0 : s.getReg .x10 + 8 = word (source n index) := by
    rw [hsrc]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok0 : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [sa0]; exact access_word (by omega) (src_align0 _ _)
  have val0 : t1.getReg .x16 = w0 := by
    change s.getMem (s.getReg .x10 + 8) = _
    rw [sa0]
    exact hm0
  have signed : t2.getReg .x9 = signWord w0 := by
    have reduce : t2.getReg .x9 = BitVec.sshiftRight (t1.getReg .x16) 63 := rfl
    rw [reduce, val0]
  have run0 : GuardedRuns regions image s t1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 9 (.base (.LD .x16 .x10 8)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [sa0]; exact access.load0 index hidx
    change (if accessValid (s.getReg .x10 + 8) 8 then some t1 else none) = _
    rw [ok0]; rfl
  have run1 : GuardedRuns regions image t1 t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t1 10 (.base (.SRAI .x9 .x16 63)) (by decide) at1 rfl) rfl rfl
  exact ⟨t2, run0 |>.thenDo run1, at2, rfl, rfl, rfl, rfl, val0, signed, fun _ => rfl⟩

private theorem seg_store0 {n index : Nat} {u16 u9 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x102c)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr16 : s.getReg .x16 = u16)
    (hr9 : s.getReg .x9 = u9) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1038 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 16) then u9
        else if a = word (destination n index + 8) then u9
        else if a = word (destination n index) then u16
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x16 0)
  let u2 := execInstrBr u1 (.SD .x11 .x9 8)
  let u3 := execInstrBr u2 (.SD .x11 .x9 16)

  have bt1 : u1.pc = 0x1030 := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x1034 := by change u1.pc + 4 = _; rw [bt1]; rfl
  have bt3 : u3.pc = 0x1038 := by change u2.pc + 4 = _; rw [bt2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da0 : s.getReg .x11 + 0#64 = word (destination n index) := by
    rw [BitVec.add_zero]; exact hdst
  have dok0 : accessValid (s.getReg .x11 + 0#64) 8 = true := by
    rw [da0]; exact access_word (by omega) (dst_align0 _ _)
  have da1 : u1.getReg .x11 + 8#64 = word (destination n index + 8) := by
    change s.getReg .x11 + 8#64 = _
    rw [hdst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
  have dok1 : accessValid (u1.getReg .x11 + 8#64) 8 = true := by
    rw [da1]; exact access_word (by omega) (dst_align1 _ _)
  have da2 : u2.getReg .x11 + 16#64 = word (destination n index + 16) := by
    change s.getReg .x11 + 16#64 = _
    rw [hdst]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]
  have dok2 : accessValid (u2.getReg .x11 + 16#64) 8 = true := by
    rw [da2]; exact access_word (by omega) (dst_align2 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 11 (.base (.SD .x11 .x16 0)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [da0]; exact access.store0 index hidx
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some u1 else none) = _
    rw [dok0]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 12 (.base (.SD .x11 .x9 8)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 8#64).toNat 8 true = true
      rw [da1]; exact access.store1 index hidx
    change (if accessValid (u1.getReg .x11 + 8#64) 8 then some u2 else none) = _
    rw [dok1]; rfl
  have srun2 : GuardedRuns regions image u2 u3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u2 13 (.base (.SD .x11 .x9 16)) (by decide) bt2 rfl)
    · change regions.permits image (u2.getReg .x11 + 16#64).toNat 8 true = true
      rw [da2]; exact access.store2 index hidx
    change (if accessValid (u2.getReg .x11 + 16#64) 8 then some u3 else none) = _
    rw [dok2]; rfl
  refine ⟨u3, srun0 |>.thenDo srun1 |>.thenDo srun2, bt3, fun _ => rfl, fun a => ?_⟩
  change (u2.setMem (u2.getReg .x11 + 16#64) (u2.getReg .x9)).getMem a = _
  rw [readMem_writeMem, da2, show u2.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 16) then u9
    else (u1.setMem (u1.getReg .x11 + 8#64) (u1.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da1, show u1.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 16) then u9
    else if a = word (destination n index + 8) then u9
    else (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x16)).getMem a) = _
  rw [BitVec.add_zero, readMem_writeMem, hdst, hr16]

private theorem seg_store1 {n index : Nat} {u9 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x1038)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr9 : s.getReg .x9 = u9) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1044 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 40) then u9
        else if a = word (destination n index + 32) then u9
        else if a = word (destination n index + 24) then u9
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x9 24)
  let u2 := execInstrBr u1 (.SD .x11 .x9 32)
  let u3 := execInstrBr u2 (.SD .x11 .x9 40)

  have bt1 : u1.pc = 0x103c := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x1040 := by change u1.pc + 4 = _; rw [bt1]; rfl
  have bt3 : u3.pc = 0x1044 := by change u2.pc + 4 = _; rw [bt2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da3 : s.getReg .x11 + 24#64 = word (destination n index + 24) := by
    rw [hdst]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]
  have dok3 : accessValid (s.getReg .x11 + 24#64) 8 = true := by
    rw [da3]; exact access_word (by omega) (dst_align3 _ _)
  have da4 : u1.getReg .x11 + 32#64 = word (destination n index + 32) := by
    change s.getReg .x11 + 32#64 = _
    rw [hdst]; change word _ + word 32 = _
    rw [← BitVec.ofNat_add]
  have dok4 : accessValid (u1.getReg .x11 + 32#64) 8 = true := by
    rw [da4]; exact access_word (by omega) (dst_align4 _ _)
  have da5 : u2.getReg .x11 + 40#64 = word (destination n index + 40) := by
    change s.getReg .x11 + 40#64 = _
    rw [hdst]; change word _ + word 40 = _
    rw [← BitVec.ofNat_add]
  have dok5 : accessValid (u2.getReg .x11 + 40#64) 8 = true := by
    rw [da5]; exact access_word (by omega) (dst_align5 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 14 (.base (.SD .x11 .x9 24)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 24#64).toNat 8 true = true
      rw [da3]; exact access.store3 index hidx
    change (if accessValid (s.getReg .x11 + 24#64) 8 then some u1 else none) = _
    rw [dok3]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 15 (.base (.SD .x11 .x9 32)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 32#64).toNat 8 true = true
      rw [da4]; exact access.store4 index hidx
    change (if accessValid (u1.getReg .x11 + 32#64) 8 then some u2 else none) = _
    rw [dok4]; rfl
  have srun2 : GuardedRuns regions image u2 u3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u2 16 (.base (.SD .x11 .x9 40)) (by decide) bt2 rfl)
    · change regions.permits image (u2.getReg .x11 + 40#64).toNat 8 true = true
      rw [da5]; exact access.store5 index hidx
    change (if accessValid (u2.getReg .x11 + 40#64) 8 then some u3 else none) = _
    rw [dok5]; rfl
  refine ⟨u3, srun0 |>.thenDo srun1 |>.thenDo srun2, bt3, fun _ => rfl, fun a => ?_⟩
  change (u2.setMem (u2.getReg .x11 + 40#64) (u2.getReg .x9)).getMem a = _
  rw [readMem_writeMem, da5, show u2.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 40) then u9
    else (u1.setMem (u1.getReg .x11 + 32#64) (u1.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da4, show u1.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 40) then u9
    else if a = word (destination n index + 32) then u9
    else (s.setMem (s.getReg .x11 + 24#64) (s.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da3, show s.getReg .x9 = u9 from hr9]

/-- `add x10, x10, x6; addi x11, x11, 48; bne x11, x15, -40`. -/
private theorem seg_advance {n index : Nat} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 1024) (hidx : index < n) (hpc : s.pc = 0x1044)
    (hdst : s.getReg .x11 = word (destination n index))
    (hlim : s.getReg .x15 = word (destination n n)) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧
      f.pc = (if index + 1 < n then 0x1024 else 0x1050) ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 + s.getReg .x6 ∧
      f.getReg .x11 = word (destination n (index + 1)) ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let z1 := execInstrBr s (.ADD .x10 .x10 .x6)
  let z2 := execInstrBr z1 (.ADDI .x11 .x11 48)
  let next := execInstrBr z2 (.BNE .x11 .x15 (-40))

  have az1 : z1.pc = 0x1048 := by change s.pc + 4 = _; rw [hpc]; rfl
  have az2 : z2.pc = 0x104c := by change z1.pc + 4 = _; rw [az1]; rfl

  have advanceSrc : GuardedRuns regions image s z1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 17 (.base (.ADD .x10 .x10 .x6)) (by decide) hpc rfl) rfl rfl
  have advanceDst : GuardedRuns regions image z1 z2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image z1 18 (.base (.ADDI .x11 .x11 48)) (by decide) az1 rfl) rfl rfl
  have branch : GuardedRuns regions image z2 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image z2 19 (.base (.BNE .x11 .x15 (-40))) (by decide) az2 rfl)
    rfl rfl

  have dstNext : z2.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 48 = _
    rw [hdst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : z2.getReg .x15 = word (destination n n) := hlim

  have nextPC : next.pc = if index + 1 < n then 0x1024 else 0x1050 := by
    by_cases more : index + 1 < n
    · have h1 := sentinel_bound dims (show index + 1 ≤ n by omega)
      have h2 := sentinel_bound dims (le_refl n)
      unfold MEMORY_BYTES at h1 h2
      have hne : z2.getReg .x11 ≠ z2.getReg .x15 := by
        rw [dstNext, limitSame]
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [next, execInstrBr, hne, more, MachineState.setPC, az2, signExtend13]
    · have same : index + 1 = n := by omega
      have heq : z2.getReg .x11 = z2.getReg .x15 := by
        rw [dstNext, limitSame, same]
      simp [next, execInstrBr, heq, more, MachineState.setPC, az2]
  have nextRegs (r : Reg) : next.getReg r = z2.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = z2.getMem a := by
    dsimp [next, execInstrBr]; split <;> simp

  exact ⟨next, advanceSrc.thenDo advanceDst |>.thenDo branch, nextPC,
    (nextRegs .x6).trans rfl, (nextRegs .x10).trans rfl, (nextRegs .x11).trans dstNext,
    (nextRegs .x15).trans rfl, fun a => (nextMem a).trans rfl⟩

private theorem row_step {n index : Nat} {v0 : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n) (row : AtRow n index v0 s) :
    ∃ next, GuardedRuns regions image s next 11 11 ∧ AtRow n (index + 1) v0 next := by
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have rpc : s.pc = 0x1024 := row.pc.trans (if_pos hidx)
  obtain ⟨L0f, L0run, L0pc, L06, L010, L011, L015, L0v0, L0s9, L0mem⟩ :=
    seg_load0 access dims hidx rpc (row.src) (row.inputs0 ⟨index, hidx⟩)
  have Ldst : L0f.getReg .x11 = word (destination n index) :=
    (L011).trans (row.dst)
  have Llim : L0f.getReg .x15 = word (destination n n) :=
    (L015).trans (row.limit)
  have Lstr : L0f.getReg .x6 = word (8 * n) :=
    (L06).trans (row.stride)
  have Lsrc : L0f.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index)) :=
    (L010).trans (row.src)
  have Lval0 : L0f.getReg .x16 = v0 ⟨index, hidx⟩ :=
    L0v0
  have Lsign : L0f.getReg .x9 = signWord (v0 ⟨index, hidx⟩) :=
    L0s9
  obtain ⟨S0f, S0run, S0pc, S0regs, S0mem⟩ :=
    seg_store0 access dims hidx L0pc Ldst Lval0 Lsign
  obtain ⟨S1f, S1run, S1pc, S1regs, S1mem⟩ :=
    seg_store1 access dims hidx S0pc ((S0regs .x11).trans (Ldst)) ((S0regs .x9).trans (Lsign))
  obtain ⟨next, Arun, Apc, A6, A10, A11, A15, Amem⟩ :=
    seg_advance dims hidx S1pc ((S1regs .x11).trans (((S0regs .x11).trans (Ldst)))) ((S1regs .x15).trans (((S0regs .x15).trans (Llim))))
  refine ⟨next, ?_, ?_⟩
  · exact L0run |>.thenDo S0run |>.thenDo S1run |>.thenDo Arun
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n index + 40) then signWord (v0 ⟨index, hidx⟩)
      else if a = word (destination n index + 32) then signWord (v0 ⟨index, hidx⟩)
      else if a = word (destination n index + 24) then signWord (v0 ⟨index, hidx⟩)
      else if a = word (destination n index + 16) then signWord (v0 ⟨index, hidx⟩)
      else if a = word (destination n index + 8) then signWord (v0 ⟨index, hidx⟩)
      else if a = word (destination n index) then v0 ⟨index, hidx⟩
      else s.getMem a := by
    rw [Amem a, S1mem a, S0mem a, L0mem a]
  have strideSame : S1f.getReg .x6 = word (8 * n) := ((S1regs .x6).trans (((S0regs .x6).trans (Lstr))))
  have srcSame : S1f.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index)) :=
    ((S1regs .x10).trans (((S0regs .x10).trans (Lsrc))))
  have limitSame : S1f.getReg .x15 = word (destination n n) := ((S1regs .x15).trans (((S0regs .x15).trans (Llim))))
  have dne0_1 : word (destination n index) ≠ word (destination n index + 8) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_2 : word (destination n index) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_3 : word (destination n index) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_4 : word (destination n index) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_5 : word (destination n index) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_2 : word (destination n index + 8) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_3 : word (destination n index + 8) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_4 : word (destination n index + 8) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_5 : word (destination n index + 8) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_3 : word (destination n index + 16) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_4 : word (destination n index + 16) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_5 : word (destination n index + 16) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_4 : word (destination n index + 24) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_5 : word (destination n index + 24) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_5 : word (destination n index + 32) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  refine ⟨Apc, ?_, ?_, A11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact A6.trans strideSame
  · rw [A10, srcSame, strideSame, ← BitVec.ofNat_add]
    apply congrArg word; ring
  · exact A15.trans limitSame
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))), if_neg (addr_ne dims i.isLt hidx (rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (rfl) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (rfl) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (rfl) (Or.inl rfl)),
      row.inputs0]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne0_5, if_neg dne0_4, if_neg dne0_3, if_neg dne0_2, if_neg dne0_1, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one5 : word (destination n i.val) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs0 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne1_5, if_neg dne1_4, if_neg dne1_3, if_neg dne1_2, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one5 : word (destination n i.val + 8) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 8) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 8) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 8) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 8) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs1 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne2_5, if_neg dne2_4, if_neg dne2_3, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one5 : word (destination n i.val + 16) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 16) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 16) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 16) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 16) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 16) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs2 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne3_5, if_neg dne3_4, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one5 : word (destination n i.val + 24) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 24) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 24) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 24) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 24) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 24) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs3 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne4_5, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one5 : word (destination n i.val + 32) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 32) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 32) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 32) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 32) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 32) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs4 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one5 : word (destination n i.val + 40) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 40) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 40) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 40) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 40) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 40) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs5 i (by omega)]

private theorem copy_rows {n : Nat} {v0 : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (initial : AtRow n 0 v0 start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (11 * k) (11 * k) ∧
      AtRow n k v0 finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (v0 : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 1024)
    (enough : 11 * n + 12 ≤ fuel)
    (limb : s.getReg .x13 = word 1) (olk : s.getReg .x14 = word 6) (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = v0 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = signWord (v0 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 16)) = signWord (v0 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 24)) = signWord (v0 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 32)) = signWord (v0 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 40)) = signWord (v0 i)) ∧
      result.cycles = 11 * n + 12 := by
  have D0key : s.getReg .x13 ≠ (5 : Word) := by rw [limb]; decide
  obtain ⟨D0f, D0run, D0pc, D0r10, D0r11, D0r12, D0r13, D0r14, D0r15, D0mem⟩ := disp_ne_0 pc D0key
  have D1key : D0f.getReg .x13 ≠ (4 : Word) := by rw [D0r13.trans (limb)]; decide
  obtain ⟨D1f, D1run, D1pc, D1r10, D1r11, D1r12, D1r13, D1r14, D1r15, D1mem⟩ := disp_ne_2 D0pc D1key
  have D2key : D1f.getReg .x13 ≠ (3 : Word) := by rw [D1r13.trans (D0r13.trans (limb))]; decide
  obtain ⟨D2f, D2run, D2pc, D2r10, D2r11, D2r12, D2r13, D2r14, D2r15, D2mem⟩ := disp_ne_4 D1pc D2key
  have D3key : D2f.getReg .x13 ≠ (2 : Word) := by rw [D2r13.trans (D1r13.trans (D0r13.trans (limb)))]; decide
  obtain ⟨D3f, D3run, D3pc, D3r10, D3r11, D3r12, D3r13, D3r14, D3r15, D3mem⟩ := disp_ne_6 D2pc D3key
  have Pcount : D3f.getReg .x12 = word n :=
    (D3r12).trans ((D2r12).trans ((D1r12).trans ((D0r12).trans (count))))
  obtain ⟨start, Prun, Ppc, P6, P10, P11, P15, Pmem⟩ :=
    seg_prologue D3pc Pcount
  have atZero : AtRow n 0 v0 start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · rw [Ppc, if_pos (by omega)]
    · exact P6
    · rw [P10, (D3r10).trans ((D2r10).trans ((D1r10).trans ((D0r10).trans (src))))]
      try simp
    · rw [P11, (D3r11).trans ((D2r11).trans ((D1r11).trans ((D0r11).trans (dst))))]
      try simp [destination]
    · rw [P15, (D3r15).trans ((D2r15).trans ((D1r15).trans ((D0r15).trans (limit))))]
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem, D3mem]
      exact inputs0 i
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1050 := by simpa using copied.pc
  let h1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let h2 := execInstrBr h1 (.ADDI .x10 .x0 0)
  have bh1 : h1.pc = 0x1054 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have bh2 : h2.pc = 0x1058 := by change h1.pc + 4 = _; rw [bh1]; rfl
  have setHalt : GuardedRuns regions image finish h1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 20 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image h1 h2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image h1 21 (.base (.ADDI .x10 .x0 0)) (by decide) bh1 rfl) rfl rfl
  have steps := D0run |>.thenDo D1run |>.thenDo D2run |>.thenDo D3run |>.thenDo Prun |>.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image h2 22 (.base .ECALL) (by decide) bh2 rfl) rfl rfl
    (fuel - (11 * n + 12))
  dsimp only
  rw [show fuel = (2 + 2 + 2 + 2 + 1 + 11 * n + 1 + 1)
    + (fuel - (11 * n + 12) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs0 i i.isLt, fun i => copied.outputs1 i i.isLt, fun i => copied.outputs2 i i.isLt, fun i => copied.outputs3 i i.isLt, fun i => copied.outputs4 i i.isLt, fun i => copied.outputs5 i i.isLt, by dsimp; omega⟩

theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p)
    (hlo : 1 ≤ p) (hp : p ≤ 188) (S : Nat) (enough : 11 * n + 12 ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))
    result.exit = .success ∧ riscvDimensionOutput p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 11 * n + 12 := by
  let initial := riscvDimensionInitial p image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
  have iw : inputLimbs p = 1 := inLimbs_c0 p hlo hp
  have ow : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 6 := outLimbs_c0 p hlo hp
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    unfold riscvDimensionOutputBase inputBytes destination
    rw [iw]
    ring
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have initial0 : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = signedLimb (basis i ⟨0, pos⟩) 0 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 0 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1)
        = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have limbKey : initial.getReg .x13 = word 1 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 1
    rw [iw]
  have olKey : initial.getReg .x14 = word 6 := by
    change BitVec.ofNat 64 (outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1) = word 6
    rw [ow]
  obtain ⟨succeeded, out0, out1, out2, out3, out4, out5, cycles⟩ := execute_copy initial
    (fun i => signedLimb (basis i ⟨0, pos⟩) 0)
    (copyAccess pos hn hlo hp S) pos (by omega) enough limbKey olKey rfl rfl
    (congrArg word base) rfl (congrArg word limitEq) initial0
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 63 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_c0 p hp)
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 63 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 63 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo2 : -(2:Int) ^ (64 * 1 - 1) ≤ basis i ⟨0, pos⟩ := (abs_lt.mp habs).1.le
  have hhi2 : basis i ⟨0, pos⟩ < (2:Int) ^ (64 * 1 - 1) := (abs_lt.mp habs).2
  have addr0 : riscvDimensionOutputBase p n + 8 * (i.val * 6 + 0)
      = destination n i.val := by
    rw [base]; unfold destination; omega
  have addr1 : riscvDimensionOutputBase p n + 8 * (i.val * 6 + 1)
      = destination n i.val + 8 := by
    rw [base]; unfold destination; omega
  have addr2 : riscvDimensionOutputBase p n + 8 * (i.val * 6 + 2)
      = destination n i.val + 16 := by
    rw [base]; unfold destination; omega
  have addr3 : riscvDimensionOutputBase p n + 8 * (i.val * 6 + 3)
      = destination n i.val + 24 := by
    rw [base]; unfold destination; omega
  have addr4 : riscvDimensionOutputBase p n + 8 * (i.val * 6 + 4)
      = destination n i.val + 32 := by
    rw [base]; unfold destination; omega
  have addr5 : riscvDimensionOutputBase p n + 8 * (i.val * 6 + 5)
      = destination n i.val + 40 := by
    rw [base]; unfold destination; omega
  have key0 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 6 + 0)))
        = signedLimb (basis i ⟨0, pos⟩) 0 := by
    rw [addr0, out0 i]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 6 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, out1 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 1) (j := 1) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 6 + 2)))
        = signedLimb (basis i ⟨0, pos⟩) 2 := by
    rw [addr2, out2 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 1) (j := 2) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key3 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 6 + 3)))
        = signedLimb (basis i ⟨0, pos⟩) 3 := by
    rw [addr3, out3 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 1) (j := 3) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key4 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 6 + 4)))
        = signedLimb (basis i ⟨0, pos⟩) 4 := by
    rw [addr4, out4 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 1) (j := 4) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key5 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 6 + 5)))
        = signedLimb (basis i ⟨0, pos⟩) 5 := by
    rw [addr5, out5 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 1) (j := 5) (by omega)
      hlo2 hhi2 (by omega)).symm
  simp only [riscvDimensionOutput, ow]
  rw [decodeSigned_congr 6 _ (signedLimb (basis i ⟨0, pos⟩)) (by
    intro j hj
    interval_cases j
    · exact key0
    · exact key1
    · exact key2
    · exact key3
    · exact key4
    · exact key5)]
  refine decodeSigned_signedLimb (by decide) _ ?_ ?_
  · exact le_trans (by norm_num) (abs_lt.mp habs).1.le
  · exact lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)

end C0

/-! ### `189 ≤ p ≤ 256`: 2 input limb(s) per entry, 6 output limbs -/
namespace C1

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + 2 * n * row)
private def destination (n row : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + 2 * n * n) + 48 * row

private theorem row_offset {n i : Nat} (hi : i < n) :
    2 * n * i + 2 * n ≤ 2 * n * n := by
  have hstep := Nat.mul_le_mul_left (2 * n) (show i + 1 ≤ n by omega)
  rw [Nat.mul_succ] at hstep
  exact hstep

private theorem square_bound {n : Nat} (dims : n ≤ 1024) :
    2 * n * n ≤ 2 * 1024 * 1024 := Nat.mul_le_mul (by omega) dims

private theorem swap_two (n : Nat) : n * n * 2 = 2 * n * n := by ring

private theorem address_bounds {n i j : Nat} (dims : n ≤ 1024) (hi : i < n) (hj : j < n) :
    source n i + 16 ≤ destination n j ∧ destination n j + 48 ≤ MEMORY_BYTES := by
  have hrow := row_offset hi
  have hsize := square_bound dims
  have hj' : j < 1024 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem sentinel_bound {n j : Nat} (dims : n ≤ 1024) (hj : j ≤ n) :
    destination n j + 48 ≤ MEMORY_BYTES := by
  have hsize := square_bound dims
  have : j ≤ 1024 := by omega
  unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem dst_align0 (n row : Nat) : (destination n row) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align1 (n row : Nat) : (destination n row + 8) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align2 (n row : Nat) : (destination n row + 16) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align3 (n row : Nat) : (destination n row + 24) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align4 (n row : Nat) : (destination n row + 32) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align5 (n row : Nat) : (destination n row + 40) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem src_align0 (n row : Nat) : (source n row) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_align1 (n row : Nat) : (source n row + 8) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load0 : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  load1 : ∀ i < n, regions.permits image (word (source n i + 8)).toNat 8 false = true
  store0 : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  store1 : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true
  store2 : ∀ i < n, regions.permits image (word (destination n i + 16)).toNat 8 true = true
  store3 : ∀ i < n, regions.permits image (word (destination n i + 24)).toNat 8 true = true
  store4 : ∀ i < n, regions.permits image (word (destination n i + 32)).toNat 8 true = true
  store5 : ∀ i < n, regions.permits image (word (destination n i + 40)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hlo : 189 ≤ p)
    (hp : p ≤ 256) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1) := by
  have iw : inputLimbs p = 2 := inLimbs_c1 p hlo hp
  have ow : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 6 := outLimbs_c1 p hlo hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 8) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 8) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 16) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 24 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 24) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 32 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 32) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 40 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 40) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

/-- Reads land strictly below every write. -/
private theorem addr_ne {n i j a b : Nat} (dims : n ≤ 1024) (hi : i < n) (hj : j < n)
    (ha : a = source n i ∨ a = source n i + 8)
    (hb : b = destination n j ∨ b = destination n j + 8 ∨ b = destination n j + 16 ∨ b = destination n j + 24 ∨ b = destination n j + 32 ∨ b = destination n j + 40) :
    word a ≠ word b := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact encoded_ne (by omega) (by omega) (by omega)

/-- Control and memory at the row boundary. -/
private structure AtRow (n index : Nat) (v0 v1 : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1068 else 0x1098
  stride : s.getReg .x6 = word (16 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (2 * n * index))
  dst : s.getReg .x11 = word (destination n index)
  limit : s.getReg .x15 = word (destination n n)
  inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i
  inputs1 : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = v1 i
  outputs0 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val)) = v0 i
  outputs1 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 8)) = v1 i
  outputs2 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 16)) = signWord (v1 i)
  outputs3 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 24)) = signWord (v1 i)
  outputs4 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 32)) = signWord (v1 i)
  outputs5 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 40)) = signWord (v1 i)

/-- The stride prologue: `x6 := 16 * n`. -/
private theorem seg_prologue {n : Nat} {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x1064) (count : s.getReg .x12 = word n) :
    ∃ f : State, GuardedRuns regions image s f 1 1 ∧ f.pc = 0x1068 ∧
      f.getReg .x6 = word (16 * n) ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let q0 := execInstrBr s (.SLLI .x6 .x12 4)
  have at0 : q0.pc = 0x1068 := by change s.pc + 4 = _; rw [hpc]; rfl
  have st0 : GuardedRuns regions image s q0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 25 (.base (.SLLI .x6 .x12 4)) (by decide) hpc rfl) rfl rfl
  have strideEq : q0.getReg .x6 = word (16 * n) := by
    have e : q0.getReg .x6 = s.getReg .x12 <<< 4 := rfl
    rw [e, count, shl4]
  exact ⟨q0, st0, at0, strideEq, rfl, rfl, rfl, fun _ => rfl⟩

private theorem seg_load0 {n index : Nat} {w0 w1 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x1068)
    (hsrc : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (2 * n * index)))
    (hm0 : s.getMem (word (source n index)) = w0)
    (hm1 : s.getMem (word (source n index + 8)) = w1) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1074 ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      f.getReg .x16 = w0 ∧
      f.getReg .x17 = w1 ∧
      f.getReg .x9 = signWord w1 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let t1 := execInstrBr s (.LD .x16 .x10 8)
  let t2 := execInstrBr t1 (.LD .x17 .x10 16)
  let t3 := execInstrBr t2 (.SRAI .x9 .x17 63)

  have at1 : t1.pc = 0x106c := by change s.pc + 4 = _; rw [hpc]; rfl
  have at2 : t2.pc = 0x1070 := by change t1.pc + 4 = _; rw [at1]; rfl
  have at3 : t3.pc = 0x1074 := by change t2.pc + 4 = _; rw [at2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have sa0 : s.getReg .x10 + 8 = word (source n index) := by
    rw [hsrc]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok0 : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [sa0]; exact access_word (by omega) (src_align0 _ _)
  have sa1 : t1.getReg .x10 + 16 = word (source n index + 8) := by
    change s.getReg .x10 + 16 = _
    rw [hsrc]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok1 : accessValid (t1.getReg .x10 + 16) 8 = true := by
    rw [sa1]; exact access_word (by omega) (src_align1 _ _)
  have val0 : t1.getReg .x16 = w0 := by
    change s.getMem (s.getReg .x10 + 8) = _
    rw [sa0]
    exact hm0
  have val1 : t2.getReg .x17 = w1 := by
    change t1.getMem (t1.getReg .x10 + 16) = _
    rw [sa1]
    change s.getMem (word (source n index + 8)) = _
    exact hm1
  have signed : t3.getReg .x9 = signWord w1 := by
    have reduce : t3.getReg .x9 = BitVec.sshiftRight (t2.getReg .x17) 63 := rfl
    rw [reduce, val1]
  have run0 : GuardedRuns regions image s t1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 26 (.base (.LD .x16 .x10 8)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [sa0]; exact access.load0 index hidx
    change (if accessValid (s.getReg .x10 + 8) 8 then some t1 else none) = _
    rw [ok0]; rfl
  have run1 : GuardedRuns regions image t1 t2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image t1 27 (.base (.LD .x17 .x10 16)) (by decide) at1 rfl)
    · change regions.permits image (t1.getReg .x10 + 16).toNat 8 false = true
      rw [sa1]; exact access.load1 index hidx
    change (if accessValid (t1.getReg .x10 + 16) 8 then some t2 else none) = _
    rw [ok1]; rfl
  have run2 : GuardedRuns regions image t2 t3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t2 28 (.base (.SRAI .x9 .x17 63)) (by decide) at2 rfl) rfl rfl
  exact ⟨t3, run0 |>.thenDo run1 |>.thenDo run2, at3, rfl, rfl, rfl, rfl, val0, val1, signed, fun _ => rfl⟩

private theorem seg_store0 {n index : Nat} {u16 u17 u9 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x1074)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr16 : s.getReg .x16 = u16)
    (hr17 : s.getReg .x17 = u17)
    (hr9 : s.getReg .x9 = u9) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1080 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 16) then u9
        else if a = word (destination n index + 8) then u17
        else if a = word (destination n index) then u16
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x16 0)
  let u2 := execInstrBr u1 (.SD .x11 .x17 8)
  let u3 := execInstrBr u2 (.SD .x11 .x9 16)

  have bt1 : u1.pc = 0x1078 := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x107c := by change u1.pc + 4 = _; rw [bt1]; rfl
  have bt3 : u3.pc = 0x1080 := by change u2.pc + 4 = _; rw [bt2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da0 : s.getReg .x11 + 0#64 = word (destination n index) := by
    rw [BitVec.add_zero]; exact hdst
  have dok0 : accessValid (s.getReg .x11 + 0#64) 8 = true := by
    rw [da0]; exact access_word (by omega) (dst_align0 _ _)
  have da1 : u1.getReg .x11 + 8#64 = word (destination n index + 8) := by
    change s.getReg .x11 + 8#64 = _
    rw [hdst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
  have dok1 : accessValid (u1.getReg .x11 + 8#64) 8 = true := by
    rw [da1]; exact access_word (by omega) (dst_align1 _ _)
  have da2 : u2.getReg .x11 + 16#64 = word (destination n index + 16) := by
    change s.getReg .x11 + 16#64 = _
    rw [hdst]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]
  have dok2 : accessValid (u2.getReg .x11 + 16#64) 8 = true := by
    rw [da2]; exact access_word (by omega) (dst_align2 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 29 (.base (.SD .x11 .x16 0)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [da0]; exact access.store0 index hidx
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some u1 else none) = _
    rw [dok0]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 30 (.base (.SD .x11 .x17 8)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 8#64).toNat 8 true = true
      rw [da1]; exact access.store1 index hidx
    change (if accessValid (u1.getReg .x11 + 8#64) 8 then some u2 else none) = _
    rw [dok1]; rfl
  have srun2 : GuardedRuns regions image u2 u3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u2 31 (.base (.SD .x11 .x9 16)) (by decide) bt2 rfl)
    · change regions.permits image (u2.getReg .x11 + 16#64).toNat 8 true = true
      rw [da2]; exact access.store2 index hidx
    change (if accessValid (u2.getReg .x11 + 16#64) 8 then some u3 else none) = _
    rw [dok2]; rfl
  refine ⟨u3, srun0 |>.thenDo srun1 |>.thenDo srun2, bt3, fun _ => rfl, fun a => ?_⟩
  change (u2.setMem (u2.getReg .x11 + 16#64) (u2.getReg .x9)).getMem a = _
  rw [readMem_writeMem, da2, show u2.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 16) then u9
    else (u1.setMem (u1.getReg .x11 + 8#64) (u1.getReg .x17)).getMem a) = _
  rw [readMem_writeMem, da1, show u1.getReg .x17 = u17 from hr17]
  change (if a = word (destination n index + 16) then u9
    else if a = word (destination n index + 8) then u17
    else (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x16)).getMem a) = _
  rw [BitVec.add_zero, readMem_writeMem, hdst, hr16]

private theorem seg_store1 {n index : Nat} {u9 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x1080)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr9 : s.getReg .x9 = u9) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x108c ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 40) then u9
        else if a = word (destination n index + 32) then u9
        else if a = word (destination n index + 24) then u9
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x9 24)
  let u2 := execInstrBr u1 (.SD .x11 .x9 32)
  let u3 := execInstrBr u2 (.SD .x11 .x9 40)

  have bt1 : u1.pc = 0x1084 := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x1088 := by change u1.pc + 4 = _; rw [bt1]; rfl
  have bt3 : u3.pc = 0x108c := by change u2.pc + 4 = _; rw [bt2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da3 : s.getReg .x11 + 24#64 = word (destination n index + 24) := by
    rw [hdst]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]
  have dok3 : accessValid (s.getReg .x11 + 24#64) 8 = true := by
    rw [da3]; exact access_word (by omega) (dst_align3 _ _)
  have da4 : u1.getReg .x11 + 32#64 = word (destination n index + 32) := by
    change s.getReg .x11 + 32#64 = _
    rw [hdst]; change word _ + word 32 = _
    rw [← BitVec.ofNat_add]
  have dok4 : accessValid (u1.getReg .x11 + 32#64) 8 = true := by
    rw [da4]; exact access_word (by omega) (dst_align4 _ _)
  have da5 : u2.getReg .x11 + 40#64 = word (destination n index + 40) := by
    change s.getReg .x11 + 40#64 = _
    rw [hdst]; change word _ + word 40 = _
    rw [← BitVec.ofNat_add]
  have dok5 : accessValid (u2.getReg .x11 + 40#64) 8 = true := by
    rw [da5]; exact access_word (by omega) (dst_align5 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 32 (.base (.SD .x11 .x9 24)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 24#64).toNat 8 true = true
      rw [da3]; exact access.store3 index hidx
    change (if accessValid (s.getReg .x11 + 24#64) 8 then some u1 else none) = _
    rw [dok3]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 33 (.base (.SD .x11 .x9 32)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 32#64).toNat 8 true = true
      rw [da4]; exact access.store4 index hidx
    change (if accessValid (u1.getReg .x11 + 32#64) 8 then some u2 else none) = _
    rw [dok4]; rfl
  have srun2 : GuardedRuns regions image u2 u3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u2 34 (.base (.SD .x11 .x9 40)) (by decide) bt2 rfl)
    · change regions.permits image (u2.getReg .x11 + 40#64).toNat 8 true = true
      rw [da5]; exact access.store5 index hidx
    change (if accessValid (u2.getReg .x11 + 40#64) 8 then some u3 else none) = _
    rw [dok5]; rfl
  refine ⟨u3, srun0 |>.thenDo srun1 |>.thenDo srun2, bt3, fun _ => rfl, fun a => ?_⟩
  change (u2.setMem (u2.getReg .x11 + 40#64) (u2.getReg .x9)).getMem a = _
  rw [readMem_writeMem, da5, show u2.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 40) then u9
    else (u1.setMem (u1.getReg .x11 + 32#64) (u1.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da4, show u1.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 40) then u9
    else if a = word (destination n index + 32) then u9
    else (s.setMem (s.getReg .x11 + 24#64) (s.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da3, show s.getReg .x9 = u9 from hr9]

/-- `add x10, x10, x6; addi x11, x11, 48; bne x11, x15, -44`. -/
private theorem seg_advance {n index : Nat} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 1024) (hidx : index < n) (hpc : s.pc = 0x108c)
    (hdst : s.getReg .x11 = word (destination n index))
    (hlim : s.getReg .x15 = word (destination n n)) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧
      f.pc = (if index + 1 < n then 0x1068 else 0x1098) ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 + s.getReg .x6 ∧
      f.getReg .x11 = word (destination n (index + 1)) ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let z1 := execInstrBr s (.ADD .x10 .x10 .x6)
  let z2 := execInstrBr z1 (.ADDI .x11 .x11 48)
  let next := execInstrBr z2 (.BNE .x11 .x15 (-44))

  have az1 : z1.pc = 0x1090 := by change s.pc + 4 = _; rw [hpc]; rfl
  have az2 : z2.pc = 0x1094 := by change z1.pc + 4 = _; rw [az1]; rfl

  have advanceSrc : GuardedRuns regions image s z1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 35 (.base (.ADD .x10 .x10 .x6)) (by decide) hpc rfl) rfl rfl
  have advanceDst : GuardedRuns regions image z1 z2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image z1 36 (.base (.ADDI .x11 .x11 48)) (by decide) az1 rfl) rfl rfl
  have branch : GuardedRuns regions image z2 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image z2 37 (.base (.BNE .x11 .x15 (-44))) (by decide) az2 rfl)
    rfl rfl

  have dstNext : z2.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 48 = _
    rw [hdst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : z2.getReg .x15 = word (destination n n) := hlim

  have nextPC : next.pc = if index + 1 < n then 0x1068 else 0x1098 := by
    by_cases more : index + 1 < n
    · have h1 := sentinel_bound dims (show index + 1 ≤ n by omega)
      have h2 := sentinel_bound dims (le_refl n)
      unfold MEMORY_BYTES at h1 h2
      have hne : z2.getReg .x11 ≠ z2.getReg .x15 := by
        rw [dstNext, limitSame]
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [next, execInstrBr, hne, more, MachineState.setPC, az2, signExtend13]
    · have same : index + 1 = n := by omega
      have heq : z2.getReg .x11 = z2.getReg .x15 := by
        rw [dstNext, limitSame, same]
      simp [next, execInstrBr, heq, more, MachineState.setPC, az2]
  have nextRegs (r : Reg) : next.getReg r = z2.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = z2.getMem a := by
    dsimp [next, execInstrBr]; split <;> simp

  exact ⟨next, advanceSrc.thenDo advanceDst |>.thenDo branch, nextPC,
    (nextRegs .x6).trans rfl, (nextRegs .x10).trans rfl, (nextRegs .x11).trans dstNext,
    (nextRegs .x15).trans rfl, fun a => (nextMem a).trans rfl⟩

private theorem row_step {n index : Nat} {v0 v1 : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n) (row : AtRow n index v0 v1 s) :
    ∃ next, GuardedRuns regions image s next 12 12 ∧ AtRow n (index + 1) v0 v1 next := by
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have rpc : s.pc = 0x1068 := row.pc.trans (if_pos hidx)
  obtain ⟨L0f, L0run, L0pc, L06, L010, L011, L015, L0v0, L0v1, L0s9, L0mem⟩ :=
    seg_load0 access dims hidx rpc (row.src) (row.inputs0 ⟨index, hidx⟩) (row.inputs1 ⟨index, hidx⟩)
  have Ldst : L0f.getReg .x11 = word (destination n index) :=
    (L011).trans (row.dst)
  have Llim : L0f.getReg .x15 = word (destination n n) :=
    (L015).trans (row.limit)
  have Lstr : L0f.getReg .x6 = word (16 * n) :=
    (L06).trans (row.stride)
  have Lsrc : L0f.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (2 * n * index)) :=
    (L010).trans (row.src)
  have Lval0 : L0f.getReg .x16 = v0 ⟨index, hidx⟩ :=
    L0v0
  have Lval1 : L0f.getReg .x17 = v1 ⟨index, hidx⟩ :=
    L0v1
  have Lsign : L0f.getReg .x9 = signWord (v1 ⟨index, hidx⟩) :=
    L0s9
  obtain ⟨S0f, S0run, S0pc, S0regs, S0mem⟩ :=
    seg_store0 access dims hidx L0pc Ldst Lval0 Lval1 Lsign
  obtain ⟨S1f, S1run, S1pc, S1regs, S1mem⟩ :=
    seg_store1 access dims hidx S0pc ((S0regs .x11).trans (Ldst)) ((S0regs .x9).trans (Lsign))
  obtain ⟨next, Arun, Apc, A6, A10, A11, A15, Amem⟩ :=
    seg_advance dims hidx S1pc ((S1regs .x11).trans (((S0regs .x11).trans (Ldst)))) ((S1regs .x15).trans (((S0regs .x15).trans (Llim))))
  refine ⟨next, ?_, ?_⟩
  · exact L0run |>.thenDo S0run |>.thenDo S1run |>.thenDo Arun
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n index + 40) then signWord (v1 ⟨index, hidx⟩)
      else if a = word (destination n index + 32) then signWord (v1 ⟨index, hidx⟩)
      else if a = word (destination n index + 24) then signWord (v1 ⟨index, hidx⟩)
      else if a = word (destination n index + 16) then signWord (v1 ⟨index, hidx⟩)
      else if a = word (destination n index + 8) then v1 ⟨index, hidx⟩
      else if a = word (destination n index) then v0 ⟨index, hidx⟩
      else s.getMem a := by
    rw [Amem a, S1mem a, S0mem a, L0mem a]
  have strideSame : S1f.getReg .x6 = word (16 * n) := ((S1regs .x6).trans (((S0regs .x6).trans (Lstr))))
  have srcSame : S1f.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (2 * n * index)) :=
    ((S1regs .x10).trans (((S0regs .x10).trans (Lsrc))))
  have limitSame : S1f.getReg .x15 = word (destination n n) := ((S1regs .x15).trans (((S0regs .x15).trans (Llim))))
  have dne0_1 : word (destination n index) ≠ word (destination n index + 8) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_2 : word (destination n index) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_3 : word (destination n index) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_4 : word (destination n index) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_5 : word (destination n index) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_2 : word (destination n index + 8) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_3 : word (destination n index + 8) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_4 : word (destination n index + 8) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_5 : word (destination n index + 8) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_3 : word (destination n index + 16) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_4 : word (destination n index + 16) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_5 : word (destination n index + 16) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_4 : word (destination n index + 24) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_5 : word (destination n index + 24) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_5 : word (destination n index + 32) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  refine ⟨Apc, ?_, ?_, A11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact A6.trans strideSame
  · rw [A10, srcSame, strideSame, ← BitVec.ofNat_add]
    apply congrArg word; ring
  · exact A15.trans limitSame
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inl rfl)),
      row.inputs0]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr (rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (rfl)) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (rfl)) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr (rfl)) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr (rfl)) (Or.inl rfl)),
      row.inputs1]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne0_5, if_neg dne0_4, if_neg dne0_3, if_neg dne0_2, if_neg dne0_1, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one5 : word (destination n i.val) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs0 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne1_5, if_neg dne1_4, if_neg dne1_3, if_neg dne1_2, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one5 : word (destination n i.val + 8) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 8) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 8) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 8) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 8) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs1 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne2_5, if_neg dne2_4, if_neg dne2_3, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one5 : word (destination n i.val + 16) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 16) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 16) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 16) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 16) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 16) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs2 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne3_5, if_neg dne3_4, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one5 : word (destination n i.val + 24) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 24) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 24) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 24) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 24) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 24) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs3 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne4_5, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one5 : word (destination n i.val + 32) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 32) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 32) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 32) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 32) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 32) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs4 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one5 : word (destination n i.val + 40) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 40) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 40) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 40) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 40) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 40) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs5 i (by omega)]

private theorem copy_rows {n : Nat} {v0 v1 : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (initial : AtRow n 0 v0 v1 start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (12 * k) (12 * k) ∧
      AtRow n k v0 v1 finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (v0 v1 : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 1024)
    (enough : 12 * n + 14 ≤ fuel)
    (limb : s.getReg .x13 = word 2) (olk : s.getReg .x14 = word 6) (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i)
    (inputs1 : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = v1 i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = v0 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = v1 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 16)) = signWord (v1 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 24)) = signWord (v1 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 32)) = signWord (v1 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 40)) = signWord (v1 i)) ∧
      result.cycles = 12 * n + 14 := by
  have D0key : s.getReg .x13 ≠ (5 : Word) := by rw [limb]; decide
  obtain ⟨D0f, D0run, D0pc, D0r10, D0r11, D0r12, D0r13, D0r14, D0r15, D0mem⟩ := disp_ne_0 pc D0key
  have D1key : D0f.getReg .x13 ≠ (4 : Word) := by rw [D0r13.trans (limb)]; decide
  obtain ⟨D1f, D1run, D1pc, D1r10, D1r11, D1r12, D1r13, D1r14, D1r15, D1mem⟩ := disp_ne_2 D0pc D1key
  have D2key : D1f.getReg .x13 ≠ (3 : Word) := by rw [D1r13.trans (D0r13.trans (limb))]; decide
  obtain ⟨D2f, D2run, D2pc, D2r10, D2r11, D2r12, D2r13, D2r14, D2r15, D2mem⟩ := disp_ne_4 D1pc D2key
  have D3key : D2f.getReg .x13 = (2 : Word) := by rw [D2r13.trans (D1r13.trans (D0r13.trans (limb)))]; rfl
  obtain ⟨D3f, D3run, D3pc, D3r10, D3r11, D3r12, D3r13, D3r14, D3r15, D3mem⟩ := disp_eq_6 D2pc D3key
  have D4key : D3f.getReg .x14 ≠ (7 : Word) := by rw [D3r14.trans (D2r14.trans (D1r14.trans (D0r14.trans (olk))))]; decide
  obtain ⟨D4f, D4run, D4pc, D4r10, D4r11, D4r12, D4r13, D4r14, D4r15, D4mem⟩ := disp_ne_23 D3pc D4key
  have Pcount : D4f.getReg .x12 = word n :=
    (D4r12).trans ((D3r12).trans ((D2r12).trans ((D1r12).trans ((D0r12).trans (count)))))
  obtain ⟨start, Prun, Ppc, P6, P10, P11, P15, Pmem⟩ :=
    seg_prologue D4pc Pcount
  have atZero : AtRow n 0 v0 v1 start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · rw [Ppc, if_pos (by omega)]
    · exact P6
    · rw [P10, (D4r10).trans ((D3r10).trans ((D2r10).trans ((D1r10).trans ((D0r10).trans (src)))))]
      try simp
    · rw [P11, (D4r11).trans ((D3r11).trans ((D2r11).trans ((D1r11).trans ((D0r11).trans (dst)))))]
      try simp [destination]
    · rw [P15, (D4r15).trans ((D3r15).trans ((D2r15).trans ((D1r15).trans ((D0r15).trans (limit)))))]
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem, D3mem, D4mem]
      exact inputs0 i
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem, D3mem, D4mem]
      exact inputs1 i
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1098 := by simpa using copied.pc
  let h1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let h2 := execInstrBr h1 (.ADDI .x10 .x0 0)
  have bh1 : h1.pc = 0x109c := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have bh2 : h2.pc = 0x10a0 := by change h1.pc + 4 = _; rw [bh1]; rfl
  have setHalt : GuardedRuns regions image finish h1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 38 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image h1 h2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image h1 39 (.base (.ADDI .x10 .x0 0)) (by decide) bh1 rfl) rfl rfl
  have steps := D0run |>.thenDo D1run |>.thenDo D2run |>.thenDo D3run |>.thenDo D4run |>.thenDo Prun |>.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image h2 40 (.base .ECALL) (by decide) bh2 rfl) rfl rfl
    (fuel - (12 * n + 14))
  dsimp only
  rw [show fuel = (2 + 2 + 2 + 2 + 2 + 1 + 12 * n + 1 + 1)
    + (fuel - (12 * n + 14) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs0 i i.isLt, fun i => copied.outputs1 i i.isLt, fun i => copied.outputs2 i i.isLt, fun i => copied.outputs3 i i.isLt, fun i => copied.outputs4 i i.isLt, fun i => copied.outputs5 i i.isLt, by dsimp; omega⟩

theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p)
    (hlo : 189 ≤ p) (hp : p ≤ 256) (S : Nat) (enough : 12 * n + 14 ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))
    result.exit = .success ∧ riscvDimensionOutput p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 12 * n + 14 := by
  let initial := riscvDimensionInitial p image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
  have iw : inputLimbs p = 2 := inLimbs_c1 p hlo hp
  have ow : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 6 := outLimbs_c1 p hlo hp
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    unfold riscvDimensionOutputBase inputBytes destination
    rw [iw]
    ring
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have initial0 : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = signedLimb (basis i ⟨0, pos⟩) 0 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 0 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1)
        = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have initial1 : ∀ i : Fin n, initial.getMem (word (source n i.val + 8))
      = signedLimb (basis i ⟨0, pos⟩) 1 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 1 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 1 + 1)
        = source n i.val + 8 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have limbKey : initial.getReg .x13 = word 2 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 2
    rw [iw]
  have olKey : initial.getReg .x14 = word 6 := by
    change BitVec.ofNat 64 (outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1) = word 6
    rw [ow]
  obtain ⟨succeeded, out0, out1, out2, out3, out4, out5, cycles⟩ := execute_copy initial
    (fun i => signedLimb (basis i ⟨0, pos⟩) 0) (fun i => signedLimb (basis i ⟨0, pos⟩) 1)
    (copyAccess pos hn hlo hp S) pos (by omega) enough limbKey olKey rfl rfl
    (congrArg word base) rfl (congrArg word limitEq) initial0 initial1
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 127 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_c1 p hp)
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 127 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 127 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo2 : -(2:Int) ^ (64 * 2 - 1) ≤ basis i ⟨0, pos⟩ := (abs_lt.mp habs).1.le
  have hhi2 : basis i ⟨0, pos⟩ < (2:Int) ^ (64 * 2 - 1) := (abs_lt.mp habs).2
  have addr0 : riscvDimensionOutputBase p n + 8 * (i.val * 6 + 0)
      = destination n i.val := by
    rw [base]; unfold destination; omega
  have addr1 : riscvDimensionOutputBase p n + 8 * (i.val * 6 + 1)
      = destination n i.val + 8 := by
    rw [base]; unfold destination; omega
  have addr2 : riscvDimensionOutputBase p n + 8 * (i.val * 6 + 2)
      = destination n i.val + 16 := by
    rw [base]; unfold destination; omega
  have addr3 : riscvDimensionOutputBase p n + 8 * (i.val * 6 + 3)
      = destination n i.val + 24 := by
    rw [base]; unfold destination; omega
  have addr4 : riscvDimensionOutputBase p n + 8 * (i.val * 6 + 4)
      = destination n i.val + 32 := by
    rw [base]; unfold destination; omega
  have addr5 : riscvDimensionOutputBase p n + 8 * (i.val * 6 + 5)
      = destination n i.val + 40 := by
    rw [base]; unfold destination; omega
  have key0 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 6 + 0)))
        = signedLimb (basis i ⟨0, pos⟩) 0 := by
    rw [addr0, out0 i]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 6 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, out1 i]
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 6 + 2)))
        = signedLimb (basis i ⟨0, pos⟩) 2 := by
    rw [addr2, out2 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 2) (j := 2) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key3 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 6 + 3)))
        = signedLimb (basis i ⟨0, pos⟩) 3 := by
    rw [addr3, out3 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 2) (j := 3) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key4 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 6 + 4)))
        = signedLimb (basis i ⟨0, pos⟩) 4 := by
    rw [addr4, out4 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 2) (j := 4) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key5 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 6 + 5)))
        = signedLimb (basis i ⟨0, pos⟩) 5 := by
    rw [addr5, out5 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 2) (j := 5) (by omega)
      hlo2 hhi2 (by omega)).symm
  simp only [riscvDimensionOutput, ow]
  rw [decodeSigned_congr 6 _ (signedLimb (basis i ⟨0, pos⟩)) (by
    intro j hj
    interval_cases j
    · exact key0
    · exact key1
    · exact key2
    · exact key3
    · exact key4
    · exact key5)]
  refine decodeSigned_signedLimb (by decide) _ ?_ ?_
  · exact le_trans (by norm_num) (abs_lt.mp habs).1.le
  · exact lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)

end C1

/-! ### `257 ≤ p ≤ 444`: 2 input limb(s) per entry, 7 output limbs -/
namespace C2

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + 2 * n * row)
private def destination (n row : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + 2 * n * n) + 56 * row

private theorem row_offset {n i : Nat} (hi : i < n) :
    2 * n * i + 2 * n ≤ 2 * n * n := by
  have hstep := Nat.mul_le_mul_left (2 * n) (show i + 1 ≤ n by omega)
  rw [Nat.mul_succ] at hstep
  exact hstep

private theorem square_bound {n : Nat} (dims : n ≤ 1024) :
    2 * n * n ≤ 2 * 1024 * 1024 := Nat.mul_le_mul (by omega) dims

private theorem swap_two (n : Nat) : n * n * 2 = 2 * n * n := by ring

private theorem address_bounds {n i j : Nat} (dims : n ≤ 1024) (hi : i < n) (hj : j < n) :
    source n i + 16 ≤ destination n j ∧ destination n j + 56 ≤ MEMORY_BYTES := by
  have hrow := row_offset hi
  have hsize := square_bound dims
  have hj' : j < 1024 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem sentinel_bound {n j : Nat} (dims : n ≤ 1024) (hj : j ≤ n) :
    destination n j + 56 ≤ MEMORY_BYTES := by
  have hsize := square_bound dims
  have : j ≤ 1024 := by omega
  unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem dst_align0 (n row : Nat) : (destination n row) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align1 (n row : Nat) : (destination n row + 8) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align2 (n row : Nat) : (destination n row + 16) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align3 (n row : Nat) : (destination n row + 24) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align4 (n row : Nat) : (destination n row + 32) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align5 (n row : Nat) : (destination n row + 40) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align6 (n row : Nat) : (destination n row + 48) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem src_align0 (n row : Nat) : (source n row) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_align1 (n row : Nat) : (source n row + 8) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load0 : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  load1 : ∀ i < n, regions.permits image (word (source n i + 8)).toNat 8 false = true
  store0 : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  store1 : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true
  store2 : ∀ i < n, regions.permits image (word (destination n i + 16)).toNat 8 true = true
  store3 : ∀ i < n, regions.permits image (word (destination n i + 24)).toNat 8 true = true
  store4 : ∀ i < n, regions.permits image (word (destination n i + 32)).toNat 8 true = true
  store5 : ∀ i < n, regions.permits image (word (destination n i + 40)).toNat 8 true = true
  store6 : ∀ i < n, regions.permits image (word (destination n i + 48)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hlo : 257 ≤ p)
    (hp : p ≤ 444) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1) := by
  have iw : inputLimbs p = 2 := inLimbs_c2 p hlo hp
  have ow : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 7 := outLimbs_c2 p hlo hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 8) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 8) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 16) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 24 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 24) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 32 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 32) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 40 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 40) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 48 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 48) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

/-- Reads land strictly below every write. -/
private theorem addr_ne {n i j a b : Nat} (dims : n ≤ 1024) (hi : i < n) (hj : j < n)
    (ha : a = source n i ∨ a = source n i + 8)
    (hb : b = destination n j ∨ b = destination n j + 8 ∨ b = destination n j + 16 ∨ b = destination n j + 24 ∨ b = destination n j + 32 ∨ b = destination n j + 40 ∨ b = destination n j + 48) :
    word a ≠ word b := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact encoded_ne (by omega) (by omega) (by omega)

/-- Control and memory at the row boundary. -/
private structure AtRow (n index : Nat) (v0 v1 : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x10a8 else 0x10dc
  stride : s.getReg .x6 = word (16 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (2 * n * index))
  dst : s.getReg .x11 = word (destination n index)
  limit : s.getReg .x15 = word (destination n n)
  inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i
  inputs1 : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = v1 i
  outputs0 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val)) = v0 i
  outputs1 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 8)) = v1 i
  outputs2 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 16)) = signWord (v1 i)
  outputs3 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 24)) = signWord (v1 i)
  outputs4 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 32)) = signWord (v1 i)
  outputs5 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 40)) = signWord (v1 i)
  outputs6 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 48)) = signWord (v1 i)

/-- The stride prologue: `x6 := 16 * n`. -/
private theorem seg_prologue {n : Nat} {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x10a4) (count : s.getReg .x12 = word n) :
    ∃ f : State, GuardedRuns regions image s f 1 1 ∧ f.pc = 0x10a8 ∧
      f.getReg .x6 = word (16 * n) ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let q0 := execInstrBr s (.SLLI .x6 .x12 4)
  have at0 : q0.pc = 0x10a8 := by change s.pc + 4 = _; rw [hpc]; rfl
  have st0 : GuardedRuns regions image s q0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 41 (.base (.SLLI .x6 .x12 4)) (by decide) hpc rfl) rfl rfl
  have strideEq : q0.getReg .x6 = word (16 * n) := by
    have e : q0.getReg .x6 = s.getReg .x12 <<< 4 := rfl
    rw [e, count, shl4]
  exact ⟨q0, st0, at0, strideEq, rfl, rfl, rfl, fun _ => rfl⟩

private theorem seg_load0 {n index : Nat} {w0 w1 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x10a8)
    (hsrc : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (2 * n * index)))
    (hm0 : s.getMem (word (source n index)) = w0)
    (hm1 : s.getMem (word (source n index + 8)) = w1) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x10b4 ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      f.getReg .x16 = w0 ∧
      f.getReg .x17 = w1 ∧
      f.getReg .x9 = signWord w1 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let t1 := execInstrBr s (.LD .x16 .x10 8)
  let t2 := execInstrBr t1 (.LD .x17 .x10 16)
  let t3 := execInstrBr t2 (.SRAI .x9 .x17 63)

  have at1 : t1.pc = 0x10ac := by change s.pc + 4 = _; rw [hpc]; rfl
  have at2 : t2.pc = 0x10b0 := by change t1.pc + 4 = _; rw [at1]; rfl
  have at3 : t3.pc = 0x10b4 := by change t2.pc + 4 = _; rw [at2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have sa0 : s.getReg .x10 + 8 = word (source n index) := by
    rw [hsrc]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok0 : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [sa0]; exact access_word (by omega) (src_align0 _ _)
  have sa1 : t1.getReg .x10 + 16 = word (source n index + 8) := by
    change s.getReg .x10 + 16 = _
    rw [hsrc]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok1 : accessValid (t1.getReg .x10 + 16) 8 = true := by
    rw [sa1]; exact access_word (by omega) (src_align1 _ _)
  have val0 : t1.getReg .x16 = w0 := by
    change s.getMem (s.getReg .x10 + 8) = _
    rw [sa0]
    exact hm0
  have val1 : t2.getReg .x17 = w1 := by
    change t1.getMem (t1.getReg .x10 + 16) = _
    rw [sa1]
    change s.getMem (word (source n index + 8)) = _
    exact hm1
  have signed : t3.getReg .x9 = signWord w1 := by
    have reduce : t3.getReg .x9 = BitVec.sshiftRight (t2.getReg .x17) 63 := rfl
    rw [reduce, val1]
  have run0 : GuardedRuns regions image s t1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 42 (.base (.LD .x16 .x10 8)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [sa0]; exact access.load0 index hidx
    change (if accessValid (s.getReg .x10 + 8) 8 then some t1 else none) = _
    rw [ok0]; rfl
  have run1 : GuardedRuns regions image t1 t2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image t1 43 (.base (.LD .x17 .x10 16)) (by decide) at1 rfl)
    · change regions.permits image (t1.getReg .x10 + 16).toNat 8 false = true
      rw [sa1]; exact access.load1 index hidx
    change (if accessValid (t1.getReg .x10 + 16) 8 then some t2 else none) = _
    rw [ok1]; rfl
  have run2 : GuardedRuns regions image t2 t3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t2 44 (.base (.SRAI .x9 .x17 63)) (by decide) at2 rfl) rfl rfl
  exact ⟨t3, run0 |>.thenDo run1 |>.thenDo run2, at3, rfl, rfl, rfl, rfl, val0, val1, signed, fun _ => rfl⟩

private theorem seg_store0 {n index : Nat} {u16 u17 u9 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x10b4)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr16 : s.getReg .x16 = u16)
    (hr17 : s.getReg .x17 = u17)
    (hr9 : s.getReg .x9 = u9) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x10c0 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 16) then u9
        else if a = word (destination n index + 8) then u17
        else if a = word (destination n index) then u16
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x16 0)
  let u2 := execInstrBr u1 (.SD .x11 .x17 8)
  let u3 := execInstrBr u2 (.SD .x11 .x9 16)

  have bt1 : u1.pc = 0x10b8 := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x10bc := by change u1.pc + 4 = _; rw [bt1]; rfl
  have bt3 : u3.pc = 0x10c0 := by change u2.pc + 4 = _; rw [bt2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da0 : s.getReg .x11 + 0#64 = word (destination n index) := by
    rw [BitVec.add_zero]; exact hdst
  have dok0 : accessValid (s.getReg .x11 + 0#64) 8 = true := by
    rw [da0]; exact access_word (by omega) (dst_align0 _ _)
  have da1 : u1.getReg .x11 + 8#64 = word (destination n index + 8) := by
    change s.getReg .x11 + 8#64 = _
    rw [hdst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
  have dok1 : accessValid (u1.getReg .x11 + 8#64) 8 = true := by
    rw [da1]; exact access_word (by omega) (dst_align1 _ _)
  have da2 : u2.getReg .x11 + 16#64 = word (destination n index + 16) := by
    change s.getReg .x11 + 16#64 = _
    rw [hdst]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]
  have dok2 : accessValid (u2.getReg .x11 + 16#64) 8 = true := by
    rw [da2]; exact access_word (by omega) (dst_align2 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 45 (.base (.SD .x11 .x16 0)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [da0]; exact access.store0 index hidx
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some u1 else none) = _
    rw [dok0]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 46 (.base (.SD .x11 .x17 8)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 8#64).toNat 8 true = true
      rw [da1]; exact access.store1 index hidx
    change (if accessValid (u1.getReg .x11 + 8#64) 8 then some u2 else none) = _
    rw [dok1]; rfl
  have srun2 : GuardedRuns regions image u2 u3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u2 47 (.base (.SD .x11 .x9 16)) (by decide) bt2 rfl)
    · change regions.permits image (u2.getReg .x11 + 16#64).toNat 8 true = true
      rw [da2]; exact access.store2 index hidx
    change (if accessValid (u2.getReg .x11 + 16#64) 8 then some u3 else none) = _
    rw [dok2]; rfl
  refine ⟨u3, srun0 |>.thenDo srun1 |>.thenDo srun2, bt3, fun _ => rfl, fun a => ?_⟩
  change (u2.setMem (u2.getReg .x11 + 16#64) (u2.getReg .x9)).getMem a = _
  rw [readMem_writeMem, da2, show u2.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 16) then u9
    else (u1.setMem (u1.getReg .x11 + 8#64) (u1.getReg .x17)).getMem a) = _
  rw [readMem_writeMem, da1, show u1.getReg .x17 = u17 from hr17]
  change (if a = word (destination n index + 16) then u9
    else if a = word (destination n index + 8) then u17
    else (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x16)).getMem a) = _
  rw [BitVec.add_zero, readMem_writeMem, hdst, hr16]

private theorem seg_store1 {n index : Nat} {u9 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x10c0)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr9 : s.getReg .x9 = u9) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x10cc ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 40) then u9
        else if a = word (destination n index + 32) then u9
        else if a = word (destination n index + 24) then u9
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x9 24)
  let u2 := execInstrBr u1 (.SD .x11 .x9 32)
  let u3 := execInstrBr u2 (.SD .x11 .x9 40)

  have bt1 : u1.pc = 0x10c4 := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x10c8 := by change u1.pc + 4 = _; rw [bt1]; rfl
  have bt3 : u3.pc = 0x10cc := by change u2.pc + 4 = _; rw [bt2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da3 : s.getReg .x11 + 24#64 = word (destination n index + 24) := by
    rw [hdst]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]
  have dok3 : accessValid (s.getReg .x11 + 24#64) 8 = true := by
    rw [da3]; exact access_word (by omega) (dst_align3 _ _)
  have da4 : u1.getReg .x11 + 32#64 = word (destination n index + 32) := by
    change s.getReg .x11 + 32#64 = _
    rw [hdst]; change word _ + word 32 = _
    rw [← BitVec.ofNat_add]
  have dok4 : accessValid (u1.getReg .x11 + 32#64) 8 = true := by
    rw [da4]; exact access_word (by omega) (dst_align4 _ _)
  have da5 : u2.getReg .x11 + 40#64 = word (destination n index + 40) := by
    change s.getReg .x11 + 40#64 = _
    rw [hdst]; change word _ + word 40 = _
    rw [← BitVec.ofNat_add]
  have dok5 : accessValid (u2.getReg .x11 + 40#64) 8 = true := by
    rw [da5]; exact access_word (by omega) (dst_align5 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 48 (.base (.SD .x11 .x9 24)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 24#64).toNat 8 true = true
      rw [da3]; exact access.store3 index hidx
    change (if accessValid (s.getReg .x11 + 24#64) 8 then some u1 else none) = _
    rw [dok3]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 49 (.base (.SD .x11 .x9 32)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 32#64).toNat 8 true = true
      rw [da4]; exact access.store4 index hidx
    change (if accessValid (u1.getReg .x11 + 32#64) 8 then some u2 else none) = _
    rw [dok4]; rfl
  have srun2 : GuardedRuns regions image u2 u3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u2 50 (.base (.SD .x11 .x9 40)) (by decide) bt2 rfl)
    · change regions.permits image (u2.getReg .x11 + 40#64).toNat 8 true = true
      rw [da5]; exact access.store5 index hidx
    change (if accessValid (u2.getReg .x11 + 40#64) 8 then some u3 else none) = _
    rw [dok5]; rfl
  refine ⟨u3, srun0 |>.thenDo srun1 |>.thenDo srun2, bt3, fun _ => rfl, fun a => ?_⟩
  change (u2.setMem (u2.getReg .x11 + 40#64) (u2.getReg .x9)).getMem a = _
  rw [readMem_writeMem, da5, show u2.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 40) then u9
    else (u1.setMem (u1.getReg .x11 + 32#64) (u1.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da4, show u1.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 40) then u9
    else if a = word (destination n index + 32) then u9
    else (s.setMem (s.getReg .x11 + 24#64) (s.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da3, show s.getReg .x9 = u9 from hr9]

private theorem seg_store2 {n index : Nat} {u9 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x10cc)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr9 : s.getReg .x9 = u9) :
    ∃ f : State, GuardedRuns regions image s f 1 1 ∧ f.pc = 0x10d0 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 48) then u9
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x9 48)

  have bt1 : u1.pc = 0x10d0 := by change s.pc + 4 = _; rw [hpc]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da6 : s.getReg .x11 + 48#64 = word (destination n index + 48) := by
    rw [hdst]; change word _ + word 48 = _
    rw [← BitVec.ofNat_add]
  have dok6 : accessValid (s.getReg .x11 + 48#64) 8 = true := by
    rw [da6]; exact access_word (by omega) (dst_align6 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 51 (.base (.SD .x11 .x9 48)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 48#64).toNat 8 true = true
      rw [da6]; exact access.store6 index hidx
    change (if accessValid (s.getReg .x11 + 48#64) 8 then some u1 else none) = _
    rw [dok6]; rfl
  refine ⟨u1, srun0, bt1, fun _ => rfl, fun a => ?_⟩
  change (s.setMem (s.getReg .x11 + 48#64) (s.getReg .x9)).getMem a = _
  rw [readMem_writeMem, da6, show s.getReg .x9 = u9 from hr9]

/-- `add x10, x10, x6; addi x11, x11, 56; bne x11, x15, -48`. -/
private theorem seg_advance {n index : Nat} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 1024) (hidx : index < n) (hpc : s.pc = 0x10d0)
    (hdst : s.getReg .x11 = word (destination n index))
    (hlim : s.getReg .x15 = word (destination n n)) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧
      f.pc = (if index + 1 < n then 0x10a8 else 0x10dc) ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 + s.getReg .x6 ∧
      f.getReg .x11 = word (destination n (index + 1)) ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let z1 := execInstrBr s (.ADD .x10 .x10 .x6)
  let z2 := execInstrBr z1 (.ADDI .x11 .x11 56)
  let next := execInstrBr z2 (.BNE .x11 .x15 (-48))

  have az1 : z1.pc = 0x10d4 := by change s.pc + 4 = _; rw [hpc]; rfl
  have az2 : z2.pc = 0x10d8 := by change z1.pc + 4 = _; rw [az1]; rfl

  have advanceSrc : GuardedRuns regions image s z1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 52 (.base (.ADD .x10 .x10 .x6)) (by decide) hpc rfl) rfl rfl
  have advanceDst : GuardedRuns regions image z1 z2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image z1 53 (.base (.ADDI .x11 .x11 56)) (by decide) az1 rfl) rfl rfl
  have branch : GuardedRuns regions image z2 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image z2 54 (.base (.BNE .x11 .x15 (-48))) (by decide) az2 rfl)
    rfl rfl

  have dstNext : z2.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 56 = _
    rw [hdst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : z2.getReg .x15 = word (destination n n) := hlim

  have nextPC : next.pc = if index + 1 < n then 0x10a8 else 0x10dc := by
    by_cases more : index + 1 < n
    · have h1 := sentinel_bound dims (show index + 1 ≤ n by omega)
      have h2 := sentinel_bound dims (le_refl n)
      unfold MEMORY_BYTES at h1 h2
      have hne : z2.getReg .x11 ≠ z2.getReg .x15 := by
        rw [dstNext, limitSame]
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [next, execInstrBr, hne, more, MachineState.setPC, az2, signExtend13]
    · have same : index + 1 = n := by omega
      have heq : z2.getReg .x11 = z2.getReg .x15 := by
        rw [dstNext, limitSame, same]
      simp [next, execInstrBr, heq, more, MachineState.setPC, az2]
  have nextRegs (r : Reg) : next.getReg r = z2.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = z2.getMem a := by
    dsimp [next, execInstrBr]; split <;> simp

  exact ⟨next, advanceSrc.thenDo advanceDst |>.thenDo branch, nextPC,
    (nextRegs .x6).trans rfl, (nextRegs .x10).trans rfl, (nextRegs .x11).trans dstNext,
    (nextRegs .x15).trans rfl, fun a => (nextMem a).trans rfl⟩

private theorem row_step {n index : Nat} {v0 v1 : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n) (row : AtRow n index v0 v1 s) :
    ∃ next, GuardedRuns regions image s next 13 13 ∧ AtRow n (index + 1) v0 v1 next := by
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have rpc : s.pc = 0x10a8 := row.pc.trans (if_pos hidx)
  obtain ⟨L0f, L0run, L0pc, L06, L010, L011, L015, L0v0, L0v1, L0s9, L0mem⟩ :=
    seg_load0 access dims hidx rpc (row.src) (row.inputs0 ⟨index, hidx⟩) (row.inputs1 ⟨index, hidx⟩)
  have Ldst : L0f.getReg .x11 = word (destination n index) :=
    (L011).trans (row.dst)
  have Llim : L0f.getReg .x15 = word (destination n n) :=
    (L015).trans (row.limit)
  have Lstr : L0f.getReg .x6 = word (16 * n) :=
    (L06).trans (row.stride)
  have Lsrc : L0f.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (2 * n * index)) :=
    (L010).trans (row.src)
  have Lval0 : L0f.getReg .x16 = v0 ⟨index, hidx⟩ :=
    L0v0
  have Lval1 : L0f.getReg .x17 = v1 ⟨index, hidx⟩ :=
    L0v1
  have Lsign : L0f.getReg .x9 = signWord (v1 ⟨index, hidx⟩) :=
    L0s9
  obtain ⟨S0f, S0run, S0pc, S0regs, S0mem⟩ :=
    seg_store0 access dims hidx L0pc Ldst Lval0 Lval1 Lsign
  obtain ⟨S1f, S1run, S1pc, S1regs, S1mem⟩ :=
    seg_store1 access dims hidx S0pc ((S0regs .x11).trans (Ldst)) ((S0regs .x9).trans (Lsign))
  obtain ⟨S2f, S2run, S2pc, S2regs, S2mem⟩ :=
    seg_store2 access dims hidx S1pc ((S1regs .x11).trans (((S0regs .x11).trans (Ldst)))) ((S1regs .x9).trans (((S0regs .x9).trans (Lsign))))
  obtain ⟨next, Arun, Apc, A6, A10, A11, A15, Amem⟩ :=
    seg_advance dims hidx S2pc ((S2regs .x11).trans (((S1regs .x11).trans (((S0regs .x11).trans (Ldst)))))) ((S2regs .x15).trans (((S1regs .x15).trans (((S0regs .x15).trans (Llim))))))
  refine ⟨next, ?_, ?_⟩
  · exact L0run |>.thenDo S0run |>.thenDo S1run |>.thenDo S2run |>.thenDo Arun
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n index + 48) then signWord (v1 ⟨index, hidx⟩)
      else if a = word (destination n index + 40) then signWord (v1 ⟨index, hidx⟩)
      else if a = word (destination n index + 32) then signWord (v1 ⟨index, hidx⟩)
      else if a = word (destination n index + 24) then signWord (v1 ⟨index, hidx⟩)
      else if a = word (destination n index + 16) then signWord (v1 ⟨index, hidx⟩)
      else if a = word (destination n index + 8) then v1 ⟨index, hidx⟩
      else if a = word (destination n index) then v0 ⟨index, hidx⟩
      else s.getMem a := by
    rw [Amem a, S2mem a, S1mem a, S0mem a, L0mem a]
  have strideSame : S2f.getReg .x6 = word (16 * n) := ((S2regs .x6).trans (((S1regs .x6).trans (((S0regs .x6).trans (Lstr))))))
  have srcSame : S2f.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (2 * n * index)) :=
    ((S2regs .x10).trans (((S1regs .x10).trans (((S0regs .x10).trans (Lsrc))))))
  have limitSame : S2f.getReg .x15 = word (destination n n) := ((S2regs .x15).trans (((S1regs .x15).trans (((S0regs .x15).trans (Llim))))))
  have dne0_1 : word (destination n index) ≠ word (destination n index + 8) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_2 : word (destination n index) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_3 : word (destination n index) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_4 : word (destination n index) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_5 : word (destination n index) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_6 : word (destination n index) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_2 : word (destination n index + 8) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_3 : word (destination n index + 8) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_4 : word (destination n index + 8) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_5 : word (destination n index + 8) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_6 : word (destination n index + 8) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_3 : word (destination n index + 16) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_4 : word (destination n index + 16) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_5 : word (destination n index + 16) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_6 : word (destination n index + 16) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_4 : word (destination n index + 24) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_5 : word (destination n index + 24) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_6 : word (destination n index + 24) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_5 : word (destination n index + 32) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_6 : word (destination n index + 32) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne5_6 : word (destination n index + 40) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  refine ⟨Apc, ?_, ?_, A11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact A6.trans strideSame
  · rw [A10, srcSame, strideSame, ← BitVec.ofNat_add]
    apply congrArg word; ring
  · exact A15.trans limitSame
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inl rfl)),
      row.inputs0]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr (rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (rfl)) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (rfl)) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr (rfl)) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr (rfl)) (Or.inl rfl)),
      row.inputs1]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne0_6, if_neg dne0_5, if_neg dne0_4, if_neg dne0_3, if_neg dne0_2, if_neg dne0_1, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one6 : word (destination n i.val) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs0 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne1_6, if_neg dne1_5, if_neg dne1_4, if_neg dne1_3, if_neg dne1_2, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one6 : word (destination n i.val + 8) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 8) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 8) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 8) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 8) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 8) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs1 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne2_6, if_neg dne2_5, if_neg dne2_4, if_neg dne2_3, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one6 : word (destination n i.val + 16) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 16) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 16) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 16) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 16) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 16) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 16) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs2 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne3_6, if_neg dne3_5, if_neg dne3_4, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one6 : word (destination n i.val + 24) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 24) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 24) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 24) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 24) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 24) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 24) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs3 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne4_6, if_neg dne4_5, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one6 : word (destination n i.val + 32) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 32) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 32) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 32) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 32) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 32) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 32) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs4 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne5_6, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one6 : word (destination n i.val + 40) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 40) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 40) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 40) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 40) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 40) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 40) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs5 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one6 : word (destination n i.val + 48) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 48) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 48) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 48) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 48) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 48) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 48) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs6 i (by omega)]

private theorem copy_rows {n : Nat} {v0 v1 : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (initial : AtRow n 0 v0 v1 start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (13 * k) (13 * k) ∧
      AtRow n k v0 v1 finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (v0 v1 : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 1024)
    (enough : 13 * n + 14 ≤ fuel)
    (limb : s.getReg .x13 = word 2) (olk : s.getReg .x14 = word 7) (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i)
    (inputs1 : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = v1 i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = v0 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = v1 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 16)) = signWord (v1 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 24)) = signWord (v1 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 32)) = signWord (v1 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 40)) = signWord (v1 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 48)) = signWord (v1 i)) ∧
      result.cycles = 13 * n + 14 := by
  have D0key : s.getReg .x13 ≠ (5 : Word) := by rw [limb]; decide
  obtain ⟨D0f, D0run, D0pc, D0r10, D0r11, D0r12, D0r13, D0r14, D0r15, D0mem⟩ := disp_ne_0 pc D0key
  have D1key : D0f.getReg .x13 ≠ (4 : Word) := by rw [D0r13.trans (limb)]; decide
  obtain ⟨D1f, D1run, D1pc, D1r10, D1r11, D1r12, D1r13, D1r14, D1r15, D1mem⟩ := disp_ne_2 D0pc D1key
  have D2key : D1f.getReg .x13 ≠ (3 : Word) := by rw [D1r13.trans (D0r13.trans (limb))]; decide
  obtain ⟨D2f, D2run, D2pc, D2r10, D2r11, D2r12, D2r13, D2r14, D2r15, D2mem⟩ := disp_ne_4 D1pc D2key
  have D3key : D2f.getReg .x13 = (2 : Word) := by rw [D2r13.trans (D1r13.trans (D0r13.trans (limb)))]; rfl
  obtain ⟨D3f, D3run, D3pc, D3r10, D3r11, D3r12, D3r13, D3r14, D3r15, D3mem⟩ := disp_eq_6 D2pc D3key
  have D4key : D3f.getReg .x14 = (7 : Word) := by rw [D3r14.trans (D2r14.trans (D1r14.trans (D0r14.trans (olk))))]; rfl
  obtain ⟨D4f, D4run, D4pc, D4r10, D4r11, D4r12, D4r13, D4r14, D4r15, D4mem⟩ := disp_eq_23 D3pc D4key
  have Pcount : D4f.getReg .x12 = word n :=
    (D4r12).trans ((D3r12).trans ((D2r12).trans ((D1r12).trans ((D0r12).trans (count)))))
  obtain ⟨start, Prun, Ppc, P6, P10, P11, P15, Pmem⟩ :=
    seg_prologue D4pc Pcount
  have atZero : AtRow n 0 v0 v1 start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · rw [Ppc, if_pos (by omega)]
    · exact P6
    · rw [P10, (D4r10).trans ((D3r10).trans ((D2r10).trans ((D1r10).trans ((D0r10).trans (src)))))]
      try simp
    · rw [P11, (D4r11).trans ((D3r11).trans ((D2r11).trans ((D1r11).trans ((D0r11).trans (dst)))))]
      try simp [destination]
    · rw [P15, (D4r15).trans ((D3r15).trans ((D2r15).trans ((D1r15).trans ((D0r15).trans (limit)))))]
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem, D3mem, D4mem]
      exact inputs0 i
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem, D3mem, D4mem]
      exact inputs1 i
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x10dc := by simpa using copied.pc
  let h1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let h2 := execInstrBr h1 (.ADDI .x10 .x0 0)
  have bh1 : h1.pc = 0x10e0 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have bh2 : h2.pc = 0x10e4 := by change h1.pc + 4 = _; rw [bh1]; rfl
  have setHalt : GuardedRuns regions image finish h1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 55 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image h1 h2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image h1 56 (.base (.ADDI .x10 .x0 0)) (by decide) bh1 rfl) rfl rfl
  have steps := D0run |>.thenDo D1run |>.thenDo D2run |>.thenDo D3run |>.thenDo D4run |>.thenDo Prun |>.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image h2 57 (.base .ECALL) (by decide) bh2 rfl) rfl rfl
    (fuel - (13 * n + 14))
  dsimp only
  rw [show fuel = (2 + 2 + 2 + 2 + 2 + 1 + 13 * n + 1 + 1)
    + (fuel - (13 * n + 14) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs0 i i.isLt, fun i => copied.outputs1 i i.isLt, fun i => copied.outputs2 i i.isLt, fun i => copied.outputs3 i i.isLt, fun i => copied.outputs4 i i.isLt, fun i => copied.outputs5 i i.isLt, fun i => copied.outputs6 i i.isLt, by dsimp; omega⟩

theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p)
    (hlo : 257 ≤ p) (hp : p ≤ 444) (S : Nat) (enough : 13 * n + 14 ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))
    result.exit = .success ∧ riscvDimensionOutput p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 13 * n + 14 := by
  let initial := riscvDimensionInitial p image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
  have iw : inputLimbs p = 2 := inLimbs_c2 p hlo hp
  have ow : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 7 := outLimbs_c2 p hlo hp
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    unfold riscvDimensionOutputBase inputBytes destination
    rw [iw]
    ring
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have initial0 : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = signedLimb (basis i ⟨0, pos⟩) 0 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 0 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1)
        = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have initial1 : ∀ i : Fin n, initial.getMem (word (source n i.val + 8))
      = signedLimb (basis i ⟨0, pos⟩) 1 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 1 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 1 + 1)
        = source n i.val + 8 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have limbKey : initial.getReg .x13 = word 2 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 2
    rw [iw]
  have olKey : initial.getReg .x14 = word 7 := by
    change BitVec.ofNat 64 (outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1) = word 7
    rw [ow]
  obtain ⟨succeeded, out0, out1, out2, out3, out4, out5, out6, cycles⟩ := execute_copy initial
    (fun i => signedLimb (basis i ⟨0, pos⟩) 0) (fun i => signedLimb (basis i ⟨0, pos⟩) 1)
    (copyAccess pos hn hlo hp S) pos (by omega) enough limbKey olKey rfl rfl
    (congrArg word base) rfl (congrArg word limitEq) initial0 initial1
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 127 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_c2 p hp)
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 127 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 127 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo2 : -(2:Int) ^ (64 * 2 - 1) ≤ basis i ⟨0, pos⟩ := (abs_lt.mp habs).1.le
  have hhi2 : basis i ⟨0, pos⟩ < (2:Int) ^ (64 * 2 - 1) := (abs_lt.mp habs).2
  have addr0 : riscvDimensionOutputBase p n + 8 * (i.val * 7 + 0)
      = destination n i.val := by
    rw [base]; unfold destination; omega
  have addr1 : riscvDimensionOutputBase p n + 8 * (i.val * 7 + 1)
      = destination n i.val + 8 := by
    rw [base]; unfold destination; omega
  have addr2 : riscvDimensionOutputBase p n + 8 * (i.val * 7 + 2)
      = destination n i.val + 16 := by
    rw [base]; unfold destination; omega
  have addr3 : riscvDimensionOutputBase p n + 8 * (i.val * 7 + 3)
      = destination n i.val + 24 := by
    rw [base]; unfold destination; omega
  have addr4 : riscvDimensionOutputBase p n + 8 * (i.val * 7 + 4)
      = destination n i.val + 32 := by
    rw [base]; unfold destination; omega
  have addr5 : riscvDimensionOutputBase p n + 8 * (i.val * 7 + 5)
      = destination n i.val + 40 := by
    rw [base]; unfold destination; omega
  have addr6 : riscvDimensionOutputBase p n + 8 * (i.val * 7 + 6)
      = destination n i.val + 48 := by
    rw [base]; unfold destination; omega
  have key0 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 7 + 0)))
        = signedLimb (basis i ⟨0, pos⟩) 0 := by
    rw [addr0, out0 i]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 7 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, out1 i]
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 7 + 2)))
        = signedLimb (basis i ⟨0, pos⟩) 2 := by
    rw [addr2, out2 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 2) (j := 2) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key3 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 7 + 3)))
        = signedLimb (basis i ⟨0, pos⟩) 3 := by
    rw [addr3, out3 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 2) (j := 3) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key4 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 7 + 4)))
        = signedLimb (basis i ⟨0, pos⟩) 4 := by
    rw [addr4, out4 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 2) (j := 4) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key5 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 7 + 5)))
        = signedLimb (basis i ⟨0, pos⟩) 5 := by
    rw [addr5, out5 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 2) (j := 5) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key6 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 7 + 6)))
        = signedLimb (basis i ⟨0, pos⟩) 6 := by
    rw [addr6, out6 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 2) (j := 6) (by omega)
      hlo2 hhi2 (by omega)).symm
  simp only [riscvDimensionOutput, ow]
  rw [decodeSigned_congr 7 _ (signedLimb (basis i ⟨0, pos⟩)) (by
    intro j hj
    interval_cases j
    · exact key0
    · exact key1
    · exact key2
    · exact key3
    · exact key4
    · exact key5
    · exact key6)]
  refine decodeSigned_signedLimb (by decide) _ ?_ ?_
  · exact le_trans (by norm_num) (abs_lt.mp habs).1.le
  · exact lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)

end C2

/-! ### `445 ≤ p ≤ 512`: 3 input limb(s) per entry, 7 output limbs -/
namespace C3

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + 3 * n * row)
private def destination (n row : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + 3 * n * n) + 56 * row

private theorem row_offset {n i : Nat} (hi : i < n) :
    3 * n * i + 3 * n ≤ 3 * n * n := by
  have hstep := Nat.mul_le_mul_left (3 * n) (show i + 1 ≤ n by omega)
  rw [Nat.mul_succ] at hstep
  exact hstep

private theorem square_bound {n : Nat} (dims : n ≤ 1024) :
    3 * n * n ≤ 3 * 1024 * 1024 := Nat.mul_le_mul (by omega) dims

private theorem swap_two (n : Nat) : n * n * 3 = 3 * n * n := by ring

private theorem address_bounds {n i j : Nat} (dims : n ≤ 1024) (hi : i < n) (hj : j < n) :
    source n i + 24 ≤ destination n j ∧ destination n j + 56 ≤ MEMORY_BYTES := by
  have hrow := row_offset hi
  have hsize := square_bound dims
  have hj' : j < 1024 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem sentinel_bound {n j : Nat} (dims : n ≤ 1024) (hj : j ≤ n) :
    destination n j + 56 ≤ MEMORY_BYTES := by
  have hsize := square_bound dims
  have : j ≤ 1024 := by omega
  unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem dst_align0 (n row : Nat) : (destination n row) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align1 (n row : Nat) : (destination n row + 8) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align2 (n row : Nat) : (destination n row + 16) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align3 (n row : Nat) : (destination n row + 24) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align4 (n row : Nat) : (destination n row + 32) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align5 (n row : Nat) : (destination n row + 40) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align6 (n row : Nat) : (destination n row + 48) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem src_align0 (n row : Nat) : (source n row) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_align1 (n row : Nat) : (source n row + 8) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_align2 (n row : Nat) : (source n row + 16) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load0 : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  load1 : ∀ i < n, regions.permits image (word (source n i + 8)).toNat 8 false = true
  load2 : ∀ i < n, regions.permits image (word (source n i + 16)).toNat 8 false = true
  store0 : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  store1 : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true
  store2 : ∀ i < n, regions.permits image (word (destination n i + 16)).toNat 8 true = true
  store3 : ∀ i < n, regions.permits image (word (destination n i + 24)).toNat 8 true = true
  store4 : ∀ i < n, regions.permits image (word (destination n i + 32)).toNat 8 true = true
  store5 : ∀ i < n, regions.permits image (word (destination n i + 40)).toNat 8 true = true
  store6 : ∀ i < n, regions.permits image (word (destination n i + 48)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hlo : 445 ≤ p)
    (hp : p ≤ 512) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1) := by
  have iw : inputLimbs p = 3 := inLimbs_c3 p hlo hp
  have ow : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 7 := outLimbs_c3 p hlo hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 8) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 16) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 8) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 16) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 24 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 24) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 32 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 32) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 40 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 40) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 48 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 48) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

/-- Reads land strictly below every write. -/
private theorem addr_ne {n i j a b : Nat} (dims : n ≤ 1024) (hi : i < n) (hj : j < n)
    (ha : a = source n i ∨ a = source n i + 8 ∨ a = source n i + 16)
    (hb : b = destination n j ∨ b = destination n j + 8 ∨ b = destination n j + 16 ∨ b = destination n j + 24 ∨ b = destination n j + 32 ∨ b = destination n j + 40 ∨ b = destination n j + 48) :
    word a ≠ word b := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact encoded_ne (by omega) (by omega) (by omega)

/-- Control and memory at the row boundary. -/
private structure AtRow (n index : Nat) (v0 v1 v2 : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x10fc else 0x1134
  stride : s.getReg .x6 = word (24 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (3 * n * index))
  dst : s.getReg .x11 = word (destination n index)
  limit : s.getReg .x15 = word (destination n n)
  inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i
  inputs1 : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = v1 i
  inputs2 : ∀ i : Fin n, s.getMem (word (source n i.val + 16)) = v2 i
  outputs0 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val)) = v0 i
  outputs1 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 8)) = v1 i
  outputs2 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 16)) = v2 i
  outputs3 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 24)) = signWord (v2 i)
  outputs4 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 32)) = signWord (v2 i)
  outputs5 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 40)) = signWord (v2 i)
  outputs6 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 48)) = signWord (v2 i)

/-- The stride prologue: `x6 := 24 * n`. -/
private theorem seg_prologue {n : Nat} {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x10f0) (count : s.getReg .x12 = word n) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x10fc ∧
      f.getReg .x6 = word (24 * n) ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let q0 := execInstrBr s (.SLLI .x6 .x12 3)
  let q1 := execInstrBr q0 (.SLLI .x7 .x12 4)
  let q2 := execInstrBr q1 (.ADD .x6 .x6 .x7)
  have at0 : q0.pc = 0x10f4 := by change s.pc + 4 = _; rw [hpc]; rfl
  have at1 : q1.pc = 0x10f8 := by change q0.pc + 4 = _; rw [at0]; rfl
  have at2 : q2.pc = 0x10fc := by change q1.pc + 4 = _; rw [at1]; rfl
  have st0 : GuardedRuns regions image s q0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 60 (.base (.SLLI .x6 .x12 3)) (by decide) hpc rfl) rfl rfl
  have st1 : GuardedRuns regions image q0 q1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image q0 61 (.base (.SLLI .x7 .x12 4)) (by decide) at0 rfl) rfl rfl
  have st2 : GuardedRuns regions image q1 q2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image q1 62 (.base (.ADD .x6 .x6 .x7)) (by decide) at1 rfl) rfl rfl
  have strideEq : q2.getReg .x6 = word (24 * n) := by
    have e : q2.getReg .x6 = s.getReg .x12 <<< 3 + s.getReg .x12 <<< 4 := rfl
    rw [e, count, shl3, shl4, ← BitVec.ofNat_add]
    apply congrArg word; omega
  exact ⟨q2, st0.thenDo st1 |>.thenDo st2, at2, strideEq, rfl, rfl, rfl, fun _ => rfl⟩

private theorem seg_load0 {n index : Nat} {w0 w1 w2 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x10fc)
    (hsrc : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (3 * n * index)))
    (hm0 : s.getMem (word (source n index)) = w0)
    (hm1 : s.getMem (word (source n index + 8)) = w1)
    (hm2 : s.getMem (word (source n index + 16)) = w2) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1108 ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      f.getReg .x16 = w0 ∧
      f.getReg .x17 = w1 ∧
      f.getReg .x18 = w2 ∧
      f.getReg .x9 = s.getReg .x9 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let t1 := execInstrBr s (.LD .x16 .x10 8)
  let t2 := execInstrBr t1 (.LD .x17 .x10 16)
  let t3 := execInstrBr t2 (.LD .x18 .x10 24)

  have at1 : t1.pc = 0x1100 := by change s.pc + 4 = _; rw [hpc]; rfl
  have at2 : t2.pc = 0x1104 := by change t1.pc + 4 = _; rw [at1]; rfl
  have at3 : t3.pc = 0x1108 := by change t2.pc + 4 = _; rw [at2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have sa0 : s.getReg .x10 + 8 = word (source n index) := by
    rw [hsrc]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok0 : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [sa0]; exact access_word (by omega) (src_align0 _ _)
  have sa1 : t1.getReg .x10 + 16 = word (source n index + 8) := by
    change s.getReg .x10 + 16 = _
    rw [hsrc]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok1 : accessValid (t1.getReg .x10 + 16) 8 = true := by
    rw [sa1]; exact access_word (by omega) (src_align1 _ _)
  have sa2 : t2.getReg .x10 + 24 = word (source n index + 16) := by
    change s.getReg .x10 + 24 = _
    rw [hsrc]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok2 : accessValid (t2.getReg .x10 + 24) 8 = true := by
    rw [sa2]; exact access_word (by omega) (src_align2 _ _)
  have val0 : t1.getReg .x16 = w0 := by
    change s.getMem (s.getReg .x10 + 8) = _
    rw [sa0]
    exact hm0
  have val1 : t2.getReg .x17 = w1 := by
    change t1.getMem (t1.getReg .x10 + 16) = _
    rw [sa1]
    change s.getMem (word (source n index + 8)) = _
    exact hm1
  have val2 : t3.getReg .x18 = w2 := by
    change t2.getMem (t2.getReg .x10 + 24) = _
    rw [sa2]
    change s.getMem (word (source n index + 16)) = _
    exact hm2
  have run0 : GuardedRuns regions image s t1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 63 (.base (.LD .x16 .x10 8)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [sa0]; exact access.load0 index hidx
    change (if accessValid (s.getReg .x10 + 8) 8 then some t1 else none) = _
    rw [ok0]; rfl
  have run1 : GuardedRuns regions image t1 t2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image t1 64 (.base (.LD .x17 .x10 16)) (by decide) at1 rfl)
    · change regions.permits image (t1.getReg .x10 + 16).toNat 8 false = true
      rw [sa1]; exact access.load1 index hidx
    change (if accessValid (t1.getReg .x10 + 16) 8 then some t2 else none) = _
    rw [ok1]; rfl
  have run2 : GuardedRuns regions image t2 t3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image t2 65 (.base (.LD .x18 .x10 24)) (by decide) at2 rfl)
    · change regions.permits image (t2.getReg .x10 + 24).toNat 8 false = true
      rw [sa2]; exact access.load2 index hidx
    change (if accessValid (t2.getReg .x10 + 24) 8 then some t3 else none) = _
    rw [ok2]; rfl
  exact ⟨t3, run0 |>.thenDo run1 |>.thenDo run2, at3, rfl, rfl, rfl, rfl, val0, val1, val2, rfl, fun _ => rfl⟩

private theorem seg_load1 {n index : Nat} {wtop : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x1108)
    (hsrc : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (3 * n * index)))
    (htop : s.getReg .x18 = wtop) :
    ∃ f : State, GuardedRuns regions image s f 1 1 ∧ f.pc = 0x110c ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      f.getReg .x16 = s.getReg .x16 ∧
      f.getReg .x17 = s.getReg .x17 ∧
      f.getReg .x18 = s.getReg .x18 ∧
      f.getReg .x9 = signWord wtop ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let t1 := execInstrBr s (.SRAI .x9 .x18 63)

  have at1 : t1.pc = 0x110c := by change s.pc + 4 = _; rw [hpc]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have signed : t1.getReg .x9 = signWord wtop := by
    have reduce : t1.getReg .x9 = BitVec.sshiftRight (s.getReg .x18) 63 := rfl
    rw [reduce, htop]
  have run0 : GuardedRuns regions image s t1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 66 (.base (.SRAI .x9 .x18 63)) (by decide) hpc rfl) rfl rfl
  exact ⟨t1, run0, at1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, signed, fun _ => rfl⟩

private theorem seg_store0 {n index : Nat} {u16 u17 u18 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x110c)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr16 : s.getReg .x16 = u16)
    (hr17 : s.getReg .x17 = u17)
    (hr18 : s.getReg .x18 = u18) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1118 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 16) then u18
        else if a = word (destination n index + 8) then u17
        else if a = word (destination n index) then u16
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x16 0)
  let u2 := execInstrBr u1 (.SD .x11 .x17 8)
  let u3 := execInstrBr u2 (.SD .x11 .x18 16)

  have bt1 : u1.pc = 0x1110 := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x1114 := by change u1.pc + 4 = _; rw [bt1]; rfl
  have bt3 : u3.pc = 0x1118 := by change u2.pc + 4 = _; rw [bt2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da0 : s.getReg .x11 + 0#64 = word (destination n index) := by
    rw [BitVec.add_zero]; exact hdst
  have dok0 : accessValid (s.getReg .x11 + 0#64) 8 = true := by
    rw [da0]; exact access_word (by omega) (dst_align0 _ _)
  have da1 : u1.getReg .x11 + 8#64 = word (destination n index + 8) := by
    change s.getReg .x11 + 8#64 = _
    rw [hdst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
  have dok1 : accessValid (u1.getReg .x11 + 8#64) 8 = true := by
    rw [da1]; exact access_word (by omega) (dst_align1 _ _)
  have da2 : u2.getReg .x11 + 16#64 = word (destination n index + 16) := by
    change s.getReg .x11 + 16#64 = _
    rw [hdst]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]
  have dok2 : accessValid (u2.getReg .x11 + 16#64) 8 = true := by
    rw [da2]; exact access_word (by omega) (dst_align2 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 67 (.base (.SD .x11 .x16 0)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [da0]; exact access.store0 index hidx
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some u1 else none) = _
    rw [dok0]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 68 (.base (.SD .x11 .x17 8)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 8#64).toNat 8 true = true
      rw [da1]; exact access.store1 index hidx
    change (if accessValid (u1.getReg .x11 + 8#64) 8 then some u2 else none) = _
    rw [dok1]; rfl
  have srun2 : GuardedRuns regions image u2 u3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u2 69 (.base (.SD .x11 .x18 16)) (by decide) bt2 rfl)
    · change regions.permits image (u2.getReg .x11 + 16#64).toNat 8 true = true
      rw [da2]; exact access.store2 index hidx
    change (if accessValid (u2.getReg .x11 + 16#64) 8 then some u3 else none) = _
    rw [dok2]; rfl
  refine ⟨u3, srun0 |>.thenDo srun1 |>.thenDo srun2, bt3, fun _ => rfl, fun a => ?_⟩
  change (u2.setMem (u2.getReg .x11 + 16#64) (u2.getReg .x18)).getMem a = _
  rw [readMem_writeMem, da2, show u2.getReg .x18 = u18 from hr18]
  change (if a = word (destination n index + 16) then u18
    else (u1.setMem (u1.getReg .x11 + 8#64) (u1.getReg .x17)).getMem a) = _
  rw [readMem_writeMem, da1, show u1.getReg .x17 = u17 from hr17]
  change (if a = word (destination n index + 16) then u18
    else if a = word (destination n index + 8) then u17
    else (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x16)).getMem a) = _
  rw [BitVec.add_zero, readMem_writeMem, hdst, hr16]

private theorem seg_store1 {n index : Nat} {u9 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x1118)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr9 : s.getReg .x9 = u9) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1124 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 40) then u9
        else if a = word (destination n index + 32) then u9
        else if a = word (destination n index + 24) then u9
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x9 24)
  let u2 := execInstrBr u1 (.SD .x11 .x9 32)
  let u3 := execInstrBr u2 (.SD .x11 .x9 40)

  have bt1 : u1.pc = 0x111c := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x1120 := by change u1.pc + 4 = _; rw [bt1]; rfl
  have bt3 : u3.pc = 0x1124 := by change u2.pc + 4 = _; rw [bt2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da3 : s.getReg .x11 + 24#64 = word (destination n index + 24) := by
    rw [hdst]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]
  have dok3 : accessValid (s.getReg .x11 + 24#64) 8 = true := by
    rw [da3]; exact access_word (by omega) (dst_align3 _ _)
  have da4 : u1.getReg .x11 + 32#64 = word (destination n index + 32) := by
    change s.getReg .x11 + 32#64 = _
    rw [hdst]; change word _ + word 32 = _
    rw [← BitVec.ofNat_add]
  have dok4 : accessValid (u1.getReg .x11 + 32#64) 8 = true := by
    rw [da4]; exact access_word (by omega) (dst_align4 _ _)
  have da5 : u2.getReg .x11 + 40#64 = word (destination n index + 40) := by
    change s.getReg .x11 + 40#64 = _
    rw [hdst]; change word _ + word 40 = _
    rw [← BitVec.ofNat_add]
  have dok5 : accessValid (u2.getReg .x11 + 40#64) 8 = true := by
    rw [da5]; exact access_word (by omega) (dst_align5 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 70 (.base (.SD .x11 .x9 24)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 24#64).toNat 8 true = true
      rw [da3]; exact access.store3 index hidx
    change (if accessValid (s.getReg .x11 + 24#64) 8 then some u1 else none) = _
    rw [dok3]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 71 (.base (.SD .x11 .x9 32)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 32#64).toNat 8 true = true
      rw [da4]; exact access.store4 index hidx
    change (if accessValid (u1.getReg .x11 + 32#64) 8 then some u2 else none) = _
    rw [dok4]; rfl
  have srun2 : GuardedRuns regions image u2 u3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u2 72 (.base (.SD .x11 .x9 40)) (by decide) bt2 rfl)
    · change regions.permits image (u2.getReg .x11 + 40#64).toNat 8 true = true
      rw [da5]; exact access.store5 index hidx
    change (if accessValid (u2.getReg .x11 + 40#64) 8 then some u3 else none) = _
    rw [dok5]; rfl
  refine ⟨u3, srun0 |>.thenDo srun1 |>.thenDo srun2, bt3, fun _ => rfl, fun a => ?_⟩
  change (u2.setMem (u2.getReg .x11 + 40#64) (u2.getReg .x9)).getMem a = _
  rw [readMem_writeMem, da5, show u2.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 40) then u9
    else (u1.setMem (u1.getReg .x11 + 32#64) (u1.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da4, show u1.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 40) then u9
    else if a = word (destination n index + 32) then u9
    else (s.setMem (s.getReg .x11 + 24#64) (s.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da3, show s.getReg .x9 = u9 from hr9]

private theorem seg_store2 {n index : Nat} {u9 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x1124)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr9 : s.getReg .x9 = u9) :
    ∃ f : State, GuardedRuns regions image s f 1 1 ∧ f.pc = 0x1128 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 48) then u9
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x9 48)

  have bt1 : u1.pc = 0x1128 := by change s.pc + 4 = _; rw [hpc]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da6 : s.getReg .x11 + 48#64 = word (destination n index + 48) := by
    rw [hdst]; change word _ + word 48 = _
    rw [← BitVec.ofNat_add]
  have dok6 : accessValid (s.getReg .x11 + 48#64) 8 = true := by
    rw [da6]; exact access_word (by omega) (dst_align6 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 73 (.base (.SD .x11 .x9 48)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 48#64).toNat 8 true = true
      rw [da6]; exact access.store6 index hidx
    change (if accessValid (s.getReg .x11 + 48#64) 8 then some u1 else none) = _
    rw [dok6]; rfl
  refine ⟨u1, srun0, bt1, fun _ => rfl, fun a => ?_⟩
  change (s.setMem (s.getReg .x11 + 48#64) (s.getReg .x9)).getMem a = _
  rw [readMem_writeMem, da6, show s.getReg .x9 = u9 from hr9]

/-- `add x10, x10, x6; addi x11, x11, 56; bne x11, x15, -52`. -/
private theorem seg_advance {n index : Nat} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 1024) (hidx : index < n) (hpc : s.pc = 0x1128)
    (hdst : s.getReg .x11 = word (destination n index))
    (hlim : s.getReg .x15 = word (destination n n)) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧
      f.pc = (if index + 1 < n then 0x10fc else 0x1134) ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 + s.getReg .x6 ∧
      f.getReg .x11 = word (destination n (index + 1)) ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let z1 := execInstrBr s (.ADD .x10 .x10 .x6)
  let z2 := execInstrBr z1 (.ADDI .x11 .x11 56)
  let next := execInstrBr z2 (.BNE .x11 .x15 (-52))

  have az1 : z1.pc = 0x112c := by change s.pc + 4 = _; rw [hpc]; rfl
  have az2 : z2.pc = 0x1130 := by change z1.pc + 4 = _; rw [az1]; rfl

  have advanceSrc : GuardedRuns regions image s z1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 74 (.base (.ADD .x10 .x10 .x6)) (by decide) hpc rfl) rfl rfl
  have advanceDst : GuardedRuns regions image z1 z2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image z1 75 (.base (.ADDI .x11 .x11 56)) (by decide) az1 rfl) rfl rfl
  have branch : GuardedRuns regions image z2 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image z2 76 (.base (.BNE .x11 .x15 (-52))) (by decide) az2 rfl)
    rfl rfl

  have dstNext : z2.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 56 = _
    rw [hdst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : z2.getReg .x15 = word (destination n n) := hlim

  have nextPC : next.pc = if index + 1 < n then 0x10fc else 0x1134 := by
    by_cases more : index + 1 < n
    · have h1 := sentinel_bound dims (show index + 1 ≤ n by omega)
      have h2 := sentinel_bound dims (le_refl n)
      unfold MEMORY_BYTES at h1 h2
      have hne : z2.getReg .x11 ≠ z2.getReg .x15 := by
        rw [dstNext, limitSame]
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [next, execInstrBr, hne, more, MachineState.setPC, az2, signExtend13]
    · have same : index + 1 = n := by omega
      have heq : z2.getReg .x11 = z2.getReg .x15 := by
        rw [dstNext, limitSame, same]
      simp [next, execInstrBr, heq, more, MachineState.setPC, az2]
  have nextRegs (r : Reg) : next.getReg r = z2.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = z2.getMem a := by
    dsimp [next, execInstrBr]; split <;> simp

  exact ⟨next, advanceSrc.thenDo advanceDst |>.thenDo branch, nextPC,
    (nextRegs .x6).trans rfl, (nextRegs .x10).trans rfl, (nextRegs .x11).trans dstNext,
    (nextRegs .x15).trans rfl, fun a => (nextMem a).trans rfl⟩

private theorem row_step {n index : Nat} {v0 v1 v2 : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n) (row : AtRow n index v0 v1 v2 s) :
    ∃ next, GuardedRuns regions image s next 14 14 ∧ AtRow n (index + 1) v0 v1 v2 next := by
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have rpc : s.pc = 0x10fc := row.pc.trans (if_pos hidx)
  obtain ⟨L0f, L0run, L0pc, L06, L010, L011, L015, L0v0, L0v1, L0v2, L0s9, L0mem⟩ :=
    seg_load0 access dims hidx rpc (row.src) (row.inputs0 ⟨index, hidx⟩) (row.inputs1 ⟨index, hidx⟩) (row.inputs2 ⟨index, hidx⟩)
  obtain ⟨L1f, L1run, L1pc, L16, L110, L111, L115, L1v0, L1v1, L1v2, L1s9, L1mem⟩ :=
    seg_load1 access dims hidx L0pc ((L010).trans (row.src)) (L0v2)
  have Ldst : L1f.getReg .x11 = word (destination n index) :=
    (L111).trans ((L011).trans (row.dst))
  have Llim : L1f.getReg .x15 = word (destination n n) :=
    (L115).trans ((L015).trans (row.limit))
  have Lstr : L1f.getReg .x6 = word (24 * n) :=
    (L16).trans ((L06).trans (row.stride))
  have Lsrc : L1f.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (3 * n * index)) :=
    (L110).trans ((L010).trans (row.src))
  have Lval0 : L1f.getReg .x16 = v0 ⟨index, hidx⟩ :=
    (L1v0).trans (L0v0)
  have Lval1 : L1f.getReg .x17 = v1 ⟨index, hidx⟩ :=
    (L1v1).trans (L0v1)
  have Lval2 : L1f.getReg .x18 = v2 ⟨index, hidx⟩ :=
    (L1v2).trans (L0v2)
  have Lsign : L1f.getReg .x9 = signWord (v2 ⟨index, hidx⟩) :=
    L1s9
  obtain ⟨S0f, S0run, S0pc, S0regs, S0mem⟩ :=
    seg_store0 access dims hidx L1pc Ldst Lval0 Lval1 Lval2
  obtain ⟨S1f, S1run, S1pc, S1regs, S1mem⟩ :=
    seg_store1 access dims hidx S0pc ((S0regs .x11).trans (Ldst)) ((S0regs .x9).trans (Lsign))
  obtain ⟨S2f, S2run, S2pc, S2regs, S2mem⟩ :=
    seg_store2 access dims hidx S1pc ((S1regs .x11).trans (((S0regs .x11).trans (Ldst)))) ((S1regs .x9).trans (((S0regs .x9).trans (Lsign))))
  obtain ⟨next, Arun, Apc, A6, A10, A11, A15, Amem⟩ :=
    seg_advance dims hidx S2pc ((S2regs .x11).trans (((S1regs .x11).trans (((S0regs .x11).trans (Ldst)))))) ((S2regs .x15).trans (((S1regs .x15).trans (((S0regs .x15).trans (Llim))))))
  refine ⟨next, ?_, ?_⟩
  · exact L0run |>.thenDo L1run |>.thenDo S0run |>.thenDo S1run |>.thenDo S2run |>.thenDo Arun
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n index + 48) then signWord (v2 ⟨index, hidx⟩)
      else if a = word (destination n index + 40) then signWord (v2 ⟨index, hidx⟩)
      else if a = word (destination n index + 32) then signWord (v2 ⟨index, hidx⟩)
      else if a = word (destination n index + 24) then signWord (v2 ⟨index, hidx⟩)
      else if a = word (destination n index + 16) then v2 ⟨index, hidx⟩
      else if a = word (destination n index + 8) then v1 ⟨index, hidx⟩
      else if a = word (destination n index) then v0 ⟨index, hidx⟩
      else s.getMem a := by
    rw [Amem a, S2mem a, S1mem a, S0mem a, L1mem a, L0mem a]
  have strideSame : S2f.getReg .x6 = word (24 * n) := ((S2regs .x6).trans (((S1regs .x6).trans (((S0regs .x6).trans (Lstr))))))
  have srcSame : S2f.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (3 * n * index)) :=
    ((S2regs .x10).trans (((S1regs .x10).trans (((S0regs .x10).trans (Lsrc))))))
  have limitSame : S2f.getReg .x15 = word (destination n n) := ((S2regs .x15).trans (((S1regs .x15).trans (((S0regs .x15).trans (Llim))))))
  have dne0_1 : word (destination n index) ≠ word (destination n index + 8) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_2 : word (destination n index) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_3 : word (destination n index) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_4 : word (destination n index) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_5 : word (destination n index) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_6 : word (destination n index) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_2 : word (destination n index + 8) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_3 : word (destination n index + 8) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_4 : word (destination n index + 8) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_5 : word (destination n index + 8) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_6 : word (destination n index + 8) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_3 : word (destination n index + 16) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_4 : word (destination n index + 16) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_5 : word (destination n index + 16) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_6 : word (destination n index + 16) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_4 : word (destination n index + 24) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_5 : word (destination n index + 24) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_6 : word (destination n index + 24) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_5 : word (destination n index + 32) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_6 : word (destination n index + 32) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne5_6 : word (destination n index + 40) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  refine ⟨Apc, ?_, ?_, A11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact A6.trans strideSame
  · rw [A10, srcSame, strideSame, ← BitVec.ofNat_add]
    apply congrArg word; ring
  · exact A15.trans limitSame
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inl rfl)),
      row.inputs0]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inl rfl)),
      row.inputs1]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (rfl))) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (rfl))) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (rfl))) (Or.inl rfl)),
      row.inputs2]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne0_6, if_neg dne0_5, if_neg dne0_4, if_neg dne0_3, if_neg dne0_2, if_neg dne0_1, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one6 : word (destination n i.val) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs0 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne1_6, if_neg dne1_5, if_neg dne1_4, if_neg dne1_3, if_neg dne1_2, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one6 : word (destination n i.val + 8) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 8) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 8) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 8) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 8) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 8) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs1 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne2_6, if_neg dne2_5, if_neg dne2_4, if_neg dne2_3, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one6 : word (destination n i.val + 16) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 16) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 16) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 16) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 16) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 16) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 16) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs2 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne3_6, if_neg dne3_5, if_neg dne3_4, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one6 : word (destination n i.val + 24) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 24) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 24) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 24) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 24) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 24) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 24) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs3 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne4_6, if_neg dne4_5, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one6 : word (destination n i.val + 32) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 32) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 32) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 32) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 32) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 32) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 32) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs4 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne5_6, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one6 : word (destination n i.val + 40) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 40) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 40) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 40) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 40) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 40) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 40) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs5 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one6 : word (destination n i.val + 48) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 48) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 48) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 48) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 48) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 48) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 48) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs6 i (by omega)]

private theorem copy_rows {n : Nat} {v0 v1 v2 : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (initial : AtRow n 0 v0 v1 v2 start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (14 * k) (14 * k) ∧
      AtRow n k v0 v1 v2 finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (v0 v1 v2 : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 1024)
    (enough : 14 * n + 14 ≤ fuel)
    (limb : s.getReg .x13 = word 3) (olk : s.getReg .x14 = word 7) (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i)
    (inputs1 : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = v1 i)
    (inputs2 : ∀ i : Fin n, s.getMem (word (source n i.val + 16)) = v2 i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = v0 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = v1 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 16)) = v2 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 24)) = signWord (v2 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 32)) = signWord (v2 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 40)) = signWord (v2 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 48)) = signWord (v2 i)) ∧
      result.cycles = 14 * n + 14 := by
  have D0key : s.getReg .x13 ≠ (5 : Word) := by rw [limb]; decide
  obtain ⟨D0f, D0run, D0pc, D0r10, D0r11, D0r12, D0r13, D0r14, D0r15, D0mem⟩ := disp_ne_0 pc D0key
  have D1key : D0f.getReg .x13 ≠ (4 : Word) := by rw [D0r13.trans (limb)]; decide
  obtain ⟨D1f, D1run, D1pc, D1r10, D1r11, D1r12, D1r13, D1r14, D1r15, D1mem⟩ := disp_ne_2 D0pc D1key
  have D2key : D1f.getReg .x13 = (3 : Word) := by rw [D1r13.trans (D0r13.trans (limb))]; rfl
  obtain ⟨D2f, D2run, D2pc, D2r10, D2r11, D2r12, D2r13, D2r14, D2r15, D2mem⟩ := disp_eq_4 D1pc D2key
  have D3key : D2f.getReg .x14 ≠ (8 : Word) := by rw [D2r14.trans (D1r14.trans (D0r14.trans (olk)))]; decide
  obtain ⟨D3f, D3run, D3pc, D3r10, D3r11, D3r12, D3r13, D3r14, D3r15, D3mem⟩ := disp_ne_58 D2pc D3key
  have Pcount : D3f.getReg .x12 = word n :=
    (D3r12).trans ((D2r12).trans ((D1r12).trans ((D0r12).trans (count))))
  obtain ⟨start, Prun, Ppc, P6, P10, P11, P15, Pmem⟩ :=
    seg_prologue D3pc Pcount
  have atZero : AtRow n 0 v0 v1 v2 start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · rw [Ppc, if_pos (by omega)]
    · exact P6
    · rw [P10, (D3r10).trans ((D2r10).trans ((D1r10).trans ((D0r10).trans (src))))]
      try simp
    · rw [P11, (D3r11).trans ((D2r11).trans ((D1r11).trans ((D0r11).trans (dst))))]
      try simp [destination]
    · rw [P15, (D3r15).trans ((D2r15).trans ((D1r15).trans ((D0r15).trans (limit))))]
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem, D3mem]
      exact inputs0 i
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem, D3mem]
      exact inputs1 i
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem, D3mem]
      exact inputs2 i
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1134 := by simpa using copied.pc
  let h1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let h2 := execInstrBr h1 (.ADDI .x10 .x0 0)
  have bh1 : h1.pc = 0x1138 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have bh2 : h2.pc = 0x113c := by change h1.pc + 4 = _; rw [bh1]; rfl
  have setHalt : GuardedRuns regions image finish h1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 77 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image h1 h2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image h1 78 (.base (.ADDI .x10 .x0 0)) (by decide) bh1 rfl) rfl rfl
  have steps := D0run |>.thenDo D1run |>.thenDo D2run |>.thenDo D3run |>.thenDo Prun |>.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image h2 79 (.base .ECALL) (by decide) bh2 rfl) rfl rfl
    (fuel - (14 * n + 14))
  dsimp only
  rw [show fuel = (2 + 2 + 2 + 2 + 3 + 14 * n + 1 + 1)
    + (fuel - (14 * n + 14) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs0 i i.isLt, fun i => copied.outputs1 i i.isLt, fun i => copied.outputs2 i i.isLt, fun i => copied.outputs3 i i.isLt, fun i => copied.outputs4 i i.isLt, fun i => copied.outputs5 i i.isLt, fun i => copied.outputs6 i i.isLt, by dsimp; omega⟩

theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p)
    (hlo : 445 ≤ p) (hp : p ≤ 512) (S : Nat) (enough : 14 * n + 14 ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))
    result.exit = .success ∧ riscvDimensionOutput p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 14 * n + 14 := by
  let initial := riscvDimensionInitial p image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
  have iw : inputLimbs p = 3 := inLimbs_c3 p hlo hp
  have ow : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 7 := outLimbs_c3 p hlo hp
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    unfold riscvDimensionOutputBase inputBytes destination
    rw [iw]
    ring
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have initial0 : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = signedLimb (basis i ⟨0, pos⟩) 0 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 0 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1)
        = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have initial1 : ∀ i : Fin n, initial.getMem (word (source n i.val + 8))
      = signedLimb (basis i ⟨0, pos⟩) 1 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 1 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 1 + 1)
        = source n i.val + 8 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have initial2 : ∀ i : Fin n, initial.getMem (word (source n i.val + 16))
      = signedLimb (basis i ⟨0, pos⟩) 2 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 2 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 2 + 1)
        = source n i.val + 16 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have limbKey : initial.getReg .x13 = word 3 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 3
    rw [iw]
  have olKey : initial.getReg .x14 = word 7 := by
    change BitVec.ofNat 64 (outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1) = word 7
    rw [ow]
  obtain ⟨succeeded, out0, out1, out2, out3, out4, out5, out6, cycles⟩ := execute_copy initial
    (fun i => signedLimb (basis i ⟨0, pos⟩) 0) (fun i => signedLimb (basis i ⟨0, pos⟩) 1) (fun i => signedLimb (basis i ⟨0, pos⟩) 2)
    (copyAccess pos hn hlo hp S) pos (by omega) enough limbKey olKey rfl rfl
    (congrArg word base) rfl (congrArg word limitEq) initial0 initial1 initial2
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 191 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_c3 p hp)
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 191 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 191 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo2 : -(2:Int) ^ (64 * 3 - 1) ≤ basis i ⟨0, pos⟩ := (abs_lt.mp habs).1.le
  have hhi2 : basis i ⟨0, pos⟩ < (2:Int) ^ (64 * 3 - 1) := (abs_lt.mp habs).2
  have addr0 : riscvDimensionOutputBase p n + 8 * (i.val * 7 + 0)
      = destination n i.val := by
    rw [base]; unfold destination; omega
  have addr1 : riscvDimensionOutputBase p n + 8 * (i.val * 7 + 1)
      = destination n i.val + 8 := by
    rw [base]; unfold destination; omega
  have addr2 : riscvDimensionOutputBase p n + 8 * (i.val * 7 + 2)
      = destination n i.val + 16 := by
    rw [base]; unfold destination; omega
  have addr3 : riscvDimensionOutputBase p n + 8 * (i.val * 7 + 3)
      = destination n i.val + 24 := by
    rw [base]; unfold destination; omega
  have addr4 : riscvDimensionOutputBase p n + 8 * (i.val * 7 + 4)
      = destination n i.val + 32 := by
    rw [base]; unfold destination; omega
  have addr5 : riscvDimensionOutputBase p n + 8 * (i.val * 7 + 5)
      = destination n i.val + 40 := by
    rw [base]; unfold destination; omega
  have addr6 : riscvDimensionOutputBase p n + 8 * (i.val * 7 + 6)
      = destination n i.val + 48 := by
    rw [base]; unfold destination; omega
  have key0 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 7 + 0)))
        = signedLimb (basis i ⟨0, pos⟩) 0 := by
    rw [addr0, out0 i]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 7 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, out1 i]
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 7 + 2)))
        = signedLimb (basis i ⟨0, pos⟩) 2 := by
    rw [addr2, out2 i]
  have key3 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 7 + 3)))
        = signedLimb (basis i ⟨0, pos⟩) 3 := by
    rw [addr3, out3 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 3) (j := 3) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key4 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 7 + 4)))
        = signedLimb (basis i ⟨0, pos⟩) 4 := by
    rw [addr4, out4 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 3) (j := 4) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key5 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 7 + 5)))
        = signedLimb (basis i ⟨0, pos⟩) 5 := by
    rw [addr5, out5 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 3) (j := 5) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key6 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 7 + 6)))
        = signedLimb (basis i ⟨0, pos⟩) 6 := by
    rw [addr6, out6 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 3) (j := 6) (by omega)
      hlo2 hhi2 (by omega)).symm
  simp only [riscvDimensionOutput, ow]
  rw [decodeSigned_congr 7 _ (signedLimb (basis i ⟨0, pos⟩)) (by
    intro j hj
    interval_cases j
    · exact key0
    · exact key1
    · exact key2
    · exact key3
    · exact key4
    · exact key5
    · exact key6)]
  refine decodeSigned_signedLimb (by decide) _ ?_ ?_
  · exact le_trans (by norm_num) (abs_lt.mp habs).1.le
  · exact lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)

end C3

/-! ### `513 ≤ p ≤ 700`: 3 input limb(s) per entry, 8 output limbs -/
namespace C4

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + 3 * n * row)
private def destination (n row : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + 3 * n * n) + 64 * row

private theorem row_offset {n i : Nat} (hi : i < n) :
    3 * n * i + 3 * n ≤ 3 * n * n := by
  have hstep := Nat.mul_le_mul_left (3 * n) (show i + 1 ≤ n by omega)
  rw [Nat.mul_succ] at hstep
  exact hstep

private theorem square_bound {n : Nat} (dims : n ≤ 1024) :
    3 * n * n ≤ 3 * 1024 * 1024 := Nat.mul_le_mul (by omega) dims

private theorem swap_two (n : Nat) : n * n * 3 = 3 * n * n := by ring

private theorem address_bounds {n i j : Nat} (dims : n ≤ 1024) (hi : i < n) (hj : j < n) :
    source n i + 24 ≤ destination n j ∧ destination n j + 64 ≤ MEMORY_BYTES := by
  have hrow := row_offset hi
  have hsize := square_bound dims
  have hj' : j < 1024 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem sentinel_bound {n j : Nat} (dims : n ≤ 1024) (hj : j ≤ n) :
    destination n j + 64 ≤ MEMORY_BYTES := by
  have hsize := square_bound dims
  have : j ≤ 1024 := by omega
  unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem dst_align0 (n row : Nat) : (destination n row) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align1 (n row : Nat) : (destination n row + 8) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align2 (n row : Nat) : (destination n row + 16) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align3 (n row : Nat) : (destination n row + 24) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align4 (n row : Nat) : (destination n row + 32) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align5 (n row : Nat) : (destination n row + 40) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align6 (n row : Nat) : (destination n row + 48) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align7 (n row : Nat) : (destination n row + 56) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem src_align0 (n row : Nat) : (source n row) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_align1 (n row : Nat) : (source n row + 8) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_align2 (n row : Nat) : (source n row + 16) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load0 : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  load1 : ∀ i < n, regions.permits image (word (source n i + 8)).toNat 8 false = true
  load2 : ∀ i < n, regions.permits image (word (source n i + 16)).toNat 8 false = true
  store0 : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  store1 : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true
  store2 : ∀ i < n, regions.permits image (word (destination n i + 16)).toNat 8 true = true
  store3 : ∀ i < n, regions.permits image (word (destination n i + 24)).toNat 8 true = true
  store4 : ∀ i < n, regions.permits image (word (destination n i + 32)).toNat 8 true = true
  store5 : ∀ i < n, regions.permits image (word (destination n i + 40)).toNat 8 true = true
  store6 : ∀ i < n, regions.permits image (word (destination n i + 48)).toNat 8 true = true
  store7 : ∀ i < n, regions.permits image (word (destination n i + 56)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hlo : 513 ≤ p)
    (hp : p ≤ 700) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1) := by
  have iw : inputLimbs p = 3 := inLimbs_c4 p hlo hp
  have ow : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 8 := outLimbs_c4 p hlo hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 8) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 16) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 8) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 16) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 24 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 24) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 32 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 32) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 40 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 40) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 48 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 48) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 56 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 56) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

/-- Reads land strictly below every write. -/
private theorem addr_ne {n i j a b : Nat} (dims : n ≤ 1024) (hi : i < n) (hj : j < n)
    (ha : a = source n i ∨ a = source n i + 8 ∨ a = source n i + 16)
    (hb : b = destination n j ∨ b = destination n j + 8 ∨ b = destination n j + 16 ∨ b = destination n j + 24 ∨ b = destination n j + 32 ∨ b = destination n j + 40 ∨ b = destination n j + 48 ∨ b = destination n j + 56) :
    word a ≠ word b := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact encoded_ne (by omega) (by omega) (by omega)

/-- Control and memory at the row boundary. -/
private structure AtRow (n index : Nat) (v0 v1 v2 : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x114c else 0x1188
  stride : s.getReg .x6 = word (24 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (3 * n * index))
  dst : s.getReg .x11 = word (destination n index)
  limit : s.getReg .x15 = word (destination n n)
  inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i
  inputs1 : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = v1 i
  inputs2 : ∀ i : Fin n, s.getMem (word (source n i.val + 16)) = v2 i
  outputs0 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val)) = v0 i
  outputs1 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 8)) = v1 i
  outputs2 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 16)) = v2 i
  outputs3 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 24)) = signWord (v2 i)
  outputs4 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 32)) = signWord (v2 i)
  outputs5 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 40)) = signWord (v2 i)
  outputs6 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 48)) = signWord (v2 i)
  outputs7 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 56)) = signWord (v2 i)

/-- The stride prologue: `x6 := 24 * n`. -/
private theorem seg_prologue {n : Nat} {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x1140) (count : s.getReg .x12 = word n) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x114c ∧
      f.getReg .x6 = word (24 * n) ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let q0 := execInstrBr s (.SLLI .x6 .x12 3)
  let q1 := execInstrBr q0 (.SLLI .x7 .x12 4)
  let q2 := execInstrBr q1 (.ADD .x6 .x6 .x7)
  have at0 : q0.pc = 0x1144 := by change s.pc + 4 = _; rw [hpc]; rfl
  have at1 : q1.pc = 0x1148 := by change q0.pc + 4 = _; rw [at0]; rfl
  have at2 : q2.pc = 0x114c := by change q1.pc + 4 = _; rw [at1]; rfl
  have st0 : GuardedRuns regions image s q0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 80 (.base (.SLLI .x6 .x12 3)) (by decide) hpc rfl) rfl rfl
  have st1 : GuardedRuns regions image q0 q1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image q0 81 (.base (.SLLI .x7 .x12 4)) (by decide) at0 rfl) rfl rfl
  have st2 : GuardedRuns regions image q1 q2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image q1 82 (.base (.ADD .x6 .x6 .x7)) (by decide) at1 rfl) rfl rfl
  have strideEq : q2.getReg .x6 = word (24 * n) := by
    have e : q2.getReg .x6 = s.getReg .x12 <<< 3 + s.getReg .x12 <<< 4 := rfl
    rw [e, count, shl3, shl4, ← BitVec.ofNat_add]
    apply congrArg word; omega
  exact ⟨q2, st0.thenDo st1 |>.thenDo st2, at2, strideEq, rfl, rfl, rfl, fun _ => rfl⟩

private theorem seg_load0 {n index : Nat} {w0 w1 w2 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x114c)
    (hsrc : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (3 * n * index)))
    (hm0 : s.getMem (word (source n index)) = w0)
    (hm1 : s.getMem (word (source n index + 8)) = w1)
    (hm2 : s.getMem (word (source n index + 16)) = w2) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1158 ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      f.getReg .x16 = w0 ∧
      f.getReg .x17 = w1 ∧
      f.getReg .x18 = w2 ∧
      f.getReg .x9 = s.getReg .x9 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let t1 := execInstrBr s (.LD .x16 .x10 8)
  let t2 := execInstrBr t1 (.LD .x17 .x10 16)
  let t3 := execInstrBr t2 (.LD .x18 .x10 24)

  have at1 : t1.pc = 0x1150 := by change s.pc + 4 = _; rw [hpc]; rfl
  have at2 : t2.pc = 0x1154 := by change t1.pc + 4 = _; rw [at1]; rfl
  have at3 : t3.pc = 0x1158 := by change t2.pc + 4 = _; rw [at2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have sa0 : s.getReg .x10 + 8 = word (source n index) := by
    rw [hsrc]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok0 : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [sa0]; exact access_word (by omega) (src_align0 _ _)
  have sa1 : t1.getReg .x10 + 16 = word (source n index + 8) := by
    change s.getReg .x10 + 16 = _
    rw [hsrc]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok1 : accessValid (t1.getReg .x10 + 16) 8 = true := by
    rw [sa1]; exact access_word (by omega) (src_align1 _ _)
  have sa2 : t2.getReg .x10 + 24 = word (source n index + 16) := by
    change s.getReg .x10 + 24 = _
    rw [hsrc]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok2 : accessValid (t2.getReg .x10 + 24) 8 = true := by
    rw [sa2]; exact access_word (by omega) (src_align2 _ _)
  have val0 : t1.getReg .x16 = w0 := by
    change s.getMem (s.getReg .x10 + 8) = _
    rw [sa0]
    exact hm0
  have val1 : t2.getReg .x17 = w1 := by
    change t1.getMem (t1.getReg .x10 + 16) = _
    rw [sa1]
    change s.getMem (word (source n index + 8)) = _
    exact hm1
  have val2 : t3.getReg .x18 = w2 := by
    change t2.getMem (t2.getReg .x10 + 24) = _
    rw [sa2]
    change s.getMem (word (source n index + 16)) = _
    exact hm2
  have run0 : GuardedRuns regions image s t1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 83 (.base (.LD .x16 .x10 8)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [sa0]; exact access.load0 index hidx
    change (if accessValid (s.getReg .x10 + 8) 8 then some t1 else none) = _
    rw [ok0]; rfl
  have run1 : GuardedRuns regions image t1 t2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image t1 84 (.base (.LD .x17 .x10 16)) (by decide) at1 rfl)
    · change regions.permits image (t1.getReg .x10 + 16).toNat 8 false = true
      rw [sa1]; exact access.load1 index hidx
    change (if accessValid (t1.getReg .x10 + 16) 8 then some t2 else none) = _
    rw [ok1]; rfl
  have run2 : GuardedRuns regions image t2 t3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image t2 85 (.base (.LD .x18 .x10 24)) (by decide) at2 rfl)
    · change regions.permits image (t2.getReg .x10 + 24).toNat 8 false = true
      rw [sa2]; exact access.load2 index hidx
    change (if accessValid (t2.getReg .x10 + 24) 8 then some t3 else none) = _
    rw [ok2]; rfl
  exact ⟨t3, run0 |>.thenDo run1 |>.thenDo run2, at3, rfl, rfl, rfl, rfl, val0, val1, val2, rfl, fun _ => rfl⟩

private theorem seg_load1 {n index : Nat} {wtop : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x1158)
    (hsrc : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (3 * n * index)))
    (htop : s.getReg .x18 = wtop) :
    ∃ f : State, GuardedRuns regions image s f 1 1 ∧ f.pc = 0x115c ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      f.getReg .x16 = s.getReg .x16 ∧
      f.getReg .x17 = s.getReg .x17 ∧
      f.getReg .x18 = s.getReg .x18 ∧
      f.getReg .x9 = signWord wtop ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let t1 := execInstrBr s (.SRAI .x9 .x18 63)

  have at1 : t1.pc = 0x115c := by change s.pc + 4 = _; rw [hpc]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have signed : t1.getReg .x9 = signWord wtop := by
    have reduce : t1.getReg .x9 = BitVec.sshiftRight (s.getReg .x18) 63 := rfl
    rw [reduce, htop]
  have run0 : GuardedRuns regions image s t1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 86 (.base (.SRAI .x9 .x18 63)) (by decide) hpc rfl) rfl rfl
  exact ⟨t1, run0, at1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, signed, fun _ => rfl⟩

private theorem seg_store0 {n index : Nat} {u16 u17 u18 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x115c)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr16 : s.getReg .x16 = u16)
    (hr17 : s.getReg .x17 = u17)
    (hr18 : s.getReg .x18 = u18) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1168 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 16) then u18
        else if a = word (destination n index + 8) then u17
        else if a = word (destination n index) then u16
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x16 0)
  let u2 := execInstrBr u1 (.SD .x11 .x17 8)
  let u3 := execInstrBr u2 (.SD .x11 .x18 16)

  have bt1 : u1.pc = 0x1160 := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x1164 := by change u1.pc + 4 = _; rw [bt1]; rfl
  have bt3 : u3.pc = 0x1168 := by change u2.pc + 4 = _; rw [bt2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da0 : s.getReg .x11 + 0#64 = word (destination n index) := by
    rw [BitVec.add_zero]; exact hdst
  have dok0 : accessValid (s.getReg .x11 + 0#64) 8 = true := by
    rw [da0]; exact access_word (by omega) (dst_align0 _ _)
  have da1 : u1.getReg .x11 + 8#64 = word (destination n index + 8) := by
    change s.getReg .x11 + 8#64 = _
    rw [hdst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
  have dok1 : accessValid (u1.getReg .x11 + 8#64) 8 = true := by
    rw [da1]; exact access_word (by omega) (dst_align1 _ _)
  have da2 : u2.getReg .x11 + 16#64 = word (destination n index + 16) := by
    change s.getReg .x11 + 16#64 = _
    rw [hdst]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]
  have dok2 : accessValid (u2.getReg .x11 + 16#64) 8 = true := by
    rw [da2]; exact access_word (by omega) (dst_align2 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 87 (.base (.SD .x11 .x16 0)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [da0]; exact access.store0 index hidx
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some u1 else none) = _
    rw [dok0]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 88 (.base (.SD .x11 .x17 8)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 8#64).toNat 8 true = true
      rw [da1]; exact access.store1 index hidx
    change (if accessValid (u1.getReg .x11 + 8#64) 8 then some u2 else none) = _
    rw [dok1]; rfl
  have srun2 : GuardedRuns regions image u2 u3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u2 89 (.base (.SD .x11 .x18 16)) (by decide) bt2 rfl)
    · change regions.permits image (u2.getReg .x11 + 16#64).toNat 8 true = true
      rw [da2]; exact access.store2 index hidx
    change (if accessValid (u2.getReg .x11 + 16#64) 8 then some u3 else none) = _
    rw [dok2]; rfl
  refine ⟨u3, srun0 |>.thenDo srun1 |>.thenDo srun2, bt3, fun _ => rfl, fun a => ?_⟩
  change (u2.setMem (u2.getReg .x11 + 16#64) (u2.getReg .x18)).getMem a = _
  rw [readMem_writeMem, da2, show u2.getReg .x18 = u18 from hr18]
  change (if a = word (destination n index + 16) then u18
    else (u1.setMem (u1.getReg .x11 + 8#64) (u1.getReg .x17)).getMem a) = _
  rw [readMem_writeMem, da1, show u1.getReg .x17 = u17 from hr17]
  change (if a = word (destination n index + 16) then u18
    else if a = word (destination n index + 8) then u17
    else (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x16)).getMem a) = _
  rw [BitVec.add_zero, readMem_writeMem, hdst, hr16]

private theorem seg_store1 {n index : Nat} {u9 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x1168)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr9 : s.getReg .x9 = u9) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1174 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 40) then u9
        else if a = word (destination n index + 32) then u9
        else if a = word (destination n index + 24) then u9
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x9 24)
  let u2 := execInstrBr u1 (.SD .x11 .x9 32)
  let u3 := execInstrBr u2 (.SD .x11 .x9 40)

  have bt1 : u1.pc = 0x116c := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x1170 := by change u1.pc + 4 = _; rw [bt1]; rfl
  have bt3 : u3.pc = 0x1174 := by change u2.pc + 4 = _; rw [bt2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da3 : s.getReg .x11 + 24#64 = word (destination n index + 24) := by
    rw [hdst]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]
  have dok3 : accessValid (s.getReg .x11 + 24#64) 8 = true := by
    rw [da3]; exact access_word (by omega) (dst_align3 _ _)
  have da4 : u1.getReg .x11 + 32#64 = word (destination n index + 32) := by
    change s.getReg .x11 + 32#64 = _
    rw [hdst]; change word _ + word 32 = _
    rw [← BitVec.ofNat_add]
  have dok4 : accessValid (u1.getReg .x11 + 32#64) 8 = true := by
    rw [da4]; exact access_word (by omega) (dst_align4 _ _)
  have da5 : u2.getReg .x11 + 40#64 = word (destination n index + 40) := by
    change s.getReg .x11 + 40#64 = _
    rw [hdst]; change word _ + word 40 = _
    rw [← BitVec.ofNat_add]
  have dok5 : accessValid (u2.getReg .x11 + 40#64) 8 = true := by
    rw [da5]; exact access_word (by omega) (dst_align5 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 90 (.base (.SD .x11 .x9 24)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 24#64).toNat 8 true = true
      rw [da3]; exact access.store3 index hidx
    change (if accessValid (s.getReg .x11 + 24#64) 8 then some u1 else none) = _
    rw [dok3]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 91 (.base (.SD .x11 .x9 32)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 32#64).toNat 8 true = true
      rw [da4]; exact access.store4 index hidx
    change (if accessValid (u1.getReg .x11 + 32#64) 8 then some u2 else none) = _
    rw [dok4]; rfl
  have srun2 : GuardedRuns regions image u2 u3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u2 92 (.base (.SD .x11 .x9 40)) (by decide) bt2 rfl)
    · change regions.permits image (u2.getReg .x11 + 40#64).toNat 8 true = true
      rw [da5]; exact access.store5 index hidx
    change (if accessValid (u2.getReg .x11 + 40#64) 8 then some u3 else none) = _
    rw [dok5]; rfl
  refine ⟨u3, srun0 |>.thenDo srun1 |>.thenDo srun2, bt3, fun _ => rfl, fun a => ?_⟩
  change (u2.setMem (u2.getReg .x11 + 40#64) (u2.getReg .x9)).getMem a = _
  rw [readMem_writeMem, da5, show u2.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 40) then u9
    else (u1.setMem (u1.getReg .x11 + 32#64) (u1.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da4, show u1.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 40) then u9
    else if a = word (destination n index + 32) then u9
    else (s.setMem (s.getReg .x11 + 24#64) (s.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da3, show s.getReg .x9 = u9 from hr9]

private theorem seg_store2 {n index : Nat} {u9 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x1174)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr9 : s.getReg .x9 = u9) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x117c ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 56) then u9
        else if a = word (destination n index + 48) then u9
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x9 48)
  let u2 := execInstrBr u1 (.SD .x11 .x9 56)

  have bt1 : u1.pc = 0x1178 := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x117c := by change u1.pc + 4 = _; rw [bt1]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da6 : s.getReg .x11 + 48#64 = word (destination n index + 48) := by
    rw [hdst]; change word _ + word 48 = _
    rw [← BitVec.ofNat_add]
  have dok6 : accessValid (s.getReg .x11 + 48#64) 8 = true := by
    rw [da6]; exact access_word (by omega) (dst_align6 _ _)
  have da7 : u1.getReg .x11 + 56#64 = word (destination n index + 56) := by
    change s.getReg .x11 + 56#64 = _
    rw [hdst]; change word _ + word 56 = _
    rw [← BitVec.ofNat_add]
  have dok7 : accessValid (u1.getReg .x11 + 56#64) 8 = true := by
    rw [da7]; exact access_word (by omega) (dst_align7 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 93 (.base (.SD .x11 .x9 48)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 48#64).toNat 8 true = true
      rw [da6]; exact access.store6 index hidx
    change (if accessValid (s.getReg .x11 + 48#64) 8 then some u1 else none) = _
    rw [dok6]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 94 (.base (.SD .x11 .x9 56)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 56#64).toNat 8 true = true
      rw [da7]; exact access.store7 index hidx
    change (if accessValid (u1.getReg .x11 + 56#64) 8 then some u2 else none) = _
    rw [dok7]; rfl
  refine ⟨u2, srun0 |>.thenDo srun1, bt2, fun _ => rfl, fun a => ?_⟩
  change (u1.setMem (u1.getReg .x11 + 56#64) (u1.getReg .x9)).getMem a = _
  rw [readMem_writeMem, da7, show u1.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 56) then u9
    else (s.setMem (s.getReg .x11 + 48#64) (s.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da6, show s.getReg .x9 = u9 from hr9]

/-- `add x10, x10, x6; addi x11, x11, 64; bne x11, x15, -56`. -/
private theorem seg_advance {n index : Nat} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 1024) (hidx : index < n) (hpc : s.pc = 0x117c)
    (hdst : s.getReg .x11 = word (destination n index))
    (hlim : s.getReg .x15 = word (destination n n)) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧
      f.pc = (if index + 1 < n then 0x114c else 0x1188) ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 + s.getReg .x6 ∧
      f.getReg .x11 = word (destination n (index + 1)) ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let z1 := execInstrBr s (.ADD .x10 .x10 .x6)
  let z2 := execInstrBr z1 (.ADDI .x11 .x11 64)
  let next := execInstrBr z2 (.BNE .x11 .x15 (-56))

  have az1 : z1.pc = 0x1180 := by change s.pc + 4 = _; rw [hpc]; rfl
  have az2 : z2.pc = 0x1184 := by change z1.pc + 4 = _; rw [az1]; rfl

  have advanceSrc : GuardedRuns regions image s z1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 95 (.base (.ADD .x10 .x10 .x6)) (by decide) hpc rfl) rfl rfl
  have advanceDst : GuardedRuns regions image z1 z2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image z1 96 (.base (.ADDI .x11 .x11 64)) (by decide) az1 rfl) rfl rfl
  have branch : GuardedRuns regions image z2 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image z2 97 (.base (.BNE .x11 .x15 (-56))) (by decide) az2 rfl)
    rfl rfl

  have dstNext : z2.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 64 = _
    rw [hdst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : z2.getReg .x15 = word (destination n n) := hlim

  have nextPC : next.pc = if index + 1 < n then 0x114c else 0x1188 := by
    by_cases more : index + 1 < n
    · have h1 := sentinel_bound dims (show index + 1 ≤ n by omega)
      have h2 := sentinel_bound dims (le_refl n)
      unfold MEMORY_BYTES at h1 h2
      have hne : z2.getReg .x11 ≠ z2.getReg .x15 := by
        rw [dstNext, limitSame]
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [next, execInstrBr, hne, more, MachineState.setPC, az2, signExtend13]
    · have same : index + 1 = n := by omega
      have heq : z2.getReg .x11 = z2.getReg .x15 := by
        rw [dstNext, limitSame, same]
      simp [next, execInstrBr, heq, more, MachineState.setPC, az2]
  have nextRegs (r : Reg) : next.getReg r = z2.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = z2.getMem a := by
    dsimp [next, execInstrBr]; split <;> simp

  exact ⟨next, advanceSrc.thenDo advanceDst |>.thenDo branch, nextPC,
    (nextRegs .x6).trans rfl, (nextRegs .x10).trans rfl, (nextRegs .x11).trans dstNext,
    (nextRegs .x15).trans rfl, fun a => (nextMem a).trans rfl⟩

private theorem row_step {n index : Nat} {v0 v1 v2 : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n) (row : AtRow n index v0 v1 v2 s) :
    ∃ next, GuardedRuns regions image s next 15 15 ∧ AtRow n (index + 1) v0 v1 v2 next := by
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have rpc : s.pc = 0x114c := row.pc.trans (if_pos hidx)
  obtain ⟨L0f, L0run, L0pc, L06, L010, L011, L015, L0v0, L0v1, L0v2, L0s9, L0mem⟩ :=
    seg_load0 access dims hidx rpc (row.src) (row.inputs0 ⟨index, hidx⟩) (row.inputs1 ⟨index, hidx⟩) (row.inputs2 ⟨index, hidx⟩)
  obtain ⟨L1f, L1run, L1pc, L16, L110, L111, L115, L1v0, L1v1, L1v2, L1s9, L1mem⟩ :=
    seg_load1 access dims hidx L0pc ((L010).trans (row.src)) (L0v2)
  have Ldst : L1f.getReg .x11 = word (destination n index) :=
    (L111).trans ((L011).trans (row.dst))
  have Llim : L1f.getReg .x15 = word (destination n n) :=
    (L115).trans ((L015).trans (row.limit))
  have Lstr : L1f.getReg .x6 = word (24 * n) :=
    (L16).trans ((L06).trans (row.stride))
  have Lsrc : L1f.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (3 * n * index)) :=
    (L110).trans ((L010).trans (row.src))
  have Lval0 : L1f.getReg .x16 = v0 ⟨index, hidx⟩ :=
    (L1v0).trans (L0v0)
  have Lval1 : L1f.getReg .x17 = v1 ⟨index, hidx⟩ :=
    (L1v1).trans (L0v1)
  have Lval2 : L1f.getReg .x18 = v2 ⟨index, hidx⟩ :=
    (L1v2).trans (L0v2)
  have Lsign : L1f.getReg .x9 = signWord (v2 ⟨index, hidx⟩) :=
    L1s9
  obtain ⟨S0f, S0run, S0pc, S0regs, S0mem⟩ :=
    seg_store0 access dims hidx L1pc Ldst Lval0 Lval1 Lval2
  obtain ⟨S1f, S1run, S1pc, S1regs, S1mem⟩ :=
    seg_store1 access dims hidx S0pc ((S0regs .x11).trans (Ldst)) ((S0regs .x9).trans (Lsign))
  obtain ⟨S2f, S2run, S2pc, S2regs, S2mem⟩ :=
    seg_store2 access dims hidx S1pc ((S1regs .x11).trans (((S0regs .x11).trans (Ldst)))) ((S1regs .x9).trans (((S0regs .x9).trans (Lsign))))
  obtain ⟨next, Arun, Apc, A6, A10, A11, A15, Amem⟩ :=
    seg_advance dims hidx S2pc ((S2regs .x11).trans (((S1regs .x11).trans (((S0regs .x11).trans (Ldst)))))) ((S2regs .x15).trans (((S1regs .x15).trans (((S0regs .x15).trans (Llim))))))
  refine ⟨next, ?_, ?_⟩
  · exact L0run |>.thenDo L1run |>.thenDo S0run |>.thenDo S1run |>.thenDo S2run |>.thenDo Arun
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n index + 56) then signWord (v2 ⟨index, hidx⟩)
      else if a = word (destination n index + 48) then signWord (v2 ⟨index, hidx⟩)
      else if a = word (destination n index + 40) then signWord (v2 ⟨index, hidx⟩)
      else if a = word (destination n index + 32) then signWord (v2 ⟨index, hidx⟩)
      else if a = word (destination n index + 24) then signWord (v2 ⟨index, hidx⟩)
      else if a = word (destination n index + 16) then v2 ⟨index, hidx⟩
      else if a = word (destination n index + 8) then v1 ⟨index, hidx⟩
      else if a = word (destination n index) then v0 ⟨index, hidx⟩
      else s.getMem a := by
    rw [Amem a, S2mem a, S1mem a, S0mem a, L1mem a, L0mem a]
  have strideSame : S2f.getReg .x6 = word (24 * n) := ((S2regs .x6).trans (((S1regs .x6).trans (((S0regs .x6).trans (Lstr))))))
  have srcSame : S2f.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (3 * n * index)) :=
    ((S2regs .x10).trans (((S1regs .x10).trans (((S0regs .x10).trans (Lsrc))))))
  have limitSame : S2f.getReg .x15 = word (destination n n) := ((S2regs .x15).trans (((S1regs .x15).trans (((S0regs .x15).trans (Llim))))))
  have dne0_1 : word (destination n index) ≠ word (destination n index + 8) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_2 : word (destination n index) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_3 : word (destination n index) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_4 : word (destination n index) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_5 : word (destination n index) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_6 : word (destination n index) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_7 : word (destination n index) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_2 : word (destination n index + 8) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_3 : word (destination n index + 8) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_4 : word (destination n index + 8) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_5 : word (destination n index + 8) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_6 : word (destination n index + 8) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_7 : word (destination n index + 8) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_3 : word (destination n index + 16) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_4 : word (destination n index + 16) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_5 : word (destination n index + 16) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_6 : word (destination n index + 16) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_7 : word (destination n index + 16) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_4 : word (destination n index + 24) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_5 : word (destination n index + 24) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_6 : word (destination n index + 24) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_7 : word (destination n index + 24) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_5 : word (destination n index + 32) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_6 : word (destination n index + 32) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_7 : word (destination n index + 32) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne5_6 : word (destination n index + 40) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne5_7 : word (destination n index + 40) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne6_7 : word (destination n index + 48) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  refine ⟨Apc, ?_, ?_, A11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact A6.trans strideSame
  · rw [A10, srcSame, strideSame, ← BitVec.ofNat_add]
    apply congrArg word; ring
  · exact A15.trans limitSame
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inl rfl)),
      row.inputs0]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inl rfl)),
      row.inputs1]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (rfl))) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (rfl))) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (rfl))) (Or.inl rfl)),
      row.inputs2]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne0_7, if_neg dne0_6, if_neg dne0_5, if_neg dne0_4, if_neg dne0_3, if_neg dne0_2, if_neg dne0_1, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one7 : word (destination n i.val) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs0 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne1_7, if_neg dne1_6, if_neg dne1_5, if_neg dne1_4, if_neg dne1_3, if_neg dne1_2, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one7 : word (destination n i.val + 8) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 8) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 8) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 8) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 8) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 8) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 8) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs1 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne2_7, if_neg dne2_6, if_neg dne2_5, if_neg dne2_4, if_neg dne2_3, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one7 : word (destination n i.val + 16) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 16) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 16) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 16) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 16) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 16) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 16) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 16) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs2 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne3_7, if_neg dne3_6, if_neg dne3_5, if_neg dne3_4, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one7 : word (destination n i.val + 24) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 24) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 24) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 24) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 24) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 24) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 24) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 24) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs3 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne4_7, if_neg dne4_6, if_neg dne4_5, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one7 : word (destination n i.val + 32) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 32) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 32) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 32) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 32) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 32) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 32) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 32) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs4 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne5_7, if_neg dne5_6, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one7 : word (destination n i.val + 40) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 40) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 40) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 40) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 40) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 40) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 40) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 40) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs5 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne6_7, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one7 : word (destination n i.val + 48) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 48) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 48) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 48) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 48) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 48) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 48) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 48) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs6 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one7 : word (destination n i.val + 56) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 56) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 56) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 56) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 56) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 56) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 56) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 56) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs7 i (by omega)]

private theorem copy_rows {n : Nat} {v0 v1 v2 : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (initial : AtRow n 0 v0 v1 v2 start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (15 * k) (15 * k) ∧
      AtRow n k v0 v1 v2 finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (v0 v1 v2 : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 1024)
    (enough : 15 * n + 14 ≤ fuel)
    (limb : s.getReg .x13 = word 3) (olk : s.getReg .x14 = word 8) (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i)
    (inputs1 : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = v1 i)
    (inputs2 : ∀ i : Fin n, s.getMem (word (source n i.val + 16)) = v2 i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = v0 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = v1 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 16)) = v2 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 24)) = signWord (v2 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 32)) = signWord (v2 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 40)) = signWord (v2 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 48)) = signWord (v2 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 56)) = signWord (v2 i)) ∧
      result.cycles = 15 * n + 14 := by
  have D0key : s.getReg .x13 ≠ (5 : Word) := by rw [limb]; decide
  obtain ⟨D0f, D0run, D0pc, D0r10, D0r11, D0r12, D0r13, D0r14, D0r15, D0mem⟩ := disp_ne_0 pc D0key
  have D1key : D0f.getReg .x13 ≠ (4 : Word) := by rw [D0r13.trans (limb)]; decide
  obtain ⟨D1f, D1run, D1pc, D1r10, D1r11, D1r12, D1r13, D1r14, D1r15, D1mem⟩ := disp_ne_2 D0pc D1key
  have D2key : D1f.getReg .x13 = (3 : Word) := by rw [D1r13.trans (D0r13.trans (limb))]; rfl
  obtain ⟨D2f, D2run, D2pc, D2r10, D2r11, D2r12, D2r13, D2r14, D2r15, D2mem⟩ := disp_eq_4 D1pc D2key
  have D3key : D2f.getReg .x14 = (8 : Word) := by rw [D2r14.trans (D1r14.trans (D0r14.trans (olk)))]; rfl
  obtain ⟨D3f, D3run, D3pc, D3r10, D3r11, D3r12, D3r13, D3r14, D3r15, D3mem⟩ := disp_eq_58 D2pc D3key
  have Pcount : D3f.getReg .x12 = word n :=
    (D3r12).trans ((D2r12).trans ((D1r12).trans ((D0r12).trans (count))))
  obtain ⟨start, Prun, Ppc, P6, P10, P11, P15, Pmem⟩ :=
    seg_prologue D3pc Pcount
  have atZero : AtRow n 0 v0 v1 v2 start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · rw [Ppc, if_pos (by omega)]
    · exact P6
    · rw [P10, (D3r10).trans ((D2r10).trans ((D1r10).trans ((D0r10).trans (src))))]
      try simp
    · rw [P11, (D3r11).trans ((D2r11).trans ((D1r11).trans ((D0r11).trans (dst))))]
      try simp [destination]
    · rw [P15, (D3r15).trans ((D2r15).trans ((D1r15).trans ((D0r15).trans (limit))))]
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem, D3mem]
      exact inputs0 i
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem, D3mem]
      exact inputs1 i
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem, D3mem]
      exact inputs2 i
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1188 := by simpa using copied.pc
  let h1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let h2 := execInstrBr h1 (.ADDI .x10 .x0 0)
  have bh1 : h1.pc = 0x118c := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have bh2 : h2.pc = 0x1190 := by change h1.pc + 4 = _; rw [bh1]; rfl
  have setHalt : GuardedRuns regions image finish h1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 98 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image h1 h2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image h1 99 (.base (.ADDI .x10 .x0 0)) (by decide) bh1 rfl) rfl rfl
  have steps := D0run |>.thenDo D1run |>.thenDo D2run |>.thenDo D3run |>.thenDo Prun |>.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image h2 100 (.base .ECALL) (by decide) bh2 rfl) rfl rfl
    (fuel - (15 * n + 14))
  dsimp only
  rw [show fuel = (2 + 2 + 2 + 2 + 3 + 15 * n + 1 + 1)
    + (fuel - (15 * n + 14) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs0 i i.isLt, fun i => copied.outputs1 i i.isLt, fun i => copied.outputs2 i i.isLt, fun i => copied.outputs3 i i.isLt, fun i => copied.outputs4 i i.isLt, fun i => copied.outputs5 i i.isLt, fun i => copied.outputs6 i i.isLt, fun i => copied.outputs7 i i.isLt, by dsimp; omega⟩

theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p)
    (hlo : 513 ≤ p) (hp : p ≤ 700) (S : Nat) (enough : 15 * n + 14 ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))
    result.exit = .success ∧ riscvDimensionOutput p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 15 * n + 14 := by
  let initial := riscvDimensionInitial p image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
  have iw : inputLimbs p = 3 := inLimbs_c4 p hlo hp
  have ow : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 8 := outLimbs_c4 p hlo hp
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    unfold riscvDimensionOutputBase inputBytes destination
    rw [iw]
    ring
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have initial0 : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = signedLimb (basis i ⟨0, pos⟩) 0 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 0 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1)
        = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have initial1 : ∀ i : Fin n, initial.getMem (word (source n i.val + 8))
      = signedLimb (basis i ⟨0, pos⟩) 1 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 1 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 1 + 1)
        = source n i.val + 8 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have initial2 : ∀ i : Fin n, initial.getMem (word (source n i.val + 16))
      = signedLimb (basis i ⟨0, pos⟩) 2 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 2 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 2 + 1)
        = source n i.val + 16 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have limbKey : initial.getReg .x13 = word 3 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 3
    rw [iw]
  have olKey : initial.getReg .x14 = word 8 := by
    change BitVec.ofNat 64 (outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1) = word 8
    rw [ow]
  obtain ⟨succeeded, out0, out1, out2, out3, out4, out5, out6, out7, cycles⟩ := execute_copy initial
    (fun i => signedLimb (basis i ⟨0, pos⟩) 0) (fun i => signedLimb (basis i ⟨0, pos⟩) 1) (fun i => signedLimb (basis i ⟨0, pos⟩) 2)
    (copyAccess pos hn hlo hp S) pos (by omega) enough limbKey olKey rfl rfl
    (congrArg word base) rfl (congrArg word limitEq) initial0 initial1 initial2
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 191 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_c4 p hp)
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 191 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 191 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo2 : -(2:Int) ^ (64 * 3 - 1) ≤ basis i ⟨0, pos⟩ := (abs_lt.mp habs).1.le
  have hhi2 : basis i ⟨0, pos⟩ < (2:Int) ^ (64 * 3 - 1) := (abs_lt.mp habs).2
  have addr0 : riscvDimensionOutputBase p n + 8 * (i.val * 8 + 0)
      = destination n i.val := by
    rw [base]; unfold destination; omega
  have addr1 : riscvDimensionOutputBase p n + 8 * (i.val * 8 + 1)
      = destination n i.val + 8 := by
    rw [base]; unfold destination; omega
  have addr2 : riscvDimensionOutputBase p n + 8 * (i.val * 8 + 2)
      = destination n i.val + 16 := by
    rw [base]; unfold destination; omega
  have addr3 : riscvDimensionOutputBase p n + 8 * (i.val * 8 + 3)
      = destination n i.val + 24 := by
    rw [base]; unfold destination; omega
  have addr4 : riscvDimensionOutputBase p n + 8 * (i.val * 8 + 4)
      = destination n i.val + 32 := by
    rw [base]; unfold destination; omega
  have addr5 : riscvDimensionOutputBase p n + 8 * (i.val * 8 + 5)
      = destination n i.val + 40 := by
    rw [base]; unfold destination; omega
  have addr6 : riscvDimensionOutputBase p n + 8 * (i.val * 8 + 6)
      = destination n i.val + 48 := by
    rw [base]; unfold destination; omega
  have addr7 : riscvDimensionOutputBase p n + 8 * (i.val * 8 + 7)
      = destination n i.val + 56 := by
    rw [base]; unfold destination; omega
  have key0 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 8 + 0)))
        = signedLimb (basis i ⟨0, pos⟩) 0 := by
    rw [addr0, out0 i]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 8 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, out1 i]
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 8 + 2)))
        = signedLimb (basis i ⟨0, pos⟩) 2 := by
    rw [addr2, out2 i]
  have key3 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 8 + 3)))
        = signedLimb (basis i ⟨0, pos⟩) 3 := by
    rw [addr3, out3 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 3) (j := 3) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key4 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 8 + 4)))
        = signedLimb (basis i ⟨0, pos⟩) 4 := by
    rw [addr4, out4 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 3) (j := 4) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key5 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 8 + 5)))
        = signedLimb (basis i ⟨0, pos⟩) 5 := by
    rw [addr5, out5 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 3) (j := 5) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key6 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 8 + 6)))
        = signedLimb (basis i ⟨0, pos⟩) 6 := by
    rw [addr6, out6 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 3) (j := 6) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key7 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 8 + 7)))
        = signedLimb (basis i ⟨0, pos⟩) 7 := by
    rw [addr7, out7 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 3) (j := 7) (by omega)
      hlo2 hhi2 (by omega)).symm
  simp only [riscvDimensionOutput, ow]
  rw [decodeSigned_congr 8 _ (signedLimb (basis i ⟨0, pos⟩)) (by
    intro j hj
    interval_cases j
    · exact key0
    · exact key1
    · exact key2
    · exact key3
    · exact key4
    · exact key5
    · exact key6
    · exact key7)]
  refine decodeSigned_signedLimb (by decide) _ ?_ ?_
  · exact le_trans (by norm_num) (abs_lt.mp habs).1.le
  · exact lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)

end C4

/-! ### `701 ≤ p ≤ 768`: 4 input limb(s) per entry, 8 output limbs -/
namespace C5

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + 4 * n * row)
private def destination (n row : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + 4 * n * n) + 64 * row

private theorem row_offset {n i : Nat} (hi : i < n) :
    4 * n * i + 4 * n ≤ 4 * n * n := by
  have hstep := Nat.mul_le_mul_left (4 * n) (show i + 1 ≤ n by omega)
  rw [Nat.mul_succ] at hstep
  exact hstep

private theorem square_bound {n : Nat} (dims : n ≤ 1024) :
    4 * n * n ≤ 4 * 1024 * 1024 := Nat.mul_le_mul (by omega) dims

private theorem swap_two (n : Nat) : n * n * 4 = 4 * n * n := by ring

private theorem address_bounds {n i j : Nat} (dims : n ≤ 1024) (hi : i < n) (hj : j < n) :
    source n i + 32 ≤ destination n j ∧ destination n j + 64 ≤ MEMORY_BYTES := by
  have hrow := row_offset hi
  have hsize := square_bound dims
  have hj' : j < 1024 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem sentinel_bound {n j : Nat} (dims : n ≤ 1024) (hj : j ≤ n) :
    destination n j + 64 ≤ MEMORY_BYTES := by
  have hsize := square_bound dims
  have : j ≤ 1024 := by omega
  unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem dst_align0 (n row : Nat) : (destination n row) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align1 (n row : Nat) : (destination n row + 8) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align2 (n row : Nat) : (destination n row + 16) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align3 (n row : Nat) : (destination n row + 24) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align4 (n row : Nat) : (destination n row + 32) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align5 (n row : Nat) : (destination n row + 40) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align6 (n row : Nat) : (destination n row + 48) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align7 (n row : Nat) : (destination n row + 56) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem src_align0 (n row : Nat) : (source n row) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_align1 (n row : Nat) : (source n row + 8) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_align2 (n row : Nat) : (source n row + 16) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_align3 (n row : Nat) : (source n row + 24) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load0 : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  load1 : ∀ i < n, regions.permits image (word (source n i + 8)).toNat 8 false = true
  load2 : ∀ i < n, regions.permits image (word (source n i + 16)).toNat 8 false = true
  load3 : ∀ i < n, regions.permits image (word (source n i + 24)).toNat 8 false = true
  store0 : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  store1 : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true
  store2 : ∀ i < n, regions.permits image (word (destination n i + 16)).toNat 8 true = true
  store3 : ∀ i < n, regions.permits image (word (destination n i + 24)).toNat 8 true = true
  store4 : ∀ i < n, regions.permits image (word (destination n i + 32)).toNat 8 true = true
  store5 : ∀ i < n, regions.permits image (word (destination n i + 40)).toNat 8 true = true
  store6 : ∀ i < n, regions.permits image (word (destination n i + 48)).toNat 8 true = true
  store7 : ∀ i < n, regions.permits image (word (destination n i + 56)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hlo : 701 ≤ p)
    (hp : p ≤ 768) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1) := by
  have iw : inputLimbs p = 4 := inLimbs_c5 p hlo hp
  have ow : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 8 := outLimbs_c5 p hlo hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 8) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 16) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 24 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 24) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 8) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 16) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 24 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 24) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 32 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 32) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 40 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 40) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 48 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 48) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 56 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 56) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

/-- Reads land strictly below every write. -/
private theorem addr_ne {n i j a b : Nat} (dims : n ≤ 1024) (hi : i < n) (hj : j < n)
    (ha : a = source n i ∨ a = source n i + 8 ∨ a = source n i + 16 ∨ a = source n i + 24)
    (hb : b = destination n j ∨ b = destination n j + 8 ∨ b = destination n j + 16 ∨ b = destination n j + 24 ∨ b = destination n j + 32 ∨ b = destination n j + 40 ∨ b = destination n j + 48 ∨ b = destination n j + 56) :
    word a ≠ word b := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact encoded_ne (by omega) (by omega) (by omega)

/-- Control and memory at the row boundary. -/
private structure AtRow (n index : Nat) (v0 v1 v2 v3 : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x11a0 else 0x11e0
  stride : s.getReg .x6 = word (32 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (4 * n * index))
  dst : s.getReg .x11 = word (destination n index)
  limit : s.getReg .x15 = word (destination n n)
  inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i
  inputs1 : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = v1 i
  inputs2 : ∀ i : Fin n, s.getMem (word (source n i.val + 16)) = v2 i
  inputs3 : ∀ i : Fin n, s.getMem (word (source n i.val + 24)) = v3 i
  outputs0 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val)) = v0 i
  outputs1 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 8)) = v1 i
  outputs2 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 16)) = v2 i
  outputs3 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 24)) = v3 i
  outputs4 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 32)) = signWord (v3 i)
  outputs5 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 40)) = signWord (v3 i)
  outputs6 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 48)) = signWord (v3 i)
  outputs7 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 56)) = signWord (v3 i)

/-- The stride prologue: `x6 := 32 * n`. -/
private theorem seg_prologue {n : Nat} {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x119c) (count : s.getReg .x12 = word n) :
    ∃ f : State, GuardedRuns regions image s f 1 1 ∧ f.pc = 0x11a0 ∧
      f.getReg .x6 = word (32 * n) ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let q0 := execInstrBr s (.SLLI .x6 .x12 5)
  have at0 : q0.pc = 0x11a0 := by change s.pc + 4 = _; rw [hpc]; rfl
  have st0 : GuardedRuns regions image s q0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 103 (.base (.SLLI .x6 .x12 5)) (by decide) hpc rfl) rfl rfl
  have strideEq : q0.getReg .x6 = word (32 * n) := by
    have e : q0.getReg .x6 = s.getReg .x12 <<< 5 := rfl
    rw [e, count, shl5]
  exact ⟨q0, st0, at0, strideEq, rfl, rfl, rfl, fun _ => rfl⟩

private theorem seg_load0 {n index : Nat} {w0 w1 w2 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x11a0)
    (hsrc : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (4 * n * index)))
    (hm0 : s.getMem (word (source n index)) = w0)
    (hm1 : s.getMem (word (source n index + 8)) = w1)
    (hm2 : s.getMem (word (source n index + 16)) = w2) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x11ac ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      f.getReg .x16 = w0 ∧
      f.getReg .x17 = w1 ∧
      f.getReg .x18 = w2 ∧
      f.getReg .x19 = s.getReg .x19 ∧
      f.getReg .x9 = s.getReg .x9 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let t1 := execInstrBr s (.LD .x16 .x10 8)
  let t2 := execInstrBr t1 (.LD .x17 .x10 16)
  let t3 := execInstrBr t2 (.LD .x18 .x10 24)

  have at1 : t1.pc = 0x11a4 := by change s.pc + 4 = _; rw [hpc]; rfl
  have at2 : t2.pc = 0x11a8 := by change t1.pc + 4 = _; rw [at1]; rfl
  have at3 : t3.pc = 0x11ac := by change t2.pc + 4 = _; rw [at2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have sa0 : s.getReg .x10 + 8 = word (source n index) := by
    rw [hsrc]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok0 : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [sa0]; exact access_word (by omega) (src_align0 _ _)
  have sa1 : t1.getReg .x10 + 16 = word (source n index + 8) := by
    change s.getReg .x10 + 16 = _
    rw [hsrc]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok1 : accessValid (t1.getReg .x10 + 16) 8 = true := by
    rw [sa1]; exact access_word (by omega) (src_align1 _ _)
  have sa2 : t2.getReg .x10 + 24 = word (source n index + 16) := by
    change s.getReg .x10 + 24 = _
    rw [hsrc]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok2 : accessValid (t2.getReg .x10 + 24) 8 = true := by
    rw [sa2]; exact access_word (by omega) (src_align2 _ _)
  have val0 : t1.getReg .x16 = w0 := by
    change s.getMem (s.getReg .x10 + 8) = _
    rw [sa0]
    exact hm0
  have val1 : t2.getReg .x17 = w1 := by
    change t1.getMem (t1.getReg .x10 + 16) = _
    rw [sa1]
    change s.getMem (word (source n index + 8)) = _
    exact hm1
  have val2 : t3.getReg .x18 = w2 := by
    change t2.getMem (t2.getReg .x10 + 24) = _
    rw [sa2]
    change s.getMem (word (source n index + 16)) = _
    exact hm2
  have run0 : GuardedRuns regions image s t1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 104 (.base (.LD .x16 .x10 8)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [sa0]; exact access.load0 index hidx
    change (if accessValid (s.getReg .x10 + 8) 8 then some t1 else none) = _
    rw [ok0]; rfl
  have run1 : GuardedRuns regions image t1 t2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image t1 105 (.base (.LD .x17 .x10 16)) (by decide) at1 rfl)
    · change regions.permits image (t1.getReg .x10 + 16).toNat 8 false = true
      rw [sa1]; exact access.load1 index hidx
    change (if accessValid (t1.getReg .x10 + 16) 8 then some t2 else none) = _
    rw [ok1]; rfl
  have run2 : GuardedRuns regions image t2 t3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image t2 106 (.base (.LD .x18 .x10 24)) (by decide) at2 rfl)
    · change regions.permits image (t2.getReg .x10 + 24).toNat 8 false = true
      rw [sa2]; exact access.load2 index hidx
    change (if accessValid (t2.getReg .x10 + 24) 8 then some t3 else none) = _
    rw [ok2]; rfl
  exact ⟨t3, run0 |>.thenDo run1 |>.thenDo run2, at3, rfl, rfl, rfl, rfl, val0, val1, val2, rfl, rfl, fun _ => rfl⟩

private theorem seg_load1 {n index : Nat} {w3 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x11ac)
    (hsrc : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (4 * n * index)))
    (hm3 : s.getMem (word (source n index + 24)) = w3) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x11b4 ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      f.getReg .x16 = s.getReg .x16 ∧
      f.getReg .x17 = s.getReg .x17 ∧
      f.getReg .x18 = s.getReg .x18 ∧
      f.getReg .x19 = w3 ∧
      f.getReg .x9 = signWord w3 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let t1 := execInstrBr s (.LD .x19 .x10 32)
  let t2 := execInstrBr t1 (.SRAI .x9 .x19 63)

  have at1 : t1.pc = 0x11b0 := by change s.pc + 4 = _; rw [hpc]; rfl
  have at2 : t2.pc = 0x11b4 := by change t1.pc + 4 = _; rw [at1]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have sa3 : s.getReg .x10 + 32 = word (source n index + 24) := by
    rw [hsrc]; change word _ + word 32 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok3 : accessValid (s.getReg .x10 + 32) 8 = true := by
    rw [sa3]; exact access_word (by omega) (src_align3 _ _)
  have val3 : t1.getReg .x19 = w3 := by
    change s.getMem (s.getReg .x10 + 32) = _
    rw [sa3]
    exact hm3
  have signed : t2.getReg .x9 = signWord w3 := by
    have reduce : t2.getReg .x9 = BitVec.sshiftRight (t1.getReg .x19) 63 := rfl
    rw [reduce, val3]
  have run0 : GuardedRuns regions image s t1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 107 (.base (.LD .x19 .x10 32)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x10 + 32).toNat 8 false = true
      rw [sa3]; exact access.load3 index hidx
    change (if accessValid (s.getReg .x10 + 32) 8 then some t1 else none) = _
    rw [ok3]; rfl
  have run1 : GuardedRuns regions image t1 t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t1 108 (.base (.SRAI .x9 .x19 63)) (by decide) at1 rfl) rfl rfl
  exact ⟨t2, run0 |>.thenDo run1, at2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, val3, signed, fun _ => rfl⟩

private theorem seg_store0 {n index : Nat} {u16 u17 u18 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x11b4)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr16 : s.getReg .x16 = u16)
    (hr17 : s.getReg .x17 = u17)
    (hr18 : s.getReg .x18 = u18) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x11c0 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 16) then u18
        else if a = word (destination n index + 8) then u17
        else if a = word (destination n index) then u16
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x16 0)
  let u2 := execInstrBr u1 (.SD .x11 .x17 8)
  let u3 := execInstrBr u2 (.SD .x11 .x18 16)

  have bt1 : u1.pc = 0x11b8 := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x11bc := by change u1.pc + 4 = _; rw [bt1]; rfl
  have bt3 : u3.pc = 0x11c0 := by change u2.pc + 4 = _; rw [bt2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da0 : s.getReg .x11 + 0#64 = word (destination n index) := by
    rw [BitVec.add_zero]; exact hdst
  have dok0 : accessValid (s.getReg .x11 + 0#64) 8 = true := by
    rw [da0]; exact access_word (by omega) (dst_align0 _ _)
  have da1 : u1.getReg .x11 + 8#64 = word (destination n index + 8) := by
    change s.getReg .x11 + 8#64 = _
    rw [hdst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
  have dok1 : accessValid (u1.getReg .x11 + 8#64) 8 = true := by
    rw [da1]; exact access_word (by omega) (dst_align1 _ _)
  have da2 : u2.getReg .x11 + 16#64 = word (destination n index + 16) := by
    change s.getReg .x11 + 16#64 = _
    rw [hdst]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]
  have dok2 : accessValid (u2.getReg .x11 + 16#64) 8 = true := by
    rw [da2]; exact access_word (by omega) (dst_align2 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 109 (.base (.SD .x11 .x16 0)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [da0]; exact access.store0 index hidx
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some u1 else none) = _
    rw [dok0]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 110 (.base (.SD .x11 .x17 8)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 8#64).toNat 8 true = true
      rw [da1]; exact access.store1 index hidx
    change (if accessValid (u1.getReg .x11 + 8#64) 8 then some u2 else none) = _
    rw [dok1]; rfl
  have srun2 : GuardedRuns regions image u2 u3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u2 111 (.base (.SD .x11 .x18 16)) (by decide) bt2 rfl)
    · change regions.permits image (u2.getReg .x11 + 16#64).toNat 8 true = true
      rw [da2]; exact access.store2 index hidx
    change (if accessValid (u2.getReg .x11 + 16#64) 8 then some u3 else none) = _
    rw [dok2]; rfl
  refine ⟨u3, srun0 |>.thenDo srun1 |>.thenDo srun2, bt3, fun _ => rfl, fun a => ?_⟩
  change (u2.setMem (u2.getReg .x11 + 16#64) (u2.getReg .x18)).getMem a = _
  rw [readMem_writeMem, da2, show u2.getReg .x18 = u18 from hr18]
  change (if a = word (destination n index + 16) then u18
    else (u1.setMem (u1.getReg .x11 + 8#64) (u1.getReg .x17)).getMem a) = _
  rw [readMem_writeMem, da1, show u1.getReg .x17 = u17 from hr17]
  change (if a = word (destination n index + 16) then u18
    else if a = word (destination n index + 8) then u17
    else (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x16)).getMem a) = _
  rw [BitVec.add_zero, readMem_writeMem, hdst, hr16]

private theorem seg_store1 {n index : Nat} {u19 u9 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x11c0)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr19 : s.getReg .x19 = u19)
    (hr9 : s.getReg .x9 = u9) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x11cc ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 40) then u9
        else if a = word (destination n index + 32) then u9
        else if a = word (destination n index + 24) then u19
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x19 24)
  let u2 := execInstrBr u1 (.SD .x11 .x9 32)
  let u3 := execInstrBr u2 (.SD .x11 .x9 40)

  have bt1 : u1.pc = 0x11c4 := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x11c8 := by change u1.pc + 4 = _; rw [bt1]; rfl
  have bt3 : u3.pc = 0x11cc := by change u2.pc + 4 = _; rw [bt2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da3 : s.getReg .x11 + 24#64 = word (destination n index + 24) := by
    rw [hdst]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]
  have dok3 : accessValid (s.getReg .x11 + 24#64) 8 = true := by
    rw [da3]; exact access_word (by omega) (dst_align3 _ _)
  have da4 : u1.getReg .x11 + 32#64 = word (destination n index + 32) := by
    change s.getReg .x11 + 32#64 = _
    rw [hdst]; change word _ + word 32 = _
    rw [← BitVec.ofNat_add]
  have dok4 : accessValid (u1.getReg .x11 + 32#64) 8 = true := by
    rw [da4]; exact access_word (by omega) (dst_align4 _ _)
  have da5 : u2.getReg .x11 + 40#64 = word (destination n index + 40) := by
    change s.getReg .x11 + 40#64 = _
    rw [hdst]; change word _ + word 40 = _
    rw [← BitVec.ofNat_add]
  have dok5 : accessValid (u2.getReg .x11 + 40#64) 8 = true := by
    rw [da5]; exact access_word (by omega) (dst_align5 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 112 (.base (.SD .x11 .x19 24)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 24#64).toNat 8 true = true
      rw [da3]; exact access.store3 index hidx
    change (if accessValid (s.getReg .x11 + 24#64) 8 then some u1 else none) = _
    rw [dok3]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 113 (.base (.SD .x11 .x9 32)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 32#64).toNat 8 true = true
      rw [da4]; exact access.store4 index hidx
    change (if accessValid (u1.getReg .x11 + 32#64) 8 then some u2 else none) = _
    rw [dok4]; rfl
  have srun2 : GuardedRuns regions image u2 u3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u2 114 (.base (.SD .x11 .x9 40)) (by decide) bt2 rfl)
    · change regions.permits image (u2.getReg .x11 + 40#64).toNat 8 true = true
      rw [da5]; exact access.store5 index hidx
    change (if accessValid (u2.getReg .x11 + 40#64) 8 then some u3 else none) = _
    rw [dok5]; rfl
  refine ⟨u3, srun0 |>.thenDo srun1 |>.thenDo srun2, bt3, fun _ => rfl, fun a => ?_⟩
  change (u2.setMem (u2.getReg .x11 + 40#64) (u2.getReg .x9)).getMem a = _
  rw [readMem_writeMem, da5, show u2.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 40) then u9
    else (u1.setMem (u1.getReg .x11 + 32#64) (u1.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da4, show u1.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 40) then u9
    else if a = word (destination n index + 32) then u9
    else (s.setMem (s.getReg .x11 + 24#64) (s.getReg .x19)).getMem a) = _
  rw [readMem_writeMem, da3, show s.getReg .x19 = u19 from hr19]

private theorem seg_store2 {n index : Nat} {u9 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x11cc)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr9 : s.getReg .x9 = u9) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x11d4 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 56) then u9
        else if a = word (destination n index + 48) then u9
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x9 48)
  let u2 := execInstrBr u1 (.SD .x11 .x9 56)

  have bt1 : u1.pc = 0x11d0 := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x11d4 := by change u1.pc + 4 = _; rw [bt1]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da6 : s.getReg .x11 + 48#64 = word (destination n index + 48) := by
    rw [hdst]; change word _ + word 48 = _
    rw [← BitVec.ofNat_add]
  have dok6 : accessValid (s.getReg .x11 + 48#64) 8 = true := by
    rw [da6]; exact access_word (by omega) (dst_align6 _ _)
  have da7 : u1.getReg .x11 + 56#64 = word (destination n index + 56) := by
    change s.getReg .x11 + 56#64 = _
    rw [hdst]; change word _ + word 56 = _
    rw [← BitVec.ofNat_add]
  have dok7 : accessValid (u1.getReg .x11 + 56#64) 8 = true := by
    rw [da7]; exact access_word (by omega) (dst_align7 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 115 (.base (.SD .x11 .x9 48)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 48#64).toNat 8 true = true
      rw [da6]; exact access.store6 index hidx
    change (if accessValid (s.getReg .x11 + 48#64) 8 then some u1 else none) = _
    rw [dok6]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 116 (.base (.SD .x11 .x9 56)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 56#64).toNat 8 true = true
      rw [da7]; exact access.store7 index hidx
    change (if accessValid (u1.getReg .x11 + 56#64) 8 then some u2 else none) = _
    rw [dok7]; rfl
  refine ⟨u2, srun0 |>.thenDo srun1, bt2, fun _ => rfl, fun a => ?_⟩
  change (u1.setMem (u1.getReg .x11 + 56#64) (u1.getReg .x9)).getMem a = _
  rw [readMem_writeMem, da7, show u1.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 56) then u9
    else (s.setMem (s.getReg .x11 + 48#64) (s.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da6, show s.getReg .x9 = u9 from hr9]

/-- `add x10, x10, x6; addi x11, x11, 64; bne x11, x15, -60`. -/
private theorem seg_advance {n index : Nat} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 1024) (hidx : index < n) (hpc : s.pc = 0x11d4)
    (hdst : s.getReg .x11 = word (destination n index))
    (hlim : s.getReg .x15 = word (destination n n)) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧
      f.pc = (if index + 1 < n then 0x11a0 else 0x11e0) ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 + s.getReg .x6 ∧
      f.getReg .x11 = word (destination n (index + 1)) ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let z1 := execInstrBr s (.ADD .x10 .x10 .x6)
  let z2 := execInstrBr z1 (.ADDI .x11 .x11 64)
  let next := execInstrBr z2 (.BNE .x11 .x15 (-60))

  have az1 : z1.pc = 0x11d8 := by change s.pc + 4 = _; rw [hpc]; rfl
  have az2 : z2.pc = 0x11dc := by change z1.pc + 4 = _; rw [az1]; rfl

  have advanceSrc : GuardedRuns regions image s z1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 117 (.base (.ADD .x10 .x10 .x6)) (by decide) hpc rfl) rfl rfl
  have advanceDst : GuardedRuns regions image z1 z2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image z1 118 (.base (.ADDI .x11 .x11 64)) (by decide) az1 rfl) rfl rfl
  have branch : GuardedRuns regions image z2 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image z2 119 (.base (.BNE .x11 .x15 (-60))) (by decide) az2 rfl)
    rfl rfl

  have dstNext : z2.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 64 = _
    rw [hdst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : z2.getReg .x15 = word (destination n n) := hlim

  have nextPC : next.pc = if index + 1 < n then 0x11a0 else 0x11e0 := by
    by_cases more : index + 1 < n
    · have h1 := sentinel_bound dims (show index + 1 ≤ n by omega)
      have h2 := sentinel_bound dims (le_refl n)
      unfold MEMORY_BYTES at h1 h2
      have hne : z2.getReg .x11 ≠ z2.getReg .x15 := by
        rw [dstNext, limitSame]
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [next, execInstrBr, hne, more, MachineState.setPC, az2, signExtend13]
    · have same : index + 1 = n := by omega
      have heq : z2.getReg .x11 = z2.getReg .x15 := by
        rw [dstNext, limitSame, same]
      simp [next, execInstrBr, heq, more, MachineState.setPC, az2]
  have nextRegs (r : Reg) : next.getReg r = z2.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = z2.getMem a := by
    dsimp [next, execInstrBr]; split <;> simp

  exact ⟨next, advanceSrc.thenDo advanceDst |>.thenDo branch, nextPC,
    (nextRegs .x6).trans rfl, (nextRegs .x10).trans rfl, (nextRegs .x11).trans dstNext,
    (nextRegs .x15).trans rfl, fun a => (nextMem a).trans rfl⟩

private theorem row_step {n index : Nat} {v0 v1 v2 v3 : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n) (row : AtRow n index v0 v1 v2 v3 s) :
    ∃ next, GuardedRuns regions image s next 16 16 ∧ AtRow n (index + 1) v0 v1 v2 v3 next := by
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have rpc : s.pc = 0x11a0 := row.pc.trans (if_pos hidx)
  obtain ⟨L0f, L0run, L0pc, L06, L010, L011, L015, L0v0, L0v1, L0v2, L0v3, L0s9, L0mem⟩ :=
    seg_load0 access dims hidx rpc (row.src) (row.inputs0 ⟨index, hidx⟩) (row.inputs1 ⟨index, hidx⟩) (row.inputs2 ⟨index, hidx⟩)
  obtain ⟨L1f, L1run, L1pc, L16, L110, L111, L115, L1v0, L1v1, L1v2, L1v3, L1s9, L1mem⟩ :=
    seg_load1 access dims hidx L0pc ((L010).trans (row.src)) ((L0mem _).trans (row.inputs3 ⟨index, hidx⟩))
  have Ldst : L1f.getReg .x11 = word (destination n index) :=
    (L111).trans ((L011).trans (row.dst))
  have Llim : L1f.getReg .x15 = word (destination n n) :=
    (L115).trans ((L015).trans (row.limit))
  have Lstr : L1f.getReg .x6 = word (32 * n) :=
    (L16).trans ((L06).trans (row.stride))
  have Lsrc : L1f.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (4 * n * index)) :=
    (L110).trans ((L010).trans (row.src))
  have Lval0 : L1f.getReg .x16 = v0 ⟨index, hidx⟩ :=
    (L1v0).trans (L0v0)
  have Lval1 : L1f.getReg .x17 = v1 ⟨index, hidx⟩ :=
    (L1v1).trans (L0v1)
  have Lval2 : L1f.getReg .x18 = v2 ⟨index, hidx⟩ :=
    (L1v2).trans (L0v2)
  have Lval3 : L1f.getReg .x19 = v3 ⟨index, hidx⟩ :=
    L1v3
  have Lsign : L1f.getReg .x9 = signWord (v3 ⟨index, hidx⟩) :=
    L1s9
  obtain ⟨S0f, S0run, S0pc, S0regs, S0mem⟩ :=
    seg_store0 access dims hidx L1pc Ldst Lval0 Lval1 Lval2
  obtain ⟨S1f, S1run, S1pc, S1regs, S1mem⟩ :=
    seg_store1 access dims hidx S0pc ((S0regs .x11).trans (Ldst)) ((S0regs .x19).trans (Lval3)) ((S0regs .x9).trans (Lsign))
  obtain ⟨S2f, S2run, S2pc, S2regs, S2mem⟩ :=
    seg_store2 access dims hidx S1pc ((S1regs .x11).trans (((S0regs .x11).trans (Ldst)))) ((S1regs .x9).trans (((S0regs .x9).trans (Lsign))))
  obtain ⟨next, Arun, Apc, A6, A10, A11, A15, Amem⟩ :=
    seg_advance dims hidx S2pc ((S2regs .x11).trans (((S1regs .x11).trans (((S0regs .x11).trans (Ldst)))))) ((S2regs .x15).trans (((S1regs .x15).trans (((S0regs .x15).trans (Llim))))))
  refine ⟨next, ?_, ?_⟩
  · exact L0run |>.thenDo L1run |>.thenDo S0run |>.thenDo S1run |>.thenDo S2run |>.thenDo Arun
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n index + 56) then signWord (v3 ⟨index, hidx⟩)
      else if a = word (destination n index + 48) then signWord (v3 ⟨index, hidx⟩)
      else if a = word (destination n index + 40) then signWord (v3 ⟨index, hidx⟩)
      else if a = word (destination n index + 32) then signWord (v3 ⟨index, hidx⟩)
      else if a = word (destination n index + 24) then v3 ⟨index, hidx⟩
      else if a = word (destination n index + 16) then v2 ⟨index, hidx⟩
      else if a = word (destination n index + 8) then v1 ⟨index, hidx⟩
      else if a = word (destination n index) then v0 ⟨index, hidx⟩
      else s.getMem a := by
    rw [Amem a, S2mem a, S1mem a, S0mem a, L1mem a, L0mem a]
  have strideSame : S2f.getReg .x6 = word (32 * n) := ((S2regs .x6).trans (((S1regs .x6).trans (((S0regs .x6).trans (Lstr))))))
  have srcSame : S2f.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (4 * n * index)) :=
    ((S2regs .x10).trans (((S1regs .x10).trans (((S0regs .x10).trans (Lsrc))))))
  have limitSame : S2f.getReg .x15 = word (destination n n) := ((S2regs .x15).trans (((S1regs .x15).trans (((S0regs .x15).trans (Llim))))))
  have dne0_1 : word (destination n index) ≠ word (destination n index + 8) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_2 : word (destination n index) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_3 : word (destination n index) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_4 : word (destination n index) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_5 : word (destination n index) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_6 : word (destination n index) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_7 : word (destination n index) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_2 : word (destination n index + 8) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_3 : word (destination n index + 8) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_4 : word (destination n index + 8) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_5 : word (destination n index + 8) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_6 : word (destination n index + 8) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_7 : word (destination n index + 8) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_3 : word (destination n index + 16) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_4 : word (destination n index + 16) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_5 : word (destination n index + 16) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_6 : word (destination n index + 16) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_7 : word (destination n index + 16) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_4 : word (destination n index + 24) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_5 : word (destination n index + 24) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_6 : word (destination n index + 24) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_7 : word (destination n index + 24) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_5 : word (destination n index + 32) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_6 : word (destination n index + 32) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_7 : word (destination n index + 32) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne5_6 : word (destination n index + 40) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne5_7 : word (destination n index + 40) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne6_7 : word (destination n index + 48) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  refine ⟨Apc, ?_, ?_, A11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact A6.trans strideSame
  · rw [A10, srcSame, strideSame, ← BitVec.ofNat_add]
    apply congrArg word; ring
  · exact A15.trans limitSame
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inl rfl)),
      row.inputs0]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inl rfl)),
      row.inputs1]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)),
      row.inputs2]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (rfl)))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (rfl)))) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (rfl)))) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (rfl)))) (Or.inl rfl)),
      row.inputs3]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne0_7, if_neg dne0_6, if_neg dne0_5, if_neg dne0_4, if_neg dne0_3, if_neg dne0_2, if_neg dne0_1, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one7 : word (destination n i.val) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs0 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne1_7, if_neg dne1_6, if_neg dne1_5, if_neg dne1_4, if_neg dne1_3, if_neg dne1_2, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one7 : word (destination n i.val + 8) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 8) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 8) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 8) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 8) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 8) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 8) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs1 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne2_7, if_neg dne2_6, if_neg dne2_5, if_neg dne2_4, if_neg dne2_3, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one7 : word (destination n i.val + 16) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 16) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 16) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 16) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 16) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 16) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 16) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 16) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs2 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne3_7, if_neg dne3_6, if_neg dne3_5, if_neg dne3_4, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one7 : word (destination n i.val + 24) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 24) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 24) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 24) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 24) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 24) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 24) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 24) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs3 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne4_7, if_neg dne4_6, if_neg dne4_5, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one7 : word (destination n i.val + 32) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 32) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 32) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 32) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 32) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 32) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 32) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 32) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs4 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne5_7, if_neg dne5_6, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one7 : word (destination n i.val + 40) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 40) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 40) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 40) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 40) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 40) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 40) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 40) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs5 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne6_7, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one7 : word (destination n i.val + 48) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 48) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 48) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 48) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 48) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 48) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 48) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 48) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs6 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one7 : word (destination n i.val + 56) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 56) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 56) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 56) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 56) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 56) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 56) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 56) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs7 i (by omega)]

private theorem copy_rows {n : Nat} {v0 v1 v2 v3 : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (initial : AtRow n 0 v0 v1 v2 v3 start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (16 * k) (16 * k) ∧
      AtRow n k v0 v1 v2 v3 finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (v0 v1 v2 v3 : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 1024)
    (enough : 16 * n + 10 ≤ fuel)
    (limb : s.getReg .x13 = word 4) (olk : s.getReg .x14 = word 8) (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i)
    (inputs1 : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = v1 i)
    (inputs2 : ∀ i : Fin n, s.getMem (word (source n i.val + 16)) = v2 i)
    (inputs3 : ∀ i : Fin n, s.getMem (word (source n i.val + 24)) = v3 i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = v0 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = v1 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 16)) = v2 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 24)) = v3 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 32)) = signWord (v3 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 40)) = signWord (v3 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 48)) = signWord (v3 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 56)) = signWord (v3 i)) ∧
      result.cycles = 16 * n + 10 := by
  have D0key : s.getReg .x13 ≠ (5 : Word) := by rw [limb]; decide
  obtain ⟨D0f, D0run, D0pc, D0r10, D0r11, D0r12, D0r13, D0r14, D0r15, D0mem⟩ := disp_ne_0 pc D0key
  have D1key : D0f.getReg .x13 = (4 : Word) := by rw [D0r13.trans (limb)]; rfl
  obtain ⟨D1f, D1run, D1pc, D1r10, D1r11, D1r12, D1r13, D1r14, D1r15, D1mem⟩ := disp_eq_2 D0pc D1key
  have D2key : D1f.getReg .x14 ≠ (9 : Word) := by rw [D1r14.trans (D0r14.trans (olk))]; decide
  obtain ⟨D2f, D2run, D2pc, D2r10, D2r11, D2r12, D2r13, D2r14, D2r15, D2mem⟩ := disp_ne_101 D1pc D2key
  have Pcount : D2f.getReg .x12 = word n :=
    (D2r12).trans ((D1r12).trans ((D0r12).trans (count)))
  obtain ⟨start, Prun, Ppc, P6, P10, P11, P15, Pmem⟩ :=
    seg_prologue D2pc Pcount
  have atZero : AtRow n 0 v0 v1 v2 v3 start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · rw [Ppc, if_pos (by omega)]
    · exact P6
    · rw [P10, (D2r10).trans ((D1r10).trans ((D0r10).trans (src)))]
      try simp
    · rw [P11, (D2r11).trans ((D1r11).trans ((D0r11).trans (dst)))]
      try simp [destination]
    · rw [P15, (D2r15).trans ((D1r15).trans ((D0r15).trans (limit)))]
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem]
      exact inputs0 i
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem]
      exact inputs1 i
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem]
      exact inputs2 i
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem]
      exact inputs3 i
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x11e0 := by simpa using copied.pc
  let h1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let h2 := execInstrBr h1 (.ADDI .x10 .x0 0)
  have bh1 : h1.pc = 0x11e4 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have bh2 : h2.pc = 0x11e8 := by change h1.pc + 4 = _; rw [bh1]; rfl
  have setHalt : GuardedRuns regions image finish h1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 120 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image h1 h2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image h1 121 (.base (.ADDI .x10 .x0 0)) (by decide) bh1 rfl) rfl rfl
  have steps := D0run |>.thenDo D1run |>.thenDo D2run |>.thenDo Prun |>.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image h2 122 (.base .ECALL) (by decide) bh2 rfl) rfl rfl
    (fuel - (16 * n + 10))
  dsimp only
  rw [show fuel = (2 + 2 + 2 + 1 + 16 * n + 1 + 1)
    + (fuel - (16 * n + 10) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs0 i i.isLt, fun i => copied.outputs1 i i.isLt, fun i => copied.outputs2 i i.isLt, fun i => copied.outputs3 i i.isLt, fun i => copied.outputs4 i i.isLt, fun i => copied.outputs5 i i.isLt, fun i => copied.outputs6 i i.isLt, fun i => copied.outputs7 i i.isLt, by dsimp; omega⟩

theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p)
    (hlo : 701 ≤ p) (hp : p ≤ 768) (S : Nat) (enough : 16 * n + 10 ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))
    result.exit = .success ∧ riscvDimensionOutput p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 16 * n + 10 := by
  let initial := riscvDimensionInitial p image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
  have iw : inputLimbs p = 4 := inLimbs_c5 p hlo hp
  have ow : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 8 := outLimbs_c5 p hlo hp
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    unfold riscvDimensionOutputBase inputBytes destination
    rw [iw]
    ring
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have initial0 : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = signedLimb (basis i ⟨0, pos⟩) 0 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 0 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1)
        = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have initial1 : ∀ i : Fin n, initial.getMem (word (source n i.val + 8))
      = signedLimb (basis i ⟨0, pos⟩) 1 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 1 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 1 + 1)
        = source n i.val + 8 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have initial2 : ∀ i : Fin n, initial.getMem (word (source n i.val + 16))
      = signedLimb (basis i ⟨0, pos⟩) 2 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 2 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 2 + 1)
        = source n i.val + 16 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have initial3 : ∀ i : Fin n, initial.getMem (word (source n i.val + 24))
      = signedLimb (basis i ⟨0, pos⟩) 3 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 3 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 3 + 1)
        = source n i.val + 24 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have limbKey : initial.getReg .x13 = word 4 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 4
    rw [iw]
  have olKey : initial.getReg .x14 = word 8 := by
    change BitVec.ofNat 64 (outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1) = word 8
    rw [ow]
  obtain ⟨succeeded, out0, out1, out2, out3, out4, out5, out6, out7, cycles⟩ := execute_copy initial
    (fun i => signedLimb (basis i ⟨0, pos⟩) 0) (fun i => signedLimb (basis i ⟨0, pos⟩) 1) (fun i => signedLimb (basis i ⟨0, pos⟩) 2) (fun i => signedLimb (basis i ⟨0, pos⟩) 3)
    (copyAccess pos hn hlo hp S) pos (by omega) enough limbKey olKey rfl rfl
    (congrArg word base) rfl (congrArg word limitEq) initial0 initial1 initial2 initial3
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 255 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_c5 p hp)
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 255 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 255 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo2 : -(2:Int) ^ (64 * 4 - 1) ≤ basis i ⟨0, pos⟩ := (abs_lt.mp habs).1.le
  have hhi2 : basis i ⟨0, pos⟩ < (2:Int) ^ (64 * 4 - 1) := (abs_lt.mp habs).2
  have addr0 : riscvDimensionOutputBase p n + 8 * (i.val * 8 + 0)
      = destination n i.val := by
    rw [base]; unfold destination; omega
  have addr1 : riscvDimensionOutputBase p n + 8 * (i.val * 8 + 1)
      = destination n i.val + 8 := by
    rw [base]; unfold destination; omega
  have addr2 : riscvDimensionOutputBase p n + 8 * (i.val * 8 + 2)
      = destination n i.val + 16 := by
    rw [base]; unfold destination; omega
  have addr3 : riscvDimensionOutputBase p n + 8 * (i.val * 8 + 3)
      = destination n i.val + 24 := by
    rw [base]; unfold destination; omega
  have addr4 : riscvDimensionOutputBase p n + 8 * (i.val * 8 + 4)
      = destination n i.val + 32 := by
    rw [base]; unfold destination; omega
  have addr5 : riscvDimensionOutputBase p n + 8 * (i.val * 8 + 5)
      = destination n i.val + 40 := by
    rw [base]; unfold destination; omega
  have addr6 : riscvDimensionOutputBase p n + 8 * (i.val * 8 + 6)
      = destination n i.val + 48 := by
    rw [base]; unfold destination; omega
  have addr7 : riscvDimensionOutputBase p n + 8 * (i.val * 8 + 7)
      = destination n i.val + 56 := by
    rw [base]; unfold destination; omega
  have key0 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 8 + 0)))
        = signedLimb (basis i ⟨0, pos⟩) 0 := by
    rw [addr0, out0 i]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 8 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, out1 i]
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 8 + 2)))
        = signedLimb (basis i ⟨0, pos⟩) 2 := by
    rw [addr2, out2 i]
  have key3 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 8 + 3)))
        = signedLimb (basis i ⟨0, pos⟩) 3 := by
    rw [addr3, out3 i]
  have key4 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 8 + 4)))
        = signedLimb (basis i ⟨0, pos⟩) 4 := by
    rw [addr4, out4 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 4) (j := 4) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key5 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 8 + 5)))
        = signedLimb (basis i ⟨0, pos⟩) 5 := by
    rw [addr5, out5 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 4) (j := 5) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key6 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 8 + 6)))
        = signedLimb (basis i ⟨0, pos⟩) 6 := by
    rw [addr6, out6 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 4) (j := 6) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key7 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 8 + 7)))
        = signedLimb (basis i ⟨0, pos⟩) 7 := by
    rw [addr7, out7 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 4) (j := 7) (by omega)
      hlo2 hhi2 (by omega)).symm
  simp only [riscvDimensionOutput, ow]
  rw [decodeSigned_congr 8 _ (signedLimb (basis i ⟨0, pos⟩)) (by
    intro j hj
    interval_cases j
    · exact key0
    · exact key1
    · exact key2
    · exact key3
    · exact key4
    · exact key5
    · exact key6
    · exact key7)]
  refine decodeSigned_signedLimb (by decide) _ ?_ ?_
  · exact le_trans (by norm_num) (abs_lt.mp habs).1.le
  · exact lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)

end C5

/-! ### `769 ≤ p ≤ 956`: 4 input limb(s) per entry, 9 output limbs -/
namespace C6

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + 4 * n * row)
private def destination (n row : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + 4 * n * n) + 72 * row

private theorem row_offset {n i : Nat} (hi : i < n) :
    4 * n * i + 4 * n ≤ 4 * n * n := by
  have hstep := Nat.mul_le_mul_left (4 * n) (show i + 1 ≤ n by omega)
  rw [Nat.mul_succ] at hstep
  exact hstep

private theorem square_bound {n : Nat} (dims : n ≤ 1024) :
    4 * n * n ≤ 4 * 1024 * 1024 := Nat.mul_le_mul (by omega) dims

private theorem swap_two (n : Nat) : n * n * 4 = 4 * n * n := by ring

private theorem address_bounds {n i j : Nat} (dims : n ≤ 1024) (hi : i < n) (hj : j < n) :
    source n i + 32 ≤ destination n j ∧ destination n j + 72 ≤ MEMORY_BYTES := by
  have hrow := row_offset hi
  have hsize := square_bound dims
  have hj' : j < 1024 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem sentinel_bound {n j : Nat} (dims : n ≤ 1024) (hj : j ≤ n) :
    destination n j + 72 ≤ MEMORY_BYTES := by
  have hsize := square_bound dims
  have : j ≤ 1024 := by omega
  unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem dst_align0 (n row : Nat) : (destination n row) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align1 (n row : Nat) : (destination n row + 8) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align2 (n row : Nat) : (destination n row + 16) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align3 (n row : Nat) : (destination n row + 24) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align4 (n row : Nat) : (destination n row + 32) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align5 (n row : Nat) : (destination n row + 40) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align6 (n row : Nat) : (destination n row + 48) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align7 (n row : Nat) : (destination n row + 56) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align8 (n row : Nat) : (destination n row + 64) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem src_align0 (n row : Nat) : (source n row) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_align1 (n row : Nat) : (source n row + 8) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_align2 (n row : Nat) : (source n row + 16) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_align3 (n row : Nat) : (source n row + 24) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load0 : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  load1 : ∀ i < n, regions.permits image (word (source n i + 8)).toNat 8 false = true
  load2 : ∀ i < n, regions.permits image (word (source n i + 16)).toNat 8 false = true
  load3 : ∀ i < n, regions.permits image (word (source n i + 24)).toNat 8 false = true
  store0 : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  store1 : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true
  store2 : ∀ i < n, regions.permits image (word (destination n i + 16)).toNat 8 true = true
  store3 : ∀ i < n, regions.permits image (word (destination n i + 24)).toNat 8 true = true
  store4 : ∀ i < n, regions.permits image (word (destination n i + 32)).toNat 8 true = true
  store5 : ∀ i < n, regions.permits image (word (destination n i + 40)).toNat 8 true = true
  store6 : ∀ i < n, regions.permits image (word (destination n i + 48)).toNat 8 true = true
  store7 : ∀ i < n, regions.permits image (word (destination n i + 56)).toNat 8 true = true
  store8 : ∀ i < n, regions.permits image (word (destination n i + 64)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hlo : 769 ≤ p)
    (hp : p ≤ 956) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1) := by
  have iw : inputLimbs p = 4 := inLimbs_c6 p hlo hp
  have ow : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 9 := outLimbs_c6 p hlo hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 8) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 16) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 24 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 24) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 8) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 16) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 24 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 24) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 32 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 32) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 40 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 40) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 48 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 48) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 56 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 56) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 64 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 64) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

/-- Reads land strictly below every write. -/
private theorem addr_ne {n i j a b : Nat} (dims : n ≤ 1024) (hi : i < n) (hj : j < n)
    (ha : a = source n i ∨ a = source n i + 8 ∨ a = source n i + 16 ∨ a = source n i + 24)
    (hb : b = destination n j ∨ b = destination n j + 8 ∨ b = destination n j + 16 ∨ b = destination n j + 24 ∨ b = destination n j + 32 ∨ b = destination n j + 40 ∨ b = destination n j + 48 ∨ b = destination n j + 56 ∨ b = destination n j + 64) :
    word a ≠ word b := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact encoded_ne (by omega) (by omega) (by omega)

/-- Control and memory at the row boundary. -/
private structure AtRow (n index : Nat) (v0 v1 v2 v3 : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x11f0 else 0x1234
  stride : s.getReg .x6 = word (32 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (4 * n * index))
  dst : s.getReg .x11 = word (destination n index)
  limit : s.getReg .x15 = word (destination n n)
  inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i
  inputs1 : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = v1 i
  inputs2 : ∀ i : Fin n, s.getMem (word (source n i.val + 16)) = v2 i
  inputs3 : ∀ i : Fin n, s.getMem (word (source n i.val + 24)) = v3 i
  outputs0 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val)) = v0 i
  outputs1 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 8)) = v1 i
  outputs2 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 16)) = v2 i
  outputs3 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 24)) = v3 i
  outputs4 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 32)) = signWord (v3 i)
  outputs5 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 40)) = signWord (v3 i)
  outputs6 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 48)) = signWord (v3 i)
  outputs7 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 56)) = signWord (v3 i)
  outputs8 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 64)) = signWord (v3 i)

/-- The stride prologue: `x6 := 32 * n`. -/
private theorem seg_prologue {n : Nat} {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x11ec) (count : s.getReg .x12 = word n) :
    ∃ f : State, GuardedRuns regions image s f 1 1 ∧ f.pc = 0x11f0 ∧
      f.getReg .x6 = word (32 * n) ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let q0 := execInstrBr s (.SLLI .x6 .x12 5)
  have at0 : q0.pc = 0x11f0 := by change s.pc + 4 = _; rw [hpc]; rfl
  have st0 : GuardedRuns regions image s q0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 123 (.base (.SLLI .x6 .x12 5)) (by decide) hpc rfl) rfl rfl
  have strideEq : q0.getReg .x6 = word (32 * n) := by
    have e : q0.getReg .x6 = s.getReg .x12 <<< 5 := rfl
    rw [e, count, shl5]
  exact ⟨q0, st0, at0, strideEq, rfl, rfl, rfl, fun _ => rfl⟩

private theorem seg_load0 {n index : Nat} {w0 w1 w2 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x11f0)
    (hsrc : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (4 * n * index)))
    (hm0 : s.getMem (word (source n index)) = w0)
    (hm1 : s.getMem (word (source n index + 8)) = w1)
    (hm2 : s.getMem (word (source n index + 16)) = w2) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x11fc ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      f.getReg .x16 = w0 ∧
      f.getReg .x17 = w1 ∧
      f.getReg .x18 = w2 ∧
      f.getReg .x19 = s.getReg .x19 ∧
      f.getReg .x9 = s.getReg .x9 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let t1 := execInstrBr s (.LD .x16 .x10 8)
  let t2 := execInstrBr t1 (.LD .x17 .x10 16)
  let t3 := execInstrBr t2 (.LD .x18 .x10 24)

  have at1 : t1.pc = 0x11f4 := by change s.pc + 4 = _; rw [hpc]; rfl
  have at2 : t2.pc = 0x11f8 := by change t1.pc + 4 = _; rw [at1]; rfl
  have at3 : t3.pc = 0x11fc := by change t2.pc + 4 = _; rw [at2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have sa0 : s.getReg .x10 + 8 = word (source n index) := by
    rw [hsrc]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok0 : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [sa0]; exact access_word (by omega) (src_align0 _ _)
  have sa1 : t1.getReg .x10 + 16 = word (source n index + 8) := by
    change s.getReg .x10 + 16 = _
    rw [hsrc]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok1 : accessValid (t1.getReg .x10 + 16) 8 = true := by
    rw [sa1]; exact access_word (by omega) (src_align1 _ _)
  have sa2 : t2.getReg .x10 + 24 = word (source n index + 16) := by
    change s.getReg .x10 + 24 = _
    rw [hsrc]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok2 : accessValid (t2.getReg .x10 + 24) 8 = true := by
    rw [sa2]; exact access_word (by omega) (src_align2 _ _)
  have val0 : t1.getReg .x16 = w0 := by
    change s.getMem (s.getReg .x10 + 8) = _
    rw [sa0]
    exact hm0
  have val1 : t2.getReg .x17 = w1 := by
    change t1.getMem (t1.getReg .x10 + 16) = _
    rw [sa1]
    change s.getMem (word (source n index + 8)) = _
    exact hm1
  have val2 : t3.getReg .x18 = w2 := by
    change t2.getMem (t2.getReg .x10 + 24) = _
    rw [sa2]
    change s.getMem (word (source n index + 16)) = _
    exact hm2
  have run0 : GuardedRuns regions image s t1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 124 (.base (.LD .x16 .x10 8)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [sa0]; exact access.load0 index hidx
    change (if accessValid (s.getReg .x10 + 8) 8 then some t1 else none) = _
    rw [ok0]; rfl
  have run1 : GuardedRuns regions image t1 t2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image t1 125 (.base (.LD .x17 .x10 16)) (by decide) at1 rfl)
    · change regions.permits image (t1.getReg .x10 + 16).toNat 8 false = true
      rw [sa1]; exact access.load1 index hidx
    change (if accessValid (t1.getReg .x10 + 16) 8 then some t2 else none) = _
    rw [ok1]; rfl
  have run2 : GuardedRuns regions image t2 t3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image t2 126 (.base (.LD .x18 .x10 24)) (by decide) at2 rfl)
    · change regions.permits image (t2.getReg .x10 + 24).toNat 8 false = true
      rw [sa2]; exact access.load2 index hidx
    change (if accessValid (t2.getReg .x10 + 24) 8 then some t3 else none) = _
    rw [ok2]; rfl
  exact ⟨t3, run0 |>.thenDo run1 |>.thenDo run2, at3, rfl, rfl, rfl, rfl, val0, val1, val2, rfl, rfl, fun _ => rfl⟩

private theorem seg_load1 {n index : Nat} {w3 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x11fc)
    (hsrc : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (4 * n * index)))
    (hm3 : s.getMem (word (source n index + 24)) = w3) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x1204 ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      f.getReg .x16 = s.getReg .x16 ∧
      f.getReg .x17 = s.getReg .x17 ∧
      f.getReg .x18 = s.getReg .x18 ∧
      f.getReg .x19 = w3 ∧
      f.getReg .x9 = signWord w3 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let t1 := execInstrBr s (.LD .x19 .x10 32)
  let t2 := execInstrBr t1 (.SRAI .x9 .x19 63)

  have at1 : t1.pc = 0x1200 := by change s.pc + 4 = _; rw [hpc]; rfl
  have at2 : t2.pc = 0x1204 := by change t1.pc + 4 = _; rw [at1]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have sa3 : s.getReg .x10 + 32 = word (source n index + 24) := by
    rw [hsrc]; change word _ + word 32 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok3 : accessValid (s.getReg .x10 + 32) 8 = true := by
    rw [sa3]; exact access_word (by omega) (src_align3 _ _)
  have val3 : t1.getReg .x19 = w3 := by
    change s.getMem (s.getReg .x10 + 32) = _
    rw [sa3]
    exact hm3
  have signed : t2.getReg .x9 = signWord w3 := by
    have reduce : t2.getReg .x9 = BitVec.sshiftRight (t1.getReg .x19) 63 := rfl
    rw [reduce, val3]
  have run0 : GuardedRuns regions image s t1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 127 (.base (.LD .x19 .x10 32)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x10 + 32).toNat 8 false = true
      rw [sa3]; exact access.load3 index hidx
    change (if accessValid (s.getReg .x10 + 32) 8 then some t1 else none) = _
    rw [ok3]; rfl
  have run1 : GuardedRuns regions image t1 t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t1 128 (.base (.SRAI .x9 .x19 63)) (by decide) at1 rfl) rfl rfl
  exact ⟨t2, run0 |>.thenDo run1, at2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, val3, signed, fun _ => rfl⟩

private theorem seg_store0 {n index : Nat} {u16 u17 u18 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x1204)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr16 : s.getReg .x16 = u16)
    (hr17 : s.getReg .x17 = u17)
    (hr18 : s.getReg .x18 = u18) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1210 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 16) then u18
        else if a = word (destination n index + 8) then u17
        else if a = word (destination n index) then u16
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x16 0)
  let u2 := execInstrBr u1 (.SD .x11 .x17 8)
  let u3 := execInstrBr u2 (.SD .x11 .x18 16)

  have bt1 : u1.pc = 0x1208 := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x120c := by change u1.pc + 4 = _; rw [bt1]; rfl
  have bt3 : u3.pc = 0x1210 := by change u2.pc + 4 = _; rw [bt2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da0 : s.getReg .x11 + 0#64 = word (destination n index) := by
    rw [BitVec.add_zero]; exact hdst
  have dok0 : accessValid (s.getReg .x11 + 0#64) 8 = true := by
    rw [da0]; exact access_word (by omega) (dst_align0 _ _)
  have da1 : u1.getReg .x11 + 8#64 = word (destination n index + 8) := by
    change s.getReg .x11 + 8#64 = _
    rw [hdst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
  have dok1 : accessValid (u1.getReg .x11 + 8#64) 8 = true := by
    rw [da1]; exact access_word (by omega) (dst_align1 _ _)
  have da2 : u2.getReg .x11 + 16#64 = word (destination n index + 16) := by
    change s.getReg .x11 + 16#64 = _
    rw [hdst]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]
  have dok2 : accessValid (u2.getReg .x11 + 16#64) 8 = true := by
    rw [da2]; exact access_word (by omega) (dst_align2 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 129 (.base (.SD .x11 .x16 0)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [da0]; exact access.store0 index hidx
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some u1 else none) = _
    rw [dok0]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 130 (.base (.SD .x11 .x17 8)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 8#64).toNat 8 true = true
      rw [da1]; exact access.store1 index hidx
    change (if accessValid (u1.getReg .x11 + 8#64) 8 then some u2 else none) = _
    rw [dok1]; rfl
  have srun2 : GuardedRuns regions image u2 u3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u2 131 (.base (.SD .x11 .x18 16)) (by decide) bt2 rfl)
    · change regions.permits image (u2.getReg .x11 + 16#64).toNat 8 true = true
      rw [da2]; exact access.store2 index hidx
    change (if accessValid (u2.getReg .x11 + 16#64) 8 then some u3 else none) = _
    rw [dok2]; rfl
  refine ⟨u3, srun0 |>.thenDo srun1 |>.thenDo srun2, bt3, fun _ => rfl, fun a => ?_⟩
  change (u2.setMem (u2.getReg .x11 + 16#64) (u2.getReg .x18)).getMem a = _
  rw [readMem_writeMem, da2, show u2.getReg .x18 = u18 from hr18]
  change (if a = word (destination n index + 16) then u18
    else (u1.setMem (u1.getReg .x11 + 8#64) (u1.getReg .x17)).getMem a) = _
  rw [readMem_writeMem, da1, show u1.getReg .x17 = u17 from hr17]
  change (if a = word (destination n index + 16) then u18
    else if a = word (destination n index + 8) then u17
    else (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x16)).getMem a) = _
  rw [BitVec.add_zero, readMem_writeMem, hdst, hr16]

private theorem seg_store1 {n index : Nat} {u19 u9 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x1210)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr19 : s.getReg .x19 = u19)
    (hr9 : s.getReg .x9 = u9) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x121c ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 40) then u9
        else if a = word (destination n index + 32) then u9
        else if a = word (destination n index + 24) then u19
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x19 24)
  let u2 := execInstrBr u1 (.SD .x11 .x9 32)
  let u3 := execInstrBr u2 (.SD .x11 .x9 40)

  have bt1 : u1.pc = 0x1214 := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x1218 := by change u1.pc + 4 = _; rw [bt1]; rfl
  have bt3 : u3.pc = 0x121c := by change u2.pc + 4 = _; rw [bt2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da3 : s.getReg .x11 + 24#64 = word (destination n index + 24) := by
    rw [hdst]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]
  have dok3 : accessValid (s.getReg .x11 + 24#64) 8 = true := by
    rw [da3]; exact access_word (by omega) (dst_align3 _ _)
  have da4 : u1.getReg .x11 + 32#64 = word (destination n index + 32) := by
    change s.getReg .x11 + 32#64 = _
    rw [hdst]; change word _ + word 32 = _
    rw [← BitVec.ofNat_add]
  have dok4 : accessValid (u1.getReg .x11 + 32#64) 8 = true := by
    rw [da4]; exact access_word (by omega) (dst_align4 _ _)
  have da5 : u2.getReg .x11 + 40#64 = word (destination n index + 40) := by
    change s.getReg .x11 + 40#64 = _
    rw [hdst]; change word _ + word 40 = _
    rw [← BitVec.ofNat_add]
  have dok5 : accessValid (u2.getReg .x11 + 40#64) 8 = true := by
    rw [da5]; exact access_word (by omega) (dst_align5 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 132 (.base (.SD .x11 .x19 24)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 24#64).toNat 8 true = true
      rw [da3]; exact access.store3 index hidx
    change (if accessValid (s.getReg .x11 + 24#64) 8 then some u1 else none) = _
    rw [dok3]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 133 (.base (.SD .x11 .x9 32)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 32#64).toNat 8 true = true
      rw [da4]; exact access.store4 index hidx
    change (if accessValid (u1.getReg .x11 + 32#64) 8 then some u2 else none) = _
    rw [dok4]; rfl
  have srun2 : GuardedRuns regions image u2 u3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u2 134 (.base (.SD .x11 .x9 40)) (by decide) bt2 rfl)
    · change regions.permits image (u2.getReg .x11 + 40#64).toNat 8 true = true
      rw [da5]; exact access.store5 index hidx
    change (if accessValid (u2.getReg .x11 + 40#64) 8 then some u3 else none) = _
    rw [dok5]; rfl
  refine ⟨u3, srun0 |>.thenDo srun1 |>.thenDo srun2, bt3, fun _ => rfl, fun a => ?_⟩
  change (u2.setMem (u2.getReg .x11 + 40#64) (u2.getReg .x9)).getMem a = _
  rw [readMem_writeMem, da5, show u2.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 40) then u9
    else (u1.setMem (u1.getReg .x11 + 32#64) (u1.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da4, show u1.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 40) then u9
    else if a = word (destination n index + 32) then u9
    else (s.setMem (s.getReg .x11 + 24#64) (s.getReg .x19)).getMem a) = _
  rw [readMem_writeMem, da3, show s.getReg .x19 = u19 from hr19]

private theorem seg_store2 {n index : Nat} {u9 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x121c)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr9 : s.getReg .x9 = u9) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1228 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 64) then u9
        else if a = word (destination n index + 56) then u9
        else if a = word (destination n index + 48) then u9
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x9 48)
  let u2 := execInstrBr u1 (.SD .x11 .x9 56)
  let u3 := execInstrBr u2 (.SD .x11 .x9 64)

  have bt1 : u1.pc = 0x1220 := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x1224 := by change u1.pc + 4 = _; rw [bt1]; rfl
  have bt3 : u3.pc = 0x1228 := by change u2.pc + 4 = _; rw [bt2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da6 : s.getReg .x11 + 48#64 = word (destination n index + 48) := by
    rw [hdst]; change word _ + word 48 = _
    rw [← BitVec.ofNat_add]
  have dok6 : accessValid (s.getReg .x11 + 48#64) 8 = true := by
    rw [da6]; exact access_word (by omega) (dst_align6 _ _)
  have da7 : u1.getReg .x11 + 56#64 = word (destination n index + 56) := by
    change s.getReg .x11 + 56#64 = _
    rw [hdst]; change word _ + word 56 = _
    rw [← BitVec.ofNat_add]
  have dok7 : accessValid (u1.getReg .x11 + 56#64) 8 = true := by
    rw [da7]; exact access_word (by omega) (dst_align7 _ _)
  have da8 : u2.getReg .x11 + 64#64 = word (destination n index + 64) := by
    change s.getReg .x11 + 64#64 = _
    rw [hdst]; change word _ + word 64 = _
    rw [← BitVec.ofNat_add]
  have dok8 : accessValid (u2.getReg .x11 + 64#64) 8 = true := by
    rw [da8]; exact access_word (by omega) (dst_align8 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 135 (.base (.SD .x11 .x9 48)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 48#64).toNat 8 true = true
      rw [da6]; exact access.store6 index hidx
    change (if accessValid (s.getReg .x11 + 48#64) 8 then some u1 else none) = _
    rw [dok6]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 136 (.base (.SD .x11 .x9 56)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 56#64).toNat 8 true = true
      rw [da7]; exact access.store7 index hidx
    change (if accessValid (u1.getReg .x11 + 56#64) 8 then some u2 else none) = _
    rw [dok7]; rfl
  have srun2 : GuardedRuns regions image u2 u3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u2 137 (.base (.SD .x11 .x9 64)) (by decide) bt2 rfl)
    · change regions.permits image (u2.getReg .x11 + 64#64).toNat 8 true = true
      rw [da8]; exact access.store8 index hidx
    change (if accessValid (u2.getReg .x11 + 64#64) 8 then some u3 else none) = _
    rw [dok8]; rfl
  refine ⟨u3, srun0 |>.thenDo srun1 |>.thenDo srun2, bt3, fun _ => rfl, fun a => ?_⟩
  change (u2.setMem (u2.getReg .x11 + 64#64) (u2.getReg .x9)).getMem a = _
  rw [readMem_writeMem, da8, show u2.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 64) then u9
    else (u1.setMem (u1.getReg .x11 + 56#64) (u1.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da7, show u1.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 64) then u9
    else if a = word (destination n index + 56) then u9
    else (s.setMem (s.getReg .x11 + 48#64) (s.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da6, show s.getReg .x9 = u9 from hr9]

/-- `add x10, x10, x6; addi x11, x11, 72; bne x11, x15, -64`. -/
private theorem seg_advance {n index : Nat} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 1024) (hidx : index < n) (hpc : s.pc = 0x1228)
    (hdst : s.getReg .x11 = word (destination n index))
    (hlim : s.getReg .x15 = word (destination n n)) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧
      f.pc = (if index + 1 < n then 0x11f0 else 0x1234) ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 + s.getReg .x6 ∧
      f.getReg .x11 = word (destination n (index + 1)) ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let z1 := execInstrBr s (.ADD .x10 .x10 .x6)
  let z2 := execInstrBr z1 (.ADDI .x11 .x11 72)
  let next := execInstrBr z2 (.BNE .x11 .x15 (-64))

  have az1 : z1.pc = 0x122c := by change s.pc + 4 = _; rw [hpc]; rfl
  have az2 : z2.pc = 0x1230 := by change z1.pc + 4 = _; rw [az1]; rfl

  have advanceSrc : GuardedRuns regions image s z1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 138 (.base (.ADD .x10 .x10 .x6)) (by decide) hpc rfl) rfl rfl
  have advanceDst : GuardedRuns regions image z1 z2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image z1 139 (.base (.ADDI .x11 .x11 72)) (by decide) az1 rfl) rfl rfl
  have branch : GuardedRuns regions image z2 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image z2 140 (.base (.BNE .x11 .x15 (-64))) (by decide) az2 rfl)
    rfl rfl

  have dstNext : z2.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 72 = _
    rw [hdst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : z2.getReg .x15 = word (destination n n) := hlim

  have nextPC : next.pc = if index + 1 < n then 0x11f0 else 0x1234 := by
    by_cases more : index + 1 < n
    · have h1 := sentinel_bound dims (show index + 1 ≤ n by omega)
      have h2 := sentinel_bound dims (le_refl n)
      unfold MEMORY_BYTES at h1 h2
      have hne : z2.getReg .x11 ≠ z2.getReg .x15 := by
        rw [dstNext, limitSame]
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [next, execInstrBr, hne, more, MachineState.setPC, az2, signExtend13]
    · have same : index + 1 = n := by omega
      have heq : z2.getReg .x11 = z2.getReg .x15 := by
        rw [dstNext, limitSame, same]
      simp [next, execInstrBr, heq, more, MachineState.setPC, az2]
  have nextRegs (r : Reg) : next.getReg r = z2.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = z2.getMem a := by
    dsimp [next, execInstrBr]; split <;> simp

  exact ⟨next, advanceSrc.thenDo advanceDst |>.thenDo branch, nextPC,
    (nextRegs .x6).trans rfl, (nextRegs .x10).trans rfl, (nextRegs .x11).trans dstNext,
    (nextRegs .x15).trans rfl, fun a => (nextMem a).trans rfl⟩

private theorem row_step {n index : Nat} {v0 v1 v2 v3 : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n) (row : AtRow n index v0 v1 v2 v3 s) :
    ∃ next, GuardedRuns regions image s next 17 17 ∧ AtRow n (index + 1) v0 v1 v2 v3 next := by
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have rpc : s.pc = 0x11f0 := row.pc.trans (if_pos hidx)
  obtain ⟨L0f, L0run, L0pc, L06, L010, L011, L015, L0v0, L0v1, L0v2, L0v3, L0s9, L0mem⟩ :=
    seg_load0 access dims hidx rpc (row.src) (row.inputs0 ⟨index, hidx⟩) (row.inputs1 ⟨index, hidx⟩) (row.inputs2 ⟨index, hidx⟩)
  obtain ⟨L1f, L1run, L1pc, L16, L110, L111, L115, L1v0, L1v1, L1v2, L1v3, L1s9, L1mem⟩ :=
    seg_load1 access dims hidx L0pc ((L010).trans (row.src)) ((L0mem _).trans (row.inputs3 ⟨index, hidx⟩))
  have Ldst : L1f.getReg .x11 = word (destination n index) :=
    (L111).trans ((L011).trans (row.dst))
  have Llim : L1f.getReg .x15 = word (destination n n) :=
    (L115).trans ((L015).trans (row.limit))
  have Lstr : L1f.getReg .x6 = word (32 * n) :=
    (L16).trans ((L06).trans (row.stride))
  have Lsrc : L1f.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (4 * n * index)) :=
    (L110).trans ((L010).trans (row.src))
  have Lval0 : L1f.getReg .x16 = v0 ⟨index, hidx⟩ :=
    (L1v0).trans (L0v0)
  have Lval1 : L1f.getReg .x17 = v1 ⟨index, hidx⟩ :=
    (L1v1).trans (L0v1)
  have Lval2 : L1f.getReg .x18 = v2 ⟨index, hidx⟩ :=
    (L1v2).trans (L0v2)
  have Lval3 : L1f.getReg .x19 = v3 ⟨index, hidx⟩ :=
    L1v3
  have Lsign : L1f.getReg .x9 = signWord (v3 ⟨index, hidx⟩) :=
    L1s9
  obtain ⟨S0f, S0run, S0pc, S0regs, S0mem⟩ :=
    seg_store0 access dims hidx L1pc Ldst Lval0 Lval1 Lval2
  obtain ⟨S1f, S1run, S1pc, S1regs, S1mem⟩ :=
    seg_store1 access dims hidx S0pc ((S0regs .x11).trans (Ldst)) ((S0regs .x19).trans (Lval3)) ((S0regs .x9).trans (Lsign))
  obtain ⟨S2f, S2run, S2pc, S2regs, S2mem⟩ :=
    seg_store2 access dims hidx S1pc ((S1regs .x11).trans (((S0regs .x11).trans (Ldst)))) ((S1regs .x9).trans (((S0regs .x9).trans (Lsign))))
  obtain ⟨next, Arun, Apc, A6, A10, A11, A15, Amem⟩ :=
    seg_advance dims hidx S2pc ((S2regs .x11).trans (((S1regs .x11).trans (((S0regs .x11).trans (Ldst)))))) ((S2regs .x15).trans (((S1regs .x15).trans (((S0regs .x15).trans (Llim))))))
  refine ⟨next, ?_, ?_⟩
  · exact L0run |>.thenDo L1run |>.thenDo S0run |>.thenDo S1run |>.thenDo S2run |>.thenDo Arun
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n index + 64) then signWord (v3 ⟨index, hidx⟩)
      else if a = word (destination n index + 56) then signWord (v3 ⟨index, hidx⟩)
      else if a = word (destination n index + 48) then signWord (v3 ⟨index, hidx⟩)
      else if a = word (destination n index + 40) then signWord (v3 ⟨index, hidx⟩)
      else if a = word (destination n index + 32) then signWord (v3 ⟨index, hidx⟩)
      else if a = word (destination n index + 24) then v3 ⟨index, hidx⟩
      else if a = word (destination n index + 16) then v2 ⟨index, hidx⟩
      else if a = word (destination n index + 8) then v1 ⟨index, hidx⟩
      else if a = word (destination n index) then v0 ⟨index, hidx⟩
      else s.getMem a := by
    rw [Amem a, S2mem a, S1mem a, S0mem a, L1mem a, L0mem a]
  have strideSame : S2f.getReg .x6 = word (32 * n) := ((S2regs .x6).trans (((S1regs .x6).trans (((S0regs .x6).trans (Lstr))))))
  have srcSame : S2f.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (4 * n * index)) :=
    ((S2regs .x10).trans (((S1regs .x10).trans (((S0regs .x10).trans (Lsrc))))))
  have limitSame : S2f.getReg .x15 = word (destination n n) := ((S2regs .x15).trans (((S1regs .x15).trans (((S0regs .x15).trans (Llim))))))
  have dne0_1 : word (destination n index) ≠ word (destination n index + 8) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_2 : word (destination n index) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_3 : word (destination n index) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_4 : word (destination n index) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_5 : word (destination n index) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_6 : word (destination n index) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_7 : word (destination n index) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_8 : word (destination n index) ≠ word (destination n index + 64) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_2 : word (destination n index + 8) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_3 : word (destination n index + 8) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_4 : word (destination n index + 8) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_5 : word (destination n index + 8) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_6 : word (destination n index + 8) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_7 : word (destination n index + 8) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_8 : word (destination n index + 8) ≠ word (destination n index + 64) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_3 : word (destination n index + 16) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_4 : word (destination n index + 16) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_5 : word (destination n index + 16) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_6 : word (destination n index + 16) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_7 : word (destination n index + 16) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_8 : word (destination n index + 16) ≠ word (destination n index + 64) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_4 : word (destination n index + 24) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_5 : word (destination n index + 24) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_6 : word (destination n index + 24) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_7 : word (destination n index + 24) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_8 : word (destination n index + 24) ≠ word (destination n index + 64) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_5 : word (destination n index + 32) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_6 : word (destination n index + 32) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_7 : word (destination n index + 32) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_8 : word (destination n index + 32) ≠ word (destination n index + 64) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne5_6 : word (destination n index + 40) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne5_7 : word (destination n index + 40) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne5_8 : word (destination n index + 40) ≠ word (destination n index + 64) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne6_7 : word (destination n index + 48) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne6_8 : word (destination n index + 48) ≠ word (destination n index + 64) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne7_8 : word (destination n index + 56) ≠ word (destination n index + 64) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  refine ⟨Apc, ?_, ?_, A11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact A6.trans strideSame
  · rw [A10, srcSame, strideSame, ← BitVec.ofNat_add]
    apply congrArg word; ring
  · exact A15.trans limitSame
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inl rfl)),
      row.inputs0]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inl rfl)),
      row.inputs1]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)),
      row.inputs2]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (rfl)))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (rfl)))) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (rfl)))) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (rfl)))) (Or.inl rfl)),
      row.inputs3]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne0_8, if_neg dne0_7, if_neg dne0_6, if_neg dne0_5, if_neg dne0_4, if_neg dne0_3, if_neg dne0_2, if_neg dne0_1, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one8 : word (destination n i.val) ≠ word (destination n index + 64) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one7 : word (destination n i.val) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one8, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs0 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne1_8, if_neg dne1_7, if_neg dne1_6, if_neg dne1_5, if_neg dne1_4, if_neg dne1_3, if_neg dne1_2, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one8 : word (destination n i.val + 8) ≠ word (destination n index + 64) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one7 : word (destination n i.val + 8) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 8) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 8) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 8) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 8) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 8) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 8) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one8, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs1 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne2_8, if_neg dne2_7, if_neg dne2_6, if_neg dne2_5, if_neg dne2_4, if_neg dne2_3, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one8 : word (destination n i.val + 16) ≠ word (destination n index + 64) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one7 : word (destination n i.val + 16) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 16) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 16) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 16) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 16) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 16) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 16) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 16) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one8, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs2 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne3_8, if_neg dne3_7, if_neg dne3_6, if_neg dne3_5, if_neg dne3_4, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one8 : word (destination n i.val + 24) ≠ word (destination n index + 64) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one7 : word (destination n i.val + 24) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 24) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 24) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 24) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 24) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 24) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 24) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 24) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one8, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs3 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne4_8, if_neg dne4_7, if_neg dne4_6, if_neg dne4_5, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one8 : word (destination n i.val + 32) ≠ word (destination n index + 64) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one7 : word (destination n i.val + 32) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 32) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 32) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 32) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 32) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 32) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 32) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 32) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one8, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs4 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne5_8, if_neg dne5_7, if_neg dne5_6, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one8 : word (destination n i.val + 40) ≠ word (destination n index + 64) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one7 : word (destination n i.val + 40) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 40) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 40) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 40) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 40) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 40) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 40) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 40) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one8, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs5 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne6_8, if_neg dne6_7, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one8 : word (destination n i.val + 48) ≠ word (destination n index + 64) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one7 : word (destination n i.val + 48) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 48) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 48) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 48) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 48) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 48) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 48) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 48) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one8, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs6 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne7_8, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one8 : word (destination n i.val + 56) ≠ word (destination n index + 64) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one7 : word (destination n i.val + 56) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 56) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 56) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 56) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 56) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 56) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 56) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 56) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one8, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs7 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one8 : word (destination n i.val + 64) ≠ word (destination n index + 64) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one7 : word (destination n i.val + 64) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 64) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 64) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 64) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 64) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 64) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 64) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 64) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one8, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs8 i (by omega)]

private theorem copy_rows {n : Nat} {v0 v1 v2 v3 : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (initial : AtRow n 0 v0 v1 v2 v3 start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (17 * k) (17 * k) ∧
      AtRow n k v0 v1 v2 v3 finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (v0 v1 v2 v3 : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 1024)
    (enough : 17 * n + 10 ≤ fuel)
    (limb : s.getReg .x13 = word 4) (olk : s.getReg .x14 = word 9) (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i)
    (inputs1 : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = v1 i)
    (inputs2 : ∀ i : Fin n, s.getMem (word (source n i.val + 16)) = v2 i)
    (inputs3 : ∀ i : Fin n, s.getMem (word (source n i.val + 24)) = v3 i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = v0 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = v1 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 16)) = v2 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 24)) = v3 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 32)) = signWord (v3 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 40)) = signWord (v3 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 48)) = signWord (v3 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 56)) = signWord (v3 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 64)) = signWord (v3 i)) ∧
      result.cycles = 17 * n + 10 := by
  have D0key : s.getReg .x13 ≠ (5 : Word) := by rw [limb]; decide
  obtain ⟨D0f, D0run, D0pc, D0r10, D0r11, D0r12, D0r13, D0r14, D0r15, D0mem⟩ := disp_ne_0 pc D0key
  have D1key : D0f.getReg .x13 = (4 : Word) := by rw [D0r13.trans (limb)]; rfl
  obtain ⟨D1f, D1run, D1pc, D1r10, D1r11, D1r12, D1r13, D1r14, D1r15, D1mem⟩ := disp_eq_2 D0pc D1key
  have D2key : D1f.getReg .x14 = (9 : Word) := by rw [D1r14.trans (D0r14.trans (olk))]; rfl
  obtain ⟨D2f, D2run, D2pc, D2r10, D2r11, D2r12, D2r13, D2r14, D2r15, D2mem⟩ := disp_eq_101 D1pc D2key
  have Pcount : D2f.getReg .x12 = word n :=
    (D2r12).trans ((D1r12).trans ((D0r12).trans (count)))
  obtain ⟨start, Prun, Ppc, P6, P10, P11, P15, Pmem⟩ :=
    seg_prologue D2pc Pcount
  have atZero : AtRow n 0 v0 v1 v2 v3 start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · rw [Ppc, if_pos (by omega)]
    · exact P6
    · rw [P10, (D2r10).trans ((D1r10).trans ((D0r10).trans (src)))]
      try simp
    · rw [P11, (D2r11).trans ((D1r11).trans ((D0r11).trans (dst)))]
      try simp [destination]
    · rw [P15, (D2r15).trans ((D1r15).trans ((D0r15).trans (limit)))]
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem]
      exact inputs0 i
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem]
      exact inputs1 i
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem]
      exact inputs2 i
    · intro i
      simp only [Pmem, D0mem, D1mem, D2mem]
      exact inputs3 i
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1234 := by simpa using copied.pc
  let h1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let h2 := execInstrBr h1 (.ADDI .x10 .x0 0)
  have bh1 : h1.pc = 0x1238 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have bh2 : h2.pc = 0x123c := by change h1.pc + 4 = _; rw [bh1]; rfl
  have setHalt : GuardedRuns regions image finish h1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 141 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image h1 h2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image h1 142 (.base (.ADDI .x10 .x0 0)) (by decide) bh1 rfl) rfl rfl
  have steps := D0run |>.thenDo D1run |>.thenDo D2run |>.thenDo Prun |>.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image h2 143 (.base .ECALL) (by decide) bh2 rfl) rfl rfl
    (fuel - (17 * n + 10))
  dsimp only
  rw [show fuel = (2 + 2 + 2 + 1 + 17 * n + 1 + 1)
    + (fuel - (17 * n + 10) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs0 i i.isLt, fun i => copied.outputs1 i i.isLt, fun i => copied.outputs2 i i.isLt, fun i => copied.outputs3 i i.isLt, fun i => copied.outputs4 i i.isLt, fun i => copied.outputs5 i i.isLt, fun i => copied.outputs6 i i.isLt, fun i => copied.outputs7 i i.isLt, fun i => copied.outputs8 i i.isLt, by dsimp; omega⟩

theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p)
    (hlo : 769 ≤ p) (hp : p ≤ 956) (S : Nat) (enough : 17 * n + 10 ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))
    result.exit = .success ∧ riscvDimensionOutput p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 17 * n + 10 := by
  let initial := riscvDimensionInitial p image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
  have iw : inputLimbs p = 4 := inLimbs_c6 p hlo hp
  have ow : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 9 := outLimbs_c6 p hlo hp
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    unfold riscvDimensionOutputBase inputBytes destination
    rw [iw]
    ring
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have initial0 : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = signedLimb (basis i ⟨0, pos⟩) 0 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 0 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1)
        = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have initial1 : ∀ i : Fin n, initial.getMem (word (source n i.val + 8))
      = signedLimb (basis i ⟨0, pos⟩) 1 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 1 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 1 + 1)
        = source n i.val + 8 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have initial2 : ∀ i : Fin n, initial.getMem (word (source n i.val + 16))
      = signedLimb (basis i ⟨0, pos⟩) 2 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 2 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 2 + 1)
        = source n i.val + 16 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have initial3 : ∀ i : Fin n, initial.getMem (word (source n i.val + 24))
      = signedLimb (basis i ⟨0, pos⟩) 3 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 3 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 3 + 1)
        = source n i.val + 24 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have limbKey : initial.getReg .x13 = word 4 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 4
    rw [iw]
  have olKey : initial.getReg .x14 = word 9 := by
    change BitVec.ofNat 64 (outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1) = word 9
    rw [ow]
  obtain ⟨succeeded, out0, out1, out2, out3, out4, out5, out6, out7, out8, cycles⟩ := execute_copy initial
    (fun i => signedLimb (basis i ⟨0, pos⟩) 0) (fun i => signedLimb (basis i ⟨0, pos⟩) 1) (fun i => signedLimb (basis i ⟨0, pos⟩) 2) (fun i => signedLimb (basis i ⟨0, pos⟩) 3)
    (copyAccess pos hn hlo hp S) pos (by omega) enough limbKey olKey rfl rfl
    (congrArg word base) rfl (congrArg word limitEq) initial0 initial1 initial2 initial3
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 255 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_c6 p hp)
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 255 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 255 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo2 : -(2:Int) ^ (64 * 4 - 1) ≤ basis i ⟨0, pos⟩ := (abs_lt.mp habs).1.le
  have hhi2 : basis i ⟨0, pos⟩ < (2:Int) ^ (64 * 4 - 1) := (abs_lt.mp habs).2
  have addr0 : riscvDimensionOutputBase p n + 8 * (i.val * 9 + 0)
      = destination n i.val := by
    rw [base]; unfold destination; omega
  have addr1 : riscvDimensionOutputBase p n + 8 * (i.val * 9 + 1)
      = destination n i.val + 8 := by
    rw [base]; unfold destination; omega
  have addr2 : riscvDimensionOutputBase p n + 8 * (i.val * 9 + 2)
      = destination n i.val + 16 := by
    rw [base]; unfold destination; omega
  have addr3 : riscvDimensionOutputBase p n + 8 * (i.val * 9 + 3)
      = destination n i.val + 24 := by
    rw [base]; unfold destination; omega
  have addr4 : riscvDimensionOutputBase p n + 8 * (i.val * 9 + 4)
      = destination n i.val + 32 := by
    rw [base]; unfold destination; omega
  have addr5 : riscvDimensionOutputBase p n + 8 * (i.val * 9 + 5)
      = destination n i.val + 40 := by
    rw [base]; unfold destination; omega
  have addr6 : riscvDimensionOutputBase p n + 8 * (i.val * 9 + 6)
      = destination n i.val + 48 := by
    rw [base]; unfold destination; omega
  have addr7 : riscvDimensionOutputBase p n + 8 * (i.val * 9 + 7)
      = destination n i.val + 56 := by
    rw [base]; unfold destination; omega
  have addr8 : riscvDimensionOutputBase p n + 8 * (i.val * 9 + 8)
      = destination n i.val + 64 := by
    rw [base]; unfold destination; omega
  have key0 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 9 + 0)))
        = signedLimb (basis i ⟨0, pos⟩) 0 := by
    rw [addr0, out0 i]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 9 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, out1 i]
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 9 + 2)))
        = signedLimb (basis i ⟨0, pos⟩) 2 := by
    rw [addr2, out2 i]
  have key3 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 9 + 3)))
        = signedLimb (basis i ⟨0, pos⟩) 3 := by
    rw [addr3, out3 i]
  have key4 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 9 + 4)))
        = signedLimb (basis i ⟨0, pos⟩) 4 := by
    rw [addr4, out4 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 4) (j := 4) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key5 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 9 + 5)))
        = signedLimb (basis i ⟨0, pos⟩) 5 := by
    rw [addr5, out5 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 4) (j := 5) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key6 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 9 + 6)))
        = signedLimb (basis i ⟨0, pos⟩) 6 := by
    rw [addr6, out6 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 4) (j := 6) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key7 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 9 + 7)))
        = signedLimb (basis i ⟨0, pos⟩) 7 := by
    rw [addr7, out7 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 4) (j := 7) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key8 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 9 + 8)))
        = signedLimb (basis i ⟨0, pos⟩) 8 := by
    rw [addr8, out8 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 4) (j := 8) (by omega)
      hlo2 hhi2 (by omega)).symm
  simp only [riscvDimensionOutput, ow]
  rw [decodeSigned_congr 9 _ (signedLimb (basis i ⟨0, pos⟩)) (by
    intro j hj
    interval_cases j
    · exact key0
    · exact key1
    · exact key2
    · exact key3
    · exact key4
    · exact key5
    · exact key6
    · exact key7
    · exact key8)]
  refine decodeSigned_signedLimb (by decide) _ ?_ ?_
  · exact le_trans (by norm_num) (abs_lt.mp habs).1.le
  · exact lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)

end C6

/-! ### `957 ≤ p ≤ 1024`: 5 input limb(s) per entry, 9 output limbs -/
namespace C7

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + 5 * n * row)
private def destination (n row : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + 5 * n * n) + 72 * row

private theorem row_offset {n i : Nat} (hi : i < n) :
    5 * n * i + 5 * n ≤ 5 * n * n := by
  have hstep := Nat.mul_le_mul_left (5 * n) (show i + 1 ≤ n by omega)
  rw [Nat.mul_succ] at hstep
  exact hstep

private theorem square_bound {n : Nat} (dims : n ≤ 1024) :
    5 * n * n ≤ 5 * 1024 * 1024 := Nat.mul_le_mul (by omega) dims

private theorem swap_two (n : Nat) : n * n * 5 = 5 * n * n := by ring

private theorem address_bounds {n i j : Nat} (dims : n ≤ 1024) (hi : i < n) (hj : j < n) :
    source n i + 40 ≤ destination n j ∧ destination n j + 72 ≤ MEMORY_BYTES := by
  have hrow := row_offset hi
  have hsize := square_bound dims
  have hj' : j < 1024 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem sentinel_bound {n j : Nat} (dims : n ≤ 1024) (hj : j ≤ n) :
    destination n j + 72 ≤ MEMORY_BYTES := by
  have hsize := square_bound dims
  have : j ≤ 1024 := by omega
  unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem dst_align0 (n row : Nat) : (destination n row) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align1 (n row : Nat) : (destination n row + 8) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align2 (n row : Nat) : (destination n row + 16) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align3 (n row : Nat) : (destination n row + 24) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align4 (n row : Nat) : (destination n row + 32) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align5 (n row : Nat) : (destination n row + 40) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align6 (n row : Nat) : (destination n row + 48) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align7 (n row : Nat) : (destination n row + 56) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_align8 (n row : Nat) : (destination n row + 64) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem src_align0 (n row : Nat) : (source n row) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_align1 (n row : Nat) : (source n row + 8) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_align2 (n row : Nat) : (source n row + 16) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_align3 (n row : Nat) : (source n row + 24) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_align4 (n row : Nat) : (source n row + 32) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load0 : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  load1 : ∀ i < n, regions.permits image (word (source n i + 8)).toNat 8 false = true
  load2 : ∀ i < n, regions.permits image (word (source n i + 16)).toNat 8 false = true
  load3 : ∀ i < n, regions.permits image (word (source n i + 24)).toNat 8 false = true
  load4 : ∀ i < n, regions.permits image (word (source n i + 32)).toNat 8 false = true
  store0 : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  store1 : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true
  store2 : ∀ i < n, regions.permits image (word (destination n i + 16)).toNat 8 true = true
  store3 : ∀ i < n, regions.permits image (word (destination n i + 24)).toNat 8 true = true
  store4 : ∀ i < n, regions.permits image (word (destination n i + 32)).toNat 8 true = true
  store5 : ∀ i < n, regions.permits image (word (destination n i + 40)).toNat 8 true = true
  store6 : ∀ i < n, regions.permits image (word (destination n i + 48)).toNat 8 true = true
  store7 : ∀ i < n, regions.permits image (word (destination n i + 56)).toNat 8 true = true
  store8 : ∀ i < n, regions.permits image (word (destination n i + 64)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hlo : 957 ≤ p)
    (hp : p ≤ 1024) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1) := by
  have iw : inputLimbs p = 5 := inLimbs_c7 p hlo hp
  have ow : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 9 := outLimbs_c7 p hlo hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 8) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 16) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 24 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 24) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 32 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 32) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 8) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 16) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 24 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 24) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 32 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 32) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 40 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 40) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 48 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 48) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 56 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 56) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 64 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
        (destination n i + 64) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

/-- Reads land strictly below every write. -/
private theorem addr_ne {n i j a b : Nat} (dims : n ≤ 1024) (hi : i < n) (hj : j < n)
    (ha : a = source n i ∨ a = source n i + 8 ∨ a = source n i + 16 ∨ a = source n i + 24 ∨ a = source n i + 32)
    (hb : b = destination n j ∨ b = destination n j + 8 ∨ b = destination n j + 16 ∨ b = destination n j + 24 ∨ b = destination n j + 32 ∨ b = destination n j + 40 ∨ b = destination n j + 48 ∨ b = destination n j + 56 ∨ b = destination n j + 64) :
    word a ≠ word b := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact encoded_ne (by omega) (by omega) (by omega)

/-- Control and memory at the row boundary. -/
private structure AtRow (n index : Nat) (v0 v1 v2 v3 v4 : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x124c else 0x1294
  stride : s.getReg .x6 = word (40 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (5 * n * index))
  dst : s.getReg .x11 = word (destination n index)
  limit : s.getReg .x15 = word (destination n n)
  inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i
  inputs1 : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = v1 i
  inputs2 : ∀ i : Fin n, s.getMem (word (source n i.val + 16)) = v2 i
  inputs3 : ∀ i : Fin n, s.getMem (word (source n i.val + 24)) = v3 i
  inputs4 : ∀ i : Fin n, s.getMem (word (source n i.val + 32)) = v4 i
  outputs0 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val)) = v0 i
  outputs1 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 8)) = v1 i
  outputs2 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 16)) = v2 i
  outputs3 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 24)) = v3 i
  outputs4 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 32)) = v4 i
  outputs5 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 40)) = signWord (v4 i)
  outputs6 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 48)) = signWord (v4 i)
  outputs7 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 56)) = signWord (v4 i)
  outputs8 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 64)) = signWord (v4 i)

/-- The stride prologue: `x6 := 40 * n`. -/
private theorem seg_prologue {n : Nat} {s : State} {regions : MemoryRegions}
    (hpc : s.pc = 0x1240) (count : s.getReg .x12 = word n) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x124c ∧
      f.getReg .x6 = word (40 * n) ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let q0 := execInstrBr s (.SLLI .x6 .x12 3)
  let q1 := execInstrBr q0 (.SLLI .x7 .x12 5)
  let q2 := execInstrBr q1 (.ADD .x6 .x6 .x7)
  have at0 : q0.pc = 0x1244 := by change s.pc + 4 = _; rw [hpc]; rfl
  have at1 : q1.pc = 0x1248 := by change q0.pc + 4 = _; rw [at0]; rfl
  have at2 : q2.pc = 0x124c := by change q1.pc + 4 = _; rw [at1]; rfl
  have st0 : GuardedRuns regions image s q0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 144 (.base (.SLLI .x6 .x12 3)) (by decide) hpc rfl) rfl rfl
  have st1 : GuardedRuns regions image q0 q1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image q0 145 (.base (.SLLI .x7 .x12 5)) (by decide) at0 rfl) rfl rfl
  have st2 : GuardedRuns regions image q1 q2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image q1 146 (.base (.ADD .x6 .x6 .x7)) (by decide) at1 rfl) rfl rfl
  have strideEq : q2.getReg .x6 = word (40 * n) := by
    have e : q2.getReg .x6 = s.getReg .x12 <<< 3 + s.getReg .x12 <<< 5 := rfl
    rw [e, count, shl3, shl5, ← BitVec.ofNat_add]
    apply congrArg word; omega
  exact ⟨q2, st0.thenDo st1 |>.thenDo st2, at2, strideEq, rfl, rfl, rfl, fun _ => rfl⟩

private theorem seg_load0 {n index : Nat} {w0 w1 w2 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x124c)
    (hsrc : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (5 * n * index)))
    (hm0 : s.getMem (word (source n index)) = w0)
    (hm1 : s.getMem (word (source n index + 8)) = w1)
    (hm2 : s.getMem (word (source n index + 16)) = w2) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1258 ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      f.getReg .x16 = w0 ∧
      f.getReg .x17 = w1 ∧
      f.getReg .x18 = w2 ∧
      f.getReg .x19 = s.getReg .x19 ∧
      f.getReg .x20 = s.getReg .x20 ∧
      f.getReg .x9 = s.getReg .x9 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let t1 := execInstrBr s (.LD .x16 .x10 8)
  let t2 := execInstrBr t1 (.LD .x17 .x10 16)
  let t3 := execInstrBr t2 (.LD .x18 .x10 24)

  have at1 : t1.pc = 0x1250 := by change s.pc + 4 = _; rw [hpc]; rfl
  have at2 : t2.pc = 0x1254 := by change t1.pc + 4 = _; rw [at1]; rfl
  have at3 : t3.pc = 0x1258 := by change t2.pc + 4 = _; rw [at2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have sa0 : s.getReg .x10 + 8 = word (source n index) := by
    rw [hsrc]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok0 : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [sa0]; exact access_word (by omega) (src_align0 _ _)
  have sa1 : t1.getReg .x10 + 16 = word (source n index + 8) := by
    change s.getReg .x10 + 16 = _
    rw [hsrc]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok1 : accessValid (t1.getReg .x10 + 16) 8 = true := by
    rw [sa1]; exact access_word (by omega) (src_align1 _ _)
  have sa2 : t2.getReg .x10 + 24 = word (source n index + 16) := by
    change s.getReg .x10 + 24 = _
    rw [hsrc]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok2 : accessValid (t2.getReg .x10 + 24) 8 = true := by
    rw [sa2]; exact access_word (by omega) (src_align2 _ _)
  have val0 : t1.getReg .x16 = w0 := by
    change s.getMem (s.getReg .x10 + 8) = _
    rw [sa0]
    exact hm0
  have val1 : t2.getReg .x17 = w1 := by
    change t1.getMem (t1.getReg .x10 + 16) = _
    rw [sa1]
    change s.getMem (word (source n index + 8)) = _
    exact hm1
  have val2 : t3.getReg .x18 = w2 := by
    change t2.getMem (t2.getReg .x10 + 24) = _
    rw [sa2]
    change s.getMem (word (source n index + 16)) = _
    exact hm2
  have run0 : GuardedRuns regions image s t1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 147 (.base (.LD .x16 .x10 8)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [sa0]; exact access.load0 index hidx
    change (if accessValid (s.getReg .x10 + 8) 8 then some t1 else none) = _
    rw [ok0]; rfl
  have run1 : GuardedRuns regions image t1 t2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image t1 148 (.base (.LD .x17 .x10 16)) (by decide) at1 rfl)
    · change regions.permits image (t1.getReg .x10 + 16).toNat 8 false = true
      rw [sa1]; exact access.load1 index hidx
    change (if accessValid (t1.getReg .x10 + 16) 8 then some t2 else none) = _
    rw [ok1]; rfl
  have run2 : GuardedRuns regions image t2 t3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image t2 149 (.base (.LD .x18 .x10 24)) (by decide) at2 rfl)
    · change regions.permits image (t2.getReg .x10 + 24).toNat 8 false = true
      rw [sa2]; exact access.load2 index hidx
    change (if accessValid (t2.getReg .x10 + 24) 8 then some t3 else none) = _
    rw [ok2]; rfl
  exact ⟨t3, run0 |>.thenDo run1 |>.thenDo run2, at3, rfl, rfl, rfl, rfl, val0, val1, val2, rfl, rfl, rfl, fun _ => rfl⟩

private theorem seg_load1 {n index : Nat} {w3 w4 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x1258)
    (hsrc : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (5 * n * index)))
    (hm3 : s.getMem (word (source n index + 24)) = w3)
    (hm4 : s.getMem (word (source n index + 32)) = w4) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1264 ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      f.getReg .x16 = s.getReg .x16 ∧
      f.getReg .x17 = s.getReg .x17 ∧
      f.getReg .x18 = s.getReg .x18 ∧
      f.getReg .x19 = w3 ∧
      f.getReg .x20 = w4 ∧
      f.getReg .x9 = signWord w4 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let t1 := execInstrBr s (.LD .x19 .x10 32)
  let t2 := execInstrBr t1 (.LD .x20 .x10 40)
  let t3 := execInstrBr t2 (.SRAI .x9 .x20 63)

  have at1 : t1.pc = 0x125c := by change s.pc + 4 = _; rw [hpc]; rfl
  have at2 : t2.pc = 0x1260 := by change t1.pc + 4 = _; rw [at1]; rfl
  have at3 : t3.pc = 0x1264 := by change t2.pc + 4 = _; rw [at2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have sa3 : s.getReg .x10 + 32 = word (source n index + 24) := by
    rw [hsrc]; change word _ + word 32 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok3 : accessValid (s.getReg .x10 + 32) 8 = true := by
    rw [sa3]; exact access_word (by omega) (src_align3 _ _)
  have sa4 : t1.getReg .x10 + 40 = word (source n index + 32) := by
    change s.getReg .x10 + 40 = _
    rw [hsrc]; change word _ + word 40 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have ok4 : accessValid (t1.getReg .x10 + 40) 8 = true := by
    rw [sa4]; exact access_word (by omega) (src_align4 _ _)
  have val3 : t1.getReg .x19 = w3 := by
    change s.getMem (s.getReg .x10 + 32) = _
    rw [sa3]
    exact hm3
  have val4 : t2.getReg .x20 = w4 := by
    change t1.getMem (t1.getReg .x10 + 40) = _
    rw [sa4]
    change s.getMem (word (source n index + 32)) = _
    exact hm4
  have signed : t3.getReg .x9 = signWord w4 := by
    have reduce : t3.getReg .x9 = BitVec.sshiftRight (t2.getReg .x20) 63 := rfl
    rw [reduce, val4]
  have run0 : GuardedRuns regions image s t1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 150 (.base (.LD .x19 .x10 32)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x10 + 32).toNat 8 false = true
      rw [sa3]; exact access.load3 index hidx
    change (if accessValid (s.getReg .x10 + 32) 8 then some t1 else none) = _
    rw [ok3]; rfl
  have run1 : GuardedRuns regions image t1 t2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image t1 151 (.base (.LD .x20 .x10 40)) (by decide) at1 rfl)
    · change regions.permits image (t1.getReg .x10 + 40).toNat 8 false = true
      rw [sa4]; exact access.load4 index hidx
    change (if accessValid (t1.getReg .x10 + 40) 8 then some t2 else none) = _
    rw [ok4]; rfl
  have run2 : GuardedRuns regions image t2 t3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t2 152 (.base (.SRAI .x9 .x20 63)) (by decide) at2 rfl) rfl rfl
  exact ⟨t3, run0 |>.thenDo run1 |>.thenDo run2, at3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, val3, val4, signed, fun _ => rfl⟩

private theorem seg_store0 {n index : Nat} {u16 u17 u18 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x1264)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr16 : s.getReg .x16 = u16)
    (hr17 : s.getReg .x17 = u17)
    (hr18 : s.getReg .x18 = u18) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1270 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 16) then u18
        else if a = word (destination n index + 8) then u17
        else if a = word (destination n index) then u16
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x16 0)
  let u2 := execInstrBr u1 (.SD .x11 .x17 8)
  let u3 := execInstrBr u2 (.SD .x11 .x18 16)

  have bt1 : u1.pc = 0x1268 := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x126c := by change u1.pc + 4 = _; rw [bt1]; rfl
  have bt3 : u3.pc = 0x1270 := by change u2.pc + 4 = _; rw [bt2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da0 : s.getReg .x11 + 0#64 = word (destination n index) := by
    rw [BitVec.add_zero]; exact hdst
  have dok0 : accessValid (s.getReg .x11 + 0#64) 8 = true := by
    rw [da0]; exact access_word (by omega) (dst_align0 _ _)
  have da1 : u1.getReg .x11 + 8#64 = word (destination n index + 8) := by
    change s.getReg .x11 + 8#64 = _
    rw [hdst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
  have dok1 : accessValid (u1.getReg .x11 + 8#64) 8 = true := by
    rw [da1]; exact access_word (by omega) (dst_align1 _ _)
  have da2 : u2.getReg .x11 + 16#64 = word (destination n index + 16) := by
    change s.getReg .x11 + 16#64 = _
    rw [hdst]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]
  have dok2 : accessValid (u2.getReg .x11 + 16#64) 8 = true := by
    rw [da2]; exact access_word (by omega) (dst_align2 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 153 (.base (.SD .x11 .x16 0)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [da0]; exact access.store0 index hidx
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some u1 else none) = _
    rw [dok0]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 154 (.base (.SD .x11 .x17 8)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 8#64).toNat 8 true = true
      rw [da1]; exact access.store1 index hidx
    change (if accessValid (u1.getReg .x11 + 8#64) 8 then some u2 else none) = _
    rw [dok1]; rfl
  have srun2 : GuardedRuns regions image u2 u3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u2 155 (.base (.SD .x11 .x18 16)) (by decide) bt2 rfl)
    · change regions.permits image (u2.getReg .x11 + 16#64).toNat 8 true = true
      rw [da2]; exact access.store2 index hidx
    change (if accessValid (u2.getReg .x11 + 16#64) 8 then some u3 else none) = _
    rw [dok2]; rfl
  refine ⟨u3, srun0 |>.thenDo srun1 |>.thenDo srun2, bt3, fun _ => rfl, fun a => ?_⟩
  change (u2.setMem (u2.getReg .x11 + 16#64) (u2.getReg .x18)).getMem a = _
  rw [readMem_writeMem, da2, show u2.getReg .x18 = u18 from hr18]
  change (if a = word (destination n index + 16) then u18
    else (u1.setMem (u1.getReg .x11 + 8#64) (u1.getReg .x17)).getMem a) = _
  rw [readMem_writeMem, da1, show u1.getReg .x17 = u17 from hr17]
  change (if a = word (destination n index + 16) then u18
    else if a = word (destination n index + 8) then u17
    else (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x16)).getMem a) = _
  rw [BitVec.add_zero, readMem_writeMem, hdst, hr16]

private theorem seg_store1 {n index : Nat} {u19 u20 u9 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x1270)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr19 : s.getReg .x19 = u19)
    (hr20 : s.getReg .x20 = u20)
    (hr9 : s.getReg .x9 = u9) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x127c ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 40) then u9
        else if a = word (destination n index + 32) then u20
        else if a = word (destination n index + 24) then u19
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x19 24)
  let u2 := execInstrBr u1 (.SD .x11 .x20 32)
  let u3 := execInstrBr u2 (.SD .x11 .x9 40)

  have bt1 : u1.pc = 0x1274 := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x1278 := by change u1.pc + 4 = _; rw [bt1]; rfl
  have bt3 : u3.pc = 0x127c := by change u2.pc + 4 = _; rw [bt2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da3 : s.getReg .x11 + 24#64 = word (destination n index + 24) := by
    rw [hdst]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]
  have dok3 : accessValid (s.getReg .x11 + 24#64) 8 = true := by
    rw [da3]; exact access_word (by omega) (dst_align3 _ _)
  have da4 : u1.getReg .x11 + 32#64 = word (destination n index + 32) := by
    change s.getReg .x11 + 32#64 = _
    rw [hdst]; change word _ + word 32 = _
    rw [← BitVec.ofNat_add]
  have dok4 : accessValid (u1.getReg .x11 + 32#64) 8 = true := by
    rw [da4]; exact access_word (by omega) (dst_align4 _ _)
  have da5 : u2.getReg .x11 + 40#64 = word (destination n index + 40) := by
    change s.getReg .x11 + 40#64 = _
    rw [hdst]; change word _ + word 40 = _
    rw [← BitVec.ofNat_add]
  have dok5 : accessValid (u2.getReg .x11 + 40#64) 8 = true := by
    rw [da5]; exact access_word (by omega) (dst_align5 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 156 (.base (.SD .x11 .x19 24)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 24#64).toNat 8 true = true
      rw [da3]; exact access.store3 index hidx
    change (if accessValid (s.getReg .x11 + 24#64) 8 then some u1 else none) = _
    rw [dok3]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 157 (.base (.SD .x11 .x20 32)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 32#64).toNat 8 true = true
      rw [da4]; exact access.store4 index hidx
    change (if accessValid (u1.getReg .x11 + 32#64) 8 then some u2 else none) = _
    rw [dok4]; rfl
  have srun2 : GuardedRuns regions image u2 u3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u2 158 (.base (.SD .x11 .x9 40)) (by decide) bt2 rfl)
    · change regions.permits image (u2.getReg .x11 + 40#64).toNat 8 true = true
      rw [da5]; exact access.store5 index hidx
    change (if accessValid (u2.getReg .x11 + 40#64) 8 then some u3 else none) = _
    rw [dok5]; rfl
  refine ⟨u3, srun0 |>.thenDo srun1 |>.thenDo srun2, bt3, fun _ => rfl, fun a => ?_⟩
  change (u2.setMem (u2.getReg .x11 + 40#64) (u2.getReg .x9)).getMem a = _
  rw [readMem_writeMem, da5, show u2.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 40) then u9
    else (u1.setMem (u1.getReg .x11 + 32#64) (u1.getReg .x20)).getMem a) = _
  rw [readMem_writeMem, da4, show u1.getReg .x20 = u20 from hr20]
  change (if a = word (destination n index + 40) then u9
    else if a = word (destination n index + 32) then u20
    else (s.setMem (s.getReg .x11 + 24#64) (s.getReg .x19)).getMem a) = _
  rw [readMem_writeMem, da3, show s.getReg .x19 = u19 from hr19]

private theorem seg_store2 {n index : Nat} {u9 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n)
    (hpc : s.pc = 0x127c)
    (hdst : s.getReg .x11 = word (destination n index))
    (hr9 : s.getReg .x9 = u9) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1288 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 64) then u9
        else if a = word (destination n index + 56) then u9
        else if a = word (destination n index + 48) then u9
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x9 48)
  let u2 := execInstrBr u1 (.SD .x11 .x9 56)
  let u3 := execInstrBr u2 (.SD .x11 .x9 64)

  have bt1 : u1.pc = 0x1280 := by change s.pc + 4 = _; rw [hpc]; rfl
  have bt2 : u2.pc = 0x1284 := by change u1.pc + 4 = _; rw [bt1]; rfl
  have bt3 : u3.pc = 0x1288 := by change u2.pc + 4 = _; rw [bt2]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have da6 : s.getReg .x11 + 48#64 = word (destination n index + 48) := by
    rw [hdst]; change word _ + word 48 = _
    rw [← BitVec.ofNat_add]
  have dok6 : accessValid (s.getReg .x11 + 48#64) 8 = true := by
    rw [da6]; exact access_word (by omega) (dst_align6 _ _)
  have da7 : u1.getReg .x11 + 56#64 = word (destination n index + 56) := by
    change s.getReg .x11 + 56#64 = _
    rw [hdst]; change word _ + word 56 = _
    rw [← BitVec.ofNat_add]
  have dok7 : accessValid (u1.getReg .x11 + 56#64) 8 = true := by
    rw [da7]; exact access_word (by omega) (dst_align7 _ _)
  have da8 : u2.getReg .x11 + 64#64 = word (destination n index + 64) := by
    change s.getReg .x11 + 64#64 = _
    rw [hdst]; change word _ + word 64 = _
    rw [← BitVec.ofNat_add]
  have dok8 : accessValid (u2.getReg .x11 + 64#64) 8 = true := by
    rw [da8]; exact access_word (by omega) (dst_align8 _ _)
  have srun0 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 159 (.base (.SD .x11 .x9 48)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 48#64).toNat 8 true = true
      rw [da6]; exact access.store6 index hidx
    change (if accessValid (s.getReg .x11 + 48#64) 8 then some u1 else none) = _
    rw [dok6]; rfl
  have srun1 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 160 (.base (.SD .x11 .x9 56)) (by decide) bt1 rfl)
    · change regions.permits image (u1.getReg .x11 + 56#64).toNat 8 true = true
      rw [da7]; exact access.store7 index hidx
    change (if accessValid (u1.getReg .x11 + 56#64) 8 then some u2 else none) = _
    rw [dok7]; rfl
  have srun2 : GuardedRuns regions image u2 u3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u2 161 (.base (.SD .x11 .x9 64)) (by decide) bt2 rfl)
    · change regions.permits image (u2.getReg .x11 + 64#64).toNat 8 true = true
      rw [da8]; exact access.store8 index hidx
    change (if accessValid (u2.getReg .x11 + 64#64) 8 then some u3 else none) = _
    rw [dok8]; rfl
  refine ⟨u3, srun0 |>.thenDo srun1 |>.thenDo srun2, bt3, fun _ => rfl, fun a => ?_⟩
  change (u2.setMem (u2.getReg .x11 + 64#64) (u2.getReg .x9)).getMem a = _
  rw [readMem_writeMem, da8, show u2.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 64) then u9
    else (u1.setMem (u1.getReg .x11 + 56#64) (u1.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da7, show u1.getReg .x9 = u9 from hr9]
  change (if a = word (destination n index + 64) then u9
    else if a = word (destination n index + 56) then u9
    else (s.setMem (s.getReg .x11 + 48#64) (s.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, da6, show s.getReg .x9 = u9 from hr9]

/-- `add x10, x10, x6; addi x11, x11, 72; bne x11, x15, -68`. -/
private theorem seg_advance {n index : Nat} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 1024) (hidx : index < n) (hpc : s.pc = 0x1288)
    (hdst : s.getReg .x11 = word (destination n index))
    (hlim : s.getReg .x15 = word (destination n n)) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧
      f.pc = (if index + 1 < n then 0x124c else 0x1294) ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 + s.getReg .x6 ∧
      f.getReg .x11 = word (destination n (index + 1)) ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let z1 := execInstrBr s (.ADD .x10 .x10 .x6)
  let z2 := execInstrBr z1 (.ADDI .x11 .x11 72)
  let next := execInstrBr z2 (.BNE .x11 .x15 (-68))

  have az1 : z1.pc = 0x128c := by change s.pc + 4 = _; rw [hpc]; rfl
  have az2 : z2.pc = 0x1290 := by change z1.pc + 4 = _; rw [az1]; rfl

  have advanceSrc : GuardedRuns regions image s z1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 162 (.base (.ADD .x10 .x10 .x6)) (by decide) hpc rfl) rfl rfl
  have advanceDst : GuardedRuns regions image z1 z2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image z1 163 (.base (.ADDI .x11 .x11 72)) (by decide) az1 rfl) rfl rfl
  have branch : GuardedRuns regions image z2 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image z2 164 (.base (.BNE .x11 .x15 (-68))) (by decide) az2 rfl)
    rfl rfl

  have dstNext : z2.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 72 = _
    rw [hdst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : z2.getReg .x15 = word (destination n n) := hlim

  have nextPC : next.pc = if index + 1 < n then 0x124c else 0x1294 := by
    by_cases more : index + 1 < n
    · have h1 := sentinel_bound dims (show index + 1 ≤ n by omega)
      have h2 := sentinel_bound dims (le_refl n)
      unfold MEMORY_BYTES at h1 h2
      have hne : z2.getReg .x11 ≠ z2.getReg .x15 := by
        rw [dstNext, limitSame]
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [next, execInstrBr, hne, more, MachineState.setPC, az2, signExtend13]
    · have same : index + 1 = n := by omega
      have heq : z2.getReg .x11 = z2.getReg .x15 := by
        rw [dstNext, limitSame, same]
      simp [next, execInstrBr, heq, more, MachineState.setPC, az2]
  have nextRegs (r : Reg) : next.getReg r = z2.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = z2.getMem a := by
    dsimp [next, execInstrBr]; split <;> simp

  exact ⟨next, advanceSrc.thenDo advanceDst |>.thenDo branch, nextPC,
    (nextRegs .x6).trans rfl, (nextRegs .x10).trans rfl, (nextRegs .x11).trans dstNext,
    (nextRegs .x15).trans rfl, fun a => (nextMem a).trans rfl⟩

private theorem row_step {n index : Nat} {v0 v1 v2 v3 v4 : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (hidx : index < n) (row : AtRow n index v0 v1 v2 v3 v4 s) :
    ∃ next, GuardedRuns regions image s next 18 18 ∧ AtRow n (index + 1) v0 v1 v2 v3 v4 next := by
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have rpc : s.pc = 0x124c := row.pc.trans (if_pos hidx)
  obtain ⟨L0f, L0run, L0pc, L06, L010, L011, L015, L0v0, L0v1, L0v2, L0v3, L0v4, L0s9, L0mem⟩ :=
    seg_load0 access dims hidx rpc (row.src) (row.inputs0 ⟨index, hidx⟩) (row.inputs1 ⟨index, hidx⟩) (row.inputs2 ⟨index, hidx⟩)
  obtain ⟨L1f, L1run, L1pc, L16, L110, L111, L115, L1v0, L1v1, L1v2, L1v3, L1v4, L1s9, L1mem⟩ :=
    seg_load1 access dims hidx L0pc ((L010).trans (row.src)) ((L0mem _).trans (row.inputs3 ⟨index, hidx⟩)) ((L0mem _).trans (row.inputs4 ⟨index, hidx⟩))
  have Ldst : L1f.getReg .x11 = word (destination n index) :=
    (L111).trans ((L011).trans (row.dst))
  have Llim : L1f.getReg .x15 = word (destination n n) :=
    (L115).trans ((L015).trans (row.limit))
  have Lstr : L1f.getReg .x6 = word (40 * n) :=
    (L16).trans ((L06).trans (row.stride))
  have Lsrc : L1f.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (5 * n * index)) :=
    (L110).trans ((L010).trans (row.src))
  have Lval0 : L1f.getReg .x16 = v0 ⟨index, hidx⟩ :=
    (L1v0).trans (L0v0)
  have Lval1 : L1f.getReg .x17 = v1 ⟨index, hidx⟩ :=
    (L1v1).trans (L0v1)
  have Lval2 : L1f.getReg .x18 = v2 ⟨index, hidx⟩ :=
    (L1v2).trans (L0v2)
  have Lval3 : L1f.getReg .x19 = v3 ⟨index, hidx⟩ :=
    L1v3
  have Lval4 : L1f.getReg .x20 = v4 ⟨index, hidx⟩ :=
    L1v4
  have Lsign : L1f.getReg .x9 = signWord (v4 ⟨index, hidx⟩) :=
    L1s9
  obtain ⟨S0f, S0run, S0pc, S0regs, S0mem⟩ :=
    seg_store0 access dims hidx L1pc Ldst Lval0 Lval1 Lval2
  obtain ⟨S1f, S1run, S1pc, S1regs, S1mem⟩ :=
    seg_store1 access dims hidx S0pc ((S0regs .x11).trans (Ldst)) ((S0regs .x19).trans (Lval3)) ((S0regs .x20).trans (Lval4)) ((S0regs .x9).trans (Lsign))
  obtain ⟨S2f, S2run, S2pc, S2regs, S2mem⟩ :=
    seg_store2 access dims hidx S1pc ((S1regs .x11).trans (((S0regs .x11).trans (Ldst)))) ((S1regs .x9).trans (((S0regs .x9).trans (Lsign))))
  obtain ⟨next, Arun, Apc, A6, A10, A11, A15, Amem⟩ :=
    seg_advance dims hidx S2pc ((S2regs .x11).trans (((S1regs .x11).trans (((S0regs .x11).trans (Ldst)))))) ((S2regs .x15).trans (((S1regs .x15).trans (((S0regs .x15).trans (Llim))))))
  refine ⟨next, ?_, ?_⟩
  · exact L0run |>.thenDo L1run |>.thenDo S0run |>.thenDo S1run |>.thenDo S2run |>.thenDo Arun
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n index + 64) then signWord (v4 ⟨index, hidx⟩)
      else if a = word (destination n index + 56) then signWord (v4 ⟨index, hidx⟩)
      else if a = word (destination n index + 48) then signWord (v4 ⟨index, hidx⟩)
      else if a = word (destination n index + 40) then signWord (v4 ⟨index, hidx⟩)
      else if a = word (destination n index + 32) then v4 ⟨index, hidx⟩
      else if a = word (destination n index + 24) then v3 ⟨index, hidx⟩
      else if a = word (destination n index + 16) then v2 ⟨index, hidx⟩
      else if a = word (destination n index + 8) then v1 ⟨index, hidx⟩
      else if a = word (destination n index) then v0 ⟨index, hidx⟩
      else s.getMem a := by
    rw [Amem a, S2mem a, S1mem a, S0mem a, L1mem a, L0mem a]
  have strideSame : S2f.getReg .x6 = word (40 * n) := ((S2regs .x6).trans (((S1regs .x6).trans (((S0regs .x6).trans (Lstr))))))
  have srcSame : S2f.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (5 * n * index)) :=
    ((S2regs .x10).trans (((S1regs .x10).trans (((S0regs .x10).trans (Lsrc))))))
  have limitSame : S2f.getReg .x15 = word (destination n n) := ((S2regs .x15).trans (((S1regs .x15).trans (((S0regs .x15).trans (Llim))))))
  have dne0_1 : word (destination n index) ≠ word (destination n index + 8) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_2 : word (destination n index) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_3 : word (destination n index) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_4 : word (destination n index) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_5 : word (destination n index) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_6 : word (destination n index) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_7 : word (destination n index) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne0_8 : word (destination n index) ≠ word (destination n index + 64) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_2 : word (destination n index + 8) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_3 : word (destination n index + 8) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_4 : word (destination n index + 8) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_5 : word (destination n index + 8) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_6 : word (destination n index + 8) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_7 : word (destination n index + 8) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne1_8 : word (destination n index + 8) ≠ word (destination n index + 64) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_3 : word (destination n index + 16) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_4 : word (destination n index + 16) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_5 : word (destination n index + 16) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_6 : word (destination n index + 16) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_7 : word (destination n index + 16) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne2_8 : word (destination n index + 16) ≠ word (destination n index + 64) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_4 : word (destination n index + 24) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_5 : word (destination n index + 24) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_6 : word (destination n index + 24) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_7 : word (destination n index + 24) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne3_8 : word (destination n index + 24) ≠ word (destination n index + 64) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_5 : word (destination n index + 32) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_6 : word (destination n index + 32) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_7 : word (destination n index + 32) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne4_8 : word (destination n index + 32) ≠ word (destination n index + 64) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne5_6 : word (destination n index + 40) ≠ word (destination n index + 48) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne5_7 : word (destination n index + 40) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne5_8 : word (destination n index + 40) ≠ word (destination n index + 64) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne6_7 : word (destination n index + 48) ≠ word (destination n index + 56) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne6_8 : word (destination n index + 48) ≠ word (destination n index + 64) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have dne7_8 : word (destination n index + 56) ≠ word (destination n index + 64) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  refine ⟨Apc, ?_, ?_, A11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact A6.trans strideSame
  · rw [A10, srcSame, strideSame, ← BitVec.ofNat_add]
    apply congrArg word; ring
  · exact A15.trans limitSame
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inl rfl)),
      row.inputs0]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inl rfl)),
      row.inputs1]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)),
      row.inputs2]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inl rfl)),
      row.inputs3]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))) (Or.inl rfl)),
      row.inputs4]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne0_8, if_neg dne0_7, if_neg dne0_6, if_neg dne0_5, if_neg dne0_4, if_neg dne0_3, if_neg dne0_2, if_neg dne0_1, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one8 : word (destination n i.val) ≠ word (destination n index + 64) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one7 : word (destination n i.val) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one8, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs0 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne1_8, if_neg dne1_7, if_neg dne1_6, if_neg dne1_5, if_neg dne1_4, if_neg dne1_3, if_neg dne1_2, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one8 : word (destination n i.val + 8) ≠ word (destination n index + 64) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one7 : word (destination n i.val + 8) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 8) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 8) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 8) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 8) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 8) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 8) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one8, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs1 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne2_8, if_neg dne2_7, if_neg dne2_6, if_neg dne2_5, if_neg dne2_4, if_neg dne2_3, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one8 : word (destination n i.val + 16) ≠ word (destination n index + 64) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one7 : word (destination n i.val + 16) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 16) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 16) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 16) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 16) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 16) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 16) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 16) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one8, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs2 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne3_8, if_neg dne3_7, if_neg dne3_6, if_neg dne3_5, if_neg dne3_4, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one8 : word (destination n i.val + 24) ≠ word (destination n index + 64) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one7 : word (destination n i.val + 24) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 24) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 24) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 24) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 24) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 24) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 24) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 24) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one8, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs3 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne4_8, if_neg dne4_7, if_neg dne4_6, if_neg dne4_5, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one8 : word (destination n i.val + 32) ≠ word (destination n index + 64) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one7 : word (destination n i.val + 32) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 32) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 32) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 32) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 32) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 32) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 32) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 32) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one8, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs4 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne5_8, if_neg dne5_7, if_neg dne5_6, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one8 : word (destination n i.val + 40) ≠ word (destination n index + 64) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one7 : word (destination n i.val + 40) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 40) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 40) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 40) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 40) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 40) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 40) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 40) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one8, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs5 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne6_8, if_neg dne6_7, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one8 : word (destination n i.val + 48) ≠ word (destination n index + 64) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one7 : word (destination n i.val + 48) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 48) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 48) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 48) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 48) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 48) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 48) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 48) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one8, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs6 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg dne7_8, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one8 : word (destination n i.val + 56) ≠ word (destination n index + 64) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one7 : word (destination n i.val + 56) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 56) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 56) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 56) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 56) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 56) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 56) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 56) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one8, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs7 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have one8 : word (destination n i.val + 64) ≠ word (destination n index + 64) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one7 : word (destination n i.val + 64) ≠ word (destination n index + 56) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one6 : word (destination n i.val + 64) ≠ word (destination n index + 48) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one5 : word (destination n i.val + 64) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one4 : word (destination n i.val + 64) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one3 : word (destination n i.val + 64) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one2 : word (destination n i.val + 64) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one1 : word (destination n i.val + 64) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have one0 : word (destination n i.val + 64) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg one8, if_neg one7, if_neg one6, if_neg one5, if_neg one4, if_neg one3, if_neg one2, if_neg one1, if_neg one0, row.outputs8 i (by omega)]

private theorem copy_rows {n : Nat} {v0 v1 v2 v3 v4 : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 1024)
    (initial : AtRow n 0 v0 v1 v2 v3 v4 start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (18 * k) (18 * k) ∧
      AtRow n k v0 v1 v2 v3 v4 finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (v0 v1 v2 v3 v4 : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 1024)
    (enough : 18 * n + 8 ≤ fuel)
    (limb : s.getReg .x13 = word 5) (olk : s.getReg .x14 = word 9) (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i)
    (inputs1 : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = v1 i)
    (inputs2 : ∀ i : Fin n, s.getMem (word (source n i.val + 16)) = v2 i)
    (inputs3 : ∀ i : Fin n, s.getMem (word (source n i.val + 24)) = v3 i)
    (inputs4 : ∀ i : Fin n, s.getMem (word (source n i.val + 32)) = v4 i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = v0 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = v1 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 16)) = v2 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 24)) = v3 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 32)) = v4 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 40)) = signWord (v4 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 48)) = signWord (v4 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 56)) = signWord (v4 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 64)) = signWord (v4 i)) ∧
      result.cycles = 18 * n + 8 := by
  have D0key : s.getReg .x13 = (5 : Word) := by rw [limb]; rfl
  obtain ⟨D0f, D0run, D0pc, D0r10, D0r11, D0r12, D0r13, D0r14, D0r15, D0mem⟩ := disp_eq_0 pc D0key
  have Pcount : D0f.getReg .x12 = word n :=
    (D0r12).trans (count)
  obtain ⟨start, Prun, Ppc, P6, P10, P11, P15, Pmem⟩ :=
    seg_prologue D0pc Pcount
  have atZero : AtRow n 0 v0 v1 v2 v3 v4 start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · rw [Ppc, if_pos (by omega)]
    · exact P6
    · rw [P10, (D0r10).trans (src)]
      try simp
    · rw [P11, (D0r11).trans (dst)]
      try simp [destination]
    · rw [P15, (D0r15).trans (limit)]
    · intro i
      simp only [Pmem, D0mem]
      exact inputs0 i
    · intro i
      simp only [Pmem, D0mem]
      exact inputs1 i
    · intro i
      simp only [Pmem, D0mem]
      exact inputs2 i
    · intro i
      simp only [Pmem, D0mem]
      exact inputs3 i
    · intro i
      simp only [Pmem, D0mem]
      exact inputs4 i
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1294 := by simpa using copied.pc
  let h1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let h2 := execInstrBr h1 (.ADDI .x10 .x0 0)
  have bh1 : h1.pc = 0x1298 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have bh2 : h2.pc = 0x129c := by change h1.pc + 4 = _; rw [bh1]; rfl
  have setHalt : GuardedRuns regions image finish h1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 165 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image h1 h2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image h1 166 (.base (.ADDI .x10 .x0 0)) (by decide) bh1 rfl) rfl rfl
  have steps := D0run |>.thenDo Prun |>.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image h2 167 (.base .ECALL) (by decide) bh2 rfl) rfl rfl
    (fuel - (18 * n + 8))
  dsimp only
  rw [show fuel = (2 + 3 + 18 * n + 1 + 1)
    + (fuel - (18 * n + 8) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs0 i i.isLt, fun i => copied.outputs1 i i.isLt, fun i => copied.outputs2 i i.isLt, fun i => copied.outputs3 i i.isLt, fun i => copied.outputs4 i i.isLt, fun i => copied.outputs5 i i.isLt, fun i => copied.outputs6 i i.isLt, fun i => copied.outputs7 i i.isLt, fun i => copied.outputs8 i i.isLt, by dsimp; omega⟩

theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p)
    (hlo : 957 ≤ p) (hp : p ≤ 1024) (S : Nat) (enough : 18 * n + 8 ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))
    result.exit = .success ∧ riscvDimensionOutput p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 18 * n + 8 := by
  let initial := riscvDimensionInitial p image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
  have iw : inputLimbs p = 5 := inLimbs_c7 p hlo hp
  have ow : outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = 9 := outLimbs_c7 p hlo hp
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    unfold riscvDimensionOutputBase inputBytes destination
    rw [iw]
    ring
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have initial0 : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = signedLimb (basis i ⟨0, pos⟩) 0 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 0 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1)
        = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have initial1 : ∀ i : Fin n, initial.getMem (word (source n i.val + 8))
      = signedLimb (basis i ⟨0, pos⟩) 1 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 1 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 1 + 1)
        = source n i.val + 8 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have initial2 : ∀ i : Fin n, initial.getMem (word (source n i.val + 16))
      = signedLimb (basis i ⟨0, pos⟩) 2 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 2 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 2 + 1)
        = source n i.val + 16 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have initial3 : ∀ i : Fin n, initial.getMem (word (source n i.val + 24))
      = signedLimb (basis i ⟨0, pos⟩) 3 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 3 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 3 + 1)
        = source n i.val + 24 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have initial4 : ∀ i : Fin n, initial.getMem (word (source n i.val + 32))
      = signedLimb (basis i ⟨0, pos⟩) 4 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1
      i 4 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 4 + 1)
        = source n i.val + 32 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have limbKey : initial.getReg .x13 = word 5 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 5
    rw [iw]
  have olKey : initial.getReg .x14 = word 9 := by
    change BitVec.ofNat 64 (outputLimbs p 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1) = word 9
    rw [ow]
  obtain ⟨succeeded, out0, out1, out2, out3, out4, out5, out6, out7, out8, cycles⟩ := execute_copy initial
    (fun i => signedLimb (basis i ⟨0, pos⟩) 0) (fun i => signedLimb (basis i ⟨0, pos⟩) 1) (fun i => signedLimb (basis i ⟨0, pos⟩) 2) (fun i => signedLimb (basis i ⟨0, pos⟩) 3) (fun i => signedLimb (basis i ⟨0, pos⟩) 4)
    (copyAccess pos hn hlo hp S) pos (by omega) enough limbKey olKey rfl rfl
    (congrArg word base) rfl (congrArg word limitEq) initial0 initial1 initial2 initial3 initial4
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 319 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_c7 p hp)
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 319 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 319 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo2 : -(2:Int) ^ (64 * 5 - 1) ≤ basis i ⟨0, pos⟩ := (abs_lt.mp habs).1.le
  have hhi2 : basis i ⟨0, pos⟩ < (2:Int) ^ (64 * 5 - 1) := (abs_lt.mp habs).2
  have addr0 : riscvDimensionOutputBase p n + 8 * (i.val * 9 + 0)
      = destination n i.val := by
    rw [base]; unfold destination; omega
  have addr1 : riscvDimensionOutputBase p n + 8 * (i.val * 9 + 1)
      = destination n i.val + 8 := by
    rw [base]; unfold destination; omega
  have addr2 : riscvDimensionOutputBase p n + 8 * (i.val * 9 + 2)
      = destination n i.val + 16 := by
    rw [base]; unfold destination; omega
  have addr3 : riscvDimensionOutputBase p n + 8 * (i.val * 9 + 3)
      = destination n i.val + 24 := by
    rw [base]; unfold destination; omega
  have addr4 : riscvDimensionOutputBase p n + 8 * (i.val * 9 + 4)
      = destination n i.val + 32 := by
    rw [base]; unfold destination; omega
  have addr5 : riscvDimensionOutputBase p n + 8 * (i.val * 9 + 5)
      = destination n i.val + 40 := by
    rw [base]; unfold destination; omega
  have addr6 : riscvDimensionOutputBase p n + 8 * (i.val * 9 + 6)
      = destination n i.val + 48 := by
    rw [base]; unfold destination; omega
  have addr7 : riscvDimensionOutputBase p n + 8 * (i.val * 9 + 7)
      = destination n i.val + 56 := by
    rw [base]; unfold destination; omega
  have addr8 : riscvDimensionOutputBase p n + 8 * (i.val * 9 + 8)
      = destination n i.val + 64 := by
    rw [base]; unfold destination; omega
  have key0 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 9 + 0)))
        = signedLimb (basis i ⟨0, pos⟩) 0 := by
    rw [addr0, out0 i]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 9 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, out1 i]
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 9 + 2)))
        = signedLimb (basis i ⟨0, pos⟩) 2 := by
    rw [addr2, out2 i]
  have key3 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 9 + 3)))
        = signedLimb (basis i ⟨0, pos⟩) 3 := by
    rw [addr3, out3 i]
  have key4 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 9 + 4)))
        = signedLimb (basis i ⟨0, pos⟩) 4 := by
    rw [addr4, out4 i]
  have key5 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 9 + 5)))
        = signedLimb (basis i ⟨0, pos⟩) 5 := by
    rw [addr5, out5 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 5) (j := 5) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key6 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 9 + 6)))
        = signedLimb (basis i ⟨0, pos⟩) 6 := by
    rw [addr6, out6 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 5) (j := 6) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key7 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 9 + 7)))
        = signedLimb (basis i ⟨0, pos⟩) 7 := by
    rw [addr7, out7 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 5) (j := 7) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key8 : (execute image W initial
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 9 + 8)))
        = signedLimb (basis i ⟨0, pos⟩) 8 := by
    rw [addr8, out8 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 5) (j := 8) (by omega)
      hlo2 hhi2 (by omega)).symm
  simp only [riscvDimensionOutput, ow]
  rw [decodeSigned_congr 9 _ (signedLimb (basis i ⟨0, pos⟩)) (by
    intro j hj
    interval_cases j
    · exact key0
    · exact key1
    · exact key2
    · exact key3
    · exact key4
    · exact key5
    · exact key6
    · exact key7
    · exact key8)]
  refine decodeSigned_signedLimb (by decide) _ ?_ ?_
  · exact le_trans (by norm_num) (abs_lt.mp habs).1.le
  · exact lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)

end C7


/-- The two-level dispatch covers all 8 admitted `(il, ol)` keys. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 1024)
    (S : Nat) (enough : 18 * p + 8 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1)
      (some (dimensionRegions p n image S 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1))
    result.exit = .success ∧ riscvDimensionOutput p n 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 18 * p + 8 := by
  by_cases hb0 : p ≤ 188
  · obtain ⟨halted, out, cyc⟩ := C0.solve basis pos hn (by omega) hb0 S
      (show 11 * n + 12 ≤ W by omega) input
    exact ⟨halted, out, by omega⟩
  · by_cases hb1 : p ≤ 256
    · obtain ⟨halted, out, cyc⟩ := C1.solve basis pos hn (by omega) hb1 S
        (show 12 * n + 14 ≤ W by omega) input
      exact ⟨halted, out, by omega⟩
    · by_cases hb2 : p ≤ 444
      · obtain ⟨halted, out, cyc⟩ := C2.solve basis pos hn (by omega) hb2 S
          (show 13 * n + 14 ≤ W by omega) input
        exact ⟨halted, out, by omega⟩
      · by_cases hb3 : p ≤ 512
        · obtain ⟨halted, out, cyc⟩ := C3.solve basis pos hn (by omega) hb3 S
            (show 14 * n + 14 ≤ W by omega) input
          exact ⟨halted, out, by omega⟩
        · by_cases hb4 : p ≤ 700
          · obtain ⟨halted, out, cyc⟩ := C4.solve basis pos hn (by omega) hb4 S
              (show 15 * n + 14 ≤ W by omega) input
            exact ⟨halted, out, by omega⟩
          · by_cases hb5 : p ≤ 768
            · obtain ⟨halted, out, cyc⟩ := C5.solve basis pos hn (by omega) hb5 S
                (show 16 * n + 10 ≤ W by omega) input
              exact ⟨halted, out, by omega⟩
            · by_cases hb6 : p ≤ 956
              · obtain ⟨halted, out, cyc⟩ := C6.solve basis pos hn (by omega) hb6 S
                  (show 17 * n + 10 ≤ W by omega) input
                exact ⟨halted, out, by omega⟩
              · obtain ⟨halted, out, cyc⟩ := C7.solve basis pos hn (by omega) (by omega) S
                  (show 18 * n + 8 ≤ W by omega) input
                exact ⟨halted, out, by omega⟩

end HermiteSVP.FirstColumnCopy
