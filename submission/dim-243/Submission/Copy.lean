import Submission.Input
import Submission.FirstColumn

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- 20-instruction (`80`-byte) triple-sentinel multi-limb first-column copy kernel. -/
def image : Image := ⟨[
  0xfff60313, -- 0 (0x1000): addi x6,  a2, -1      (x6 = k - 1, 1 cyc)
  0x00369893, -- 1 (0x1004): slli x17, a3, 3       (x17 = 8 * mi, 1 cyc)
  0x03130333, -- 2 (0x1008): mul  x6,  x6, x17     (x6 = 8 * (k - 1) * mi, 2 cyc)
  0x00371913, -- 3 (0x100c): slli x18, a4, 3       (x18 = 8 * mo, 1 cyc)
  0x01158433, -- 4 (0x1010): add  x8,  a1, x17     (x8  = a1_row + 8 * mi = end1, 1 cyc)
  0x012589b3, -- 5 (0x1014): add  x19, a1, x18     (x19 = a1_row + 8 * mo = end2, 1 cyc)
  0x00853483, -- 6 (0x1018): ld   x9,  8(a0)       (load limb j of B[row, 0], 1 cyc)
  0x0095b023, -- 7 (0x101c): sd   x9,  0(a1)       (store limb j to out[row], 1 cyc)
  0x00850513, -- 8 (0x1020): addi a0,  a0, 8       (a0 += 8, 1 cyc)
  0x00858593, -- 9 (0x1024): addi a1,  a1, 8       (a1 += 8, 1 cyc)
  0xfe8598e3, -- 10(0x1028): bne  a1,  x8, -16     (loop to 0x1018 while a1 != end1, 1 cyc)
  0x43f4d493, -- 11(0x102c): srai x9,  x9, 63      (x9 = x9.sshiftRight 63, 1 cyc)
  0x0095b023, -- 12(0x1030): sd   x9,  0(a1)       (store sign limb, 1 cyc)
  0x00858593, -- 13(0x1034): addi a1,  a1, 8       (a1 += 8, 1 cyc)
  0xff359ce3, -- 14(0x1038): bne  a1,  x19, -8     (loop to 0x1030 while a1 != end2, 1 cyc)
  0x00650533, -- 15(0x103c): add  a0,  a0, x6      (a0 += 8 * (k - 1) * mi, 1 cyc)
  0xfcf598e3, -- 16(0x1040): bne  a1,  a5, -48     (loop to 0x1010 while a1 != scratch_base, 1 cyc)
  0x00100293, -- 17(0x1044): addi t0,  zero, 1     (HALT selector, 1 cyc)
  0x00000513, -- 18(0x1048): addi a0,  zero, 0     (status 0, 1 cyc)
  0x00000073  -- 19(0x104c): ecall                 (halt, 1 cyc)
], []⟩

private abbrev word := BitVec.ofNat 64

private theorem ite_true_left {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn => False.elim (hn h)

private theorem ite_false_right {α : Type} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp => False.elim (h hp)

private def inAddr (k mi row l : Nat) : Nat :=
  DIMENSION_INPUT_BASE + 8 * (1 + row * k * mi + l)

private def outAddr (outBase mo row j : Nat) : Nat :=
  outBase + 8 * (row * mo + j)

private theorem outputBytes_eq (p k a b : Nat) :
    outputBytes p k a b = 8 * (k * outputLimbs p a b) := by
  unfold outputBytes
  ring

private theorem inAddr_bounds {p k i l : Nat} (hk : k ≤ p) (hp : p ≤ 1024)
    (hi : i < k) (hl : l < inputLimbs p) :
    DIMENSION_INPUT_BASE ≤ inAddr k (inputLimbs p) i l ∧
      inAddr k (inputLimbs p) i l + 8 ≤ riscvDimensionOutputBase p k ∧
      riscvDimensionOutputBase p k ≤ 2 ^ 60 := by
  have h1 : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 : (i * k + 1) * inputLimbs p ≤ k * k * inputLimbs p :=
    Nat.mul_le_mul_right (inputLimbs p) (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h2
  have hk1024 : k ≤ 1024 := hk.trans hp
  have hsq : k * k ≤ 1024 * 1024 := Nat.mul_le_mul hk1024 hk1024
  have hmi : inputLimbs p ≤ 5 := inputLimbs_le_five hp
  have hprod : k * k * inputLimbs p ≤ 1024 * 1024 * 5 := Nat.mul_le_mul hsq hmi
  unfold inAddr riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE
  omega

private theorem outAddr_bounds {p k a b i j : Nat} (hk : k ≤ p) (hp : p ≤ 1024)
    (hmo : outputLimbs p a b ≤ 9) (hi : i < k) (hj : j < outputLimbs p a b) :
    riscvDimensionOutputBase p k ≤ outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i j ∧
      outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i j + 8 ≤
        riscvDimensionOutputBase p k + outputBytes p k a b ∧
      riscvDimensionOutputBase p k + outputBytes p k a b ≤ 2 ^ 61 := by
  have h1 : (i + 1) * outputLimbs p a b ≤ k * outputLimbs p a b :=
    Nat.mul_le_mul_right (outputLimbs p a b) (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  have hk1024 : k ≤ 1024 := hk.trans hp
  have hsq : k * k ≤ 1024 * 1024 := Nat.mul_le_mul hk1024 hk1024
  have hmi : inputLimbs p ≤ 5 := inputLimbs_le_five hp
  have hin : k * k * inputLimbs p ≤ 1024 * 1024 * 5 := Nat.mul_le_mul hsq hmi
  have hout : k * outputLimbs p a b ≤ 1024 * 9 := Nat.mul_le_mul hk1024 hmo
  rw [outputBytes_eq]
  unfold outAddr riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE
  omega

private theorem inAddr_aligned (k mi i l : Nat) : inAddr k mi i l % 8 = 0 := by
  unfold inAddr DIMENSION_INPUT_BASE
  omega

private theorem outAddr_aligned (p k mo i j : Nat) :
    outAddr (riscvDimensionOutputBase p k) mo i j % 8 = 0 := by
  unfold outAddr riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE
  omega

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem encoded_ne {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) :
    word x ≠ word y := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact h this

private theorem outSlot_ne {mo i₁ j₁ i₂ j₂ : Nat} (hj₁ : j₁ < mo) (hj₂ : j₂ < mo)
    (hne : i₁ ≠ i₂ ∨ j₁ ≠ j₂) : i₁ * mo + j₁ ≠ i₂ * mo + j₂ := by
  by_cases hlt : i₁ < i₂
  · have h := Nat.mul_le_mul_right mo (show i₁ + 1 ≤ i₂ by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    omega
  · by_cases hgt : i₂ < i₁
    · have h := Nat.mul_le_mul_right mo (show i₂ + 1 ≤ i₁ by omega)
      rw [Nat.add_mul, Nat.one_mul] at h
      omega
    · have hi : i₁ = i₂ := by omega
      subst hi
      rcases hne with h | h <;> omega

private theorem in_out_separate {p k a b i₁ l i₂ j : Nat}
    (hk : k ≤ p) (hp : p ≤ 1024) (hmo : outputLimbs p a b ≤ 9)
    (hi₁ : i₁ < k) (hl : l < inputLimbs p) (hi₂ : i₂ < k) (hj : j < outputLimbs p a b) :
    word (inAddr k (inputLimbs p) i₁ l) ≠
      word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i₂ j) := by
  obtain ⟨_, hin_hi, _⟩ := inAddr_bounds hk hp hi₁ hl
  obtain ⟨hout_lo, hout_hi, htop⟩ := outAddr_bounds hk hp hmo hi₂ hj
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem out_out_ne {p k a b i₁ j₁ i₂ j₂ : Nat}
    (hk : k ≤ p) (hp : p ≤ 1024) (hmo : outputLimbs p a b ≤ 9)
    (hi₁ : i₁ < k) (hj₁ : j₁ < outputLimbs p a b)
    (hi₂ : i₂ < k) (hj₂ : j₂ < outputLimbs p a b)
    (hne : i₁ ≠ i₂ ∨ j₁ ≠ j₂) :
    word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i₁ j₁) ≠
      word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i₂ j₂) := by
  obtain ⟨_, h1, htop1⟩ := outAddr_bounds hk hp hmo hi₁ hj₁
  obtain ⟨_, h2, htop2⟩ := outAddr_bounds hk hp hmo hi₂ hj₂
  have hslot := outSlot_ne hj₁ hj₂ hne
  apply encoded_ne (by omega) (by omega)
  unfold outAddr
  omega

private structure CopyAccess (p k a b : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < k, ∀ l < inputLimbs p,
    regions.permits image (word (inAddr k (inputLimbs p) i l)).toNat 8 false = true
  store : ∀ i < k, ∀ j < outputLimbs p a b,
    regions.permits image
      (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i j)).toNat 8 true = true

private theorem copyAccess {p k a b : Nat} (hk : k ≤ p) (hp : p ≤ 1024)
    (hmo : outputLimbs p a b ≤ 9) (S : Nat) :
    CopyAccess p k a b (dimensionRegions p k image S a b) := by
  constructor
  · intro i hi l hl
    obtain ⟨hlo, hhi, htop⟩ := inAddr_bounds hk hp hi hl
    have haddr : inAddr k (inputLimbs p) i l < 2 ^ 64 := by omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p k)
        (inAddr k (inputLimbs p) i l) 8 = true := by
      unfold riscvDimensionOutputBase at hhi
      simp only [regionContains, decide_eq_true_eq]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi j hj
    obtain ⟨hlo, hhi, htop⟩ := outAddr_bounds hk hp hmo hi hj
    have haddr : outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i j < 2 ^ 64 := by omega
    have allowed : regionContains (riscvDimensionOutputBase p k, outputBytes p k a b)
        (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i j) 8 = true := by
      simp only [regionContains, decide_eq_true_eq]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem stride_shift (m : Nat) : word m <<< (3 : Nat) = word (8 * m) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word m * word 8 = word (8 * m)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem decrement_one {k : Nat} (hk : 1 ≤ k) :
    word k + signExtend12 (-1) = word (k - 1) := by
  unfold word
  conv_lhs => rw [show k = (k - 1) + 1 by omega]
  rw [BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 64 1 + signExtend12 (-1) = 0#64 from rfl, BitVec.add_zero]

/-- Invariant for Inner Loop 1 (`0 ≤ l ≤ mi` on row `r < k`). -/
private structure AtCopyLimb (p k a b r : Nat) (hr : r < k) (col : Vector k)
    (l : Nat) (s : State) : Prop where
  pc : s.pc = if l < inputLimbs p then 0x1018 else 0x102c
  r_x6 : s.getReg .x6 = word (8 * ((k - 1) * inputLimbs p))
  r_x8 : s.getReg .x8 = word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r (inputLimbs p))
  r_x9 : ∀ (_ : 0 < l), s.getReg .x9 = signedLimb (col ⟨r, hr⟩) (l - 1)
  r_x10 : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (r * k * inputLimbs p + l))
  r_x11 : s.getReg .x11 = word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r l)
  r_x15 : s.getReg .x15 = word (riscvDimensionOutputBase p k + 8 * (k * outputLimbs p a b))
  r_x17 : s.getReg .x17 = word (8 * inputLimbs p)
  r_x18 : s.getReg .x18 = word (8 * outputLimbs p a b)
  r_x19 : s.getReg .x19 = word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r (outputLimbs p a b))
  inputs : ∀ (i : Fin k) (m : Nat), m < inputLimbs p →
    s.getMem (word (inAddr k (inputLimbs p) i.val m)) = signedLimb (col i) m
  prev_rows : ∀ (i : Fin k) (j : Nat), i.val < r → j < outputLimbs p a b →
    s.getMem (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i.val j)) = signedLimb (col i) j
  curr_row : ∀ (j : Nat), j < l →
    s.getMem (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r j)) = signedLimb (col ⟨r, hr⟩) j

private theorem copyLimb_step {p k a b r l : Nat} {hr : r < k} {col : Vector k}
    {s : State} {regions : MemoryRegions}
    (access : CopyAccess p k a b regions) (hk : k ≤ p) (hp : p ≤ 1024)
    (hmimo : inputLimbs p + 1 ≤ outputLimbs p a b) (hmo : outputLimbs p a b ≤ 9)
    (hl : l < inputLimbs p) (inv : AtCopyLimb p k a b r hr col l s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ AtCopyLimb p k a b r hr col (l + 1) next := by
  let s1 := execInstrBr s (.LD .x9 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x9 0)
  let s3 := execInstrBr s2 (.ADDI .x10 .x10 8)
  let s4 := execInstrBr s3 (.ADDI .x11 .x11 8)
  let next := execInstrBr s4 (.BNE .x11 .x8 (-16))

  have pc : s.pc = 0x1018 := inv.pc.trans (ite_true_left hl _ _)
  have at1 : s1.pc = 0x101c := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1020 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1024 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1028 := by change s3.pc + 4 = _; rw [at3]; rfl

  have srcWord : s.getReg .x10 + signExtend12 8 = word (inAddr k (inputLimbs p) r l) := by
    rw [inv.r_x10]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; unfold inAddr; omega
  have hl_mo : l < outputLimbs p a b := by omega
  obtain ⟨_, hin_end, hin_top⟩ := inAddr_bounds hk hp hr hl
  obtain ⟨_, hout_end, hout_top⟩ := outAddr_bounds hk hp hmo hr hl_mo
  have loadOK : accessValid (s.getReg .x10 + signExtend12 8) 8 = true := by
    rw [srcWord]; exact access_word (by unfold MEMORY_BYTES; omega) (inAddr_aligned _ _ _ _)
  have dstWord : s1.getReg .x11 + signExtend12 0 =
      word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r l) := by
    change s.getReg .x11 + 0#64 = _
    rw [BitVec.add_zero, inv.r_x11]
  have storeOK : accessValid (s1.getReg .x11 + signExtend12 0) 8 = true := by
    rw [dstWord]; exact access_word (by unfold MEMORY_BYTES; omega) (outAddr_aligned _ _ _ _ _)

  have step1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 6 (.base (.LD .x9 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + signExtend12 8).toNat 8 false = true
      rw [srcWord]; exact access.load r hr l hl
    · change (if accessValid (s.getReg .x10 + signExtend12 8) 8 then some s1 else none) = _
      rw [loadOK]; rfl
  have step2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 7 (.base (.SD .x11 .x9 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + signExtend12 0).toNat 8 true = true
      rw [dstWord]; exact access.store r hr l hl_mo
    · change (if accessValid (s1.getReg .x11 + signExtend12 0) 8 then some s2 else none) = _
      rw [storeOK]; rfl
  have step3 : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 8 (.base (.ADDI .x10 .x10 8)) (by decide) at2 rfl) rfl rfl
  have step4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 9 (.base (.ADDI .x11 .x11 8)) (by decide) at3 rfl) rfl rfl
  have step5 : GuardedRuns regions image s4 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 10 (.base (.BNE .x11 .x8 (-16))) (by decide) at4 rfl) rfl rfl

  refine ⟨next, step1.thenDo step2 |>.thenDo step3 |>.thenDo step4 |>.thenDo step5, ?_⟩

  have nextDst : s4.getReg .x11 =
      word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r (l + 1)) := by
    change s.getReg .x11 + signExtend12 8 = _
    rw [inv.r_x11]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; unfold outAddr; omega
  have x8Val : s4.getReg .x8 =
      word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r (inputLimbs p)) := by
    change s.getReg .x8 = _; exact inv.r_x8

  have nextPC : next.pc = if l + 1 < inputLimbs p then 0x1018 else 0x102c := by
    by_cases more : l + 1 < inputLimbs p
    · obtain ⟨_, _, htopA⟩ := outAddr_bounds hk hp hmo hr (show l + 1 < outputLimbs p a b by omega)
      obtain ⟨_, _, htopB⟩ := outAddr_bounds hk hp hmo hr (show inputLimbs p < outputLimbs p a b by omega)
      have hne : word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r (l + 1)) ≠
          word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r (inputLimbs p)) :=
        encoded_ne (by unfold outAddr at *; omega) (by unfold outAddr at *; omega)
          (by unfold outAddr; omega)
      simp [next, execInstrBr, nextDst, x8Val, hne, more, MachineState.setPC, at4, signExtend13]
    · have heq : l + 1 = inputLimbs p := by omega
      simp [next, execInstrBr, nextDst, x8Val, heq, MachineState.setPC, at4]

  have nextRegs (reg : Reg) : next.getReg reg = s4.getReg reg := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (addr : Word) : next.getMem addr =
      if addr = word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r l) then
        signedLimb (col ⟨r, hr⟩) l
      else s.getMem addr := by
    have hbr : next.getMem addr = s4.getMem addr := by
      dsimp [next, execInstrBr]; split <;> simp
    rw [hbr]
    change (s.setMem (s1.getReg .x11 + signExtend12 0) (s.getMem (s.getReg .x10 + signExtend12 8))).getMem addr = _
    rw [readMem_writeMem, dstWord, srcWord, inv.inputs ⟨r, hr⟩ l hl]

  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact inv.r_x6
  · rw [nextRegs]; exact inv.r_x8
  · intro _; rw [nextRegs]; change s.getMem (s.getReg .x10 + signExtend12 8) = _
    rw [srcWord, Nat.add_sub_cancel, inv.inputs ⟨r, hr⟩ l hl]
  · rw [nextRegs]; change s.getReg .x10 + signExtend12 8 = _
    rw [inv.r_x10]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; omega
  · rw [nextRegs]; exact nextDst
  · rw [nextRegs]; exact inv.r_x15
  · rw [nextRegs]; exact inv.r_x17
  · rw [nextRegs]; exact inv.r_x18
  · rw [nextRegs]; exact inv.r_x19
  · intro i m hm
    rw [nextMem, ite_false_right (in_out_separate hk hp hmo i.isLt hm hr hl_mo), inv.inputs i m hm]
  · intro i j hir hj
    have hne := out_out_ne hk hp hmo i.isLt hj hr hl_mo (Or.inl (by omega))
    rw [nextMem, ite_false_right hne, inv.prev_rows i j hir hj]
  · intro j hj
    by_cases hsame : j = l
    · subst hsame; rw [nextMem, ite_true_left rfl]
    · have hj_mo : j < outputLimbs p a b := by omega
      have hne := out_out_ne hk hp hmo hr hj_mo hr hl_mo (Or.inr hsame)
      rw [nextMem, ite_false_right hne, inv.curr_row j (by omega)]

private theorem copyLimbs_loop {p k a b r : Nat} {hr : r < k} {col : Vector k}
    {start : State} {regions : MemoryRegions}
    (access : CopyAccess p k a b regions) (hk : k ≤ p) (hp : p ≤ 1024)
    (hmimo : inputLimbs p + 1 ≤ outputLimbs p a b) (hmo : outputLimbs p a b ≤ 9)
    (init : AtCopyLimb p k a b r hr col 0 start) (l : Nat) (hl : l ≤ inputLimbs p) :
    ∃ finish, GuardedRuns regions image start finish (5 * l) (5 * l) ∧
      AtCopyLimb p k a b r hr col l finish := by
  induction l with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, init⟩
  | succ l ih =>
    obtain ⟨mid, prev, inv⟩ := ih (by omega)
    obtain ⟨finish, step, inv'⟩ := copyLimb_step access hk hp hmimo hmo (by omega) inv
    exact ⟨finish, by simpa only [Nat.mul_succ] using prev.thenDo step, inv'⟩

/-- Invariant for Inner Loop 2 (`0 ≤ t ≤ mo - mi` on row `r < k`). -/
private structure AtSignLimb (p k a b r : Nat) (hr : r < k) (col : Vector k)
    (t : Nat) (s : State) : Prop where
  pc : s.pc = if t < outputLimbs p a b - inputLimbs p then 0x1030 else 0x103c
  r_x6 : s.getReg .x6 = word (8 * ((k - 1) * inputLimbs p))
  r_x9 : s.getReg .x9 = (signedLimb (col ⟨r, hr⟩) (inputLimbs p - 1)).sshiftRight 63
  r_x10 : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (r * k * inputLimbs p + inputLimbs p))
  r_x11 : s.getReg .x11 = word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r (inputLimbs p + t))
  r_x15 : s.getReg .x15 = word (riscvDimensionOutputBase p k + 8 * (k * outputLimbs p a b))
  r_x17 : s.getReg .x17 = word (8 * inputLimbs p)
  r_x18 : s.getReg .x18 = word (8 * outputLimbs p a b)
  r_x19 : s.getReg .x19 = word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r (outputLimbs p a b))
  inputs : ∀ (i : Fin k) (m : Nat), m < inputLimbs p →
    s.getMem (word (inAddr k (inputLimbs p) i.val m)) = signedLimb (col i) m
  prev_rows : ∀ (i : Fin k) (j : Nat), i.val < r → j < outputLimbs p a b →
    s.getMem (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i.val j)) = signedLimb (col i) j
  curr_row : ∀ (j : Nat), j < inputLimbs p + t →
    s.getMem (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r j)) = signedLimb (col ⟨r, hr⟩) j

private theorem signLimb_step {p k a b r t : Nat} {hr : r < k} {col : Vector k}
    {s : State} {regions : MemoryRegions}
    (access : CopyAccess p k a b regions) (hk : k ≤ p) (hp : p ≤ 1024)
    (hmimo : inputLimbs p + 1 ≤ outputLimbs p a b) (hmo : outputLimbs p a b ≤ 9)
    (hentry : (col ⟨r, hr⟩).natAbs < 2 ^ riscvDimensionEntryBits p)
    (ht : t < outputLimbs p a b - inputLimbs p)
    (inv : AtSignLimb p k a b r hr col t s) :
    ∃ next, GuardedRuns regions image s next 3 3 ∧ AtSignLimb p k a b r hr col (t + 1) next := by
  let s1 := execInstrBr s (.SD .x11 .x9 0)
  let s2 := execInstrBr s1 (.ADDI .x11 .x11 8)
  let next := execInstrBr s2 (.BNE .x11 .x19 (-8))

  have pc : s.pc = 0x1030 := inv.pc.trans (ite_true_left ht _ _)
  have at1 : s1.pc = 0x1034 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1038 := by change s1.pc + 4 = _; rw [at1]; rfl

  have hj_mo : inputLimbs p + t < outputLimbs p a b := by omega
  obtain ⟨_, hout_end, hout_top⟩ := outAddr_bounds hk hp hmo hr hj_mo
  have dstWord : s.getReg .x11 + signExtend12 0 =
      word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r (inputLimbs p + t)) := by
    change s.getReg .x11 + 0#64 = _
    rw [BitVec.add_zero, inv.r_x11]
  have storeOK : accessValid (s.getReg .x11 + signExtend12 0) 8 = true := by
    rw [dstWord]; exact access_word (by unfold MEMORY_BYTES; omega) (outAddr_aligned _ _ _ _ _)

  have step1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 12 (.base (.SD .x11 .x9 0)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x11 + signExtend12 0).toNat 8 true = true
      rw [dstWord]; exact access.store r hr (inputLimbs p + t) hj_mo
    · change (if accessValid (s.getReg .x11 + signExtend12 0) 8 then some s1 else none) = _
      rw [storeOK]; rfl
  have step2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 13 (.base (.ADDI .x11 .x11 8)) (by decide) at1 rfl) rfl rfl
  have step3 : GuardedRuns regions image s2 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 14 (.base (.BNE .x11 .x19 (-8))) (by decide) at2 rfl) rfl rfl

  refine ⟨next, step1.thenDo step2 |>.thenDo step3, ?_⟩

  have nextDst : s2.getReg .x11 =
      word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r (inputLimbs p + (t + 1))) := by
    change s.getReg .x11 + signExtend12 8 = _
    rw [inv.r_x11]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; unfold outAddr; omega
  have x19Val : s2.getReg .x19 =
      word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r (outputLimbs p a b)) := by
    change s.getReg .x19 = _; exact inv.r_x19

  have nextPC : next.pc = if t + 1 < outputLimbs p a b - inputLimbs p then 0x1030 else 0x103c := by
    by_cases more : t + 1 < outputLimbs p a b - inputLimbs p
    · obtain ⟨_, _, htopA⟩ := outAddr_bounds hk hp hmo hr
        (show inputLimbs p + (t + 1) < outputLimbs p a b by omega)
      have htopB : outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r (outputLimbs p a b) < 2 ^ 64 := by
        have hk1024 : k ≤ 1024 := hk.trans hp
        have hsq : k * k ≤ 1024 * 1024 := Nat.mul_le_mul hk1024 hk1024
        have hmi : inputLimbs p ≤ 5 := inputLimbs_le_five hp
        have hin : k * k * inputLimbs p ≤ 1024 * 1024 * 5 := Nat.mul_le_mul hsq hmi
        have hout : (r + 1) * outputLimbs p a b ≤ 1024 * 9 :=
          Nat.mul_le_mul (by omega) hmo
        rw [Nat.add_mul, Nat.one_mul] at hout
        unfold outAddr riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE
        omega
      have hne : word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r (inputLimbs p + (t + 1))) ≠
          word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r (outputLimbs p a b)) :=
        encoded_ne (by unfold outAddr at *; omega) htopB (by unfold outAddr; omega)
      simp [next, execInstrBr, nextDst, x19Val, hne, more, MachineState.setPC, at2, signExtend13]
    · have heq : inputLimbs p + (t + 1) = outputLimbs p a b := by omega
      simp [next, execInstrBr, nextDst, x19Val, heq, more, MachineState.setPC, at2]

  have nextRegs (reg : Reg) : next.getReg reg = s2.getReg reg := by
    dsimp [next, execInstrBr]; split <;> simp
  have hsign : (signedLimb (col ⟨r, hr⟩) (inputLimbs p - 1)).sshiftRight 63 =
      signedLimb (col ⟨r, hr⟩) (inputLimbs p + t) :=
    signLimb_sshiftRight_eq hentry (by omega)
  have nextMem (addr : Word) : next.getMem addr =
      if addr = word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r (inputLimbs p + t)) then
        signedLimb (col ⟨r, hr⟩) (inputLimbs p + t)
      else s.getMem addr := by
    have hbr : next.getMem addr = s2.getMem addr := by
      dsimp [next, execInstrBr]; split <;> simp
    rw [hbr]
    change (s.setMem (s.getReg .x11 + signExtend12 0) (s.getReg .x9)).getMem addr = _
    rw [readMem_writeMem, dstWord, inv.r_x9, hsign]

  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact inv.r_x6
  · rw [nextRegs]; exact inv.r_x9
  · rw [nextRegs]; exact inv.r_x10
  · rw [nextRegs]; exact nextDst
  · rw [nextRegs]; exact inv.r_x15
  · rw [nextRegs]; exact inv.r_x17
  · rw [nextRegs]; exact inv.r_x18
  · rw [nextRegs]; exact inv.r_x19
  · intro i m hm
    rw [nextMem, ite_false_right (in_out_separate hk hp hmo i.isLt hm hr hj_mo), inv.inputs i m hm]
  · intro i j hir hj
    have hne := out_out_ne hk hp hmo i.isLt hj hr hj_mo (Or.inl (by omega))
    rw [nextMem, ite_false_right hne, inv.prev_rows i j hir hj]
  · intro j hj
    by_cases hsame : j = inputLimbs p + t
    · subst hsame; rw [nextMem, ite_true_left rfl]
    · have hj2 : j < outputLimbs p a b := by omega
      have hne := out_out_ne hk hp hmo hr hj2 hr hj_mo (Or.inr hsame)
      rw [nextMem, ite_false_right hne, inv.curr_row j (by omega)]

private theorem signLimbs_loop {p k a b r : Nat} {hr : r < k} {col : Vector k}
    {start : State} {regions : MemoryRegions}
    (access : CopyAccess p k a b regions) (hk : k ≤ p) (hp : p ≤ 1024)
    (hmimo : inputLimbs p + 1 ≤ outputLimbs p a b) (hmo : outputLimbs p a b ≤ 9)
    (hentry : (col ⟨r, hr⟩).natAbs < 2 ^ riscvDimensionEntryBits p)
    (init : AtSignLimb p k a b r hr col 0 start)
    (t : Nat) (ht : t ≤ outputLimbs p a b - inputLimbs p) :
    ∃ finish, GuardedRuns regions image start finish (3 * t) (3 * t) ∧
      AtSignLimb p k a b r hr col t finish := by
  induction t with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, init⟩
  | succ t ih =>
    obtain ⟨mid, prev, inv⟩ := ih (by omega)
    obtain ⟨finish, step, inv'⟩ := signLimb_step access hk hp hmimo hmo hentry (by omega) inv
    exact ⟨finish, by simpa only [Nat.mul_succ] using prev.thenDo step, inv'⟩

/-- Invariant at the outer row boundary (`0 ≤ r ≤ k`). -/
private structure AtRow (p k a b r : Nat) (col : Vector k) (s : State) : Prop where
  pc : s.pc = if r < k then 0x1010 else 0x1044
  r_x6 : s.getReg .x6 = word (8 * ((k - 1) * inputLimbs p))
  r_x10 : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (r * k * inputLimbs p))
  r_x11 : s.getReg .x11 = word (riscvDimensionOutputBase p k + 8 * (r * outputLimbs p a b))
  r_x15 : s.getReg .x15 = word (riscvDimensionOutputBase p k + 8 * (k * outputLimbs p a b))
  r_x17 : s.getReg .x17 = word (8 * inputLimbs p)
  r_x18 : s.getReg .x18 = word (8 * outputLimbs p a b)
  inputs : ∀ (i : Fin k) (m : Nat), m < inputLimbs p →
    s.getMem (word (inAddr k (inputLimbs p) i.val m)) = signedLimb (col i) m
  outputs : ∀ (i : Fin k) (j : Nat), i.val < r → j < outputLimbs p a b →
    s.getMem (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i.val j)) = signedLimb (col i) j

private theorem row_step {p k a b r : Nat} {col : Vector k} {s : State} {regions : MemoryRegions}
    (access : CopyAccess p k a b regions) (hk : k ≤ p) (hp : p ≤ 1024)
    (hmimo : inputLimbs p + 1 ≤ outputLimbs p a b) (hmo : outputLimbs p a b ≤ 9)
    (hr : r < k) (hentry : (col ⟨r, hr⟩).natAbs < 2 ^ riscvDimensionEntryBits p)
    (row : AtRow p k a b r col s) :
    ∃ next,
      GuardedRuns regions image s next
        (5 + 2 * inputLimbs p + 3 * outputLimbs p a b)
        (5 + 2 * inputLimbs p + 3 * outputLimbs p a b) ∧
      AtRow p k a b (r + 1) col next := by
  have hmi_pos : 1 ≤ inputLimbs p := inputLimbs_pos p
  have pc0 : s.pc = 0x1010 := row.pc.trans (ite_true_left hr _ _)
  let s1 := execInstrBr s (.ADD .x8 .x11 .x17)
  let s2 := execInstrBr s1 (.ADD .x19 .x11 .x18)
  have at1 : s1.pc = 0x1014 := by change s.pc + 4 = _; rw [pc0]; rfl
  have at2 : s2.pc = 0x1018 := by change s1.pc + 4 = _; rw [at1]; rfl
  have h4 : GuardedRuns regions image s s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 4 (.base (.ADD .x8 .x11 .x17)) (by decide) pc0 rfl) rfl rfl
  have h5 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 5 (.base (.ADD .x19 .x11 .x18)) (by decide) at1 rfl) rfl rfl

  have initCopy : AtCopyLimb p k a b r hr col 0 s2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, row.inputs, row.outputs, fun _ hj => False.elim (by omega)⟩
    · rw [at2, ite_true_left (by omega)]
    · exact row.r_x6
    · change s.getReg .x11 + s.getReg .x17 = _
      rw [row.r_x11, row.r_x17, ← BitVec.ofNat_add]; apply congrArg word; unfold outAddr; omega
    · intro h0; omega
    · change s.getReg .x10 = _; simpa only [Nat.add_zero] using row.r_x10
    · change s.getReg .x11 = _; simpa only [outAddr, Nat.add_zero] using row.r_x11
    · exact row.r_x15
    · exact row.r_x17
    · exact row.r_x18
    · change s.getReg .x11 + s.getReg .x18 = _
      rw [row.r_x11, row.r_x18, ← BitVec.ofNat_add]; apply congrArg word; unfold outAddr; omega

  obtain ⟨s3, runCopy, afterCopy⟩ :=
    copyLimbs_loop access hk hp hmimo hmo initCopy (inputLimbs p) (le_refl _)
  have pc3 : s3.pc = 0x102c := afterCopy.pc.trans (ite_false_right (Nat.lt_irrefl _) _ _)

  let s4 := execInstrBr s3 (.SRAI .x9 .x9 63)
  have at4 : s4.pc = 0x1030 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have h11 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 11 (.base (.SRAI .x9 .x9 63)) (by decide) pc3 rfl) rfl rfl

  have initSign : AtSignLimb p k a b r hr col 0 s4 := by
    refine ⟨?_, afterCopy.r_x6, ?_, afterCopy.r_x10, ?_, afterCopy.r_x15, afterCopy.r_x17,
      afterCopy.r_x18, afterCopy.r_x19, afterCopy.inputs, afterCopy.prev_rows, ?_⟩
    · rw [at4, ite_true_left (by omega)]
    · change BitVec.sshiftRight (s3.getReg .x9) 63 = _
      rw [afterCopy.r_x9 (by omega)]
    · change s3.getReg .x11 = _; simpa only [Nat.add_zero] using afterCopy.r_x11
    · intro j hj; change s3.getMem _ = _; exact afterCopy.curr_row j (by omega)

  obtain ⟨s5, runSign, afterSign⟩ :=
    signLimbs_loop access hk hp hmimo hmo hentry initSign
      (outputLimbs p a b - inputLimbs p) (le_refl _)
  have pc5 : s5.pc = 0x103c := afterSign.pc.trans (ite_false_right (Nat.lt_irrefl _) _ _)

  let s6 := execInstrBr s5 (.ADD .x10 .x10 .x6)
  let next := execInstrBr s6 (.BNE .x11 .x15 (-48))
  have at6 : s6.pc = 0x1040 := by change s5.pc + 4 = _; rw [pc5]; rfl
  have h15 : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 15 (.base (.ADD .x10 .x10 .x6)) (by decide) pc5 rfl) rfl rfl
  have h16 : GuardedRuns regions image s6 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 16 (.base (.BNE .x11 .x15 (-48))) (by decide) at6 rfl) rfl rfl

  have totalRun := h4.thenDo h5 |>.thenDo runCopy |>.thenDo h11 |>.thenDo runSign |>.thenDo h15 |>.thenDo h16
  have hcount : 1 + 1 + 5 * inputLimbs p + 1 + 3 * (outputLimbs p a b - inputLimbs p) + 1 + 1 =
      5 + 2 * inputLimbs p + 3 * outputLimbs p a b := by omega

  have s6_a1 : s6.getReg .x11 = word (riscvDimensionOutputBase p k + 8 * ((r + 1) * outputLimbs p a b)) := by
    change s5.getReg .x11 = _
    rw [afterSign.r_x11]
    apply congrArg word
    unfold outAddr
    rw [show inputLimbs p + (outputLimbs p a b - inputLimbs p) = outputLimbs p a b by omega]
    ring
  have s6_a5 : s6.getReg .x15 = word (riscvDimensionOutputBase p k + 8 * (k * outputLimbs p a b)) := by
    change s5.getReg .x15 = _; exact afterSign.r_x15

  have nextPC : next.pc = if r + 1 < k then 0x1010 else 0x1044 := by
    by_cases more : r + 1 < k
    · have hk1024 : k ≤ 1024 := hk.trans hp
      have hsq : k * k ≤ 1024 * 1024 := Nat.mul_le_mul hk1024 hk1024
      have hmi5 : inputLimbs p ≤ 5 := inputLimbs_le_five hp
      have hin : k * k * inputLimbs p ≤ 1024 * 1024 * 5 := Nat.mul_le_mul hsq hmi5
      have hout_k : k * outputLimbs p a b ≤ 1024 * 9 := Nat.mul_le_mul hk1024 hmo
      have hlt_mul : (r + 1) * outputLimbs p a b < k * outputLimbs p a b :=
        Nat.mul_lt_mul_of_pos_right more (by omega)
      have hne : word (riscvDimensionOutputBase p k + 8 * ((r + 1) * outputLimbs p a b)) ≠
          word (riscvDimensionOutputBase p k + 8 * (k * outputLimbs p a b)) := by
        apply encoded_ne
        · unfold riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE; omega
        · unfold riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE; omega
        · omega
      simp [next, execInstrBr, s6_a1, s6_a5, hne, more, MachineState.setPC, at6, signExtend13]
    · have heq : r + 1 = k := by omega
      simp [next, execInstrBr, s6_a1, s6_a5, heq, MachineState.setPC, at6]

  have nextRegs (reg : Reg) : next.getReg reg = s6.getReg reg := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (addr : Word) : next.getMem addr = s5.getMem addr := by
    have hbr : next.getMem addr = s6.getMem addr := by
      dsimp [next, execInstrBr]; split <;> simp
    rw [hbr]; rfl

  refine ⟨next, by simpa only [hcount] using totalRun, nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact afterSign.r_x6
  · rw [nextRegs]; change s5.getReg .x10 + s5.getReg .x6 = _
    rw [afterSign.r_x10, afterSign.r_x6, ← BitVec.ofNat_add]
    apply congrArg word
    have hk1 : 1 + (k - 1) = k := by omega
    calc
      DIMENSION_INPUT_BASE + 8 * (r * k * inputLimbs p + inputLimbs p) +
          8 * ((k - 1) * inputLimbs p)
        = DIMENSION_INPUT_BASE + 8 * (r * k * inputLimbs p + (1 + (k - 1)) * inputLimbs p) := by ring
      _ = DIMENSION_INPUT_BASE + 8 * (r * k * inputLimbs p + k * inputLimbs p) := by rw [hk1]
      _ = DIMENSION_INPUT_BASE + 8 * ((r + 1) * k * inputLimbs p) := by ring
  · rw [nextRegs]; exact s6_a1
  · rw [nextRegs]; exact s6_a5
  · rw [nextRegs]; exact afterSign.r_x17
  · rw [nextRegs]; exact afterSign.r_x18
  · intro i m hm; rw [nextMem]; exact afterSign.inputs i m hm
  · intro i j hi_lt hj
    rw [nextMem]
    by_cases hsame : i.val = r
    · have hcurr := afterSign.curr_row j (by omega)
      have hfin : (⟨r, hr⟩ : Fin k) = i := Fin.ext hsame.symm
      simpa only [hsame, hfin] using hcurr
    · exact afterSign.prev_rows i j (by omega) hj

private theorem copy_rows {p k a b : Nat} {col : Vector k} {start : State} {regions : MemoryRegions}
    (access : CopyAccess p k a b regions) (hk : k ≤ p) (hp : p ≤ 1024)
    (hmimo : inputLimbs p + 1 ≤ outputLimbs p a b) (hmo : outputLimbs p a b ≤ 9)
    (hentries : ∀ i : Fin k, (col i).natAbs < 2 ^ riscvDimensionEntryBits p)
    (init : AtRow p k a b 0 col start) (r : Nat) (hr : r ≤ k) :
    ∃ finish,
      GuardedRuns regions image start finish
        (r * (5 + 2 * inputLimbs p + 3 * outputLimbs p a b))
        (r * (5 + 2 * inputLimbs p + 3 * outputLimbs p a b)) ∧
      AtRow p k a b r col finish := by
  induction r with
  | zero => exact ⟨start, by simpa only [Nat.zero_mul] using GuardedRuns.zero _ _ _, init⟩
  | succ r ih =>
    obtain ⟨mid, prev, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access hk hp hmimo hmo (by omega) (hentries ⟨r, by omega⟩) row
    exact ⟨finish, by simpa only [Nat.succ_mul] using prev.thenDo step, row'⟩

private theorem execute_copy {p k a b W : Nat} (s0 : State) (col : Vector k)
    {regions : MemoryRegions} (access : CopyAccess p k a b regions)
    (hk0 : 0 < k) (hkp : k ≤ p) (hp1024 : p ≤ 1024)
    (hmimo : inputLimbs p + 1 ≤ outputLimbs p a b) (hmo : outputLimbs p a b ≤ 9)
    (hentries : ∀ i : Fin k, (col i).natAbs < 2 ^ riscvDimensionEntryBits p)
    (enough : 8 + k * (5 + 2 * inputLimbs p + 3 * outputLimbs p a b) ≤ W)
    (hpc : s0.pc = 0x1000)
    (ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1 : s0.getReg .x11 = word (riscvDimensionOutputBase p k))
    (ha2 : s0.getReg .x12 = word k)
    (ha3 : s0.getReg .x13 = word (inputLimbs p))
    (ha4 : s0.getReg .x14 = word (outputLimbs p a b))
    (ha5 : s0.getReg .x15 = word (riscvDimensionOutputBase p k + outputBytes p k a b))
    (hmem0 : ∀ (i : Fin k) (m : Nat), m < inputLimbs p →
      s0.getMem (word (inAddr k (inputLimbs p) i.val m)) = signedLimb (col i) m) :
    let result := execute image W s0 (some regions)
    result.exit = .success ∧
      (∀ (i : Fin k) (j : Nat), j < outputLimbs p a b →
        result.state.getMem (word (riscvDimensionOutputBase p k + 8 * (i.val * outputLimbs p a b + j))) =
          signedLimb (col i) j) ∧
      result.cycles = 8 + k * (5 + 2 * inputLimbs p + 3 * outputLimbs p a b) := by
  let s1 := execInstrBr s0 (.ADDI .x6 .x12 (-1))
  let s2 := execInstrBr s1 (.SLLI .x17 .x13 3)
  let s3 := execInstrBr s2 (.MUL .x6 .x6 .x17)
  let s4 := execInstrBr s3 (.SLLI .x18 .x14 3)

  have pc1 : s1.pc = 0x1004 := by change s0.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1010 := by change s3.pc + 4 = _; rw [pc3]; rfl

  have p0 : GuardedRuns regions image s0 s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s0 0 (.base (.ADDI .x6 .x12 (-1))) (by decide) hpc rfl) rfl rfl
  have p1 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 1 (.base (.SLLI .x17 .x13 3)) (by decide) pc1 rfl) rfl rfl
  have p2 : GuardedRuns regions image s2 s3 1 2 := GuardedRuns.ordinary
    (fetch_of_code image s2 2 (.base (.MUL .x6 .x6 .x17)) (by decide) pc2 rfl) rfl rfl
  have p3 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 3 (.base (.SLLI .x18 .x14 3)) (by decide) pc3 rfl) rfl rfl

  have prologue : GuardedRuns regions image s0 s4 4 5 :=
    p0.thenDo p1 |>.thenDo p2 |>.thenDo p3

  have atRow0 : AtRow p k a b 0 col s4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ h => False.elim (by omega)⟩
    · rw [pc4, ite_true_left hk0]
    · change (s0.getReg .x12 + signExtend12 (-1)) * (s0.getReg .x13 <<< (3 : Nat)) = _
      rw [ha2, ha3, decrement_one hk0, stride_shift, ← BitVec.ofNat_mul]
      apply congrArg word; ring
    · change s0.getReg .x10 = _; simpa only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] using ha0
    · change s0.getReg .x11 = _; simpa only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] using ha1
    · change s0.getReg .x15 = _; rw [ha5, outputBytes_eq]
    · change s0.getReg .x13 <<< (3 : Nat) = _; rw [ha3, stride_shift]
    · change s0.getReg .x14 <<< (3 : Nat) = _; rw [ha4, stride_shift]
    · intro i m hm; change s0.getMem _ = _; exact hmem0 i m hm

  obtain ⟨sEnd, runRows, doneRows⟩ :=
    copy_rows access hkp hp1024 hmimo hmo hentries atRow0 k (le_refl k)
  have pcEnd : sEnd.pc = 0x1044 := doneRows.pc.trans (ite_false_right (Nat.lt_irrefl k) _ _)

  let e1 := execInstrBr sEnd (.ADDI .x5 .x0 1)
  let e2 := execInstrBr e1 (.ADDI .x10 .x0 0)
  have pce1 : e1.pc = 0x1048 := by change sEnd.pc + 4 = _; rw [pcEnd]; rfl
  have pce2 : e2.pc = 0x104c := by change e1.pc + 4 = _; rw [pce1]; rfl
  have ep1 : GuardedRuns regions image sEnd e1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image sEnd 17 (.base (.ADDI .x5 .x0 1)) (by decide) pcEnd rfl) rfl rfl
  have ep2 : GuardedRuns regions image e1 e2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image e1 18 (.base (.ADDI .x10 .x0 0)) (by decide) pce1 rfl) rfl rfl

  let rowCost := 5 + 2 * inputLimbs p + 3 * outputLimbs p a b
  have allOrdinary := prologue.thenDo runRows |>.thenDo ep1 |>.thenDo ep2
  have halted := allOrdinary.halt_success
    (fetch_of_code image e2 19 (.base .ECALL) (by decide) pce2 rfl)
    rfl rfl (W - (7 + k * rowCost))

  dsimp only
  rw [show W = (4 + k * rowCost + 1 + 1) + (W - (7 + k * rowCost) + 1) by dsimp [rowCost] at *; omega,
      halted]
  exact ⟨rfl, fun i j hj => doneRows.outputs i j i.isLt hj, by dsimp [rowCost]; omega⟩

/-- Symbolic execution of the 20-instruction multi-limb copy kernel on any `(p, k)` with `1 ≤ k ≤ p ≤ N ≤ 1024`. -/
theorem run {N p k W S a b : Nat} (basis : Basis k)
    (hk0 : 0 < k) (hkp : k ≤ p) (hpN : p ≤ N) (hN : N ≤ 1024)
    (hb : 0 < b)
    (hmimoN : ∀ q, 1 ≤ q → q ≤ N → inputLimbs q + 1 ≤ outputLimbs q a b)
    (hmoN : outputLimbs N a b ≤ 9)
    (hgamma : b ^ 2 * (N * (2 ^ riscvDimensionEntryBits N - 1) ^ 2) ≤ a ^ 2)
    (enough : 8 + k * (5 + 2 * inputLimbs p + 3 * outputLimbs p a b) ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S a b)
      (some (dimensionRegions p k image S a b))
    result.exit = .success ∧
      riscvDimensionOutput p k a b result.state = (fun i : Fin k => basis i ⟨0, hk0⟩) ∧
      result.cycles = 8 + k * (5 + 2 * inputLimbs p + 3 * outputLimbs p a b) := by
  have hp1024 : p ≤ 1024 := hpN.trans hN
  have hmimo : inputLimbs p + 1 ≤ outputLimbs p a b := hmimoN p (by omega) hpN
  have hmo : outputLimbs p a b ≤ 9 := (outputLimbs_mono hpN).trans hmoN
  let s0 := riscvDimensionInitial p image basis S a b
  let col : Vector k := fun i => basis i ⟨0, hk0⟩
  obtain ⟨succeeded, hmem, cycles⟩ := execute_copy s0 col (copyAccess hkp hp1024 hmo S)
    hk0 hkp hp1024 hmimo hmo (fun i => input.2 i ⟨0, hk0⟩) enough
    rfl rfl rfl rfl rfl rfl rfl
    (fun i m hm => initial_firstColumn_limb hp1024 hk0 hkp image basis S a b i m hm)
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  dsimp only [riscvDimensionOutput]
  rw [decodeSigned_congr (outputLimbs p a b) _ (signedLimb (col i)) (fun j hj => hmem i j hj)]
  have hshort := RiscvChallenge.firstColumn_short hk0 hkp hpN hb hgamma basis input
  exact hermite_output_roundTrip hk0 hkp hp1024 hb input hshort.2.2 i

/-- Symbolic layout validity for all `1 ≤ k ≤ p ≤ N ≤ 1024` under tight `S = fixedSpaceBits N N image a b`. -/
theorem layoutValid {N p k S a b : Nat}
    (hkp : k ≤ p) (hpN : p ≤ N) (hN : N ≤ 1024)
    (hmoN : outputLimbs N a b ≤ 9)
    (hS_lo : fixedSpaceBits N N image a b ≤ S)
    (hS_hi : S ≤ 2 ^ 60) :
    DimensionLayoutValid p k image S a b := by
  have hkN : k ≤ N := hkp.trans hpN
  have hsq : k * k ≤ N * N := Nat.mul_le_mul hkN hkN
  have hmi : inputLimbs p ≤ inputLimbs N := inputLimbs_mono hpN
  have hmo : outputLimbs p a b ≤ outputLimbs N a b := outputLimbs_mono hpN
  have hin : k * k * inputLimbs p ≤ N * N * inputLimbs N := Nat.mul_le_mul hsq hmi
  have hout : k * outputLimbs p a b ≤ N * outputLimbs N a b := Nat.mul_le_mul hkN hmo
  have hin_bytes : inputBytes p k ≤ inputBytes N N := by unfold inputBytes; omega
  have hout_bytes : outputBytes p k a b ≤ outputBytes N N a b := by
    rw [outputBytes_eq p k a b, outputBytes_eq N N a b]; omega
  have hfixed : fixedSpaceBits p k image a b ≤ fixedSpaceBits N N image a b := by
    unfold fixedSpaceBits; omega
  have hmi5 : inputLimbs N ≤ 5 := inputLimbs_le_five hN
  have hNN : N * N ≤ 1024 * 1024 := Nat.mul_le_mul hN hN
  have hin_max : N * N * inputLimbs N ≤ 1024 * 1024 * 5 := Nat.mul_le_mul hNN hmi5
  have hout_max : N * outputLimbs N a b ≤ 1024 * 9 := Nat.mul_le_mul hN hmoN
  have hin_max_b : inputBytes p k ≤ 8 * (1 + 1024 * 1024 * 5) :=
    hin_bytes.trans (by unfold inputBytes; omega)
  have hout_max_b : outputBytes p k a b ≤ 8 * (1024 * 9) :=
    hout_bytes.trans (by rw [outputBytes_eq]; omega)
  refine ⟨by decide, hfixed.trans hS_lo, ?_⟩
  dsimp only [dimensionRegions]
  have hdb : dataBase image = 2 ^ 64 := by decide
  rw [hdb]
  unfold riscvDimensionOutputBase DIMENSION_INPUT_BASE
  omega

end HermiteSVP.FirstColumnCopy
