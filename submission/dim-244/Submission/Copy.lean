import Submission.Input
import Submission.FirstColumn
import Std.Tactic.BVDecide

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- 20-instruction (`80`-byte) pipelined first-column copy kernel. -/
def image : Image := ⟨[
  1049235, -- 0  (0x1000): addi x5,  x0, 1
  2523923, -- 1  (0x1004): addi x6,  x13, 2
  6690995, -- 2  (0x1008): sll  x17, x12, x6
  3610899, -- 3  (0x100c): slli x18, x14, 3
  4293296915, -- 4 (0x1010): addi x6, x13, -2
  6789555, -- 5  (0x1014): sll  x19, x15, x6
  33554531, -- 6 (0x1018): beq  x0, x0, 32
  17118083, -- 7 (0x101c): ld   x7, 16(x10)
  1140053011, -- 8 (0x1020): srai x8, x7, 63
  9809955, -- 9  (0x1024): sd   x9, 0(x11)
  7713827, -- 10 (0x1028): sd   x7, 8(x11)
  8763427, -- 11 (0x102c): sd   x8, 16(x11)
  18154803, -- 12 (0x1030): add  x10, x10, x17
  19236275, -- 13 (0x1034): add  x11, x11, x18
  8729731, -- 14 (0x1038): ld   x9, 8(x10)
  4281721059, -- 15 (0x103c): bltu x11, x19, -32
  1140118419, -- 16 (0x1040): srai x7, x9, 63
  4243975907, -- 17 (0x1044): bltu x11, x15, -36
  1299, -- 18 (0x1048): addi x10, x0, 0
  115  -- 19 (0x104c): ecall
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

private def inPtr (k mi row : Nat) : Nat :=
  DIMENSION_INPUT_BASE + row * (8 * k * mi)

private def outPtr (outBase mo row : Nat) : Nat :=
  outBase + row * (8 * mo)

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

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem decrement_one {k : Nat} (hk : 1 ≤ k) :
    word k + signExtend12 (-1) = word (k - 1) := by
  unfold word
  conv_lhs => rw [show k = (k - 1) + 1 by omega]
  rw [BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 64 1 + signExtend12 (-1) = 0#64 from rfl, BitVec.add_zero]

private theorem shift3 (m : Nat) : word m <<< (3 : Nat) = word (8 * m) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word m * BitVec.twoPow 64 3 = word (8 * m)
  have hp : BitVec.twoPow 64 3 = word 8 := by decide
  rw [hp, ← BitVec.ofNat_mul, Nat.mul_comm]

private theorem shift4 (m : Nat) : word m <<< (4 : Nat) = word (16 * m) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word m * BitVec.twoPow 64 4 = word (16 * m)
  have hp : BitVec.twoPow 64 4 = word 16 := by decide
  rw [hp, ← BitVec.ofNat_mul, Nat.mul_comm]

private theorem word_add {a b : Nat} (h : a + b < 2 ^ 64) :
    word a + word b = word (a + b) := by
  rw [← BitVec.ofNat_add]

private structure KernelAccess (p k a b : Nat) (regions : MemoryRegions) : Prop where
  load0 : ∀ i < k,
    regions.permits image (inAddr k (inputLimbs p) i 0) 8 false = true
  load0out : regions.permits image (riscvDimensionOutputBase p k) 8 false = true
  load1 : 1 < inputLimbs p → ∀ i < k,
    regions.permits image (inAddr k (inputLimbs p) i 1) 8 false = true
  store0 : ∀ i < k,
    regions.permits image (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i 0) 8 true = true
  store1 : ∀ i < k,
    regions.permits image (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i 1) 8 true = true
  store2 : outputLimbs p a b = 3 → ∀ i < k,
    regions.permits image (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i 2) 8 true = true
  storeNext : outputLimbs p a b = 2 → ∀ i < k, i + 1 < k →
    regions.permits image
      (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) (i + 1) 0) 8 true = true
  storeScratch : outputLimbs p a b = 2 → ∀ i < k, i + 1 = k →
    regions.permits image (riscvDimensionOutputBase p k + outputBytes p k a b) 8 true = true

private theorem inAddr_region {p k i l : Nat} (hk : k ≤ p) (hp : p ≤ 1024)
    (hi : i < k) (hl : l < inputLimbs p) :
    regionContains (DIMENSION_INPUT_BASE, inputBytes p k)
      (inAddr k (inputLimbs p) i l) 8 = true := by
  obtain ⟨hlo, hhi, _⟩ := inAddr_bounds hk hp hi hl
  simp only [regionContains, decide_eq_true_eq]
  unfold riscvDimensionOutputBase at hhi
  omega

private theorem outAddr_region {p k a b i j : Nat} (hk : k ≤ p) (hp : p ≤ 1024)
    (hmo : outputLimbs p a b ≤ 9) (hi : i < k) (hj : j < outputLimbs p a b) :
    regionContains (riscvDimensionOutputBase p k, outputBytes p k a b)
      (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i j) 8 = true := by
  obtain ⟨hlo, hhi, _⟩ := outAddr_bounds hk hp hmo hi hj
  simp only [regionContains, decide_eq_true_eq]
  omega

private theorem copyAccess {p k a b S : Nat} (hk : k ≤ p) (hp : p ≤ 1024)
    (hk0 : 0 < k) (hmo_le : outputLimbs p a b ≤ 9) (hmo_ge2 : 2 ≤ outputLimbs p a b)
    (hscratch : outputLimbs p a b = 2 → S - fixedSpaceBits p k image a b ≥ 64) :
    KernelAccess p k a b (dimensionRegions p k image S a b) := by
  have hmi_p : 1 ≤ inputLimbs p := inputLimbs_pos p
  have hmo1 : 1 ≤ outputLimbs p a b := by omega
  have htop : riscvDimensionOutputBase p k ≤ 2 ^ 60 := by
    obtain ⟨_, _, h⟩ := inAddr_bounds (p:=p) (k:=k) (i:=0) (l:=0) hk hp hk0 (by omega : 0 < inputLimbs p)
    exact h
  have hk1024 : k ≤ 1024 := hk.trans hp
  have hsq : k * k ≤ 1024 * 1024 := Nat.mul_le_mul hk1024 hk1024
  have hmi5 : inputLimbs p ≤ 5 := inputLimbs_le_five hp
  have hout_le : outputLimbs p a b ≤ 9 := hmo_le
  have hout_bytes_ge8 : 8 ≤ outputBytes p k a b := by
    rw [outputBytes_eq]
    have h1 : 1 * 1 ≤ k * outputLimbs p a b := Nat.mul_le_mul hk0 hmo1
    omega
  have htop_out : riscvDimensionOutputBase p k + outputBytes p k a b ≤ 2 ^ 61 := by
    rw [outputBytes_eq]
    unfold riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE
    have hin : k * k * inputLimbs p ≤ 1024 * 1024 * 5 := Nat.mul_le_mul hsq hmi5
    have hout : k * outputLimbs p a b ≤ 1024 * 9 := Nat.mul_le_mul hk1024 hout_le
    omega
  have hbase64 : riscvDimensionOutputBase p k < 2 ^ 64 := by omega
  have hbase_out64 : riscvDimensionOutputBase p k + outputBytes p k a b < 2 ^ 64 := by omega
  constructor
  · intro i hi
    have hreg := inAddr_region (p:=p) (k:=k) (i:=i) (l:=0) hk hp hi (by omega)
    simp [MemoryRegions.permits, dimensionRegions, hreg]
  · -- load0out
    have hreg : regionContains (riscvDimensionOutputBase p k, outputBytes p k a b)
        (riscvDimensionOutputBase p k) 8 = true := by
      simp only [regionContains, decide_eq_true_eq]
      omega
    simp [MemoryRegions.permits, dimensionRegions, hreg]
  · -- load1
    intro h2 i hi
    have hreg := inAddr_region (p:=p) (k:=k) (i:=i) (l:=1) hk hp hi h2
    simp [MemoryRegions.permits, dimensionRegions, hreg]
  · -- store0
    intro i hi
    have hj : 0 < outputLimbs p a b := by omega
    have hreg := outAddr_region (p:=p) (k:=k) (a:=a) (b:=b) (i:=i) (j:=0) hk hp hout_le hi hj
    simp [MemoryRegions.permits, dimensionRegions, hreg]
  · -- store1
    intro i hi
    have hj : 1 < outputLimbs p a b := by omega
    have hreg := outAddr_region (p:=p) (k:=k) (a:=a) (b:=b) (i:=i) (j:=1) hk hp hout_le hi hj
    simp [MemoryRegions.permits, dimensionRegions, hreg]
  · -- store2
    intro hmo3 i hi
    have hj : 2 < outputLimbs p a b := by omega
    have hreg := outAddr_region (p:=p) (k:=k) (a:=a) (b:=b) (i:=i) (j:=2) hk hp hout_le hi hj
    simp [MemoryRegions.permits, dimensionRegions, hreg]
  · -- storeNext
    intro hmo2 i hi hik
    have hj : 0 < outputLimbs p a b := by omega
    have hrow : i + 1 < k := by omega
    have hreg := outAddr_region (p:=p) (k:=k) (a:=a) (b:=b) (i:=i+1) (j:=0) hk hp hout_le hrow hj
    simp [MemoryRegions.permits, dimensionRegions, hreg]
  · -- storeScratch
    intro hmo2 i hi hik
    have hdiff : S - fixedSpaceBits p k image a b ≥ 64 := hscratch hmo2
    have hscratch_size : 8 ≤ (S - fixedSpaceBits p k image a b) / 8 := by omega
    have hreg : regionContains (riscvDimensionOutputBase p k + outputBytes p k a b,
        (S - fixedSpaceBits p k image a b) / 8)
        (riscvDimensionOutputBase p k + outputBytes p k a b) 8 = true := by
      simp only [regionContains, decide_eq_true_eq]
      omega
    simp [MemoryRegions.permits, dimensionRegions, hreg]

private theorem srai63_idem (w : BitVec 64) :
    (w.sshiftRight 63).sshiftRight 63 = w.sshiftRight 63 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_sshiftRight]
  simp only [BitVec.getLsbD_sshiftRight]
  by_cases h0 : i = 0
  · subst i
    simp [BitVec.msb_eq_getLsbD_last]
  · have h63 : ¬ (63 + i < 64) := by omega
    simp [h63]

private theorem shift63_word8 (t : Nat) :
    word (8 * t) <<< (63 : Nat) = 0 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  have hw : word (8 * t) = word 8 * word t := by
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  rw [hw, BitVec.mul_comm (word 8) (word t), BitVec.mul_assoc]
  have h8 : (word 8) * BitVec.twoPow 64 63 = 0 := by decide
  rw [h8]
  simp

private theorem ult_word {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (word a) (word b) = decide (a < b) := by
  have ha' : (word a).toNat = a := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt ha)
  have hb' : (word b).toNat = b := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hb)
  simp [BitVec.ult, ha', hb']

private theorem mem_write3 (s : State) (a0 a1 a2 v0 v1 v2 x : Word) :
    (((s.setMem a0 v0).setMem a1 v1).setMem a2 v2).getMem x =
      if x = a2 then v2 else if x = a1 then v1 else if x = a0 then v0 else s.getMem x := by
  simp [readMem_writeMem]

private theorem srai_signedLimb1_mi2 {p : Nat} {x : Int}
    (hmi : inputLimbs p = 2) (hx : x.natAbs < 2 ^ riscvDimensionEntryBits p) :
    (signedLimb x 1).sshiftRight 63 = signedLimb x 2 := by
  have h := Starter.signLimb_sshiftRight_eq (p:=p) (x:=x) hx (j:=2) (by omega)
  rw [hmi] at h
  simpa using h

private theorem srai_signedLimb1_mi1 {p : Nat} {x : Int}
    (hmi : inputLimbs p = 1) (hx : x.natAbs < 2 ^ riscvDimensionEntryBits p) :
    (signedLimb x 1).sshiftRight 63 = signedLimb x 1 := by
  have h0 := Starter.signLimb_sshiftRight_eq (p:=p) (x:=x) hx (j:=1) (by omega)
  rw [hmi] at h0
  have h0' : (signedLimb x 0).sshiftRight 63 = signedLimb x 1 := by simpa using h0
  rw [← h0']
  exact srai63_idem (signedLimb x 0)

private theorem signLimb1_eq_two_mi1 {p : Nat} {x : Int}
    (hmi : inputLimbs p = 1) (hx : x.natAbs < 2 ^ riscvDimensionEntryBits p) :
    signedLimb x 1 = signedLimb x 2 := by
  have h1 := Starter.signLimb_sshiftRight_eq (p:=p) (x:=x) hx (j:=1) (by omega)
  have h2 := Starter.signLimb_sshiftRight_eq (p:=p) (x:=x) hx (j:=2) (by omega)
  rw [hmi] at h1 h2
  have h1' : (signedLimb x 0).sshiftRight 63 = signedLimb x 1 := by simpa using h1
  have h2' : (signedLimb x 0).sshiftRight 63 = signedLimb x 2 := by simpa using h2
  rw [← h1', h2']

private theorem inPtr_add8 (k mi r : Nat) :
    inPtr k mi r + 8 = inAddr k mi r 0 := by
  unfold inPtr inAddr
  ring

private theorem inPtr_add16_mi2 (k r : Nat) :
    inPtr k 2 r + 16 = inAddr k 2 r 1 := by
  unfold inPtr inAddr
  ring

private theorem outPtr_add0 (base mo r : Nat) :
    outPtr base mo r = outAddr base mo r 0 := by
  unfold outPtr outAddr
  ring

private theorem outPtr_add8 (base mo r : Nat) :
    outPtr base mo r + 8 = outAddr base mo r 1 := by
  unfold outPtr outAddr
  ring

private theorem outPtr_add16_mo3 (base r : Nat) :
    outPtr base 3 r + 16 = outAddr base 3 r 2 := by
  unfold outPtr outAddr
  ring

private theorem outPtr_add16_mo2 (base r : Nat) :
    outPtr base 2 r + 16 = outAddr base 2 (r + 1) 0 := by
  unfold outPtr outAddr
  ring

private structure AtC (p k a b r : Nat) (hr : r ≤ k) (col : Vector k) (s : State) : Prop where
  pc : s.pc = if r < k then 0x101c else 0x1040
  r_x5 : s.getReg .x5 = word 1
  r_x10 : s.getReg .x10 = word (inPtr k 2 r)
  r_x11 : s.getReg .x11 = word (outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) r)
  r_x12 : s.getReg .x12 = word k
  r_x13 : s.getReg .x13 = word 2
  r_x14 : s.getReg .x14 = word (outputLimbs p a b)
  r_x15 : s.getReg .x15 = word (riscvDimensionOutputBase p k + outputBytes p k a b)
  r_x17 : s.getReg .x17 = word (8 * k * 2)
  r_x18 : s.getReg .x18 = word (8 * outputLimbs p a b)
  r_x19 : s.getReg .x19 = word (riscvDimensionOutputBase p k + outputBytes p k a b)
  r_X : ∀ (hrk : r < k), s.getReg .x9 = signedLimb (col ⟨r, hrk⟩) 0
  inputs : ∀ i : Fin k, ∀ l, l < 2 →
    s.getMem (word (inAddr k 2 i.val l)) = signedLimb (col i) l
  outputs : ∀ i : Fin k, ∀ j, i.val < r → j < outputLimbs p a b →
    s.getMem (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i.val j)) =
      signedLimb (col i) j

private structure AtB (p k a b r : Nat) (hr : r ≤ k) (col : Vector k) (s : State) : Prop where
  pc : s.pc = if r < k then 0x1020 else 0x1048
  r_x5 : s.getReg .x5 = word 1
  r_x10 : s.getReg .x10 = word (inPtr k 1 r)
  r_x11 : s.getReg .x11 = word (outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) r)
  r_x12 : s.getReg .x12 = word k
  r_x13 : s.getReg .x13 = word 1
  r_x14 : s.getReg .x14 = word (outputLimbs p a b)
  r_x15 : s.getReg .x15 = word (riscvDimensionOutputBase p k + outputBytes p k a b)
  r_x17 : s.getReg .x17 = word (8 * k * 1)
  r_x18 : s.getReg .x18 = word (8 * outputLimbs p a b)
  r_x19 : s.getReg .x19 = word 0
  r_X : ∀ (hrk : r < k), s.getReg .x9 = signedLimb (col ⟨r, hrk⟩) 0
  r_Ra : ∀ (hrk : r < k), s.getReg .x7 = signedLimb (col ⟨r, hrk⟩) 1
  inputs : ∀ i : Fin k, ∀ l, l < 1 →
    s.getMem (word (inAddr k 1 i.val l)) = signedLimb (col i) l
  outputs : ∀ i : Fin k, ∀ j, i.val < r → j < outputLimbs p a b →
    s.getMem (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i.val j)) =
      signedLimb (col i) j

private theorem inPtr_step (k mi r : Nat) :
    inPtr k mi (r + 1) = inPtr k mi r + 8 * k * mi := by
  unfold inPtr
  ring

private theorem outPtr_step (base mo r : Nat) :
    outPtr base mo (r + 1) = outPtr base mo r + 8 * mo := by
  unfold outPtr
  ring

private theorem outPtr_eq_end (p k a b : Nat) :
    outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) k =
      riscvDimensionOutputBase p k + outputBytes p k a b := by
  unfold outPtr outputBytes
  ring

private theorem outPtr_lt_end {p k a b r : Nat} (hr : r < k) (hmo : 1 ≤ outputLimbs p a b) :
    outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) r <
      riscvDimensionOutputBase p k + outputBytes p k a b := by
  unfold outPtr outputBytes
  have hm : 0 < 8 * outputLimbs p a b := by omega
  have h := Nat.mul_lt_mul_of_pos_right hr hm
  have hk : 8 * k * outputLimbs p a b = k * (8 * outputLimbs p a b) := by ring
  rw [hk]
  exact Nat.add_lt_add_left h _

private theorem outPtr_le_end {p k a b r : Nat} (hr : r ≤ k) :
    outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) r ≤
      riscvDimensionOutputBase p k + outputBytes p k a b := by
  unfold outPtr outputBytes
  have h := Nat.mul_le_mul_right (8 * outputLimbs p a b) hr
  have hk : 8 * k * outputLimbs p a b = k * (8 * outputLimbs p a b) := by ring
  rw [hk]
  exact Nat.add_le_add_left h _

private theorem execInstrBr_BLTU_getMem (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (addr : Word) :
    (execInstrBr s (.BLTU rs1 rs2 off)).getMem addr = s.getMem addr := by
  dsimp [execInstrBr]
  split <;> simp [MachineState.getMem, MachineState.setPC]

private theorem execInstrBr_BLTU_getReg (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BLTU rs1 rs2 off)).getReg r = s.getReg r := by
  dsimp [execInstrBr]
  split <;> simp [MachineState.getReg, MachineState.setPC]

private theorem outEnd_lt {p k a b : Nat} (hk : k ≤ p) (hp : p ≤ 1024)
    (hmo : outputLimbs p a b ≤ 9) (hk0 : 0 < k) (hmo1 : 1 ≤ outputLimbs p a b) :
    riscvDimensionOutputBase p k + outputBytes p k a b < 2 ^ 64 := by
  have hb := outAddr_bounds (p:=p) (k:=k) (a:=a) (b:=b) (i:=0) (j:=0) hk hp hmo hk0 (by omega)
  omega


private theorem c_row_step {p k a b S r : Nat} {hr : r ≤ k} {hrk : r < k}
    {col : Vector k} {s : State}
    (access : KernelAccess p k a b (dimensionRegions p k image S a b))
    (hk : k ≤ p) (hp : p ≤ 1024) (hk0 : 0 < k)
    (hmi : inputLimbs p = 2) (hmo3 : outputLimbs p a b = 3)
    (hmo_le : outputLimbs p a b ≤ 9)
    (hentries : ∀ i : Fin k, (col i).natAbs < 2 ^ riscvDimensionEntryBits p)
    (inv : AtC p k a b r hr col s) :
    ∃ next, GuardedRuns (dimensionRegions p k image S a b) image s next 9 9 ∧
      AtC p k a b (r + 1) (by omega) col next := by
  let regions := dimensionRegions p k image S a b
  let o := riscvDimensionOutputBase p k
  let mo := outputLimbs p a b
  have hmo_pos : 0 < mo := by omega
  have hmo1 : 1 ≤ mo := by omega
  have pc7 : s.pc = 0x101c := inv.pc.trans (ite_true_left hrk _ _)
  let s1 := execInstrBr s (.LD .x7 .x10 16)
  let s2 := execInstrBr s1 (.SRAI .x8 .x7 63)
  let s3 := execInstrBr s2 (.SD .x11 .x9 0)
  let s4 := execInstrBr s3 (.SD .x11 .x7 8)
  let s5 := execInstrBr s4 (.SD .x11 .x8 16)
  let s6 := execInstrBr s5 (.ADD .x10 .x10 .x17)
  let s7 := execInstrBr s6 (.ADD .x11 .x11 .x18)
  let s8 := execInstrBr s7 (.LD .x9 .x10 8)
  let next := execInstrBr s8 (.BLTU .x11 .x19 (-32 : BitVec 13))
  have hr1 : r + 1 ≤ k := by omega

  -- bounds for the current row
  have hbIn1 := inAddr_bounds (p:=p) (k:=k) (i:=r) (l:=1) hk hp hrk (by rw [hmi]; omega)
  rw [hmi] at hbIn1
  have hltIn1 : inAddr k 2 r 1 < 2 ^ 64 := by have := hbIn1.2.2; omega
  have hltIn0 : inAddr k 2 r 0 < 2 ^ 64 := by
    have hb := inAddr_bounds (p:=p) (k:=k) (i:=r) (l:=0) hk hp hrk (by rw [hmi]; omega)
    rw [hmi] at hb
    have := hb.2.2; omega
  have hbOut0 := outAddr_bounds (p:=p) (k:=k) (a:=a) (b:=b) (i:=r) (j:=0) hk hp hmo_le hrk (by omega)
  have hbOut1 := outAddr_bounds (p:=p) (k:=k) (a:=a) (b:=b) (i:=r) (j:=1) hk hp hmo_le hrk (by omega)
  have hbOut2 := outAddr_bounds (p:=p) (k:=k) (a:=a) (b:=b) (i:=r) (j:=2) hk hp hmo_le hrk (by omega)
  have hEndLt : o + outputBytes p k a b < 2 ^ 64 :=
    outEnd_lt hk hp hmo_le hk0 hmo1
  have hltOut0 : outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 0 < 2 ^ 64 := by
    have h1 := hbOut0.2.1; omega
  have hltOut1 : outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 1 < 2 ^ 64 := by
    have h1 := hbOut1.2.1; omega
  have hltOut2 : outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2 < 2 ^ 64 := by
    have h1 := hbOut2.2.1; omega

  -- addresses in terms of s (unchanged registers)
  have hoff0 : signExtend12 (0 : BitVec 12) = word 0 := by decide
  have hoff8 : signExtend12 (8 : BitVec 12) = word 8 := by decide
  have hoff16 : signExtend12 (16 : BitVec 12) = word 16 := by decide
  have ha0s : s.getReg .x11 + signExtend12 (0 : BitVec 12) = word (outAddr o mo r 0) := by
    rw [inv.r_x11, hoff0, ← outPtr_add0 o mo r]
    exact word_add (by simpa [outPtr_add0, o, mo] using hltOut0)
  have ha1s : s.getReg .x11 + signExtend12 (8 : BitVec 12) = word (outAddr o mo r 1) := by
    rw [inv.r_x11, hoff8, ← outPtr_add8 o mo r]
    exact word_add (by simpa [outPtr_add8, o, mo] using hltOut1)
  have ha2s : s.getReg .x11 + signExtend12 (16 : BitVec 12) = word (outAddr o mo r 2) := by
    rw [inv.r_x11, hoff16]
    have hmain : word (outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) r) + word 16 =
        word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2) := by
      rw [hmo3]
      have hlt2 : outAddr (riscvDimensionOutputBase p k) 3 r 2 < 2 ^ 64 := by
        simpa [hmo3] using hltOut2
      have hlt : outPtr (riscvDimensionOutputBase p k) 3 r + 16 < 2 ^ 64 := by
        rw [outPtr_add16_mo3]; exact hlt2
      rw [← outPtr_add16_mo3 (riscvDimensionOutputBase p k) r]
      exact word_add hlt
    exact hmain
  have haddr1 : s.getReg .x10 + signExtend12 (16 : BitVec 12) = word (inAddr k 2 r 1) := by
    rw [inv.r_x10, hoff16, ← inPtr_add16_mi2 k r]
    exact word_add (by simpa [inPtr_add16_mi2] using hltIn1)
  -- values
  have hv0 : s.getReg .x9 = signedLimb (col ⟨r, hrk⟩) 0 := inv.r_X hrk
  have hv1 : s.getMem (s.getReg .x10 + signExtend12 (16 : BitVec 12)) = signedLimb (col ⟨r, hrk⟩) 1 := by
    rw [haddr1]; exact inv.inputs ⟨r, hrk⟩ 1 (by omega)
  have hv2 : (s.getMem (s.getReg .x10 + signExtend12 (16 : BitVec 12))).sshiftRight 63 =
      signedLimb (col ⟨r, hrk⟩) 2 := by
    rw [hv1]; exact srai_signedLimb1_mi2 hmi (hentries ⟨r, hrk⟩)
  -- states' registers
  have hx7_s2 : s2.getReg .x7 = signedLimb (col ⟨r, hrk⟩) 1 := by
    change s.getMem (s.getReg .x10 + signExtend12 (16 : BitVec 12)) = _
    exact hv1
  have hx8_s2 : s2.getReg .x8 = signedLimb (col ⟨r, hrk⟩) 2 := by
    change (s.getMem (s.getReg .x10 + signExtend12 (16 : BitVec 12))).sshiftRight 63 = _
    exact hv2
  have hx9_s2 : s2.getReg .x9 = signedLimb (col ⟨r, hrk⟩) 0 := by
    change s.getReg .x9 = _; exact hv0
  have hx11_s2 : s2.getReg .x11 = s.getReg .x11 := by rfl
  have hx7_s3 : s3.getReg .x7 = signedLimb (col ⟨r, hrk⟩) 1 := by
    change s2.getReg .x7 = _; exact hx7_s2
  have hx8_s4 : s4.getReg .x8 = signedLimb (col ⟨r, hrk⟩) 2 := by
    change s2.getReg .x8 = _; exact hx8_s2
  have hx9_s2' : s2.getReg .x9 = signedLimb (col ⟨r, hrk⟩) 0 := hx9_s2
  have hpc1 : s1.pc = 0x1020 := by change s.pc + 4 = _; rw [pc7]; rfl
  have hpc2 : s2.pc = 0x1024 := by change s1.pc + 4 = _; rw [hpc1]; rfl
  have hpc3 : s3.pc = 0x1028 := by change s2.pc + 4 = _; rw [hpc2]; rfl
  have hpc4 : s4.pc = 0x102c := by change s3.pc + 4 = _; rw [hpc3]; rfl
  have hpc5 : s5.pc = 0x1030 := by change s4.pc + 4 = _; rw [hpc4]; rfl
  have hpc6 : s6.pc = 0x1034 := by change s5.pc + 4 = _; rw [hpc5]; rfl
  have hpc7' : s7.pc = 0x1038 := by change s6.pc + 4 = _; rw [hpc6]; rfl
  have hpc8 : s8.pc = 0x103c := by change s7.pc + 4 = _; rw [hpc7']; rfl
  -- steps
  have step1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 7 (.base (.LD .x7 .x10 16)) (by decide) pc7 rfl)
    · change regions.permits image (s.getReg .x10 + signExtend12 (16 : BitVec 12)).toNat 8 false = true
      rw [haddr1]
      have hnat : (word (inAddr k 2 r 1)).toNat = inAddr k 2 r 1 :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hltIn1)
      rw [hnat]
      simpa [hmi] using access.load1 (by omega) r hrk
    · change (if accessValid (s.getReg .x10 + signExtend12 (16 : BitVec 12)) 8 then some s1 else none) = some s1
      have hv : accessValid (word (inAddr k 2 r 1)) 8 = true :=
        access_word (by unfold MEMORY_BYTES; omega) (inAddr_aligned k 2 r 1)
      rw [haddr1, hv]; rfl
  have step2 : GuardedRuns regions image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 8 (.base (.SRAI .x8 .x7 63)) (by decide) hpc1 rfl) rfl rfl
  have step3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 9 (.base (.SD .x11 .x9 0)) (by decide) hpc2 rfl)
    · change regions.permits image (s2.getReg .x11 + signExtend12 (0 : BitVec 12)).toNat 8 true = true
      have ha0 : s2.getReg .x11 + signExtend12 (0 : BitVec 12) = word (outAddr o mo r 0) := by
        change s.getReg .x11 + signExtend12 (0 : BitVec 12) = _; exact ha0s
      rw [ha0]
      have hnat : (word (outAddr o mo r 0)).toNat = outAddr o mo r 0 :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hltOut0)
      rw [hnat]; exact access.store0 r hrk
    · change (if accessValid (s2.getReg .x11 + signExtend12 (0 : BitVec 12)) 8 then some s3 else none) = some s3
      have ha0 : s2.getReg .x11 + signExtend12 (0 : BitVec 12) = word (outAddr o mo r 0) := by
        change s.getReg .x11 + signExtend12 (0 : BitVec 12) = _; exact ha0s
      have hv : accessValid (word (outAddr o mo r 0)) 8 = true :=
        access_word (by
          unfold MEMORY_BYTES
          change outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 0 + 8 ≤ 2 ^ 64
          have := hltOut0; omega) (outAddr_aligned p k mo r 0)
      rw [ha0, hv]; rfl
  have step4 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 10 (.base (.SD .x11 .x7 8)) (by decide) hpc3 rfl)
    · change regions.permits image (s3.getReg .x11 + signExtend12 (8 : BitVec 12)).toNat 8 true = true
      have ha1 : s3.getReg .x11 + signExtend12 (8 : BitVec 12) = word (outAddr o mo r 1) := by
        change s.getReg .x11 + signExtend12 (8 : BitVec 12) = _; exact ha1s
      rw [ha1]
      have hnat : (word (outAddr o mo r 1)).toNat = outAddr o mo r 1 :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hltOut1)
      rw [hnat]; exact access.store1 r hrk
    · change (if accessValid (s3.getReg .x11 + signExtend12 (8 : BitVec 12)) 8 then some s4 else none) = some s4
      have ha1 : s3.getReg .x11 + signExtend12 (8 : BitVec 12) = word (outAddr o mo r 1) := by
        change s.getReg .x11 + signExtend12 (8 : BitVec 12) = _; exact ha1s
      have hv : accessValid (word (outAddr o mo r 1)) 8 = true :=
        access_word (by
          unfold MEMORY_BYTES
          change outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 1 + 8 ≤ 2 ^ 64
          have := hltOut1; omega) (outAddr_aligned p k mo r 1)
      rw [ha1, hv]; rfl
  have step5 : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 11 (.base (.SD .x11 .x8 16)) (by decide) hpc4 rfl)
    · change regions.permits image (s4.getReg .x11 + signExtend12 (16 : BitVec 12)).toNat 8 true = true
      have ha2 : s4.getReg .x11 + signExtend12 (16 : BitVec 12) = word (outAddr o mo r 2) := by
        change s.getReg .x11 + signExtend12 (16 : BitVec 12) = _; exact ha2s
      rw [ha2]
      have hnat : (word (outAddr o mo r 2)).toNat = outAddr o mo r 2 :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hltOut2)
      rw [hnat]; exact access.store2 hmo3 r hrk
    · change (if accessValid (s4.getReg .x11 + signExtend12 (16 : BitVec 12)) 8 then some s5 else none) = some s5
      have ha2 : s4.getReg .x11 + signExtend12 (16 : BitVec 12) = word (outAddr o mo r 2) := by
        change s.getReg .x11 + signExtend12 (16 : BitVec 12) = _; exact ha2s
      have hv : accessValid (word (outAddr o mo r 2)) 8 = true :=
        access_word (by
          unfold MEMORY_BYTES
          change outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2 + 8 ≤ 2 ^ 64
          have := hltOut2; omega) (outAddr_aligned p k mo r 2)
      rw [ha2, hv]; rfl
  -- memory after three stores
  have hs2mem : ∀ addr : Word, s2.getMem addr = s.getMem addr := by
    intro addr; rfl
  have hmem5 : ∀ addr : Word, s5.getMem addr =
      if addr = word (outAddr o mo r 2) then signedLimb (col ⟨r, hrk⟩) 2
      else if addr = word (outAddr o mo r 1) then signedLimb (col ⟨r, hrk⟩) 1
      else if addr = word (outAddr o mo r 0) then signedLimb (col ⟨r, hrk⟩) 0
      else s.getMem addr := by
    intro addr
    have hs3 : s3.getMem addr =
        if addr = word (outAddr o mo r 0) then signedLimb (col ⟨r, hrk⟩) 0 else s.getMem addr := by
      change (s2.setMem (s2.getReg .x11 + signExtend12 (0 : BitVec 12)) (s2.getReg .x9)).getMem addr = _
      rw [readMem_writeMem]
      have ha0 : s2.getReg .x11 + signExtend12 (0 : BitVec 12) = word (outAddr o mo r 0) := by
        change s.getReg .x11 + signExtend12 (0 : BitVec 12) = _; exact ha0s
      have hv9 : s2.getReg .x9 = signedLimb (col ⟨r, hrk⟩) 0 := hx9_s2
      rw [ha0, hv9, hs2mem addr]
    have hs4 : s4.getMem addr =
        if addr = word (outAddr o mo r 1) then signedLimb (col ⟨r, hrk⟩) 1 else s3.getMem addr := by
      change (s3.setMem (s3.getReg .x11 + signExtend12 (8 : BitVec 12)) (s3.getReg .x7)).getMem addr = _
      rw [readMem_writeMem]
      have ha1 : s3.getReg .x11 + signExtend12 (8 : BitVec 12) = word (outAddr o mo r 1) := by
        change s.getReg .x11 + signExtend12 (8 : BitVec 12) = _; exact ha1s
      have hv7 : s3.getReg .x7 = signedLimb (col ⟨r, hrk⟩) 1 := hx7_s3
      rw [ha1, hv7]
    have hs5 : s5.getMem addr =
        if addr = word (outAddr o mo r 2) then signedLimb (col ⟨r, hrk⟩) 2 else s4.getMem addr := by
      change (s4.setMem (s4.getReg .x11 + signExtend12 (16 : BitVec 12)) (s4.getReg .x8)).getMem addr = _
      rw [readMem_writeMem]
      have ha2 : s4.getReg .x11 + signExtend12 (16 : BitVec 12) = word (outAddr o mo r 2) := by
        change s.getReg .x11 + signExtend12 (16 : BitVec 12) = _; exact ha2s
      have hv8 : s4.getReg .x8 = signedLimb (col ⟨r, hrk⟩) 2 := hx8_s4
      rw [ha2, hv8]
    simp only [hs5, hs4, hs3]
  -- x10/x11/x9 after steps
  have hx10_s5 : s5.getReg .x10 = s.getReg .x10 := by rfl
  have hx17_s5 : s5.getReg .x17 = word (8 * k * 2) := by
    change s.getReg .x17 = _; exact inv.r_x17
  have hx11_s5 : s5.getReg .x11 = s.getReg .x11 := by rfl
  have hx18_s5 : s5.getReg .x18 = word (8 * mo) := by
    change s.getReg .x18 = _; exact inv.r_x18
  have hx10_s6 : s6.getReg .x10 = word (inPtr k 2 (r + 1)) := by
    change s.getReg .x10 + s.getReg .x17 = _
    rw [inv.r_x10, inv.r_x17, inPtr_step k 2 r]
    have hb : inPtr k 2 r + 8 * k * 2 < 2 ^ 64 := by
      rw [← inPtr_step k 2 r]
      have hk1024 : k ≤ 1024 := hk.trans hp
      have hbound : (r + 1) * (8 * k * 2) ≤ 1024 * (8 * 1024 * 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      unfold inPtr DIMENSION_INPUT_BASE
      omega
    exact word_add hb
  have hx10_s8 : s8.getReg .x10 = word (inPtr k 2 (r + 1)) := by
    change s7.getReg .x10 = _
    change s6.getReg .x10 = _; exact hx10_s6
  have hx11_s7 : s7.getReg .x11 = word (outPtr o mo (r + 1)) := by
    change s.getReg .x11 + s.getReg .x18 = _
    rw [inv.r_x11, inv.r_x18, outPtr_step o mo r]
    have hb : outPtr o mo r + 8 * mo < 2 ^ 64 := by
      change outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) r + 8 * outputLimbs p a b < 2 ^ 64
      have hle : outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1) ≤
          riscvDimensionOutputBase p k + outputBytes p k a b :=
        outPtr_le_end (p:=p) (k:=k) (a:=a) (b:=b) (r:=r+1) hr1
      rw [outPtr_step] at hle
      have hEnd : riscvDimensionOutputBase p k + outputBytes p k a b < 2 ^ 64 := by
        simpa [o] using hEndLt
      omega
    exact word_add hb
  have hx11_s8 : s8.getReg .x11 = word (outPtr o mo (r + 1)) := by
    change s7.getReg .x11 = _; exact hx11_s7
  -- x9 after prefetch load
  have hx9_s8 (hnext : r + 1 < k) : s8.getReg .x9 = signedLimb (col ⟨r + 1, hnext⟩) 0 := by
    change s7.getMem (s7.getReg .x10 + signExtend12 (8 : BitVec 12)) = _
    have hx10v : s7.getReg .x10 = word (inPtr k 2 (r + 1)) := by
      change s6.getReg .x10 = _; exact hx10_s6
    have haddr8 : s7.getReg .x10 + signExtend12 (8 : BitVec 12) = word (inAddr k 2 (r + 1) 0) := by
      rw [hx10v, hoff8, ← inPtr_add8 k 2 (r + 1)]
      apply word_add
      have hb := inAddr_bounds (p:=p) (k:=k) (i:=r+1) (l:=0) hk hp hnext (by rw [hmi]; omega)
      rw [hmi] at hb
      have h1 := hb.2.1; have h2 := hb.2.2
      rw [← inPtr_add8 k 2 (r + 1)] at h1
      omega
    rw [haddr8]
    -- transfer memory from s to s7
    have hmem_s7 : s7.getMem (word (inAddr k 2 (r + 1) 0)) = s.getMem (word (inAddr k 2 (r + 1) 0)) := by
      -- ADD/LD don't write memory; s5 mem via hmem5, and stores don't hit input
      have h5 := hmem5 (word (inAddr k 2 (r + 1) 0))
      have hinLt : inAddr k 2 (r + 1) 0 < 2 ^ 64 := by
        have hb := inAddr_bounds (p:=p) (k:=k) (i:=r+1) (l:=0) hk hp hnext (by rw [hmi]; omega)
        rw [hmi] at hb
        have h1 := hb.2.1; have h2 := hb.2.2; omega
      have hne2 : word (inAddr k 2 (r + 1) 0) ≠ word (outAddr o mo r 2) := by
        apply encoded_ne hinLt hltOut2
        intro h
        have hw : word (inAddr k (inputLimbs p) (r + 1) 0) =
            word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2) := by
          simpa [hmi, o, mo] using congrArg word h
        exact in_out_separate (p:=p) (k:=k) (a:=a) (b:=b) (i₁:=r+1) (l:=0) (i₂:=r) (j:=2)
          hk hp hmo_le hnext (by omega) hrk (by omega) hw
      have hne1 : word (inAddr k 2 (r + 1) 0) ≠ word (outAddr o mo r 1) := by
        apply encoded_ne hinLt hltOut1
        intro h
        have hw : word (inAddr k (inputLimbs p) (r + 1) 0) =
            word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 1) := by
          simpa [hmi, o, mo] using congrArg word h
        exact in_out_separate (p:=p) (k:=k) (a:=a) (b:=b) (i₁:=r+1) (l:=0) (i₂:=r) (j:=1)
          hk hp hmo_le hnext (by omega) hrk (by omega) hw
      have hne0 : word (inAddr k 2 (r + 1) 0) ≠ word (outAddr o mo r 0) := by
        apply encoded_ne hinLt hltOut0
        intro h
        have hw : word (inAddr k (inputLimbs p) (r + 1) 0) =
            word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 0) := by
          simpa [hmi, o, mo] using congrArg word h
        exact in_out_separate (p:=p) (k:=k) (a:=a) (b:=b) (i₁:=r+1) (l:=0) (i₂:=r) (j:=0)
          hk hp hmo_le hnext (by omega) hrk (by omega) hw
      have hs5 : s5.getMem (word (inAddr k 2 (r + 1) 0)) = s.getMem (word (inAddr k 2 (r + 1) 0)) := by
        rw [h5, if_neg hne2, if_neg hne1, if_neg hne0]
      change s5.getMem (word (inAddr k 2 (r + 1) 0)) = _
      exact hs5
    rw [hmem_s7]
    exact inv.inputs ⟨r + 1, hnext⟩ 0 (by omega)
  -- memory of next equals memory of s5
  have hmem_s8 : ∀ addr, s8.getMem addr = s5.getMem addr := by
    intro addr; rfl
  have hmem_next : ∀ addr, next.getMem addr = s5.getMem addr := by
    intro addr
    change (execInstrBr s8 (.BLTU .x11 .x19 (-32 : BitVec 13))).getMem addr = _
    rw [execInstrBr_BLTU_getMem]
    exact hmem_s8 addr
  -- remaining steps 6, 7, 8, 9
  have hx10_s7 : s7.getReg .x10 = word (inPtr k 2 (r + 1)) := by
    change s6.getReg .x10 = _; exact hx10_s6
  have hnextPtrLt : inPtr k 2 (r + 1) + 8 < 2 ^ 64 := by
    have hk1024 : k ≤ 1024 := hk.trans hp
    have hbound : (r + 1) * (8 * k * 2) ≤ 1024 * (8 * 1024 * 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold inPtr DIMENSION_INPUT_BASE
    omega
  have hs7addr : s7.getReg .x10 + signExtend12 (8 : BitVec 12) =
      word (inPtr k 2 (r + 1) + 8) := by
    rw [hx10_s7, hoff8]
    exact word_add hnextPtrLt
  have step6 : GuardedRuns regions image s5 s6 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s5 12 (.base (.ADD .x10 .x10 .x17)) (by decide) hpc5 rfl) rfl rfl
  have step7 : GuardedRuns regions image s6 s7 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s6 13 (.base (.ADD .x11 .x11 .x18)) (by decide) hpc6 rfl) rfl rfl
  have step8 : GuardedRuns regions image s7 s8 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s7 14 (.base (.LD .x9 .x10 8)) (by decide) hpc7' rfl)
    · change regions.permits image (s7.getReg .x10 + signExtend12 (8 : BitVec 12)).toNat 8 false = true
      rw [hs7addr]
      have hnat : (word (inPtr k 2 (r + 1) + 8)).toNat = inPtr k 2 (r + 1) + 8 :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hnextPtrLt)
      rw [hnat]
      by_cases hnext : r + 1 < k
      · have hEq : inPtr k 2 (r + 1) + 8 = inAddr k 2 (r + 1) 0 :=
          inPtr_add8 k 2 (r + 1)
        rw [hEq]
        simpa [hmi] using access.load0 (r + 1) hnext
      · have heq : r + 1 = k := by omega
        have hEq : inPtr k 2 (r + 1) + 8 = riscvDimensionOutputBase p k := by
          rw [heq]
          unfold inPtr riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE
          rw [hmi]
          ring
        rw [hEq]
        exact access.load0out
    · change (if accessValid (s7.getReg .x10 + signExtend12 (8 : BitVec 12)) 8 then some s8 else none) = some s8
      have hPtrBound : inPtr k 2 (r + 1) + 16 ≤ MEMORY_BYTES := by
        have hk1024 : k ≤ 1024 := hk.trans hp
        have hbound : (r + 1) * (8 * k * 2) ≤ 1024 * (8 * 1024 * 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        unfold inPtr DIMENSION_INPUT_BASE MEMORY_BYTES
        omega
      have hPtrAligned : (inPtr k 2 (r + 1) + 8) % 8 = 0 := by
        have hExp : inPtr k 2 (r + 1) + 8 =
            DIMENSION_INPUT_BASE + 8 * ((r + 1) * k * 2 + 1) := by
          unfold inPtr DIMENSION_INPUT_BASE; ring
        rw [hExp]
        have hdb : DIMENSION_INPUT_BASE = 8 * 262144 := by decide
        rw [hdb]
        omega
      have hv : accessValid (word (inPtr k 2 (r + 1) + 8)) 8 = true :=
        access_word hPtrBound hPtrAligned
      rw [hs7addr, hv]; rfl
  have hx19_s8 : s8.getReg .x19 = word (riscvDimensionOutputBase p k + outputBytes p k a b) := by
    change s.getReg .x19 = _; exact inv.r_x19
  have hEndLt' : riscvDimensionOutputBase p k + outputBytes p k a b < 2 ^ 64 :=
    outEnd_lt hk hp hmo_le hk0 hmo1
  have nextPC : next.pc = if r + 1 < k then 0x101c else 0x1040 := by
    by_cases hnext : r + 1 < k
    · have hOutLt : outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1) <
          riscvDimensionOutputBase p k + outputBytes p k a b :=
        outPtr_lt_end (p:=p) (k:=k) (a:=a) (b:=b) (r:=r+1) hnext hmo1
      have hx11ex : s8.getReg .x11 =
          word (outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1)) := by
        simpa [o, mo] using hx11_s8
      have hx19ex : s8.getReg .x19 =
          word (riscvDimensionOutputBase p k + outputBytes p k a b) := hx19_s8
      have hult : BitVec.ult (s8.getReg .x11) (s8.getReg .x19) = true := by
        rw [hx11ex, hx19ex, ult_word (by omega) (by omega)]
        exact decide_eq_true hOutLt
      simp [next, execInstrBr, hult, hnext, MachineState.setPC, hpc8, signExtend13]
    · have heq : r + 1 = k := by omega
      have hx11ex : s8.getReg .x11 =
          word (riscvDimensionOutputBase p k + outputBytes p k a b) := by
        have hEq : outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1) =
            riscvDimensionOutputBase p k + outputBytes p k a b := by
          rw [heq]; exact outPtr_eq_end (p:=p) (k:=k) (a:=a) (b:=b)
        have hx11ex' : s8.getReg .x11 =
            word (outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1)) := by
          simpa [o, mo] using hx11_s8
        rw [hx11ex', hEq]
      have hx19ex : s8.getReg .x19 =
          word (riscvDimensionOutputBase p k + outputBytes p k a b) := hx19_s8
      have hnb : ¬ r + 1 < k := by omega
      have hultf : BitVec.ult (s8.getReg .x11) (s8.getReg .x19) = false := by
        rw [hx11ex, hx19ex]
        simp [BitVec.ult]
      simp [next, execInstrBr, hultf, hnb, MachineState.setPC, hpc8]
  have run9 : GuardedRuns regions image s next 9 9 := by
    have run5 := step1.thenDo step2 |>.thenDo step3 |>.thenDo step4 |>.thenDo step5
    have all := run5.thenDo step6 |>.thenDo step7 |>.thenDo step8 |>.thenDo
      (by
        exact GuardedRuns.ordinary
          (fetch_of_code image s8 15 (.base (.BLTU .x11 .x19 (-32 : BitVec 13))) (by decide) hpc8 rfl)
          rfl rfl)
    exact all
  have nextReg (reg : Reg) : next.getReg reg = s8.getReg reg := by
    change (execInstrBr s8 (.BLTU .x11 .x19 (-32 : BitVec 13))).getReg reg = _
    exact execInstrBr_BLTU_getReg s8 .x11 .x19 (-32 : BitVec 13) reg
  have outNe : ∀ i j i' j', i < k → i' < k → j < mo → j' < mo →
      (i ≠ i' ∨ j ≠ j') →
      word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i j) ≠
        word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i' j') := by
    intro i j i' j' hi hi' hj hj' hne
    exact out_out_ne (p:=p) (k:=k) (a:=a) (b:=b) hk hp hmo_le hi hj hi' hj' hne
  have hmem5E : ∀ addr, s5.getMem addr =
      if addr = word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2) then
        signedLimb (col ⟨r, hrk⟩) 2
      else if addr = word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 1) then
        signedLimb (col ⟨r, hrk⟩) 1
      else if addr = word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 0) then
        signedLimb (col ⟨r, hrk⟩) 0
      else s.getMem addr := by
    intro addr
    simpa [o, mo] using hmem5 addr
  have inOutNe : ∀ i l i' j, i < k → i' < k → l < 2 → j < mo →
      word (inAddr k 2 i l) ≠ word (outAddr o mo i' j) := by
    intro i l i' j hi hi' hl hj
    have h := in_out_separate (p:=p) (k:=k) (a:=a) (b:=b) (i₁:=i) (l:=l) (i₂:=i') (j:=j)
      hk hp hmo_le hi (by omega) hi' hj
    simpa [hmi, o, mo] using h
  refine ⟨next, run9, nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextReg]; change s.getReg .x5 = _; exact inv.r_x5
  · rw [nextReg]; exact hx10_s8
  · rw [nextReg]; exact hx11_s8
  · rw [nextReg]; change s.getReg .x12 = _; exact inv.r_x12
  · rw [nextReg]; change s.getReg .x13 = _; exact inv.r_x13
  · rw [nextReg]; change s.getReg .x14 = _; exact inv.r_x14
  · rw [nextReg]; change s.getReg .x15 = _; exact inv.r_x15
  · rw [nextReg]; change s.getReg .x17 = _; exact inv.r_x17
  · rw [nextReg]; change s.getReg .x18 = _; exact inv.r_x18
  · rw [nextReg]; change s.getReg .x19 = _; exact inv.r_x19
  · intro hrk'
    rw [nextReg]
    exact hx9_s8 hrk'
  · intro i l hl
    rw [hmem_next]
    rw [hmem5E]
    have hne2 := inOutNe i.val l r 2 i.isLt hrk hl (by omega)
    have hne1 := inOutNe i.val l r 1 i.isLt hrk hl (by omega)
    have hne0 := inOutNe i.val l r 0 i.isLt hrk hl (by omega)
    have hne2' : word (inAddr k 2 i.val l) ≠
        word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2) := by
      simpa [o, mo] using hne2
    have hne1' : word (inAddr k 2 i.val l) ≠
        word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 1) := by
      simpa [o, mo] using hne1
    have hne0' : word (inAddr k 2 i.val l) ≠
        word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 0) := by
      simpa [o, mo] using hne0
    rw [if_neg hne2', if_neg hne1', if_neg hne0']
    exact inv.inputs i l hl
  · intro i j hi hj
    rw [hmem_next]
    by_cases hlt : i.val < r
    · rw [hmem5E]
      have hne2 := outNe i.val j r 2 i.isLt hrk hj (by omega) (Or.inl (by omega))
      have hne1 := outNe i.val j r 1 i.isLt hrk hj (by omega) (Or.inl (by omega))
      have hne0 := outNe i.val j r 0 i.isLt hrk hj (by omega) (Or.inl (by omega))
      rw [if_neg hne2, if_neg hne1, if_neg hne0]
      exact inv.outputs i j hlt hj
    · have hieq : i.val = r := by omega
      have hfin : (⟨r, hrk⟩ : Fin k) = i := Fin.ext hieq.symm
      have hcol : signedLimb (col i) j = signedLimb (col ⟨r, hrk⟩) j := by
        rw [← hfin]
      rw [hcol, hieq]
      have hj3 : j < 3 := by rw [hmo3] at hj; exact hj
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj' with rfl | rfl | rfl
      · rw [hmem5E]
        have hne2 := outNe r 0 r 2 hrk hrk (by omega) (by omega) (Or.inr (by omega))
        have hne1 := outNe r 0 r 1 hrk hrk (by omega) (by omega) (Or.inr (by omega))
        rw [if_neg hne2, if_neg hne1]
        simp
      · rw [hmem5E]
        have hne2 := outNe r 1 r 2 hrk hrk (by omega) (by omega) (Or.inr (by omega))
        rw [if_neg hne2]
        simp
      · rw [hmem5E]
        simp

private theorem srai_signedLimb1_mi1_eq2 {p : Nat} {x : Int}
    (hmi : inputLimbs p = 1) (hx : x.natAbs < 2 ^ riscvDimensionEntryBits p) :
    (signedLimb x 1).sshiftRight 63 = signedLimb x 2 := by
  rw [srai_signedLimb1_mi1 hmi hx, signLimb1_eq_two_mi1 hmi hx]

private theorem b_row_step {p k a b S r : Nat} {hr : r ≤ k} {hrk : r < k}
    {col : Vector k} {s : State}
    (access : KernelAccess p k a b (dimensionRegions p k image S a b))
    (hk : k ≤ p) (hp : p ≤ 1024) (hk0 : 0 < k)
    (hmi : inputLimbs p = 1) (hmo23 : outputLimbs p a b = 2 ∨ outputLimbs p a b = 3)
    (hmo_le : outputLimbs p a b ≤ 9)
    (hentries : ∀ i : Fin k, (col i).natAbs < 2 ^ riscvDimensionEntryBits p)
    (inv : AtB p k a b r hr col s) :
    ∃ next, GuardedRuns (dimensionRegions p k image S a b) image s next 10 10 ∧
      AtB p k a b (r + 1) (by omega) col next := by
  let regions := dimensionRegions p k image S a b
  let o := riscvDimensionOutputBase p k
  let mo := outputLimbs p a b
  have hmo_pos : 0 < mo := by omega
  have hmo1 : 1 ≤ mo := by omega
  have pc8 : s.pc = 0x1020 := inv.pc.trans (ite_true_left hrk _ _)
  let s1 := execInstrBr s (.SRAI .x8 .x7 63)
  let s2 := execInstrBr s1 (.SD .x11 .x9 0)
  let s3 := execInstrBr s2 (.SD .x11 .x7 8)
  let s4 := execInstrBr s3 (.SD .x11 .x8 16)
  let s5 := execInstrBr s4 (.ADD .x10 .x10 .x17)
  let s6 := execInstrBr s5 (.ADD .x11 .x11 .x18)
  let s7 := execInstrBr s6 (.LD .x9 .x10 8)
  let s8 := execInstrBr s7 (.BLTU .x11 .x19 (-32 : BitVec 13))
  let s9 := execInstrBr s8 (.SRAI .x7 .x9 63)
  let next := execInstrBr s9 (.BLTU .x11 .x15 (-36 : BitVec 13))
  have hr1 : r + 1 ≤ k := by omega

  -- bounds
  have hbIn0 := inAddr_bounds (p:=p) (k:=k) (i:=r) (l:=0) hk hp hrk (by omega)
  rw [hmi] at hbIn0
  have hbOut0 := outAddr_bounds (p:=p) (k:=k) (a:=a) (b:=b) (i:=r) (j:=0) hk hp hmo_le hrk (by omega)
  have hbOut1 := outAddr_bounds (p:=p) (k:=k) (a:=a) (b:=b) (i:=r) (j:=1) hk hp hmo_le hrk (by omega)
  have hEndLt' : riscvDimensionOutputBase p k + outputBytes p k a b < 2 ^ 64 :=
    outEnd_lt hk hp hmo_le hk0 hmo1
  have hEndLt : o + outputBytes p k a b < 2 ^ 64 := hEndLt'
  have hltOut0 : outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 0 < 2 ^ 64 := by
    have h1 := hbOut0.2.1; omega
  have hltOut1 : outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 1 < 2 ^ 64 := by
    have h1 := hbOut1.2.1; omega
  have outLt : ∀ i j, i < k → j < mo →
      outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i j < 2 ^ 64 := by
    intro i j hi hj
    have hb := outAddr_bounds (p:=p) (k:=k) (a:=a) (b:=b) (i:=i) (j:=j) hk hp hmo_le hi hj
    have h1 := hb.2.1
    have h2 := hEndLt'
    omega
  have inLt : ∀ i, i < k → inAddr k 1 i 0 < 2 ^ 64 := by
    intro i hi
    have hb := inAddr_bounds (p:=p) (k:=k) (i:=i) (l:=0) hk hp hi (by omega)
    rw [hmi] at hb
    have h1 := hb.2.1; have h2 := hb.2.2; omega
  have hTlt : outAddr o mo r 2 < 2 ^ 64 := by
    change outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2 < 2 ^ 64
    rcases hmo23 with hmo2 | hmo3
    · have hTeq : outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1) =
          outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2 := by
        unfold outPtr outAddr; rw [hmo2]; ring
      have hle := outPtr_le_end (p:=p) (k:=k) (a:=a) (b:=b) (r:=r+1) hr1
      have hT : outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1) < 2 ^ 64 := by
        have := hEndLt'; omega
      rwa [← hTeq]
    · have hb := outAddr_bounds (p:=p) (k:=k) (a:=a) (b:=b) (i:=r) (j:=2) hk hp hmo_le hrk
        (by rw [hmo3]; omega)
      have h1 := hb.2.1
      have h2 := hEndLt'
      omega

  -- addresses
  have hoff0 : signExtend12 (0 : BitVec 12) = word 0 := by decide
  have hoff8 : signExtend12 (8 : BitVec 12) = word 8 := by decide
  have hoff16 : signExtend12 (16 : BitVec 12) = word 16 := by decide
  have ha0s : s.getReg .x11 + signExtend12 (0 : BitVec 12) =
      word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 0) := by
    rw [inv.r_x11, hoff0, ← outPtr_add0 (riscvDimensionOutputBase p k) (outputLimbs p a b) r]
    exact word_add (by simpa [outPtr_add0] using hltOut0)
  have ha1s : s.getReg .x11 + signExtend12 (8 : BitVec 12) =
      word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 1) := by
    rw [inv.r_x11, hoff8, ← outPtr_add8 (riscvDimensionOutputBase p k) (outputLimbs p a b) r]
    exact word_add (by simpa [outPtr_add8] using hltOut1)
  have ha2s : s.getReg .x11 + signExtend12 (16 : BitVec 12) =
      word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2) := by
    rw [inv.r_x11, hoff16]
    have hEq : outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) r + 16 =
        outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2 := by
      unfold outPtr outAddr; ring
    rw [← hEq]
    exact word_add (by rw [hEq]; exact hTlt)
  have haddrIn : s.getReg .x10 + signExtend12 (8 : BitVec 12) =
      word (inAddr k 1 r 0) := by
    rw [inv.r_x10, hoff8, ← inPtr_add8 k 1 r]
    exact word_add (by
      have h1 := hbIn0.2.1; have h2 := hbIn0.2.2
      rw [← inPtr_add8 k 1 r] at h1
      omega)

  -- values at row r
  have hv0 : s.getReg .x9 = signedLimb (col ⟨r, hrk⟩) 0 := inv.r_X hrk
  have hv1 : s.getReg .x7 = signedLimb (col ⟨r, hrk⟩) 1 := inv.r_Ra hrk
  have hx8_s1 : s1.getReg .x8 = signedLimb (col ⟨r, hrk⟩) 2 := by
    change (s.getReg .x7).sshiftRight 63 = _
    rw [hv1]
    exact srai_signedLimb1_mi1_eq2 hmi (hentries ⟨r, hrk⟩)

  -- program counters
  have hpc1 : s1.pc = 0x1024 := by change s.pc + 4 = _; rw [pc8]; rfl
  have hpc2 : s2.pc = 0x1028 := by change s1.pc + 4 = _; rw [hpc1]; rfl
  have hpc3 : s3.pc = 0x102c := by change s2.pc + 4 = _; rw [hpc2]; rfl
  have hpc4 : s4.pc = 0x1030 := by change s3.pc + 4 = _; rw [hpc3]; rfl
  have hpc5 : s5.pc = 0x1034 := by change s4.pc + 4 = _; rw [hpc4]; rfl
  have hpc6 : s6.pc = 0x1038 := by change s5.pc + 4 = _; rw [hpc5]; rfl
  have hpc7 : s7.pc = 0x103c := by change s6.pc + 4 = _; rw [hpc6]; rfl

  -- row step proofs (instructions 8..11)
  have step1 : GuardedRuns regions image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s 8 (.base (.SRAI .x8 .x7 63)) (by decide) pc8 rfl) rfl rfl
  have step2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 9 (.base (.SD .x11 .x9 0)) (by decide) hpc1 rfl)
    · change regions.permits image (s1.getReg .x11 + signExtend12 (0 : BitVec 12)).toNat 8 true = true
      have ha : s1.getReg .x11 + signExtend12 (0 : BitVec 12) =
          word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 0) := by
        change s.getReg .x11 + signExtend12 (0 : BitVec 12) = _; exact ha0s
      rw [ha]
      have hnat : (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 0)).toNat =
          outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 0 :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hltOut0)
      rw [hnat]
      exact access.store0 r hrk
    · change (if accessValid (s1.getReg .x11 + signExtend12 (0 : BitVec 12)) 8 then some s2 else none) = some s2
      have ha : s1.getReg .x11 + signExtend12 (0 : BitVec 12) =
          word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 0) := by
        change s.getReg .x11 + signExtend12 (0 : BitVec 12) = _; exact ha0s
      have hv : accessValid (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 0)) 8 = true :=
        access_word (by unfold MEMORY_BYTES; have := hltOut0; omega)
          (outAddr_aligned p k (outputLimbs p a b) r 0)
      rw [ha, hv]; rfl
  have step3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 10 (.base (.SD .x11 .x7 8)) (by decide) hpc2 rfl)
    · change regions.permits image (s2.getReg .x11 + signExtend12 (8 : BitVec 12)).toNat 8 true = true
      have ha : s2.getReg .x11 + signExtend12 (8 : BitVec 12) =
          word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 1) := by
        change s.getReg .x11 + signExtend12 (8 : BitVec 12) = _; exact ha1s
      rw [ha]
      have hnat : (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 1)).toNat =
          outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 1 :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hltOut1)
      rw [hnat]
      exact access.store1 r hrk
    · change (if accessValid (s2.getReg .x11 + signExtend12 (8 : BitVec 12)) 8 then some s3 else none) = some s3
      have ha : s2.getReg .x11 + signExtend12 (8 : BitVec 12) =
          word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 1) := by
        change s.getReg .x11 + signExtend12 (8 : BitVec 12) = _; exact ha1s
      have hv : accessValid (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 1)) 8 = true :=
        access_word (by unfold MEMORY_BYTES; have := hltOut1; omega)
          (outAddr_aligned p k (outputLimbs p a b) r 1)
      rw [ha, hv]; rfl
  have step4 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 11 (.base (.SD .x11 .x8 16)) (by decide) hpc3 rfl)
    · change regions.permits image (s3.getReg .x11 + signExtend12 (16 : BitVec 12)).toNat 8 true = true
      have ha : s3.getReg .x11 + signExtend12 (16 : BitVec 12) =
          word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2) := by
        change s.getReg .x11 + signExtend12 (16 : BitVec 12) = _; exact ha2s
      rw [ha]
      have hnat : (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2)).toNat =
          outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2 :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hTlt)
      rw [hnat]
      by_cases hmo3 : outputLimbs p a b = 3
      · exact access.store2 hmo3 r hrk
      · have hmo2 : outputLimbs p a b = 2 := by rcases hmo23 with h | h <;> omega
        have hTtoNext : outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2 =
            outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1) 0 := by
          unfold outAddr; rw [hmo2]; ring
        rw [hTtoNext]
        by_cases hnext : r + 1 < k
        · exact access.storeNext hmo2 r hrk hnext
        · have heq : r + 1 = k := by omega
          have hEndEq : outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1) 0 =
              riscvDimensionOutputBase p k + outputBytes p k a b := by
            unfold outAddr outputBytes; rw [heq, hmo2]; ring
          rw [hEndEq]
          exact access.storeScratch hmo2 r hrk heq
    · change (if accessValid (s3.getReg .x11 + signExtend12 (16 : BitVec 12)) 8 then some s4 else none) = some s4
      have ha : s3.getReg .x11 + signExtend12 (16 : BitVec 12) =
          word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2) := by
        change s.getReg .x11 + signExtend12 (16 : BitVec 12) = _; exact ha2s
      have hTle : outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2 ≤
          riscvDimensionOutputBase p k + outputBytes p k a b := by
        rcases hmo23 with hmo2 | hmo3
        · have hTeq : outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1) =
              outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2 := by
            unfold outPtr outAddr; rw [hmo2]; ring
          rw [← hTeq]
          exact outPtr_le_end (p:=p) (k:=k) (a:=a) (b:=b) (r:=r+1) hr1
        · have hb := outAddr_bounds (p:=p) (k:=k) (a:=a) (b:=b) (i:=r) (j:=2) hk hp hmo_le hrk
            (by rw [hmo3]; omega)
          have h1 := hb.2.1; omega
      have hTplus : outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2 + 8 ≤ MEMORY_BYTES := by
        have htop := hbOut0.2.2
        unfold MEMORY_BYTES
        omega
      have hv : accessValid (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2)) 8 = true :=
        access_word hTplus (outAddr_aligned p k (outputLimbs p a b) r 2)
      rw [ha, hv]; rfl

  -- memory after the three stores
  have hs1mem : ∀ addr : Word, s1.getMem addr = s.getMem addr := by intro addr; rfl
  have hs2 : ∀ addr : Word, s2.getMem addr =
      if addr = word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 0) then
        signedLimb (col ⟨r, hrk⟩) 0 else s.getMem addr := by
    intro addr
    change (s1.setMem (s1.getReg .x11 + signExtend12 (0 : BitVec 12)) (s1.getReg .x9)).getMem addr = _
    rw [readMem_writeMem]
    have ha : s1.getReg .x11 + signExtend12 (0 : BitVec 12) =
        word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 0) := by
      change s.getReg .x11 + signExtend12 (0 : BitVec 12) = _; exact ha0s
    have hv : s1.getReg .x9 = signedLimb (col ⟨r, hrk⟩) 0 := by
      change s.getReg .x9 = _; exact hv0
    rw [ha, hv, hs1mem addr]
  have hs3 : ∀ addr : Word, s3.getMem addr =
      if addr = word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 1) then
        signedLimb (col ⟨r, hrk⟩) 1 else s2.getMem addr := by
    intro addr
    change (s2.setMem (s2.getReg .x11 + signExtend12 (8 : BitVec 12)) (s2.getReg .x7)).getMem addr = _
    rw [readMem_writeMem]
    have ha : s2.getReg .x11 + signExtend12 (8 : BitVec 12) =
        word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 1) := by
      change s.getReg .x11 + signExtend12 (8 : BitVec 12) = _; exact ha1s
    have hv : s2.getReg .x7 = signedLimb (col ⟨r, hrk⟩) 1 := by
      change s.getReg .x7 = _; exact hv1
    rw [ha, hv]
  have hs4 : ∀ addr : Word, s4.getMem addr =
      if addr = word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2) then
        signedLimb (col ⟨r, hrk⟩) 2 else s3.getMem addr := by
    intro addr
    change (s3.setMem (s3.getReg .x11 + signExtend12 (16 : BitVec 12)) (s3.getReg .x8)).getMem addr = _
    rw [readMem_writeMem]
    have ha : s3.getReg .x11 + signExtend12 (16 : BitVec 12) =
        word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2) := by
      change s.getReg .x11 + signExtend12 (16 : BitVec 12) = _; exact ha2s
    have hv : s3.getReg .x8 = signedLimb (col ⟨r, hrk⟩) 2 := by
      change s1.getReg .x8 = _; exact hx8_s1
    rw [ha, hv]
  have hmem4 : ∀ addr : Word, s4.getMem addr =
      if addr = word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2) then
        signedLimb (col ⟨r, hrk⟩) 2
      else if addr = word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 1) then
        signedLimb (col ⟨r, hrk⟩) 1
      else if addr = word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 0) then
        signedLimb (col ⟨r, hrk⟩) 0
      else s.getMem addr := by
    intro addr
    rw [hs4 addr, hs3 addr, hs2 addr]

  -- address distinctness helpers
  have outNe : ∀ i j i' j', i < k → i' < k → j < mo → j' < mo →
      (i ≠ i' ∨ j ≠ j') →
      word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i j) ≠
        word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i' j') := by
    intro i j i' j' hi hi' hj hj' hne
    exact out_out_ne (p:=p) (k:=k) (a:=a) (b:=b) hk hp hmo_le hi hj hi' hj' hne
  have inOutNe : ∀ i l i' j, i < k → i' < k → l < 1 → j < mo →
      word (inAddr k 1 i l) ≠
        word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i' j) := by
    intro i l i' j hi hi' hl hj
    have h := in_out_separate (p:=p) (k:=k) (a:=a) (b:=b) (i₁:=i) (l:=l) (i₂:=i') (j:=j)
      hk hp hmo_le hi (by omega) hi' hj
    simpa [hmi] using h
  have T_ne_input : ∀ i, i < k →
      word (inAddr k 1 i 0) ≠
        word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2) := by
    intro i hi
    by_cases hmo3 : outputLimbs p a b = 3
    · have hmo3' : mo = 3 := hmo3
      exact inOutNe i 0 r 2 hi hrk (by omega) (by rw [hmo3']; omega)
    · have hmo2 : outputLimbs p a b = 2 := by rcases hmo23 with h | h <;> omega
      have hmo2' : mo = 2 := hmo2
      have hEqT : outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2 =
          outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1) 0 := by
        unfold outAddr; rw [hmo2]; ring
      rw [hEqT]
      by_cases hnext : r + 1 < k
      · exact inOutNe i 0 (r + 1) 0 hi hnext (by omega) (by omega)
      · have heq : r + 1 = k := by omega
        have hEndEq : outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1) 0 =
            riscvDimensionOutputBase p k + outputBytes p k a b := by
          unfold outAddr outputBytes; rw [heq, hmo2]; ring
        rw [hEndEq]
        apply encoded_ne (inLt i hi)
        · have htop := hbOut0.2.2; omega
        · intro hEqAddr
          have hb := inAddr_bounds (p:=p) (k:=k) (i:=i) (l:=0) hk hp hi (by omega)
          rw [hmi] at hb
          have h1 := hb.2.1; have h2 := hb.2.2
          omega
  have T_ne_output : ∀ i j, i ≤ r → j < mo → (i < r ∨ j < 2) →
      word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i j) ≠
        word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2) := by
    intro i j hle hj hcase
    have hik : i < k := by omega
    by_cases hmo3 : outputLimbs p a b = 3
    · have hmo3' : mo = 3 := hmo3
      have hne : i ≠ r ∨ j ≠ 2 := by omega
      exact outNe i j r 2 hik hrk hj (by rw [hmo3']; omega) hne
    · have hmo2 : outputLimbs p a b = 2 := by rcases hmo23 with h | h <;> omega
      have hmo2' : mo = 2 := hmo2
      have hEqT : outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) r 2 =
          outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1) 0 := by
        unfold outAddr; rw [hmo2]; ring
      rw [hEqT]
      by_cases hnext : r + 1 < k
      · have hne : i ≠ r + 1 ∨ j ≠ 0 := Or.inl (by omega)
        exact outNe i j (r + 1) 0 hik hnext hj (by omega) hne
      · have heq : r + 1 = k := by omega
        have hEndEq : outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1) 0 =
            riscvDimensionOutputBase p k + outputBytes p k a b := by
          unfold outAddr outputBytes; rw [heq, hmo2]; ring
        rw [hEndEq]
        apply encoded_ne (outLt i j hik hj)
        · have htop := hbOut0.2.2; omega
        · intro hEqAddr
          have hb := outAddr_bounds (p:=p) (k:=k) (a:=a) (b:=b) (i:=i) (j:=j)
            hk hp hmo_le hik hj
          have h1 := hb.2.1
          omega

  -- pointer and sign values after the arithmetic and branch instructions
  have hx10_s5 : s5.getReg .x10 = word (inPtr k 1 (r + 1)) := by
    change s.getReg .x10 + s.getReg .x17 = _
    rw [inv.r_x10, inv.r_x17, inPtr_step k 1 r]
    have hb : inPtr k 1 r + 8 * k * 1 < 2 ^ 64 := by
      rw [← inPtr_step k 1 r]
      have hk1024 : k ≤ 1024 := hk.trans hp
      have hbound : (r + 1) * (8 * k * 1) ≤ 1024 * (8 * 1024 * 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      unfold inPtr DIMENSION_INPUT_BASE
      omega
    exact word_add hb
  have hx10_s6 : s6.getReg .x10 = word (inPtr k 1 (r + 1)) := by
    change s5.getReg .x10 = _; exact hx10_s5
  have hx11_s6 : s6.getReg .x11 =
      word (outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1)) := by
    change s.getReg .x11 + s.getReg .x18 = _
    rw [inv.r_x11, inv.r_x18, outPtr_step (riscvDimensionOutputBase p k) (outputLimbs p a b) r]
    have hb : outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) r + 8 * outputLimbs p a b < 2 ^ 64 := by
      have hle := outPtr_le_end (p:=p) (k:=k) (a:=a) (b:=b) (r:=r+1) hr1
      rw [outPtr_step] at hle
      have hEnd := hEndLt'
      omega
    exact word_add hb
  have hx10_s7 : s7.getReg .x10 = word (inPtr k 1 (r + 1)) := by
    change s6.getReg .x10 = _; exact hx10_s6
  have hx11_s7 : s7.getReg .x11 =
      word (outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1)) := by
    change s6.getReg .x11 = _; exact hx11_s6
  have hx19_s7 : s7.getReg .x19 = word 0 := by
    change s.getReg .x19 = _; exact inv.r_x19

  -- step 5 and 6: pointer additions
  have step5 : GuardedRuns regions image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 12 (.base (.ADD .x10 .x10 .x17)) (by decide) hpc4 rfl) rfl rfl
  have step6 : GuardedRuns regions image s5 s6 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s5 13 (.base (.ADD .x11 .x11 .x18)) (by decide) hpc5 rfl) rfl rfl

  -- step 7: prefetch load of next row limb 0
  have hnextPtrLt : inPtr k 1 (r + 1) + 8 < 2 ^ 64 := by
    have hk1024 : k ≤ 1024 := hk.trans hp
    have hbound : (r + 1) * (8 * k * 1) ≤ 1024 * (8 * 1024 * 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold inPtr DIMENSION_INPUT_BASE
    omega
  have hs6addr : s6.getReg .x10 + signExtend12 (8 : BitVec 12) =
      word (inPtr k 1 (r + 1) + 8) := by
    rw [hx10_s6, hoff8]
    exact word_add hnextPtrLt
  have step7 : GuardedRuns regions image s6 s7 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s6 14 (.base (.LD .x9 .x10 8)) (by decide) hpc6 rfl)
    · change regions.permits image (s6.getReg .x10 + signExtend12 (8 : BitVec 12)).toNat 8 false = true
      rw [hs6addr]
      have hnat : (word (inPtr k 1 (r + 1) + 8)).toNat = inPtr k 1 (r + 1) + 8 :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hnextPtrLt)
      rw [hnat]
      by_cases hnext : r + 1 < k
      · have hEq : inPtr k 1 (r + 1) + 8 = inAddr k 1 (r + 1) 0 :=
          inPtr_add8 k 1 (r + 1)
        rw [hEq]
        simpa [hmi] using access.load0 (r + 1) hnext
      · have heq : r + 1 = k := by omega
        have hEq : inPtr k 1 (r + 1) + 8 = riscvDimensionOutputBase p k := by
          rw [heq]
          unfold inPtr riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE
          rw [hmi]
          ring
        rw [hEq]
        exact access.load0out
    · change (if accessValid (s6.getReg .x10 + signExtend12 (8 : BitVec 12)) 8 then some s7 else none) = some s7
      have hPtrBound : inPtr k 1 (r + 1) + 16 ≤ MEMORY_BYTES := by
        have hk1024 : k ≤ 1024 := hk.trans hp
        have hbound : (r + 1) * (8 * k * 1) ≤ 1024 * (8 * 1024 * 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        unfold inPtr DIMENSION_INPUT_BASE MEMORY_BYTES
        omega
      have hPtrAligned : (inPtr k 1 (r + 1) + 8) % 8 = 0 := by
        have hExp : inPtr k 1 (r + 1) + 8 =
            DIMENSION_INPUT_BASE + 8 * ((r + 1) * k * 1 + 1) := by
          unfold inPtr DIMENSION_INPUT_BASE; ring
        rw [hExp]
        have hdb : DIMENSION_INPUT_BASE = 8 * 262144 := by decide
        rw [hdb]
        omega
      have hv : accessValid (word (inPtr k 1 (r + 1) + 8)) 8 = true :=
        access_word hPtrBound hPtrAligned
      rw [hs6addr, hv]; rfl

  -- step 8: BLTU x11, x19 (always false because x19 = 0)
  have hult0 : BitVec.ult (s7.getReg .x11) (s7.getReg .x19) = false := by
    rw [hx19_s7]
    simp [BitVec.ult]
  have step8 : GuardedRuns regions image s7 s8 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s7 15 (.base (.BLTU .x11 .x19 (-32 : BitVec 13)))
      (by decide) hpc7 rfl) rfl rfl
  have hpc8' : s8.pc = 0x1040 := by
    change (execInstrBr s7 (.BLTU .x11 .x19 (-32 : BitVec 13))).pc = _
    simp [execInstrBr, hult0, MachineState.setPC, hpc7]
  have step9 : GuardedRuns regions image s8 s9 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s8 16 (.base (.SRAI .x7 .x9 63)) (by decide) hpc8' rfl) rfl rfl
  have hpc9 : s9.pc = 0x1044 := by change s8.pc + 4 = _; rw [hpc8']; rfl

  -- x11, x15, x10 values passed to step 10
  have hx10_s8' : s8.getReg .x10 = word (inPtr k 1 (r + 1)) := by
    change (execInstrBr s7 (.BLTU .x11 .x19 (-32 : BitVec 13))).getReg .x10 = _
    rw [execInstrBr_BLTU_getReg]
    exact hx10_s7
  have hx10_s9 : s9.getReg .x10 = word (inPtr k 1 (r + 1)) := by
    change s8.getReg .x10 = _; exact hx10_s8'
  have hx11_s8' : s8.getReg .x11 =
      word (outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1)) := by
    change (execInstrBr s7 (.BLTU .x11 .x19 (-32 : BitVec 13))).getReg .x11 = _
    rw [execInstrBr_BLTU_getReg]
    exact hx11_s7
  have hx11_s9 : s9.getReg .x11 =
      word (outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1)) := by
    change s8.getReg .x11 = _; exact hx11_s8'
  have hx15_s9 : s9.getReg .x15 = word (riscvDimensionOutputBase p k + outputBytes p k a b) := by
    change s8.getReg .x15 = _
    change (execInstrBr s7 (.BLTU .x11 .x19 (-32 : BitVec 13))).getReg .x15 = _
    rw [execInstrBr_BLTU_getReg]
    change s.getReg .x15 = _; exact inv.r_x15

  -- step 10 and branch decision
  have hx9_s7 (hnext : r + 1 < k) :
      s7.getReg .x9 = signedLimb (col ⟨r + 1, hnext⟩) 0 := by
    change s6.getMem (s6.getReg .x10 + signExtend12 (8 : BitVec 12)) = _
    have haddr8 : s6.getReg .x10 + signExtend12 (8 : BitVec 12) =
        word (inAddr k 1 (r + 1) 0) := by
      rw [hx10_s6, hoff8, ← inPtr_add8 k 1 (r + 1)]
      apply word_add
      have hb := inAddr_bounds (p:=p) (k:=k) (i:=r+1) (l:=0) hk hp hnext (by omega)
      rw [hmi] at hb
      have h1 := hb.2.1; have h2 := hb.2.2
      rw [← inPtr_add8 k 1 (r + 1)] at h1
      omega
    rw [haddr8]
    have hmem_s6 : s6.getMem (word (inAddr k 1 (r + 1) 0)) =
        s4.getMem (word (inAddr k 1 (r + 1) 0)) := by
      change s4.getMem (word (inAddr k 1 (r + 1) 0)) = _
      rfl
    rw [hmem_s6, hmem4]
    have hneT := T_ne_input (r + 1) hnext
    have hne1 := inOutNe (r + 1) 0 r 1 hnext hrk (by omega) (by omega)
    have hne0 := inOutNe (r + 1) 0 r 0 hnext hrk (by omega) (by omega)
    rw [if_neg hneT, if_neg hne1, if_neg hne0]
    exact inv.inputs ⟨r + 1, hnext⟩ 0 (by omega)
  have hx9_s9 (hnext : r + 1 < k) :
      s9.getReg .x9 = signedLimb (col ⟨r + 1, hnext⟩) 0 := by
    change s8.getReg .x9 = _
    change (execInstrBr s7 (.BLTU .x11 .x19 (-32 : BitVec 13))).getReg .x9 = _
    rw [execInstrBr_BLTU_getReg]
    exact hx9_s7 hnext
  have hx7_s9 (hnext : r + 1 < k) :
      s9.getReg .x7 = signedLimb (col ⟨r + 1, hnext⟩) 1 := by
    change (s8.getReg .x9).sshiftRight 63 = _
    have hx9_s8 : s8.getReg .x9 = signedLimb (col ⟨r + 1, hnext⟩) 0 := by
      change (execInstrBr s7 (.BLTU .x11 .x19 (-32 : BitVec 13))).getReg .x9 = _
      rw [execInstrBr_BLTU_getReg]
      exact hx9_s7 hnext
    rw [hx9_s8]
    have hshift := Starter.signLimb_sshiftRight_eq (p:=p) (x:=col ⟨r + 1, hnext⟩)
      (hentries ⟨r + 1, hnext⟩) (j:=1) (by rw [hmi])
    simpa [hmi] using hshift
  have nextPC : next.pc = if r + 1 < k then 0x1020 else 0x1048 := by
    by_cases hnext : r + 1 < k
    · have hOutLt : outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1) <
          riscvDimensionOutputBase p k + outputBytes p k a b :=
        outPtr_lt_end (p:=p) (k:=k) (a:=a) (b:=b) (r:=r+1) hnext hmo1
      have hult : BitVec.ult (s9.getReg .x11) (s9.getReg .x15) = true := by
        rw [hx11_s9, hx15_s9, ult_word (by omega) (by omega)]
        exact decide_eq_true hOutLt
      simp [next, execInstrBr, hult, hnext, MachineState.setPC, hpc9, signExtend13]
    · have heq : r + 1 = k := by omega
      have hx11Eq : s9.getReg .x11 =
          word (riscvDimensionOutputBase p k + outputBytes p k a b) := by
        rw [hx11_s9]
        have hEq : outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) (r + 1) =
            riscvDimensionOutputBase p k + outputBytes p k a b := by
          rw [heq]; exact outPtr_eq_end (p:=p) (k:=k) (a:=a) (b:=b)
        rw [hEq]
      have hultf : BitVec.ult (s9.getReg .x11) (s9.getReg .x15) = false := by
        rw [hx11Eq, hx15_s9]
        simp [BitVec.ult]
      have hnb : ¬ r + 1 < k := by omega
      simp [next, execInstrBr, hultf, hnb, MachineState.setPC, hpc9]
  have step10 : GuardedRuns regions image s9 next 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s9 17 (.base (.BLTU .x11 .x15 (-36 : BitVec 13)))
      (by decide) hpc9 rfl) rfl rfl
  have run10 : GuardedRuns regions image s next 10 10 := by
    have all := step1.thenDo step2 |>.thenDo step3 |>.thenDo step4 |>.thenDo step5 |>.thenDo
      step6 |>.thenDo step7 |>.thenDo step8 |>.thenDo step9 |>.thenDo step10
    exact all
  have nextReg (reg : Reg) : next.getReg reg = s9.getReg reg := by
    change (execInstrBr s9 (.BLTU .x11 .x15 (-36 : BitVec 13))).getReg reg = _
    exact execInstrBr_BLTU_getReg s9 .x11 .x15 (-36 : BitVec 13) reg
  have s8_pres (reg : Reg) : s8.getReg reg = s7.getReg reg := by
    change (execInstrBr s7 (.BLTU .x11 .x19 (-32 : BitVec 13))).getReg reg = _
    exact execInstrBr_BLTU_getReg s7 .x11 .x19 (-32 : BitVec 13) reg
  have hmem_next : ∀ addr : Word, next.getMem addr = s4.getMem addr := by
    intro addr
    change (execInstrBr s9 (.BLTU .x11 .x15 (-36 : BitVec 13))).getMem addr = _
    rw [execInstrBr_BLTU_getMem]
    change s8.getMem addr = _
    rw [show s8.getMem addr = s7.getMem addr from execInstrBr_BLTU_getMem s7 .x11 .x19 (-32 : BitVec 13) addr]
    change s7.getMem addr = _
    change s6.getMem addr = _
    change s5.getMem addr = _
    change s4.getMem addr = _
    rfl

  refine ⟨next, run10, nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextReg]; change s8.getReg .x5 = _; rw [s8_pres .x5]
    change s.getReg .x5 = _; exact inv.r_x5
  · rw [nextReg]; exact hx10_s9
  · rw [nextReg]; exact hx11_s9
  · rw [nextReg]; change s8.getReg .x12 = _; rw [s8_pres .x12]
    change s.getReg .x12 = _; exact inv.r_x12
  · rw [nextReg]; change s8.getReg .x13 = _; rw [s8_pres .x13]
    change s.getReg .x13 = _; exact inv.r_x13
  · rw [nextReg]; change s8.getReg .x14 = _; rw [s8_pres .x14]
    change s.getReg .x14 = _; exact inv.r_x14
  · rw [nextReg]; change s8.getReg .x15 = _; rw [s8_pres .x15]
    change s.getReg .x15 = _; exact inv.r_x15
  · rw [nextReg]; change s8.getReg .x17 = _; rw [s8_pres .x17]
    change s.getReg .x17 = _; exact inv.r_x17
  · rw [nextReg]; change s8.getReg .x18 = _; rw [s8_pres .x18]
    change s.getReg .x18 = _; exact inv.r_x18
  · rw [nextReg]; change s8.getReg .x19 = _; rw [s8_pres .x19]
    change s.getReg .x19 = _; exact inv.r_x19
  · intro hrk'
    rw [nextReg]
    exact hx9_s9 hrk'
  · intro hrk'
    rw [nextReg]
    exact hx7_s9 hrk'
  · intro i l hl
    have hl0 : l = 0 := by omega
    rw [hl0]
    rw [hmem_next, hmem4]
    have hneT := T_ne_input i i.isLt
    have hne1 := inOutNe i 0 r 1 i.isLt hrk (by omega) (by omega)
    have hne0 := inOutNe i 0 r 0 i.isLt hrk (by omega) (by omega)
    rw [if_neg hneT, if_neg hne1, if_neg hne0]
    exact inv.inputs i 0 (by omega)
  · intro i j hi hj
    rw [hmem_next, hmem4]
    by_cases hlt : i.val < r
    · have hneT := T_ne_output i.val j (by omega) hj (Or.inl hlt)
      have hne1 := outNe i.val j r 1 i.isLt hrk hj (by omega) (Or.inl (by omega))
      have hne0 := outNe i.val j r 0 i.isLt hrk hj (by omega) (Or.inl (by omega))
      rw [if_neg hneT, if_neg hne1, if_neg hne0]
      exact inv.outputs i j hlt hj
    · have hieq : i.val = r := by omega
      have hfin : (⟨r, hrk⟩ : Fin k) = i := Fin.ext hieq.symm
      have hcol : signedLimb (col i) j = signedLimb (col ⟨r, hrk⟩) j := by
        rw [← hfin]
      rw [hcol, hieq]
      rcases hmo23 with hmo2 | hmo3
      · have hj2 : j = 0 ∨ j = 1 := by omega
        rcases hj2 with rfl | rfl
        · have hneT := T_ne_output r 0 (le_refl r) (by omega) (Or.inr (by omega))
          have hne1 := outNe r 0 r 1 hrk hrk (by omega) (by omega) (Or.inr (by omega))
          rw [if_neg hneT, if_neg hne1]
          simp
        · have hneT := T_ne_output r 1 (le_refl r) (by omega) (Or.inr (by omega))
          rw [if_neg hneT]
          simp
      · have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hj3 with rfl | rfl | rfl
        · have hneT := T_ne_output r 0 (le_refl r) (by omega) (Or.inr (by omega))
          have hne1 := outNe r 0 r 1 hrk hrk (by omega) (by omega) (Or.inr (by omega))
          rw [if_neg hneT, if_neg hne1]
          simp
        · have hneT := T_ne_output r 1 (le_refl r) (by omega) (Or.inr (by omega))
          rw [if_neg hneT]
          simp
        · simp

private theorem shift3_word (m : Nat) : word m <<< (3 : Nat) = word (8 * m) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  have hp : BitVec.twoPow 64 3 = word 8 := by decide
  rw [hp, ← BitVec.ofNat_mul, Nat.mul_comm]

private theorem shift4_word (m : Nat) : word m <<< (4 : Nat) = word (16 * m) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  have hp : BitVec.twoPow 64 4 = word 16 := by decide
  rw [hp, ← BitVec.ofNat_mul, Nat.mul_comm]

private theorem sext12_1 : signExtend12 (1 : BitVec 12) = word 1 := by decide
private theorem sext12_2 : signExtend12 (2 : BitVec 12) = word 2 := by decide
private theorem sext12_8 : signExtend12 (8 : BitVec 12) = word 8 := by decide

private theorem outputLimbs_pos (p a b : Nat) : 0 < outputLimbs p a b := by
  unfold outputLimbs
  rw [Nat.ceilDiv_eq_add_pred_div]
  apply Nat.div_pos
  · simp only [OUTPUT_DIMENSION_BITS, SIGN_BIT_COUNT]; omega
  · decide

private theorem prologue_setup {p k a b mi mo : Nat} (regions : MemoryRegions) (s0 : State)
    (hmi : mi = 1 ∨ mi = 2)
    (hpc : s0.pc = 0x1000)
    (r0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (r1 : s0.getReg .x11 = word (riscvDimensionOutputBase p k))
    (r2 : s0.getReg .x12 = word k)
    (r3 : s0.getReg .x13 = word mi)
    (r4 : s0.getReg .x14 = word mo)
    (r5 : s0.getReg .x15 = word (riscvDimensionOutputBase p k + outputBytes p k a b)) :
    ∃ s6, GuardedRuns regions image s0 s6 6 6 ∧
      s6.pc = 0x1018 ∧
      s6.getReg .x5 = word 1 ∧
      s6.getReg .x10 = word DIMENSION_INPUT_BASE ∧
      s6.getReg .x11 = word (riscvDimensionOutputBase p k) ∧
      s6.getReg .x12 = word k ∧
      s6.getReg .x13 = word mi ∧
      s6.getReg .x14 = word mo ∧
      s6.getReg .x15 = word (riscvDimensionOutputBase p k + outputBytes p k a b) ∧
      s6.getReg .x17 = word (8 * k * mi) ∧
      s6.getReg .x18 = word (8 * mo) ∧
      s6.getReg .x19 = (if mi = 2 then
        word (riscvDimensionOutputBase p k + outputBytes p k a b) else word 0) ∧
      (∀ addr : Word, s6.getMem addr = s0.getMem addr) := by
  let s1 := execInstrBr s0 (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x6 .x13 2)
  let s3 := execInstrBr s2 (.SLL .x17 .x12 .x6)
  let s4 := execInstrBr s3 (.SLLI .x18 .x14 3)
  let s5 := execInstrBr s4 (.ADDI .x6 .x13 (-2))
  let s6 := execInstrBr s5 (.SLL .x19 .x15 .x6)
  have hpc1 : s1.pc = 0x1004 := by change s0.pc + 4 = _; rw [hpc]; rfl
  have hpc2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [hpc1]; rfl
  have hpc3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [hpc2]; rfl
  have hpc4 : s4.pc = 0x1010 := by change s3.pc + 4 = _; rw [hpc3]; rfl
  have hpc5 : s5.pc = 0x1014 := by change s4.pc + 4 = _; rw [hpc4]; rfl
  have hpc6 : s6.pc = 0x1018 := by change s5.pc + 4 = _; rw [hpc5]; rfl
  have step0 : GuardedRuns regions image s0 s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.ADDI .x5 .x0 1)) (by decide) hpc rfl) rfl rfl
  have step1 : GuardedRuns regions image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.ADDI .x6 .x13 2)) (by decide) hpc1 rfl) rfl rfl
  have step2 : GuardedRuns regions image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.SLL .x17 .x12 .x6)) (by decide) hpc2 rfl) rfl rfl
  have step3 : GuardedRuns regions image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.SLLI .x18 .x14 3)) (by decide) hpc3 rfl) rfl rfl
  have step4 : GuardedRuns regions image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 4 (.base (.ADDI .x6 .x13 (-2))) (by decide) hpc4 rfl) rfl rfl
  have step5 : GuardedRuns regions image s5 s6 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s5 5 (.base (.SLL .x19 .x15 .x6)) (by decide) hpc5 rfl) rfl rfl
  have run6 : GuardedRuns regions image s0 s6 6 6 := by
    have all := step0.thenDo step1 |>.thenDo step2 |>.thenDo step3 |>.thenDo step4 |>.thenDo step5
    exact all
  have hx5_s1 : s1.getReg .x5 = word 1 := by
    change (0#64) + signExtend12 (1 : BitVec 12) = _
    rw [sext12_1]
    simp
  have hx5_s6 : s6.getReg .x5 = word 1 := by
    change s1.getReg .x5 = _; exact hx5_s1
  have hx6_s2 : s2.getReg .x6 = word (mi + 2) := by
    have hmile : mi ≤ 2 := by omega
    change (s1.getReg .x13) + signExtend12 (2 : BitVec 12) = _
    rw [show s1.getReg .x13 = word mi from r3, sext12_2]
    exact word_add (by omega)
  have hx17_s3 : s3.getReg .x17 = word (8 * k * mi) := by
    change s2.getReg .x12 <<< ((s2.getReg .x6).toNat % 64) = _
    rw [show s2.getReg .x12 = word k from r2, hx6_s2]
    rcases hmi with hmi | hmi
    · subst mi
      have hsh : (word (1 + 2)).toNat % 64 = 3 := by decide
      rw [hsh]
      simpa using shift3_word k
    · subst mi
      have hsh : (word (2 + 2)).toNat % 64 = 4 := by decide
      rw [hsh]
      simpa [show 8 * k * 2 = 16 * k by ring] using shift4_word k
  have hx18_s4 : s4.getReg .x18 = word (8 * mo) := by
    change s3.getReg .x14 <<< (3 : BitVec 5).toNat = _
    rw [show s3.getReg .x14 = word mo from r4]
    exact shift3_word mo
  have hx17_s4 : s4.getReg .x17 = word (8 * k * mi) := by
    change s3.getReg .x17 = _; exact hx17_s3
  have hx17_s5 : s5.getReg .x17 = word (8 * k * mi) := by
    have h : s5.getReg .x17 = s4.getReg .x17 := by
      simp [s5, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    rw [h]; exact hx17_s4
  have hx17_s6 : s6.getReg .x17 = word (8 * k * mi) := by
    have h : s6.getReg .x17 = s5.getReg .x17 := by
      simp [s6, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    rw [h]; exact hx17_s5
  have hx18_s5 : s5.getReg .x18 = word (8 * mo) := by
    have h : s5.getReg .x18 = s4.getReg .x18 := by
      simp [s5, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    rw [h]; exact hx18_s4
  have hx18_s6 : s6.getReg .x18 = word (8 * mo) := by
    have h : s6.getReg .x18 = s5.getReg .x18 := by
      simp [s6, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    rw [h]; exact hx18_s5
  have hx19_s6 : s6.getReg .x19 = if mi = 2 then
      word (riscvDimensionOutputBase p k + outputBytes p k a b) else word 0 := by
    change s5.getReg .x15 <<< ((s5.getReg .x6).toNat % 64) = _
    rw [show s5.getReg .x15 = word (riscvDimensionOutputBase p k + outputBytes p k a b) from r5]
    have hx6_s5 : s5.getReg .x6 = word mi + signExtend12 (-2 : BitVec 12) := by
      change s4.getReg .x13 + signExtend12 (-2 : BitVec 12) = _
      rw [show s4.getReg .x13 = word mi from r3]
    rw [hx6_s5]
    rcases hmi with hmi | hmi
    · subst mi
      have hv : word 1 + signExtend12 (-2 : BitVec 12) = BitVec.allOnes 64 := by decide
      have hsh : (BitVec.allOnes 64).toNat % 64 = 63 := by decide
      rw [hv, hsh]
      have hout8 : riscvDimensionOutputBase p k + outputBytes p k a b =
          8 * (262144 + (1 + k * k * inputLimbs p) + k * outputLimbs p a b) := by
        unfold riscvDimensionOutputBase inputBytes outputBytes DIMENSION_INPUT_BASE
        ring
      rw [hout8]
      rw [shift63_word8]
      simp
    · subst mi
      have hv : word 2 + signExtend12 (-2 : BitVec 12) = (0#64) := by decide
      have hsh : ((0#64) : Word).toNat % 64 = 0 := by decide
      rw [hv, hsh]
      simp
  have hx10_s6 : s6.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change s0.getReg .x10 = _; exact r0
  have hx11_s6 : s6.getReg .x11 = word (riscvDimensionOutputBase p k) := by
    change s0.getReg .x11 = _; exact r1
  have hx12_s6 : s6.getReg .x12 = word k := by
    change s0.getReg .x12 = _; exact r2
  have hx13_s6 : s6.getReg .x13 = word mi := by
    change s0.getReg .x13 = _; exact r3
  have hx14_s6 : s6.getReg .x14 = word mo := by
    change s0.getReg .x14 = _; exact r4
  have hx15_s6 : s6.getReg .x15 = word (riscvDimensionOutputBase p k + outputBytes p k a b) := by
    change s0.getReg .x15 = _; exact r5
  have hmem6 : ∀ addr : Word, s6.getMem addr = s0.getMem addr := by
    intro addr; rfl
  exact ⟨s6, run6, hpc6, hx5_s6, hx10_s6, hx11_s6, hx12_s6, hx13_s6, hx14_s6,
    hx15_s6, hx17_s6, hx18_s6, hx19_s6, hmem6⟩

private theorem prologue_C {p k a b S : Nat} {col : Vector k} {s0 : State}
    (access : KernelAccess p k a b (dimensionRegions p k image S a b))
    (hk : k ≤ p) (hp : p ≤ 1024) (hk0 : 0 < k)
    (hmi : inputLimbs p = 2) (hmo : outputLimbs p a b = 3)
    (hmo_le : outputLimbs p a b ≤ 9)
    (hpc : s0.pc = 0x1000)
    (r0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (r1 : s0.getReg .x11 = word (riscvDimensionOutputBase p k))
    (r2 : s0.getReg .x12 = word k)
    (r3 : s0.getReg .x13 = word (inputLimbs p))
    (r4 : s0.getReg .x14 = word (outputLimbs p a b))
    (r5 : s0.getReg .x15 = word (riscvDimensionOutputBase p k + outputBytes p k a b))
    (rmem : ∀ (i : Fin k) (l : Nat), l < inputLimbs p →
      s0.getMem (word (inAddr k (inputLimbs p) i.val l)) = signedLimb (col i) l) :
    ∃ s, GuardedRuns (dimensionRegions p k image S a b) image s0 s 9 9 ∧
      AtC p k a b 0 (Nat.zero_le k) col s := by
  let regions := dimensionRegions p k image S a b
  have r3' : s0.getReg .x13 = word 2 := by simpa [hmi] using r3
  have r4' : s0.getReg .x14 = word 3 := by simpa [hmo] using r4
  obtain ⟨s6, run6, hpc6, hx5_6, hx10_6, hx11_6, hx12_6, hx13_6, hx14_6,
    hx15_6, hx17_6, hx18_6, hx19_6, hmem6⟩ :=
    prologue_setup (p:=p) (k:=k) (a:=a) (b:=b) (mi:=2) (mo:=3) regions s0
      (Or.inr rfl) hpc r0 r1 r2 r3' r4' r5
  have hx19_6' : s6.getReg .x19 =
      word (riscvDimensionOutputBase p k + outputBytes p k a b) := by
    simpa using hx19_6
  let sb := execInstrBr s6 (.BEQ .x0 .x0 32)
  have step6 : GuardedRuns regions image s6 sb 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s6 6 (.base (.BEQ .x0 .x0 32)) (by decide) hpc6 rfl) rfl rfl
  have sb_pres (r : Reg) : sb.getReg r = s6.getReg r := by
    simp [sb, execInstrBr, MachineState.getReg, MachineState.setPC]
  have sb_mem (a : Word) : sb.getMem a = s6.getMem a := by
    simp [sb, execInstrBr, MachineState.getMem, MachineState.setPC]
  have hpcb : sb.pc = 0x1038 := by
    change (execInstrBr s6 (.BEQ .x0 .x0 32)).pc = _
    dsimp [execInstrBr]
    simp [MachineState.setPC, hpc6, signExtend13]
  let sd := execInstrBr sb (.LD .x9 .x10 8)
  have sb_x10 : sb.getReg .x10 = word DIMENSION_INPUT_BASE := by
    rw [sb_pres]; exact hx10_6
  have haddr : sb.getReg .x10 + signExtend12 (8 : BitVec 12) = word (inAddr k 2 0 0) := by
    rw [sb_x10, sext12_8]
    have hEq : DIMENSION_INPUT_BASE + 8 = inAddr k 2 0 0 := by unfold inAddr; ring
    rw [← hEq]
    exact word_add (by decide)
  have step7 : GuardedRuns regions image sb sd 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image sb 14 (.base (.LD .x9 .x10 8)) (by decide) hpcb rfl)
    · change regions.permits image (sb.getReg .x10 + signExtend12 (8 : BitVec 12)).toNat 8 false = true
      rw [haddr]
      have hnat : (word (inAddr k 2 0 0)).toNat = inAddr k 2 0 0 :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by unfold inAddr DIMENSION_INPUT_BASE; omega))
      rw [hnat]
      simpa [hmi] using access.load0 0 hk0
    · change (if accessValid (sb.getReg .x10 + signExtend12 (8 : BitVec 12)) 8 then some sd else none) = some sd
      have hv : accessValid (word (inAddr k 2 0 0)) 8 = true :=
        access_word (by unfold MEMORY_BYTES; unfold inAddr DIMENSION_INPUT_BASE; omega)
          (inAddr_aligned k 2 0 0)
      rw [haddr, hv]; rfl
  have hmem_sb_s0 : ∀ a : Word, sb.getMem a = s0.getMem a := by
    intro a; rw [sb_mem, hmem6]
  have hmem_in0 : s0.getMem (word (inAddr k 2 0 0)) = signedLimb (col ⟨0, hk0⟩) 0 := by
    have h := rmem ⟨0, hk0⟩ 0 (by omega)
    simpa [hmi] using h
  have sd_x9 : sd.getReg .x9 = signedLimb (col ⟨0, hk0⟩) 0 := by
    change sb.getMem (sb.getReg .x10 + signExtend12 (8 : BitVec 12)) = _
    rw [haddr, hmem_sb_s0, hmem_in0]
  have hpc_sd : sd.pc = 0x103c := by change sb.pc + 4 = _; rw [hpcb]; rfl
  have sb_x11 : sb.getReg .x11 = word (riscvDimensionOutputBase p k) := by
    rw [sb_pres]; exact hx11_6
  have sb_x19 : sb.getReg .x19 =
      word (riscvDimensionOutputBase p k + outputBytes p k a b) := by
    rw [sb_pres]; exact hx19_6'
  have sd_x11 : sd.getReg .x11 = word (riscvDimensionOutputBase p k) := by
    change sb.getReg .x11 = _; exact sb_x11
  have sd_x19 : sd.getReg .x19 =
      word (riscvDimensionOutputBase p k + outputBytes p k a b) := by
    change sb.getReg .x19 = _; exact sb_x19
  let s9 := execInstrBr sd (.BLTU .x11 .x19 (-32 : BitVec 13))
  have hult : BitVec.ult (sd.getReg .x11) (sd.getReg .x19) = true := by
    rw [sd_x11, sd_x19]
    have houtPos : 0 < outputBytes p k a b := by
      unfold outputBytes; rw [show outputLimbs p a b = 3 from hmo]; omega
    have hbaseLtEnd : riscvDimensionOutputBase p k <
        riscvDimensionOutputBase p k + outputBytes p k a b := by omega
    have hEndLt : riscvDimensionOutputBase p k + outputBytes p k a b < 2 ^ 64 :=
      outEnd_lt hk hp hmo_le hk0 (by omega)
    have hbaseLt64 : riscvDimensionOutputBase p k < 2 ^ 64 := by omega
    rw [ult_word hbaseLt64 hEndLt]
    exact decide_eq_true hbaseLtEnd
  have step8 : GuardedRuns regions image sd s9 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image sd 15 (.base (.BLTU .x11 .x19 (-32 : BitVec 13)))
      (by decide) hpc_sd rfl) rfl rfl
  have hpc_s9 : s9.pc = 0x101c := by
    change (execInstrBr sd (.BLTU .x11 .x19 (-32 : BitVec 13))).pc = _
    simp [execInstrBr, hult, MachineState.setPC, hpc_sd, signExtend13]
  have run9 : GuardedRuns regions image s0 s9 9 9 := by
    have all := run6.thenDo step6 |>.thenDo step7 |>.thenDo step8
    exact all
  have s9_reg (r : Reg) : s9.getReg r = sd.getReg r := by
    change (execInstrBr sd (.BLTU .x11 .x19 (-32 : BitVec 13))).getReg r = _
    exact execInstrBr_BLTU_getReg sd .x11 .x19 (-32 : BitVec 13) r
  have hmem_sd : ∀ a : Word, sd.getMem a = s0.getMem a := by
    intro a; change sb.getMem a = _; exact hmem_sb_s0 a
  have hmem_s9 : ∀ a : Word, s9.getMem a = s0.getMem a := by
    intro a
    change (execInstrBr sd (.BLTU .x11 .x19 (-32 : BitVec 13))).getMem a = _
    rw [execInstrBr_BLTU_getMem]
    exact hmem_sd a
  refine ⟨s9, run9, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc_s9, if_pos hk0]
  · rw [s9_reg]; change sb.getReg .x5 = _; rw [sb_pres]; exact hx5_6
  · rw [s9_reg]; change sb.getReg .x10 = _; rw [sb_pres, show s6.getReg .x10 = word DIMENSION_INPUT_BASE from hx10_6]
    apply congrArg word
    unfold inPtr; simp
  · rw [s9_reg]; change sb.getReg .x11 = _; rw [sb_x11]
    unfold outPtr; simp
  · rw [s9_reg]; change sb.getReg .x12 = _; rw [sb_pres]; exact hx12_6
  · rw [s9_reg]; change sb.getReg .x13 = _; rw [sb_pres]; exact hx13_6
  · rw [s9_reg]; change sb.getReg .x14 = _; rw [sb_pres, hmo]; exact hx14_6
  · rw [s9_reg]; change sb.getReg .x15 = _; rw [sb_pres]; exact hx15_6
  · rw [s9_reg]; change sb.getReg .x17 = _; rw [sb_pres]; exact hx17_6
  · rw [s9_reg]; change sb.getReg .x18 = _; rw [sb_pres, hmo]; exact hx18_6
  · rw [s9_reg]; change sb.getReg .x19 = _; exact sb_x19
  · intro hrk0
    have hx9' : sd.getReg .x9 = signedLimb (col ⟨0, hrk0⟩) 0 := by
      have hfin : (⟨0, hk0⟩ : Fin k) = ⟨0, hrk0⟩ := Fin.ext rfl
      simpa [hfin] using sd_x9
    rw [s9_reg .x9]
    exact hx9'
  · intro i l hl
    rw [hmem_s9]
    have h := rmem i l (by omega)
    simpa [hmi] using h
  · intro i j hi hj
    omega

private theorem prologue_B {p k a b S : Nat} {col : Vector k} {s0 : State}
    (access : KernelAccess p k a b (dimensionRegions p k image S a b))
    (hk : k ≤ p) (hp : p ≤ 1024) (hk0 : 0 < k)
    (hmi : inputLimbs p = 1) (hmo_le : outputLimbs p a b ≤ 9)
    (hentries : ∀ i : Fin k, (col i).natAbs < 2 ^ riscvDimensionEntryBits p)
    (hpc : s0.pc = 0x1000)
    (r0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (r1 : s0.getReg .x11 = word (riscvDimensionOutputBase p k))
    (r2 : s0.getReg .x12 = word k)
    (r3 : s0.getReg .x13 = word (inputLimbs p))
    (r4 : s0.getReg .x14 = word (outputLimbs p a b))
    (r5 : s0.getReg .x15 = word (riscvDimensionOutputBase p k + outputBytes p k a b))
    (rmem : ∀ (i : Fin k) (l : Nat), l < inputLimbs p →
      s0.getMem (word (inAddr k (inputLimbs p) i.val l)) = signedLimb (col i) l) :
    ∃ s, GuardedRuns (dimensionRegions p k image S a b) image s0 s 11 11 ∧
      AtB p k a b 0 (Nat.zero_le k) col s := by
  let regions := dimensionRegions p k image S a b
  have r3' : s0.getReg .x13 = word 1 := by simpa [hmi] using r3
  obtain ⟨s6, run6, hpc6, hx5_6, hx10_6, hx11_6, hx12_6, hx13_6, hx14_6,
    hx15_6, hx17_6, hx18_6, hx19_6, hmem6⟩ :=
    prologue_setup (p:=p) (k:=k) (a:=a) (b:=b) (mi:=1) (mo:=outputLimbs p a b) regions s0
      (Or.inl rfl) hpc r0 r1 r2 r3' r4 r5
  have hx19_6' : s6.getReg .x19 = word 0 := by
    simpa using hx19_6
  let sb := execInstrBr s6 (.BEQ .x0 .x0 32)
  have step6 : GuardedRuns regions image s6 sb 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s6 6 (.base (.BEQ .x0 .x0 32)) (by decide) hpc6 rfl) rfl rfl
  have sb_pres (r : Reg) : sb.getReg r = s6.getReg r := by
    simp [sb, execInstrBr, MachineState.getReg, MachineState.setPC]
  have sb_mem (a : Word) : sb.getMem a = s6.getMem a := by
    simp [sb, execInstrBr, MachineState.getMem, MachineState.setPC]
  have hpcb : sb.pc = 0x1038 := by
    change (execInstrBr s6 (.BEQ .x0 .x0 32)).pc = _
    dsimp [execInstrBr]
    simp [MachineState.setPC, hpc6, signExtend13]
  let sd := execInstrBr sb (.LD .x9 .x10 8)
  have sb_x10 : sb.getReg .x10 = word DIMENSION_INPUT_BASE := by
    rw [sb_pres]; exact hx10_6
  have haddr : sb.getReg .x10 + signExtend12 (8 : BitVec 12) = word (inAddr k 1 0 0) := by
    rw [sb_x10, sext12_8]
    have hEq : DIMENSION_INPUT_BASE + 8 = inAddr k 1 0 0 := by unfold inAddr; ring
    rw [← hEq]
    exact word_add (by decide)
  have step7 : GuardedRuns regions image sb sd 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image sb 14 (.base (.LD .x9 .x10 8)) (by decide) hpcb rfl)
    · change regions.permits image (sb.getReg .x10 + signExtend12 (8 : BitVec 12)).toNat 8 false = true
      rw [haddr]
      have hnat : (word (inAddr k 1 0 0)).toNat = inAddr k 1 0 0 :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by unfold inAddr DIMENSION_INPUT_BASE; omega))
      rw [hnat]
      simpa [hmi] using access.load0 0 hk0
    · change (if accessValid (sb.getReg .x10 + signExtend12 (8 : BitVec 12)) 8 then some sd else none) = some sd
      have hv : accessValid (word (inAddr k 1 0 0)) 8 = true :=
        access_word (by unfold MEMORY_BYTES; unfold inAddr DIMENSION_INPUT_BASE; omega)
          (inAddr_aligned k 1 0 0)
      rw [haddr, hv]; rfl
  have hmem_sb_s0 : ∀ a : Word, sb.getMem a = s0.getMem a := by
    intro a; rw [sb_mem, hmem6]
  have hmem_in0 : s0.getMem (word (inAddr k 1 0 0)) = signedLimb (col ⟨0, hk0⟩) 0 := by
    have h := rmem ⟨0, hk0⟩ 0 (by omega)
    simpa [hmi] using h
  have sd_x9 : sd.getReg .x9 = signedLimb (col ⟨0, hk0⟩) 0 := by
    change sb.getMem (sb.getReg .x10 + signExtend12 (8 : BitVec 12)) = _
    rw [haddr, hmem_sb_s0, hmem_in0]
  have hpc_sd : sd.pc = 0x103c := by change sb.pc + 4 = _; rw [hpcb]; rfl
  have sb_x11 : sb.getReg .x11 = word (riscvDimensionOutputBase p k) := by
    rw [sb_pres]; exact hx11_6
  have sb_x15 : sb.getReg .x15 =
      word (riscvDimensionOutputBase p k + outputBytes p k a b) := by
    rw [sb_pres]; exact hx15_6
  have sb_x19 : sb.getReg .x19 = word 0 := by
    rw [sb_pres]; exact hx19_6'
  have sd_x11 : sd.getReg .x11 = word (riscvDimensionOutputBase p k) := by
    change sb.getReg .x11 = _; exact sb_x11
  have sd_x15 : sd.getReg .x15 =
      word (riscvDimensionOutputBase p k + outputBytes p k a b) := by
    change sb.getReg .x15 = _; exact sb_x15
  have sd_x19 : sd.getReg .x19 = word 0 := by
    change sb.getReg .x19 = _; exact sb_x19
  -- instruction 15: BLTU x11, x19 (x19 = 0), always false
  let t1 := execInstrBr sd (.BLTU .x11 .x19 (-32 : BitVec 13))
  have hult0 : BitVec.ult (sd.getReg .x11) (sd.getReg .x19) = false := by
    rw [sd_x19]; simp [BitVec.ult]
  have step15 : GuardedRuns regions image sd t1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image sd 15 (.base (.BLTU .x11 .x19 (-32 : BitVec 13)))
      (by decide) hpc_sd rfl) rfl rfl
  have hpc_t1 : t1.pc = 0x1040 := by
    change (execInstrBr sd (.BLTU .x11 .x19 (-32 : BitVec 13))).pc = _
    simp [execInstrBr, hult0, MachineState.setPC, hpc_sd]
  have t1_reg (r : Reg) : t1.getReg r = sd.getReg r := by
    change (execInstrBr sd (.BLTU .x11 .x19 (-32 : BitVec 13))).getReg r = _
    exact execInstrBr_BLTU_getReg sd .x11 .x19 (-32 : BitVec 13) r
  -- instruction 16: SRAI x7, x9, 63
  let t2 := execInstrBr t1 (.SRAI .x7 .x9 63)
  have step16 : GuardedRuns regions image t1 t2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image t1 16 (.base (.SRAI .x7 .x9 63)) (by decide) hpc_t1 rfl) rfl rfl
  have hpc_t2 : t2.pc = 0x1044 := by change t1.pc + 4 = _; rw [hpc_t1]; rfl
  have t1_x9 : t1.getReg .x9 = signedLimb (col ⟨0, hk0⟩) 0 := by
    rw [t1_reg]; exact sd_x9
  have t2_x7 : t2.getReg .x7 = signedLimb (col ⟨0, hk0⟩) 1 := by
    change (t1.getReg .x9).sshiftRight 63 = _
    rw [t1_x9]
    have hshift := Starter.signLimb_sshiftRight_eq (p:=p) (x:=col ⟨0, hk0⟩)
      (hentries ⟨0, hk0⟩) (j:=1) (by rw [hmi])
    simpa [hmi] using hshift
  have t2_x11 : t2.getReg .x11 = word (riscvDimensionOutputBase p k) := by
    change t1.getReg .x11 = _; rw [t1_reg]; exact sd_x11
  have t2_x15 : t2.getReg .x15 =
      word (riscvDimensionOutputBase p k + outputBytes p k a b) := by
    change t1.getReg .x15 = _; rw [t1_reg]; exact sd_x15
  -- instruction 17: BLTU x11, x15, -36 (taken while rows remain, here row 0 < k)
  let s11 := execInstrBr t2 (.BLTU .x11 .x15 (-36 : BitVec 13))
  have hult : BitVec.ult (t2.getReg .x11) (t2.getReg .x15) = true := by
    rw [t2_x11, t2_x15]
    have hmo1 : 0 < outputLimbs p a b := outputLimbs_pos p a b
    have houtPos : 0 < outputBytes p k a b := by
      unfold outputBytes
      exact Nat.mul_pos (Nat.mul_pos (by decide) hk0) hmo1
    have hbaseLtEnd : riscvDimensionOutputBase p k <
        riscvDimensionOutputBase p k + outputBytes p k a b := by omega
    have hEndLt : riscvDimensionOutputBase p k + outputBytes p k a b < 2 ^ 64 :=
      outEnd_lt hk hp hmo_le hk0 (by omega)
    have hbaseLt64 : riscvDimensionOutputBase p k < 2 ^ 64 := by omega
    rw [ult_word hbaseLt64 hEndLt]
    exact decide_eq_true hbaseLtEnd
  have step17 : GuardedRuns regions image t2 s11 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image t2 17 (.base (.BLTU .x11 .x15 (-36 : BitVec 13)))
      (by decide) hpc_t2 rfl) rfl rfl
  have hpc_s11 : s11.pc = 0x1020 := by
    change (execInstrBr t2 (.BLTU .x11 .x15 (-36 : BitVec 13))).pc = _
    simp [execInstrBr, hult, MachineState.setPC, hpc_t2, signExtend13]
  have run11 : GuardedRuns regions image s0 s11 11 11 := by
    have all := run6.thenDo step6 |>.thenDo step7 |>.thenDo step15 |>.thenDo step16 |>.thenDo step17
    exact all
  have s11_reg (r : Reg) : s11.getReg r = t2.getReg r := by
    change (execInstrBr t2 (.BLTU .x11 .x15 (-36 : BitVec 13))).getReg r = _
    exact execInstrBr_BLTU_getReg t2 .x11 .x15 (-36 : BitVec 13) r
  have hmem_sd : ∀ a : Word, sd.getMem a = s0.getMem a := by
    intro a; change sb.getMem a = _; exact hmem_sb_s0 a
  have hmem_t1 : ∀ a : Word, t1.getMem a = s0.getMem a := by
    intro a
    change (execInstrBr sd (.BLTU .x11 .x19 (-32 : BitVec 13))).getMem a = _
    rw [execInstrBr_BLTU_getMem]; exact hmem_sd a
  have hmem_t2 : ∀ a : Word, t2.getMem a = s0.getMem a := by
    intro a; change t1.getMem a = _; exact hmem_t1 a
  have hmem_s11 : ∀ a : Word, s11.getMem a = s0.getMem a := by
    intro a
    change (execInstrBr t2 (.BLTU .x11 .x15 (-36 : BitVec 13))).getMem a = _
    rw [execInstrBr_BLTU_getMem]; exact hmem_t2 a
  refine ⟨s11, run11, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc_s11, if_pos hk0]
  · rw [s11_reg]; change t1.getReg .x5 = _; rw [t1_reg]; change sb.getReg .x5 = _
    rw [sb_pres]; exact hx5_6
  · rw [s11_reg]; change t1.getReg .x10 = _; rw [t1_reg]; change sb.getReg .x10 = _
    rw [sb_pres, show s6.getReg .x10 = word DIMENSION_INPUT_BASE from hx10_6]
    apply congrArg word
    unfold inPtr; simp
  · rw [s11_reg]; change t1.getReg .x11 = _; rw [t1_reg]; change sb.getReg .x11 = _
    rw [sb_x11]; unfold outPtr; simp
  · rw [s11_reg]; change t1.getReg .x12 = _; rw [t1_reg]; change sb.getReg .x12 = _
    rw [sb_pres]; exact hx12_6
  · rw [s11_reg]; change t1.getReg .x13 = _; rw [t1_reg]; change sb.getReg .x13 = _
    rw [sb_pres]; exact hx13_6
  · rw [s11_reg]; change t1.getReg .x14 = _; rw [t1_reg]; change sb.getReg .x14 = _
    rw [sb_pres]; exact hx14_6
  · rw [s11_reg]; change t1.getReg .x15 = _; rw [t1_reg]; change sb.getReg .x15 = _
    rw [sb_pres]; exact hx15_6
  · rw [s11_reg]; change t1.getReg .x17 = _; rw [t1_reg]; change sb.getReg .x17 = _
    rw [sb_pres]; exact hx17_6
  · rw [s11_reg]; change t1.getReg .x18 = _; rw [t1_reg]; change sb.getReg .x18 = _
    rw [sb_pres]; exact hx18_6
  · rw [s11_reg]; change t1.getReg .x19 = _; rw [t1_reg]; change sb.getReg .x19 = _; exact sb_x19
  · intro hrk0
    have hx9' : t2.getReg .x9 = signedLimb (col ⟨0, hrk0⟩) 0 := by
      have hfin : (⟨0, hk0⟩ : Fin k) = ⟨0, hrk0⟩ := Fin.ext rfl
      have h := t1_x9
      rw [hfin] at h
      change t1.getReg .x9 = _; exact h
    rw [s11_reg .x9]; exact hx9'
  · intro hrk0
    have hx7' : t2.getReg .x7 = signedLimb (col ⟨0, hrk0⟩) 1 := by
      have hfin : (⟨0, hk0⟩ : Fin k) = ⟨0, hrk0⟩ := Fin.ext rfl
      have h := t2_x7
      rw [hfin] at h
      exact h
    rw [s11_reg .x7]; exact hx7'
  · intro i l hl
    rw [hmem_s11]
    have h := rmem i l (by omega)
    simpa [hmi] using h
  · intro i j hi hj
    omega

private theorem copy_rows_C {p k a b S : Nat} {col : Vector k} {s : State}
    (access : KernelAccess p k a b (dimensionRegions p k image S a b))
    (hk : k ≤ p) (hp : p ≤ 1024) (hk0 : 0 < k)
    (hmi : inputLimbs p = 2) (hmo3 : outputLimbs p a b = 3)
    (hmo_le : outputLimbs p a b ≤ 9)
    (hentries : ∀ i : Fin k, (col i).natAbs < 2 ^ riscvDimensionEntryBits p)
    (init : AtC p k a b 0 (Nat.zero_le k) col s) (r : Nat) (hr : r ≤ k) :
    ∃ finish, GuardedRuns (dimensionRegions p k image S a b) image s finish (9 * r) (9 * r) ∧
      AtC p k a b r hr col finish := by
  induction r with
  | zero =>
    exact ⟨s, by simpa only [Nat.zero_mul] using GuardedRuns.zero _ _ _, init⟩
  | succ r ih =>
    obtain ⟨mid, prev, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ :=
      c_row_step (hrk := by omega) access hk hp hk0 hmi hmo3 hmo_le hentries row
    refine ⟨finish, ?_, row'⟩
    rw [show 9 * (r + 1) = 9 * r + 9 by omega]
    exact prev.thenDo step

private theorem copy_rows_B {p k a b S : Nat} {col : Vector k} {s : State}
    (access : KernelAccess p k a b (dimensionRegions p k image S a b))
    (hk : k ≤ p) (hp : p ≤ 1024) (hk0 : 0 < k)
    (hmi : inputLimbs p = 1)
    (hmo23 : outputLimbs p a b = 2 ∨ outputLimbs p a b = 3)
    (hmo_le : outputLimbs p a b ≤ 9)
    (hentries : ∀ i : Fin k, (col i).natAbs < 2 ^ riscvDimensionEntryBits p)
    (init : AtB p k a b 0 (Nat.zero_le k) col s) (r : Nat) (hr : r ≤ k) :
    ∃ finish, GuardedRuns (dimensionRegions p k image S a b) image s finish (10 * r) (10 * r) ∧
      AtB p k a b r hr col finish := by
  induction r with
  | zero =>
    exact ⟨s, by simpa only [Nat.zero_mul] using GuardedRuns.zero _ _ _, init⟩
  | succ r ih =>
    obtain ⟨mid, prev, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ :=
      b_row_step (hrk := by omega) access hk hp hk0 hmi hmo23 hmo_le hentries row
    refine ⟨finish, ?_, row'⟩
    rw [show 10 * (r + 1) = 10 * r + 10 by omega]
    exact prev.thenDo step

private theorem finish_C {p k a b S : Nat} {col : Vector k} {s : State}
    (inv : AtC p k a b k (le_refl k) col s) :
    ∃ fin, GuardedRuns (dimensionRegions p k image S a b) image s fin 3 3 ∧
      fin.pc = 0x104c ∧ fin.getReg .x5 = word 1 ∧ fin.getReg .x10 = word 0 ∧
      (∀ (i : Fin k) (j : Nat), j < outputLimbs p a b →
        fin.getMem (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i.val j)) =
          signedLimb (col i) j) := by
  let regions := dimensionRegions p k image S a b
  have pc16 : s.pc = 0x1040 := inv.pc.trans (ite_false_right (Nat.lt_irrefl k) _ _)
  let e1 := execInstrBr s (.SRAI .x7 .x9 63)
  let e2 := execInstrBr e1 (.BLTU .x11 .x15 (-36 : BitVec 13))
  let e3 := execInstrBr e2 (.ADDI .x10 .x0 0)
  have hpc17 : e1.pc = 0x1044 := by change s.pc + 4 = _; rw [pc16]; rfl
  have hx11_s : s.getReg .x11 =
      word (outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) k) := inv.r_x11
  have hx11_e1 : e1.getReg .x11 = word (riscvDimensionOutputBase p k + outputBytes p k a b) := by
    change s.getReg .x11 = _
    rw [hx11_s]
    have hEq : outPtr (riscvDimensionOutputBase p k) (outputLimbs p a b) k =
        riscvDimensionOutputBase p k + outputBytes p k a b := outPtr_eq_end (p:=p) (k:=k) (a:=a) (b:=b)
    rw [hEq]
  have hx15_e1 : e1.getReg .x15 =
      word (riscvDimensionOutputBase p k + outputBytes p k a b) := by
    change s.getReg .x15 = _; exact inv.r_x15
  have hultf : BitVec.ult (e1.getReg .x11) (e1.getReg .x15) = false := by
    rw [hx11_e1, hx15_e1]
    simp [BitVec.ult]
  have hpc18 : e2.pc = 0x1048 := by
    change (execInstrBr e1 (.BLTU .x11 .x15 (-36 : BitVec 13))).pc = _
    simp [execInstrBr, hultf, MachineState.setPC, hpc17]
  have hpc19 : e3.pc = 0x104c := by change e2.pc + 4 = _; rw [hpc18]; rfl
  have step16 : GuardedRuns regions image s e1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s 16 (.base (.SRAI .x7 .x9 63)) (by decide) pc16 rfl) rfl rfl
  have step17 : GuardedRuns regions image e1 e2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image e1 17 (.base (.BLTU .x11 .x15 (-36 : BitVec 13)))
      (by decide) hpc17 rfl) rfl rfl
  have step18 : GuardedRuns regions image e2 e3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image e2 18 (.base (.ADDI .x10 .x0 0)) (by decide) hpc18 rfl) rfl rfl
  have run3 : GuardedRuns regions image s e3 3 3 := by
    have all := step16.thenDo step17 |>.thenDo step18
    exact all
  have e1_x5 : e1.getReg .x5 = s.getReg .x5 := by
    simp [e1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  have e2_x5 : e2.getReg .x5 = s.getReg .x5 := by
    change (execInstrBr e1 (.BLTU .x11 .x15 (-36 : BitVec 13))).getReg .x5 = _
    rw [execInstrBr_BLTU_getReg]
    exact e1_x5
  have hx5_e3 : e3.getReg .x5 = word 1 := by
    have h3 : e3.getReg .x5 = e2.getReg .x5 := by
      simp [e3, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    rw [h3, e2_x5]
    exact inv.r_x5
  have hx10_e3 : e3.getReg .x10 = word 0 := by
    change (0#64) + signExtend12 (0 : BitVec 12) = _
    have h0 : signExtend12 (0 : BitVec 12) = word 0 := by decide
    rw [h0]; simp
  have hmem_e3 : ∀ a : Word, e3.getMem a = s.getMem a := by
    intro a
    change e2.getMem a = _
    change (execInstrBr e1 (.BLTU .x11 .x15 (-36 : BitVec 13))).getMem a = _
    rw [execInstrBr_BLTU_getMem]
    change s.getMem a = _
    rfl
  refine ⟨e3, run3, hpc19, hx5_e3, hx10_e3, ?_⟩
  intro i j hj
  rw [hmem_e3]
  exact inv.outputs i j i.isLt hj

private theorem finish_B {p k a b S : Nat} {col : Vector k} {s : State}
    (inv : AtB p k a b k (le_refl k) col s) :
    ∃ fin, GuardedRuns (dimensionRegions p k image S a b) image s fin 1 1 ∧
      fin.pc = 0x104c ∧ fin.getReg .x5 = word 1 ∧ fin.getReg .x10 = word 0 ∧
      (∀ (i : Fin k) (j : Nat), j < outputLimbs p a b →
        fin.getMem (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i.val j)) =
          signedLimb (col i) j) := by
  let regions := dimensionRegions p k image S a b
  have pc18 : s.pc = 0x1048 := inv.pc.trans (ite_false_right (Nat.lt_irrefl k) _ _)
  let ef := execInstrBr s (.ADDI .x10 .x0 0)
  have step18 : GuardedRuns regions image s ef 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s 18 (.base (.ADDI .x10 .x0 0)) (by decide) pc18 rfl) rfl rfl
  have hpc : ef.pc = 0x104c := by change s.pc + 4 = _; rw [pc18]; rfl
  have hx5 : ef.getReg .x5 = word 1 := by
    change s.getReg .x5 = _; exact inv.r_x5
  have hx10 : ef.getReg .x10 = word 0 := by
    change (0#64) + signExtend12 (0 : BitVec 12) = _
    have h0 : signExtend12 (0 : BitVec 12) = word 0 := by decide
    rw [h0]; simp
  have hmem : ∀ a : Word, ef.getMem a = s.getMem a := by intro a; rfl
  refine ⟨ef, step18, hpc, hx5, hx10, ?_⟩
  intro i j hj
  rw [hmem]
  exact inv.outputs i j i.isLt hj

private theorem execute_C {p k a b S W : Nat} {col : Vector k} {s0 : State}
    (access : KernelAccess p k a b (dimensionRegions p k image S a b))
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ 1024)
    (hmi : inputLimbs p = 2) (hmo3 : outputLimbs p a b = 3)
    (hmo_le : outputLimbs p a b ≤ 9)
    (hentries : ∀ i : Fin k, (col i).natAbs < 2 ^ riscvDimensionEntryBits p)
    (enough : 9 * k + 13 ≤ W)
    (hpc : s0.pc = 0x1000)
    (ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1 : s0.getReg .x11 = word (riscvDimensionOutputBase p k))
    (ha2 : s0.getReg .x12 = word k)
    (ha3 : s0.getReg .x13 = word (inputLimbs p))
    (ha4 : s0.getReg .x14 = word (outputLimbs p a b))
    (ha5 : s0.getReg .x15 = word (riscvDimensionOutputBase p k + outputBytes p k a b))
    (hmem0 : ∀ (i : Fin k) (l : Nat), l < inputLimbs p →
      s0.getMem (word (inAddr k (inputLimbs p) i.val l)) = signedLimb (col i) l) :
    let result := execute image W s0 (some (dimensionRegions p k image S a b))
    result.exit = .success ∧ result.cycles = 9 * k + 13 ∧
      (∀ (i : Fin k) (j : Nat), j < outputLimbs p a b →
        result.state.getMem (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i.val j)) =
          signedLimb (col i) j) := by
  let regions := dimensionRegions p k image S a b
  obtain ⟨sAt0, runPrologue, inv0⟩ :=
    prologue_C (S:=S) access hkp hp hk0 hmi hmo3 hmo_le hpc ha0 ha1 ha2 ha3 ha4 ha5 hmem0
  obtain ⟨sEnd, runRows, invEnd⟩ :=
    copy_rows_C access hkp hp hk0 hmi hmo3 hmo_le hentries inv0 k (le_refl k)
  obtain ⟨fin, runFin, hpcFin, hx5Fin, hx10Fin, hmemOut⟩ := finish_C (S:=S) invEnd
  have allOrd : GuardedRuns regions image s0 fin (9 + 9 * k + 3) (9 + 9 * k + 3) :=
    runPrologue.thenDo runRows |>.thenDo runFin
  have hsteps : (9 + 9 * k + 3 : Nat) = 9 * k + 12 := by omega
  have allOrd' : GuardedRuns regions image s0 fin (9 * k + 12) (9 * k + 12) := by
    rw [← hsteps]; exact allOrd
  have fetchedFin : fetch image fin = some (.base .ECALL) :=
    fetch_of_code image fin 19 (.base .ECALL) (by decide) hpcFin rfl
  have halted := allOrd'.halt_success fetchedFin hx5Fin hx10Fin (W - (9 * k + 13))
  have hW : (9 * k + 12) + (W - (9 * k + 13) + 1) = W := by omega
  have hex : execute image W s0 (some regions) =
      { exit := .success, state := fin, cycles := 9 * k + 13 } := by
    have h := halted
    rw [hW] at h
    simpa using h
  refine ⟨?_, ?_, ?_⟩
  · rw [hex]
  · rw [hex]
  · intro i j hj
    rw [hex]
    exact hmemOut i j hj

private theorem execute_B {p k a b S W : Nat} {col : Vector k} {s0 : State}
    (access : KernelAccess p k a b (dimensionRegions p k image S a b))
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ 1024)
    (hmi : inputLimbs p = 1)
    (hmo23 : outputLimbs p a b = 2 ∨ outputLimbs p a b = 3)
    (hmo_le : outputLimbs p a b ≤ 9)
    (hentries : ∀ i : Fin k, (col i).natAbs < 2 ^ riscvDimensionEntryBits p)
    (enough : 10 * k + 13 ≤ W)
    (hpc : s0.pc = 0x1000)
    (ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1 : s0.getReg .x11 = word (riscvDimensionOutputBase p k))
    (ha2 : s0.getReg .x12 = word k)
    (ha3 : s0.getReg .x13 = word (inputLimbs p))
    (ha4 : s0.getReg .x14 = word (outputLimbs p a b))
    (ha5 : s0.getReg .x15 = word (riscvDimensionOutputBase p k + outputBytes p k a b))
    (hmem0 : ∀ (i : Fin k) (l : Nat), l < inputLimbs p →
      s0.getMem (word (inAddr k (inputLimbs p) i.val l)) = signedLimb (col i) l) :
    let result := execute image W s0 (some (dimensionRegions p k image S a b))
    result.exit = .success ∧ result.cycles = 10 * k + 13 ∧
      (∀ (i : Fin k) (j : Nat), j < outputLimbs p a b →
        result.state.getMem (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i.val j)) =
          signedLimb (col i) j) := by
  let regions := dimensionRegions p k image S a b
  obtain ⟨sAt0, runPrologue, inv0⟩ :=
    prologue_B (S:=S) access hkp hp hk0 hmi hmo_le hentries hpc ha0 ha1 ha2 ha3 ha4 ha5 hmem0
  obtain ⟨sEnd, runRows, invEnd⟩ :=
    copy_rows_B access hkp hp hk0 hmi hmo23 hmo_le hentries inv0 k (le_refl k)
  obtain ⟨fin, runFin, hpcFin, hx5Fin, hx10Fin, hmemOut⟩ := finish_B (S:=S) invEnd
  have allOrd : GuardedRuns regions image s0 fin (11 + 10 * k + 1) (11 + 10 * k + 1) :=
    runPrologue.thenDo runRows |>.thenDo runFin
  have hsteps : (11 + 10 * k + 1 : Nat) = 10 * k + 12 := by omega
  have allOrd' : GuardedRuns regions image s0 fin (10 * k + 12) (10 * k + 12) := by
    rw [← hsteps]; exact allOrd
  have fetchedFin : fetch image fin = some (.base .ECALL) :=
    fetch_of_code image fin 19 (.base .ECALL) (by decide) hpcFin rfl
  have halted := allOrd'.halt_success fetchedFin hx5Fin hx10Fin (W - (10 * k + 13))
  have hW : (10 * k + 12) + (W - (10 * k + 13) + 1) = W := by omega
  have hex : execute image W s0 (some regions) =
      { exit := .success, state := fin, cycles := 10 * k + 13 } := by
    have h := halted
    rw [hW] at h
    simpa using h
  refine ⟨?_, ?_, ?_⟩
  · rw [hex]
  · rw [hex]
  · intro i j hj
    rw [hex]
    exact hmemOut i j hj

theorem layout_cases_244 {p a b : Nat} (hc : (a ⌈/⌉ b).log2 + 1 = 81)
    (hp0 : 0 < p) (hp : p ≤ 244) :
    (inputLimbs p = 2 ∧ outputLimbs p a b = 3) ∨
      (inputLimbs p = 1 ∧ (outputLimbs p a b = 2 ∨ outputLimbs p a b = 3) ∧ p ≤ 188) := by
  have iw : inputLimbs p = (riscvDimensionEntryBits p + 1 + 64 - 1) / 64 := by
    change (riscvDimensionEntryBits p + SIGN_BIT_COUNT) ⌈/⌉ WORD_BITS = _
    rfl
  have ow : outputLimbs p a b = (riscvDimensionEntryBits p + 10 + 81 + 1 + 64 - 1) / 64 := by
    unfold outputLimbs
    dsimp only
    rw [hc]
    rfl
  have eb : riscvDimensionEntryBits p = (p + 3) / 4 + 16 := by
    unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  rw [iw, ow, eb]
  by_cases h80 : p ≤ 80
  · right
    refine ⟨by omega, Or.inl ?_, by omega⟩
    omega
  by_cases h188 : p ≤ 188
  · right
    refine ⟨by omega, Or.inr ?_, h188⟩
    omega
  · left
    constructor <;> omega

private theorem output_eq_of_mem {p k a b : Nat} (basis : Basis k)
    (input : RiscvDimensionInput p basis)
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ 244) (hb : 0 < b)
    (hgamma : b ^ 2 * (244 * (2 ^ riscvDimensionEntryBits 244 - 1) ^ 2) ≤ a ^ 2)
    {state : State}
    (hmem : ∀ (i : Fin k) (j : Nat), j < outputLimbs p a b →
      state.getMem (word (outAddr (riscvDimensionOutputBase p k) (outputLimbs p a b) i.val j)) =
        signedLimb (basis i ⟨0, hk0⟩) j) :
    riscvDimensionOutput p k a b state = (fun i : Fin k => basis i ⟨0, hk0⟩) := by
  funext i
  dsimp only [riscvDimensionOutput]
  rw [decodeSigned_congr (outputLimbs p a b)
      (fun j => state.getMem (word (riscvDimensionOutputBase p k + 8 * (i.val * outputLimbs p a b + j))))
      (fun j => signedLimb (basis i ⟨0, hk0⟩) j)
      (fun j hj => by simpa [outAddr] using hmem i j hj)]
  have hp1024 : p ≤ 1024 := by omega
  have hshort := RiscvChallenge.firstColumn_short hk0 hkp hp hb hgamma basis input
  exact hermite_output_roundTrip hk0 hkp hp1024 hb input hshort.2.2 i

theorem cycles_le_2209 {p k a b : Nat} (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ 244)
    (hc : (a ⌈/⌉ b).log2 + 1 = 81) :
    (if inputLimbs p = 2 then 9 * k + 13 else 10 * k + 13) ≤ 2209 := by
  rcases layout_cases_244 (a:=a) (b:=b) hc (by omega) hp with hC | hB
  · rcases hC with ⟨hmi2, _⟩
    rw [if_pos hmi2]
    omega
  · rcases hB with ⟨hmi1, _, hp188⟩
    have hnot2 : inputLimbs p ≠ 2 := by omega
    rw [if_neg hnot2]
    omega

theorem run {p k W S a b : Nat} (basis : Basis k)
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ 244)
    (hb : 0 < b)
    (hc : (a ⌈/⌉ b).log2 + 1 = 81)
    (hgamma : b ^ 2 * (244 * (2 ^ riscvDimensionEntryBits 244 - 1) ^ 2) ≤ a ^ 2)
    (hscratch : outputLimbs p a b = 2 → S - fixedSpaceBits p k image a b ≥ 64)
    (enough : (if inputLimbs p = 2 then 9 * k + 13 else 10 * k + 13) ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S a b)
      (some (dimensionRegions p k image S a b))
    result.exit = .success ∧
      riscvDimensionOutput p k a b result.state = (fun i : Fin k => basis i ⟨0, hk0⟩) ∧
      result.cycles = (if inputLimbs p = 2 then 9 * k + 13 else 10 * k + 13) := by
  have hp1024 : p ≤ 1024 := by omega
  let s0 := riscvDimensionInitial p image basis S a b
  let col : Vector k := fun i => basis i ⟨0, hk0⟩
  have hentries : ∀ i : Fin k, (col i).natAbs < 2 ^ riscvDimensionEntryBits p :=
    fun i => input.2 i ⟨0, hk0⟩
  have hmem0 : ∀ (i : Fin k) (l : Nat), l < inputLimbs p →
      s0.getMem (word (inAddr k (inputLimbs p) i.val l)) = signedLimb (col i) l := by
    intro i l hl
    have h := initial_firstColumn_limb hp1024 hk0 hkp image basis S a b i l hl
    simpa [s0, inAddr, col] using h
  rcases layout_cases_244 (a:=a) (b:=b) hc (by omega) hp with hC | hB
  · rcases hC with ⟨hmi2, hmo3⟩
    have hmo_le : outputLimbs p a b ≤ 9 := by omega
    have hmo_ge2 : 2 ≤ outputLimbs p a b := by omega
    have access : KernelAccess p k a b (dimensionRegions p k image S a b) :=
      copyAccess hkp hp1024 hk0 hmo_le hmo_ge2 (fun hmo2 => by omega)
    have en : 9 * k + 13 ≤ W := by simpa [hmi2] using enough
    obtain ⟨hexit, hcyc, hmemOut⟩ :=
      execute_C access hk0 hkp hp1024 hmi2 hmo3 hmo_le hentries en rfl rfl rfl rfl rfl rfl rfl hmem0
    have hout := output_eq_of_mem basis input hk0 hkp hp hb hgamma hmemOut
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · exact hexit
    · rw [hout]
    · rw [if_pos hmi2]; exact hcyc
  · rcases hB with ⟨hmi1, hmo23, hp188⟩
    have hmo_le : outputLimbs p a b ≤ 9 := by rcases hmo23 with h | h <;> omega
    have hmo_ge2 : 2 ≤ outputLimbs p a b := by rcases hmo23 with h | h <;> omega
    have access : KernelAccess p k a b (dimensionRegions p k image S a b) :=
      copyAccess hkp hp1024 hk0 hmo_le hmo_ge2 hscratch
    have en : 10 * k + 13 ≤ W := by simpa [hmi1] using enough
    obtain ⟨hexit, hcyc, hmemOut⟩ :=
      execute_B access hk0 hkp hp1024 hmi1 hmo23 hmo_le hentries en rfl rfl rfl rfl rfl rfl rfl hmem0
    have hout := output_eq_of_mem basis input hk0 hkp hp hb hgamma hmemOut
    have hnot2 : inputLimbs p ≠ 2 := by omega
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · exact hexit
    · rw [hout]
    · rw [if_neg hnot2]; exact hcyc

theorem layoutValid {p k S a b : Nat}
    (hkp : k ≤ p) (hp : p ≤ 244)
    (hmoN : outputLimbs 244 a b ≤ 9)
    (hS_lo : fixedSpaceBits 244 244 image a b ≤ S)
    (hS_hi : S ≤ 2 ^ 60) :
    DimensionLayoutValid p k image S a b := by
  have hkN : k ≤ 244 := hkp.trans hp
  have hsq : k * k ≤ 244 * 244 := Nat.mul_le_mul hkN hkN
  have hmi : inputLimbs p ≤ inputLimbs 244 := inputLimbs_mono hp
  have hmo : outputLimbs p a b ≤ outputLimbs 244 a b := outputLimbs_mono hp
  have hin : k * k * inputLimbs p ≤ 244 * 244 * inputLimbs 244 :=
    Nat.mul_le_mul hsq hmi
  have hout : k * outputLimbs p a b ≤ 244 * outputLimbs 244 a b :=
    Nat.mul_le_mul hkN hmo
  have hin_bytes : inputBytes p k ≤ inputBytes 244 244 := by unfold inputBytes; omega
  have hout_bytes : outputBytes p k a b ≤ outputBytes 244 244 a b := by
    rw [outputBytes_eq p k a b, outputBytes_eq 244 244 a b]; omega
  have hfixed : fixedSpaceBits p k image a b ≤ fixedSpaceBits 244 244 image a b := by
    unfold fixedSpaceBits; omega
  have hmi5 : inputLimbs 244 ≤ 5 := inputLimbs_le_five (by decide)
  have hNN : 244 * 244 ≤ 1024 * 1024 := by decide
  have hin_max : 244 * 244 * inputLimbs 244 ≤ 1024 * 1024 * 5 := Nat.mul_le_mul hNN hmi5
  have hout_max : 244 * outputLimbs 244 a b ≤ 1024 * 9 := Nat.mul_le_mul (by decide) hmoN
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
