import Submission.Loop
import Submission.Bounds
import Submission.SignExt

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

def image : Image := ⟨[
  -- preamble (idx 0-6)
  46566963, 4070931, 3610771, 1049235, 3146643, 8720147, 361235,
  -- shared limb-0 copy + IL dispatch (idx 7-9): LD; SD; BEQ x13,x5,+40 (→ idx19 = IL1 block)
  996355, 8761379, 39224419,
  -- IL=2 block (idx 10-16): LD; SD(limb1); SRAI; SD(limb2); ADD x30; ADD x11; BNE x30,x6,-36 (→ idx7)
  9384963, 8762403, 1140085779, 8763427, 30347059, 18187699, 4235140835,
  -- epilogue (idx 17-18): ADDI x10,0; ECALL  (IL=2 exit falls through here)
  1299, 115,
  -- IL=1 block (idx 19-25): SRAI; SD(limb1); BNE x14,x7,+8; SD(limb2); ADD x30; ADD x11; BNE x30,x6,-72 (→ idx7)
  1140085779, 8762403, 7804003, 8763427, 30347059, 18187699, 4201585891,
  -- IL=1 exit jump (idx 26): BEQ x0,x0,-36 (→ idx17 epilogue)
  4227862243
], []⟩

private abbrev IL (p : Nat) : Nat := inputLimbs p
private abbrev OL (p : Nat) : Nat := outputLimbs p gammaNum gammaDen

private def srcAddr (p k i l : Nat) : Nat :=
  DIMENSION_INPUT_BASE + 8 * ((k * i + 0) * inputLimbs p + l + 1)
private def dstAddr (p k i j : Nat) : Nat :=
  riscvDimensionOutputBase p k + 8 * (outputLimbs p gammaNum gammaDen * i + j)

private abbrev word := BitVec.ofNat 64

private theorem outBase_eq (p k : Nat) :
    riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + inputBytes p k := rfl

private theorem src_in {p k i l : Nat} (hk : 1 ≤ k) (hi : i < k) (hl : l < inputLimbs p) :
    DIMENSION_INPUT_BASE ≤ srcAddr p k i l ∧
      srcAddr p k i l + 8 ≤ DIMENSION_INPUT_BASE + inputBytes p k := by
  have hb : (k * i + 0) * inputLimbs p + l + 1 ≤ k * k * inputLimbs p := by
    have h1 : k * i + 1 ≤ k * k := by nlinarith [hi]
    have h2 : (k * i + 1) * inputLimbs p ≤ (k * k) * inputLimbs p := Nat.mul_le_mul_right _ h1
    nlinarith [h2, hl]
  refine ⟨by unfold srcAddr DIMENSION_INPUT_BASE; omega, ?_⟩
  unfold srcAddr inputBytes
  omega

private theorem dst_in {p k i j : Nat} (hi : i < k) (hj : j < outputLimbs p gammaNum gammaDen) :
    riscvDimensionOutputBase p k ≤ dstAddr p k i j ∧
      dstAddr p k i j + 8 ≤ riscvDimensionOutputBase p k + outputBytes p k gammaNum gammaDen := by
  have hb : outputLimbs p gammaNum gammaDen * i + j + 1 ≤ k * outputLimbs p gammaNum gammaDen := by
    have h2 : outputLimbs p gammaNum gammaDen * (i + 1) ≤ outputLimbs p gammaNum gammaDen * k :=
      Nat.mul_le_mul_left _ hi
    have h3 : outputLimbs p gammaNum gammaDen * k = k * outputLimbs p gammaNum gammaDen := Nat.mul_comm _ _
    nlinarith [h2, hj, h3]
  refine ⟨by unfold dstAddr; omega, ?_⟩
  unfold dstAddr outputBytes
  have key : 8 * (outputLimbs p gammaNum gammaDen * i + j) + 8 ≤ 8 * k * outputLimbs p gammaNum gammaDen := by
    have hm : 8 * (outputLimbs p gammaNum gammaDen * i + j + 1) ≤ 8 * (k * outputLimbs p gammaNum gammaDen) :=
      Nat.mul_le_mul_left _ hb
    calc 8 * (outputLimbs p gammaNum gammaDen * i + j) + 8
        = 8 * (outputLimbs p gammaNum gammaDen * i + j + 1) := by ring
      _ ≤ 8 * (k * outputLimbs p gammaNum gammaDen) := hm
      _ = 8 * k * outputLimbs p gammaNum gammaDen := by ring
  omega

private theorem src_lt_dst {p k i l i' j' : Nat} (hk : 1 ≤ k) (hi : i < k) (hl : l < inputLimbs p)
    (hi' : i' < k) (hj' : j' < outputLimbs p gammaNum gammaDen) :
    srcAddr p k i l < dstAddr p k i' j' := by
  have h1 := (src_in hk hi hl).2
  have h2 := (dst_in hi' hj').1
  rw [outBase_eq] at h2
  omega

private theorem inputBytes_small {p k : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256) :
    inputBytes p k ≤ 8 * (1 + 256 * 256 * 2) := by
  have hil : inputLimbs p ≤ 2 := (limbBounds hp1 hp).2.1
  have hsq : k * k ≤ 256 * 256 := Nat.mul_le_mul hk hk
  have hkk : k * k * inputLimbs p ≤ 256 * 256 * 2 := Nat.mul_le_mul hsq hil
  unfold inputBytes; omega

private theorem outputBytes_small {p k : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256) :
    outputBytes p k gammaNum gammaDen ≤ 8 * 256 * 3 := by
  have hol : outputLimbs p gammaNum gammaDen ≤ 3 := (limbBounds hp1 hp).2.2.2
  unfold outputBytes
  exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl 8) hk) hol

private theorem src_small {p k i l : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256) (hk1 : 1 ≤ k)
    (hi : i < k) (hl : l < inputLimbs p) : srcAddr p k i l + 8 ≤ 2 ^ 64 := by
  have h1 := (src_in hk1 hi hl).2
  have hib := inputBytes_small hp1 hp hk
  unfold DIMENSION_INPUT_BASE at h1
  omega

private theorem dst_small {p k i j : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256) (hk1 : 1 ≤ k)
    (hi : i < k) (hj : j < outputLimbs p gammaNum gammaDen) : dstAddr p k i j + 8 ≤ 2 ^ 64 := by
  have h1 := (dst_in hi hj).2
  have hib := inputBytes_small hp1 hp hk
  have hob := outputBytes_small hp1 hp hk
  rw [outBase_eq] at h1
  unfold DIMENSION_INPUT_BASE at h1
  omega

private theorem src_aligned (p k i l : Nat) : srcAddr p k i l % 8 = 0 := by
  unfold srcAddr DIMENSION_INPUT_BASE; omega
private theorem dst_aligned (p k i j : Nat) : dstAddr p k i j % 8 = 0 := by
  unfold dstAddr riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE; omega

private theorem srcAddr_succ (p k i l : Nat) : srcAddr p k i (l + 1) = srcAddr p k i l + 8 := by
  unfold srcAddr; ring
private theorem dstAddr_succ (p k i j : Nat) : dstAddr p k i (j + 1) = dstAddr p k i j + 8 := by
  unfold dstAddr; ring
private theorem srcAddr_stride (p k i : Nat) :
    srcAddr p k i 0 + 8 * inputLimbs p * k = srcAddr p k (i + 1) 0 := by
  unfold srcAddr; ring

private theorem access_word {address : Nat} (h : address + 8 ≤ 2 ^ 64) (align : address % 8 = 0) :
    accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by omega
  have hnat : (word address).toNat = address :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp only [accessValid, rangeValid, hnat, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, align⟩

private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem srcEnd_small {p k : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256) :
    srcAddr p k k 0 < 2 ^ 64 := by
  have hib := inputBytes_small hp1 hp hk
  have heq : srcAddr p k k 0 = DIMENSION_INPUT_BASE + inputBytes p k := by
    unfold srcAddr inputBytes; ring
  rw [heq]; unfold DIMENSION_INPUT_BASE; omega

private theorem srcAddr_lt_end {p k i : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hi : i < k) :
    srcAddr p k i 0 < srcAddr p k k 0 := by
  have hIL : 0 < inputLimbs p := (limbBounds hp1 hp).1
  have hk0 : 0 < k := by omega
  have hki : k * i < k * k := Nat.mul_lt_mul_of_pos_left hi hk0
  unfold srcAddr
  have hinner : (k * i + 0) * inputLimbs p < (k * k + 0) * inputLimbs p :=
    Nat.mul_lt_mul_of_pos_right (by omega) hIL
  omega

private theorem srcAddr_word_ne {p k i : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (hi : i < k) : word (srcAddr p k i 0) ≠ word (srcAddr p k k 0) := by
  have hk1 : 1 ≤ k := by omega
  have hIL0 : 0 < inputLimbs p := (limbBounds hp1 hp).1
  have h1 : srcAddr p k i 0 + 8 ≤ 2 ^ 64 := src_small hp1 hp hk hk1 hi hIL0
  have h2 : srcAddr p k k 0 < 2 ^ 64 := srcEnd_small hp1 hp hk
  exact encoded_ne (by omega) h2 (Nat.ne_of_lt (srcAddr_lt_end hp1 hp hi))

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem decrement {n i : Nat} (hi : i < n) :
    word (n - i) + signExtend12 (-1) = word (n - (i + 1)) := by
  unfold word
  rw [show n - i = (n - (i + 1)) + 1 by omega, BitVec.ofNat_add]
  rw [BitVec.add_assoc, show BitVec.ofNat 64 1 + signExtend12 (-1) = 0#64 from rfl, BitVec.add_zero]

private theorem dst_lt_cur {p k i' j' i t : Nat} (hj' : j' < outputLimbs p gammaNum gammaDen)
    (hcond : i' < i ∨ (i' = i ∧ j' < t)) : dstAddr p k i' j' < dstAddr p k i t := by
  have hinner : outputLimbs p gammaNum gammaDen * i' + j' < outputLimbs p gammaNum gammaDen * i + t := by
    rcases hcond with h | ⟨rfl, h⟩
    · have hm : outputLimbs p gammaNum gammaDen * (i' + 1) ≤ outputLimbs p gammaNum gammaDen * i :=
        Nat.mul_le_mul_left _ h
      nlinarith [hm, hj']
    · omega
  unfold dstAddr; omega

private theorem word_mul {a b : Nat} (h : a * b < 2 ^ 64) : word a * word b = word (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp [word, BitVec.toNat_mul, Nat.mod_eq_of_lt h, Nat.mul_mod, Nat.mod_mod_of_dvd]
private theorem word_shiftLeft3 {m : Nat} (h : m * 8 < 2 ^ 64) :
    word m <<< (3 : Nat) = word (m * 8) := by
  apply BitVec.eq_of_toNat_eq
  simp [word, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt h]; omega

private theorem src_off0 {p k i : Nat} {s : State} (h : s.getReg .x30 = word (srcAddr p k i 0)) :
    s.getReg .x30 + signExtend12 0 = word (srcAddr p k i 0) := by
  rw [h]; exact BitVec.add_zero _
private theorem src_off8 {p k i : Nat} {s : State} (h : s.getReg .x30 = word (srcAddr p k i 0)) :
    s.getReg .x30 + signExtend12 8 = word (srcAddr p k i 1) := by
  rw [h, show signExtend12 8 = word 8 from by decide, ← BitVec.ofNat_add]
  exact congrArg word (srcAddr_succ p k i 0).symm
private theorem dst_off0 {p k i : Nat} {s : State} (h : s.getReg .x11 = word (dstAddr p k i 0)) :
    s.getReg .x11 + signExtend12 0 = word (dstAddr p k i 0) := by
  rw [h]; exact BitVec.add_zero _
private theorem dst_off8 {p k i : Nat} {s : State} (h : s.getReg .x11 = word (dstAddr p k i 0)) :
    s.getReg .x11 + signExtend12 8 = word (dstAddr p k i 1) := by
  rw [h, show signExtend12 8 = word 8 from by decide, ← BitVec.ofNat_add]
  exact congrArg word (dstAddr_succ p k i 0).symm
private theorem dst_off16 {p k i : Nat} {s : State} (h : s.getReg .x11 = word (dstAddr p k i 0)) :
    s.getReg .x11 + signExtend12 16 = word (dstAddr p k i 2) := by
  rw [h, show signExtend12 16 = word 16 from by decide, ← BitVec.ofNat_add]
  exact congrArg word (by unfold dstAddr; ring)

private theorem src_permit {p k i l S : Nat} (hk1 : 1 ≤ k) (hi : i < k) (hl : l < inputLimbs p) :
    (dimensionRegions p k image S gammaNum gammaDen).permits image (srcAddr p k i l) 8 false = true := by
  have hin := src_in hk1 hi hl
  unfold MemoryRegions.permits
  have hreg : regionContains (dimensionRegions p k image S gammaNum gammaDen).input (srcAddr p k i l) 8 = true := by
    unfold dimensionRegions regionContains; rw [decide_eq_true_eq]; exact hin
  rw [hreg]; simp

private theorem dst_permit {p k i j S : Nat} (hi : i < k) (hj : j < outputLimbs p gammaNum gammaDen) :
    (dimensionRegions p k image S gammaNum gammaDen).permits image (dstAddr p k i j) 8 true = true := by
  have hd := dst_in hi hj
  unfold MemoryRegions.permits
  have hreg : regionContains (dimensionRegions p k image S gammaNum gammaDen).output (dstAddr p k i j) 8 = true := by
    unfold dimensionRegions regionContains; rw [decide_eq_true_eq]; exact hd
  rw [hreg]; simp

/-- Fetch/allowed/stepped bundle for a load `ld x8, off(x30)` at image index `idx`,
reading source limb `l` of coordinate `i`. -/
private theorem load_step {p k i l : Nat} {off : BitVec 12} {S : Nat} {s : State}
    (hp1 : 1 ≤ p) (hp : p ≤ 256)
    (hk : k ≤ 256) (hk1 : 1 ≤ k) (hi : i < k) (hl : l < inputLimbs p) (idx : Nat)
    (hbnd : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hoff : s.getReg .x30 + signExtend12 off = word (srcAddr p k i l))
    (hcode : (image.code[idx]?).bind decodeInstruction = some (.base (.LD .x8 .x30 off))) :
    GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s
      (execInstrBr s (.LD .x8 .x30 off)) 1 1 := by
  apply GuardedRuns.ordinary (fetch_of_code image s idx _ hbnd hpc hcode)
  · change (dimensionRegions p k image S gammaNum gammaDen).permits image
      (s.getReg .x30 + signExtend12 off).toNat 8 false = true
    rw [hoff, (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by have := src_small hp1 hp hk hk1 hi hl; omega))]
    exact src_permit hk1 hi hl
  · change (if accessValid (s.getReg .x30 + signExtend12 off) 8 then
      some (execInstrBr s (.LD .x8 .x30 off)) else none) = _
    rw [hoff, access_word (src_small hp1 hp hk hk1 hi hl) (src_aligned p k i l)]; rfl

/-- Fetch/allowed/stepped bundle for a store `sd x8, off(x31)` writing output limb `j`. -/
private theorem store_step {p k i j : Nat} {off : BitVec 12} {S : Nat} {s : State}
    (hp1 : 1 ≤ p) (hp : p ≤ 256)
    (hk : k ≤ 256) (hk1 : 1 ≤ k) (hi : i < k) (hj : j < outputLimbs p gammaNum gammaDen) (idx : Nat)
    (hbnd : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hoff : s.getReg .x11 + signExtend12 off = word (dstAddr p k i j))
    (hcode : (image.code[idx]?).bind decodeInstruction = some (.base (.SD .x11 .x8 off))) :
    GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s
      (execInstrBr s (.SD .x11 .x8 off)) 1 1 := by
  apply GuardedRuns.ordinary (fetch_of_code image s idx _ hbnd hpc hcode)
  · change (dimensionRegions p k image S gammaNum gammaDen).permits image
      (s.getReg .x11 + signExtend12 off).toNat 8 true = true
    rw [hoff, (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by have := dst_small hp1 hp hk hk1 hi hj; omega))]
    exact dst_permit hi hj
  · change (if accessValid (s.getReg .x11 + signExtend12 off) 8 then
      some (execInstrBr s (.SD .x11 .x8 off)) else none) = _
    rw [hoff, access_word (dst_small hp1 hp hk hk1 hi hj) (dst_aligned p k i j)]; rfl

/-! ### Coordinate-loop invariants (v8: two straight-line blocks, IL-dependent exit). -/

/-- Loop-top invariant, parameterised by the loop-exit PC `ep` (IL-dependent: 4164 when the
`inputLimbs = 2` block falls straight through to the epilogue, 4200 when the `inputLimbs = 1`
block reaches its exit jump). -/
private structure AtCoord (p k : Nat) (basis : Basis k) (S : Nat) (pos : 0 < k)
    (ep : Nat) (i : Nat) (s : State) : Prop where
  pc : s.pc = BitVec.ofNat 64 (if i < k then 4124 else ep)
  rIL : s.getReg .x13 = word (inputLimbs p)
  rOL : s.getReg .x14 = word (outputLimbs p gammaNum gammaDen)
  rone : s.getReg .x5 = word 1
  rthree : s.getReg .x7 = word 3
  rstride : s.getReg .x28 = word (8 * inputLimbs p * k)
  rdstride : s.getReg .x17 = word (8 * outputLimbs p gammaNum gammaDen)
  rend : s.getReg .x6 = word (srcAddr p k k 0)
  rcs : s.getReg .x30 = word (srcAddr p k i 0)
  rcd : s.getReg .x11 = word (dstAddr p k i 0)
  hin : ∀ i' l', (hi' : i' < k) → l' < inputLimbs p →
    s.getMem (word (srcAddr p k i' l')) = signedLimb (basis ⟨i', hi'⟩ ⟨0, pos⟩) l'
  hout : ∀ i' j', (hi' : i' < k) → j' < outputLimbs p gammaNum gammaDen → i' < i →
    s.getMem (word (dstAddr p k i' j')) = signedLimb (basis ⟨i', hi'⟩ ⟨0, pos⟩) j'

/-- All output limbs of coordinate `i` are written; the state sits at the pointer-advance
instruction `pcv` (block-specific). -/
private structure PostFill (p k : Nat) (basis : Basis k) (S : Nat) (pos : 0 < k)
    (pcv : Nat) (i : Nat) (s : State) : Prop where
  pc : s.pc = BitVec.ofNat 64 pcv
  rIL : s.getReg .x13 = word (inputLimbs p)
  rOL : s.getReg .x14 = word (outputLimbs p gammaNum gammaDen)
  rone : s.getReg .x5 = word 1
  rthree : s.getReg .x7 = word 3
  rstride : s.getReg .x28 = word (8 * inputLimbs p * k)
  rdstride : s.getReg .x17 = word (8 * outputLimbs p gammaNum gammaDen)
  rend : s.getReg .x6 = word (srcAddr p k k 0)
  rcs : s.getReg .x30 = word (srcAddr p k i 0)
  rcd : s.getReg .x11 = word (dstAddr p k i 0)
  hin : ∀ i' l', (hi' : i' < k) → l' < inputLimbs p →
    s.getMem (word (srcAddr p k i' l')) = signedLimb (basis ⟨i', hi'⟩ ⟨0, pos⟩) l'
  hout : ∀ i' j', (hi' : i' < k) → j' < outputLimbs p gammaNum gammaDen → (i' < i ∨ i' = i) →
    s.getMem (word (dstAddr p k i' j')) = signedLimb (basis ⟨i', hi'⟩ ⟨0, pos⟩) j'

/-- Instructions (equivalently single-cycle cost) spent on one coordinate: `7 + outputLimbs`. -/
def coordCost (p : Nat) : Nat := 7 + outputLimbs p gammaNum gammaDen

theorem coordCost_bound {p : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 256) : coordCost p ≤ 10 := by
  unfold coordCost
  have h4 := (limbBounds hp1 hp).2.2.2
  omega

/-- Sign-extension bounds for a first-column entry. -/
private theorem entrySignBounds {p k : Nat} {basis : Basis k} {pos : 0 < k} {i : Nat} (hi : i < k)
    (hp1 : 1 ≤ p) (hp : p ≤ 256) (hfit : EntriesFit (riscvDimensionEntryBits p) basis) :
    -(2 : Int) ^ (64 * inputLimbs p - 1) ≤ basis ⟨i, hi⟩ ⟨0, pos⟩ ∧
      basis ⟨i, hi⟩ ⟨0, pos⟩ < (2 : Int) ^ (64 * inputLimbs p - 1) := by
  have hb : (basis ⟨i, hi⟩ ⟨0, pos⟩).natAbs < 2 ^ riscvDimensionEntryBits p := hfit ⟨i, hi⟩ ⟨0, pos⟩
  have habs : |basis ⟨i, hi⟩ ⟨0, pos⟩| < (2 : Int) ^ riscvDimensionEntryBits p := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hb
  have hpow : (2 : Int) ^ riscvDimensionEntryBits p ≤ (2 : Int) ^ (64 * inputLimbs p - 1) := by
    apply pow_le_pow_right₀ (by norm_num)
    have := entrySignBound hp1 hp; omega
  exact ⟨by have := (abs_lt.mp habs).1; linarith, by have := (abs_lt.mp habs).2; linarith⟩


/-! ### Finishes: `PostFill → AtCoord (i+1)` (pointer advance + loop-back branch). -/

private theorem finish_IL2 {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {i : Nat} (hi : i < k) {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (inv : PostFill p k basis S pos 4152 i s) :
    ∃ next, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s next 3 3 ∧
      AtCoord p k basis S pos 4164 (i + 1) next := by
  set regions := dimensionRegions p k image S gammaNum gammaDen with hregions
  have pc0 : s.pc = BitVec.ofNat 64 (4096 + 4 * 14) := inv.pc
  let s1 := execInstrBr s (.ADD .x30 .x30 .x28)
  let s2 := execInstrBr s1 (.ADD .x11 .x11 .x17)
  let next := execInstrBr s2 (.BNE .x30 .x6 (-36))
  have at1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 15) := by change s.pc + 4 = _; rw [pc0]; rfl
  have at2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 16) := by change s1.pc + 4 = _; rw [at1]; rfl
  have g1 : GuardedRuns regions image s s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 14 (.base (.ADD .x30 .x30 .x28)) (by decide) pc0 rfl) rfl rfl
  have g2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 15 (.base (.ADD .x11 .x11 .x17)) (by decide) at1 rfl) rfl rfl
  have g3 : GuardedRuns regions image s2 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 16 (.base (.BNE .x30 .x6 (-36))) (by decide) at2 rfl) rfl rfl
  have nextRegs : ∀ r, next.getReg r = s2.getReg r := by
    intro r; dsimp only [next, execInstrBr]; split <;> simp [MachineState.getReg, MachineState.setPC]
  have x30s1 : s1.getReg .x30 = word (srcAddr p k (i + 1) 0) := by
    show s.getReg .x30 + s.getReg .x28 = _
    rw [inv.rcs, inv.rstride, ← BitVec.ofNat_add]; exact congrArg word (srcAddr_stride p k i)
  have x30s2 : s2.getReg .x30 = word (srcAddr p k (i + 1) 0) := by
    rw [show s2.getReg .x30 = s1.getReg .x30 from by
      dsimp only [s2, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC]]
    exact x30s1
  have x6s2 : s2.getReg .x6 = word (srcAddr p k k 0) := by
    rw [show s2.getReg .x6 = s1.getReg .x6 from by
      dsimp only [s2, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC],
      show s1.getReg .x6 = s.getReg .x6 from by
      dsimp only [s1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC],
      inv.rend]
  have x31s2 : s2.getReg .x11 = word (dstAddr p k (i + 1) 0) := by
    show s1.getReg .x11 + s1.getReg .x17 = _
    rw [show s1.getReg .x11 = s.getReg .x11 from by
      dsimp only [s1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC],
      show s1.getReg .x17 = s.getReg .x17 from by
      dsimp only [s1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC],
      inv.rcd, inv.rdstride, ← BitVec.ofNat_add]
    exact congrArg word (by unfold dstAddr; ring)
  have nextPC : next.pc = BitVec.ofNat 64 (if i + 1 < k then 4124 else 4164) := by
    by_cases more : i + 1 < k
    · have ne : word (srcAddr p k (i + 1) 0) ≠ word (srcAddr p k k 0) :=
        srcAddr_word_ne hp1 hp hk (by omega)
      rw [if_pos more]
      simp [next, execInstrBr, x30s2, x6s2, ne, MachineState.setPC, at2, signExtend13]
    · have heq : i + 1 = k := by omega
      rw [if_neg more]
      simp [next, execInstrBr, x30s2, x6s2, heq, MachineState.setPC, at2, word]
  have hmem : ∀ a : Word, next.getMem a = s.getMem a := by
    intro a; dsimp only [next, s2, s1, execInstrBr]
    split <;> simp [MachineState.getMem, MachineState.setReg, MachineState.setPC]
  have preserved : ∀ r, r ≠ Reg.x30 → r ≠ Reg.x11 → next.getReg r = s.getReg r := by
    intro r h30 h31
    rw [nextRegs,
      show s2.getReg r = s1.getReg r from by
        dsimp only [s2, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, h31],
      show s1.getReg r = s.getReg r from by
        dsimp only [s1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, h30]]
  refine ⟨next, g1.thenDo g2 |>.thenDo g3, nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [preserved .x13 (by decide) (by decide)]; exact inv.rIL
  · rw [preserved .x14 (by decide) (by decide)]; exact inv.rOL
  · rw [preserved .x5 (by decide) (by decide)]; exact inv.rone
  · rw [preserved .x7 (by decide) (by decide)]; exact inv.rthree
  · rw [preserved .x28 (by decide) (by decide)]; exact inv.rstride
  · rw [preserved .x17 (by decide) (by decide)]; exact inv.rdstride
  · rw [preserved .x6 (by decide) (by decide)]; exact inv.rend
  · rw [nextRegs]; exact x30s2
  · rw [nextRegs]; exact x31s2
  · intro i' l' hi' hl'; rw [hmem]; exact inv.hin i' l' hi' hl'
  · intro i' j' hi' hj' hlt; rw [hmem]; exact inv.hout i' j' hi' hj' (by omega)

private theorem finish_IL1 {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {i : Nat} (hi : i < k) {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (inv : PostFill p k basis S pos 4188 i s) :
    ∃ next, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s next 3 3 ∧
      AtCoord p k basis S pos 4200 (i + 1) next := by
  set regions := dimensionRegions p k image S gammaNum gammaDen with hregions
  have pc0 : s.pc = BitVec.ofNat 64 (4096 + 4 * 23) := inv.pc
  let s1 := execInstrBr s (.ADD .x30 .x30 .x28)
  let s2 := execInstrBr s1 (.ADD .x11 .x11 .x17)
  let next := execInstrBr s2 (.BNE .x30 .x6 (-72))
  have at1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 24) := by change s.pc + 4 = _; rw [pc0]; rfl
  have at2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 25) := by change s1.pc + 4 = _; rw [at1]; rfl
  have g1 : GuardedRuns regions image s s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 23 (.base (.ADD .x30 .x30 .x28)) (by decide) pc0 rfl) rfl rfl
  have g2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 24 (.base (.ADD .x11 .x11 .x17)) (by decide) at1 rfl) rfl rfl
  have g3 : GuardedRuns regions image s2 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 25 (.base (.BNE .x30 .x6 (-72))) (by decide) at2 rfl) rfl rfl
  have nextRegs : ∀ r, next.getReg r = s2.getReg r := by
    intro r; dsimp only [next, execInstrBr]; split <;> simp [MachineState.getReg, MachineState.setPC]
  have x30s1 : s1.getReg .x30 = word (srcAddr p k (i + 1) 0) := by
    show s.getReg .x30 + s.getReg .x28 = _
    rw [inv.rcs, inv.rstride, ← BitVec.ofNat_add]; exact congrArg word (srcAddr_stride p k i)
  have x30s2 : s2.getReg .x30 = word (srcAddr p k (i + 1) 0) := by
    rw [show s2.getReg .x30 = s1.getReg .x30 from by
      dsimp only [s2, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC]]
    exact x30s1
  have x6s2 : s2.getReg .x6 = word (srcAddr p k k 0) := by
    rw [show s2.getReg .x6 = s1.getReg .x6 from by
      dsimp only [s2, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC],
      show s1.getReg .x6 = s.getReg .x6 from by
      dsimp only [s1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC],
      inv.rend]
  have x31s2 : s2.getReg .x11 = word (dstAddr p k (i + 1) 0) := by
    show s1.getReg .x11 + s1.getReg .x17 = _
    rw [show s1.getReg .x11 = s.getReg .x11 from by
      dsimp only [s1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC],
      show s1.getReg .x17 = s.getReg .x17 from by
      dsimp only [s1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC],
      inv.rcd, inv.rdstride, ← BitVec.ofNat_add]
    exact congrArg word (by unfold dstAddr; ring)
  have nextPC : next.pc = BitVec.ofNat 64 (if i + 1 < k then 4124 else 4200) := by
    by_cases more : i + 1 < k
    · have ne : word (srcAddr p k (i + 1) 0) ≠ word (srcAddr p k k 0) :=
        srcAddr_word_ne hp1 hp hk (by omega)
      rw [if_pos more]
      simp [next, execInstrBr, x30s2, x6s2, ne, MachineState.setPC, at2, signExtend13]
    · have heq : i + 1 = k := by omega
      rw [if_neg more]
      simp [next, execInstrBr, x30s2, x6s2, heq, MachineState.setPC, at2, word]
  have hmem : ∀ a : Word, next.getMem a = s.getMem a := by
    intro a; dsimp only [next, s2, s1, execInstrBr]
    split <;> simp [MachineState.getMem, MachineState.setReg, MachineState.setPC]
  have preserved : ∀ r, r ≠ Reg.x30 → r ≠ Reg.x11 → next.getReg r = s.getReg r := by
    intro r h30 h31
    rw [nextRegs,
      show s2.getReg r = s1.getReg r from by
        dsimp only [s2, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, h31],
      show s1.getReg r = s.getReg r from by
        dsimp only [s1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, h30]]
  refine ⟨next, g1.thenDo g2 |>.thenDo g3, nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [preserved .x13 (by decide) (by decide)]; exact inv.rIL
  · rw [preserved .x14 (by decide) (by decide)]; exact inv.rOL
  · rw [preserved .x5 (by decide) (by decide)]; exact inv.rone
  · rw [preserved .x7 (by decide) (by decide)]; exact inv.rthree
  · rw [preserved .x28 (by decide) (by decide)]; exact inv.rstride
  · rw [preserved .x17 (by decide) (by decide)]; exact inv.rdstride
  · rw [preserved .x6 (by decide) (by decide)]; exact inv.rend
  · rw [nextRegs]; exact x30s2
  · rw [nextRegs]; exact x31s2
  · intro i' l' hi' hl'; rw [hmem]; exact inv.hin i' l' hi' hl'
  · intro i' j' hi' hj' hlt; rw [hmem]; exact inv.hout i' j' hi' hj' (by omega)

/-! ### IL=2 store block (indices 7-13): copy limbs 0,1, broadcast sign to limb 2. -/

private theorem sd_getMem (s : State) (off : BitVec 12) (a : Word) :
    (execInstrBr s (.SD .x11 .x8 off)).getMem a
      = if a = s.getReg .x11 + signExtend12 off then s.getReg .x8 else s.getMem a := by
  show (s.setMem (s.getReg .x11 + signExtend12 off) (s.getReg .x8)).getMem a = _
  rw [readMem_writeMem]

set_option maxHeartbeats 1600000 in
private theorem enter_IL2 {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {i : Nat} (hi : i < k) {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (hfit : EntriesFit (riscvDimensionEntryBits p) basis) (hIL : inputLimbs p = 2)
    (inv : AtCoord p k basis S pos 4164 i s) :
    ∃ next, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s next 7 7 ∧
      PostFill p k basis S pos 4152 i next := by
  set regions := dimensionRegions p k image S gammaNum gammaDen with hregions
  have hk1 : 1 ≤ k := pos
  have hOL3 : (2 : Nat) < outputLimbs p gammaNum gammaDen := by
    have h := (limbBounds hp1 hp).2.2.1; omega
  have hbnds := entrySignBounds (pos := pos) hi hp1 hp hfit
  have h0IL : (0 : Nat) < inputLimbs p := by omega
  have h1IL : (1 : Nat) < inputLimbs p := by omega
  have pc0 : s.pc = BitVec.ofNat 64 (4096 + 4 * 7) := inv.pc.trans (by rw [if_pos hi])
  let s1 := execInstrBr s (.LD .x8 .x30 0)
  let s2 := execInstrBr s1 (.SD .x11 .x8 0)
  let s3 := execInstrBr s2 (.BEQ .x13 .x5 40)
  let s4 := execInstrBr s3 (.LD .x8 .x30 8)
  let s5 := execInstrBr s4 (.SD .x11 .x8 8)
  let s6 := execInstrBr s5 (.SRAI .x8 .x8 63)
  let next := execInstrBr s6 (.SD .x11 .x8 16)
  have regChain : ∀ r, r ≠ Reg.x8 → s6.getReg r = s.getReg r := by
    intro r hr
    dsimp only [s6, s5, s4, s3, s2, s1, execInstrBr]
    split <;> simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, hr]
  have x30s : s.getReg .x30 = word (srcAddr p k i 0) := inv.rcs
  have x30s3 : s3.getReg .x30 = word (srcAddr p k i 0) := by
    rw [show s3.getReg .x30 = s2.getReg .x30 from by
      dsimp only [s3, execInstrBr]; split <;> simp [MachineState.getReg, MachineState.setPC],
      show s2.getReg .x30 = s1.getReg .x30 from by
      dsimp only [s2, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem],
      show s1.getReg .x30 = s.getReg .x30 from by
      dsimp only [s1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem],
      x30s]
  have x31s1 : s1.getReg .x11 = word (dstAddr p k i 0) := by
    rw [show s1.getReg .x11 = s.getReg .x11 from by
      dsimp only [s1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem]]
    exact inv.rcd
  have x31s4 : s4.getReg .x11 = word (dstAddr p k i 0) := by
    rw [show s4.getReg .x11 = s3.getReg .x11 from by
      dsimp only [s4, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem],
      show s3.getReg .x11 = s2.getReg .x11 from by
      dsimp only [s3, execInstrBr]; split <;> simp [MachineState.getReg, MachineState.setPC],
      show s2.getReg .x11 = s1.getReg .x11 from by
      dsimp only [s2, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem],
      x31s1]
  have x31s6 : s6.getReg .x11 = word (dstAddr p k i 0) := (regChain .x11 (by decide)).trans inv.rcd
  have x8s1 : s1.getReg .x8 = signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) 0 := by
    show s.getMem (s.getReg .x30 + signExtend12 0) = _
    rw [src_off0 x30s]; exact inv.hin i 0 hi h0IL
  have x8s4 : s4.getReg .x8 = signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) 1 := by
    show s3.getMem (s3.getReg .x30 + signExtend12 8) = _
    rw [src_off8 x30s3]
    have m3 : s3.getMem (word (srcAddr p k i 1)) = s.getMem (word (srcAddr p k i 1)) := by
      rw [show s3.getMem (word (srcAddr p k i 1)) = s2.getMem (word (srcAddr p k i 1)) from by
        dsimp only [s3, execInstrBr]; split <;> simp [MachineState.getMem, MachineState.setPC]]
      rw [show s2.getMem (word (srcAddr p k i 1))
          = (s1.setMem (s1.getReg .x11 + signExtend12 0) (s1.getReg .x8)).getMem (word (srcAddr p k i 1))
          from rfl, readMem_writeMem, dst_off0 x31s1,
        if_neg (encoded_ne (by have := src_small hp1 hp hk hk1 hi h1IL; omega)
          (by have := dst_small hp1 hp hk hk1 hi (by omega : (0:Nat) < outputLimbs p gammaNum gammaDen); omega)
          (Nat.ne_of_lt (src_lt_dst hk1 hi h1IL hi (by omega : (0:Nat) < outputLimbs p gammaNum gammaDen))))]
      dsimp only [s1, execInstrBr]; simp [MachineState.getMem, MachineState.setReg, MachineState.setPC]
    rw [m3]; exact inv.hin i 1 hi h1IL
  have x8s6 : s6.getReg .x8 = signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) 2 := by
    have h65 : s6.getReg .x8 = BitVec.sshiftRight (s5.getReg .x8) 63 := by
      dsimp only [s6, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem]
    have h54 : s5.getReg .x8 = s4.getReg .x8 := by
      dsimp only [s5, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem]
    rw [h65, h54, show s4.getReg .x8 = signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) (inputLimbs p - 1) from by
      rw [show inputLimbs p - 1 = 1 from by omega]; exact x8s4]
    exact signExtend_fill h0IL hbnds.1 hbnds.2 (by omega)
  have at1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 8) := by change s.pc + 4 = _; rw [pc0]; rfl
  have at2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 9) := by change s1.pc + 4 = _; rw [at1]; rfl
  have e13s2 : s2.getReg .x13 = word 2 := by
    rw [show s2.getReg .x13 = s1.getReg .x13 from by
      dsimp only [s2, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem],
      show s1.getReg .x13 = s.getReg .x13 from by
      dsimp only [s1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem],
      inv.rIL, hIL]
  have e6s2 : s2.getReg .x5 = word 1 := by
    rw [show s2.getReg .x5 = s1.getReg .x5 from by
      dsimp only [s2, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem],
      show s1.getReg .x5 = s.getReg .x5 from by
      dsimp only [s1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem],
      inv.rone]
  have at3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 10) := by
    have hc : (s2.getReg .x13 == s2.getReg .x5) = false := by rw [e13s2, e6s2]; decide
    show (execInstrBr s2 (.BEQ .x13 .x5 40)).pc = _
    simp only [execInstrBr, hc, if_false, MachineState.setPC]
    rw [at2]; rfl
  have at4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 11) := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 12) := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = BitVec.ofNat 64 (4096 + 4 * 13) := by change s5.pc + 4 = _; rw [at5]; rfl
  have g1 : GuardedRuns regions image s s1 1 1 := load_step hp1 hp hk hk1 hi h0IL 7 (by decide) pc0
    (src_off0 x30s) rfl
  have g2 : GuardedRuns regions image s1 s2 1 1 := store_step hp1 hp hk hk1 hi (by omega) 8 (by decide) at1
    (dst_off0 x31s1) rfl
  have g3 : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 9 (.base (.BEQ .x13 .x5 40)) (by decide) at2 rfl) rfl rfl
  have g4 : GuardedRuns regions image s3 s4 1 1 := load_step hp1 hp hk hk1 hi h1IL 10 (by decide) at3
    (src_off8 x30s3) rfl
  have g5 : GuardedRuns regions image s4 s5 1 1 := store_step hp1 hp hk hk1 hi (by omega) 11 (by decide) at4
    (dst_off8 x31s4) rfl
  have g6 : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 12 (.base (.SRAI .x8 .x8 63)) (by decide) at5 rfl) rfl rfl
  have g7 : GuardedRuns regions image s6 next 1 1 := store_step hp1 hp hk hk1 hi hOL3 13 (by decide) at6
    (dst_off16 x31s6) rfl
  have m_s1 : ∀ a, s1.getMem a = s.getMem a := by
    intro a; dsimp only [s1, execInstrBr]; simp [MachineState.getMem, MachineState.setReg, MachineState.setPC]
  have m_s4 : ∀ a, s4.getMem a = s2.getMem a := by
    intro a; dsimp only [s4, s3, execInstrBr]
    split <;> simp [MachineState.getMem, MachineState.setReg, MachineState.setPC]
  have m_s6 : ∀ a : Word, s6.getMem a =
      if a = word (dstAddr p k i 1) then signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) 1
      else if a = word (dstAddr p k i 0) then signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) 0
      else s.getMem a := by
    intro a
    rw [show s6.getMem a = s5.getMem a from by
      dsimp only [s6, execInstrBr]; simp [MachineState.getMem, MachineState.setReg, MachineState.setPC, MachineState.setMem]]
    show (s4.setMem (s4.getReg .x11 + signExtend12 8) (s4.getReg .x8)).getMem a = _
    rw [readMem_writeMem, dst_off8 x31s4, x8s4, m_s4]
    show (if a = word (dstAddr p k i 1) then _ else
      (s1.setMem (s1.getReg .x11 + signExtend12 0) (s1.getReg .x8)).getMem a) = _
    rw [readMem_writeMem, dst_off0 x31s1, x8s1, m_s1]
  have nextMem : ∀ a : Word, next.getMem a =
      if a = word (dstAddr p k i 2) then signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) 2
      else if a = word (dstAddr p k i 1) then signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) 1
      else if a = word (dstAddr p k i 0) then signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) 0
      else s.getMem a := by
    intro a
    dsimp only [next]
    rw [sd_getMem s6 16 a, dst_off16 x31s6, x8s6, m_s6]
  have nextRegs : ∀ r, next.getReg r = s6.getReg r := by
    intro r; dsimp only [next, execInstrBr]
    simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem]
  refine ⟨next, g1.thenDo g2 |>.thenDo g3 |>.thenDo g4 |>.thenDo g5 |>.thenDo g6 |>.thenDo g7,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show next.pc = _; change s6.pc + 4 = _; rw [at6]; rfl
  · rw [nextRegs, regChain .x13 (by decide)]; exact inv.rIL
  · rw [nextRegs, regChain .x14 (by decide)]; exact inv.rOL
  · rw [nextRegs, regChain .x5 (by decide)]; exact inv.rone
  · rw [nextRegs, regChain .x7 (by decide)]; exact inv.rthree
  · rw [nextRegs, regChain .x28 (by decide)]; exact inv.rstride
  · rw [nextRegs, regChain .x17 (by decide)]; exact inv.rdstride
  · rw [nextRegs, regChain .x6 (by decide)]; exact inv.rend
  · rw [nextRegs, regChain .x30 (by decide)]; exact inv.rcs
  · rw [nextRegs, x31s6]
  · intro i' l' hi' hl'; rw [nextMem]
    have hne2 : word (srcAddr p k i' l') ≠ word (dstAddr p k i 2) :=
      encoded_ne (by have := src_small hp1 hp hk hk1 hi' hl'; omega)
        (by have := dst_small hp1 hp hk hk1 hi hOL3; omega)
        (Nat.ne_of_lt (src_lt_dst hk1 hi' hl' hi hOL3))
    have hne1 : word (srcAddr p k i' l') ≠ word (dstAddr p k i 1) :=
      encoded_ne (by have := src_small hp1 hp hk hk1 hi' hl'; omega)
        (by have := dst_small hp1 hp hk hk1 hi (by omega : (1:Nat) < outputLimbs p gammaNum gammaDen); omega)
        (Nat.ne_of_lt (src_lt_dst hk1 hi' hl' hi (by omega)))
    have hne0 : word (srcAddr p k i' l') ≠ word (dstAddr p k i 0) :=
      encoded_ne (by have := src_small hp1 hp hk hk1 hi' hl'; omega)
        (by have := dst_small hp1 hp hk hk1 hi (by omega : (0:Nat) < outputLimbs p gammaNum gammaDen); omega)
        (Nat.ne_of_lt (src_lt_dst hk1 hi' hl' hi (by omega)))
    rw [if_neg hne2, if_neg hne1, if_neg hne0]; exact inv.hin i' l' hi' hl'
  · intro i' j' hi' hj' hcond; rw [nextMem]
    rcases hcond with hlt | hie
    · have hne2 : word (dstAddr p k i' j') ≠ word (dstAddr p k i 2) :=
        encoded_ne (by have := dst_small hp1 hp hk hk1 hi' hj'; omega)
          (by have := dst_small hp1 hp hk hk1 hi hOL3; omega)
          (Nat.ne_of_lt (dst_lt_cur hj' (Or.inl hlt)))
      have hne1 : word (dstAddr p k i' j') ≠ word (dstAddr p k i 1) :=
        encoded_ne (by have := dst_small hp1 hp hk hk1 hi' hj'; omega)
          (by have := dst_small hp1 hp hk hk1 hi (by omega : (1:Nat) < outputLimbs p gammaNum gammaDen); omega)
          (Nat.ne_of_lt (dst_lt_cur hj' (Or.inl hlt)))
      have hne0 : word (dstAddr p k i' j') ≠ word (dstAddr p k i 0) :=
        encoded_ne (by have := dst_small hp1 hp hk hk1 hi' hj'; omega)
          (by have := dst_small hp1 hp hk hk1 hi (by omega : (0:Nat) < outputLimbs p gammaNum gammaDen); omega)
          (Nat.ne_of_lt (dst_lt_cur hj' (Or.inl hlt)))
      rw [if_neg hne2, if_neg hne1, if_neg hne0]; exact inv.hout i' j' hi' hj' hlt
    · subst hie
      have hj3 : j' < 3 := by have := (limbBounds hp1 hp).2.2.2; omega
      have hd01 : dstAddr p k i' 0 ≠ dstAddr p k i' 1 :=
        Nat.ne_of_lt (dst_lt_cur (by omega) (Or.inr ⟨rfl, by omega⟩))
      have hd02 : dstAddr p k i' 0 ≠ dstAddr p k i' 2 :=
        Nat.ne_of_lt (dst_lt_cur (by omega) (Or.inr ⟨rfl, by omega⟩))
      have hd12 : dstAddr p k i' 1 ≠ dstAddr p k i' 2 :=
        Nat.ne_of_lt (dst_lt_cur (by omega) (Or.inr ⟨rfl, by omega⟩))
      interval_cases j'
      · rw [if_neg (encoded_ne
              (by have := dst_small hp1 hp hk hk1 hi' (by omega : (0:Nat) < outputLimbs p gammaNum gammaDen); omega)
              (by have := dst_small hp1 hp hk hk1 hi' hOL3; omega) hd02),
          if_neg (encoded_ne
              (by have := dst_small hp1 hp hk hk1 hi' (by omega : (0:Nat) < outputLimbs p gammaNum gammaDen); omega)
              (by have := dst_small hp1 hp hk hk1 hi' (by omega : (1:Nat) < outputLimbs p gammaNum gammaDen); omega) hd01),
          if_pos rfl]
      · rw [if_neg (encoded_ne
              (by have := dst_small hp1 hp hk hk1 hi' (by omega : (1:Nat) < outputLimbs p gammaNum gammaDen); omega)
              (by have := dst_small hp1 hp hk hk1 hi' hOL3; omega) hd12),
          if_pos rfl]
      · rw [if_pos rfl]

private theorem coord_IL2 {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {i : Nat} (hi : i < k) {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (hfit : EntriesFit (riscvDimensionEntryBits p) basis) (hIL : inputLimbs p = 2)
    (inv : AtCoord p k basis S pos 4164 i s) :
    ∃ next, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s next
        (coordCost p) (coordCost p) ∧ AtCoord p k basis S pos 4164 (i + 1) next := by
  obtain ⟨m, gm, pf⟩ := enter_IL2 hi hp1 hp hk hfit hIL inv
  obtain ⟨nx, gf, an⟩ := finish_IL2 hi hp1 hp hk pf
  refine ⟨nx, ?_, an⟩
  rw [show coordCost p = 7 + 3 from by
    unfold coordCost; have h := (limbBounds hp1 hp).2.2.1; have h2 := (limbBounds hp1 hp).2.2.2; omega]
  exact gm.thenDo gf

/-! ### IL=1 block: limb 0 copy, sign broadcast, OL-dependent tail. -/

private structure MidCoord (p k : Nat) (basis : Basis k) (S : Nat) (pos : 0 < k)
    (i : Nat) (hi : i < k) (s : State) : Prop where
  pc : s.pc = BitVec.ofNat 64 4180
  hx8 : ∀ l, inputLimbs p ≤ l → s.getReg .x8 = signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) l
  rIL : s.getReg .x13 = word (inputLimbs p)
  rOL : s.getReg .x14 = word (outputLimbs p gammaNum gammaDen)
  rone : s.getReg .x5 = word 1
  rthree : s.getReg .x7 = word 3
  rstride : s.getReg .x28 = word (8 * inputLimbs p * k)
  rdstride : s.getReg .x17 = word (8 * outputLimbs p gammaNum gammaDen)
  rend : s.getReg .x6 = word (srcAddr p k k 0)
  rcs : s.getReg .x30 = word (srcAddr p k i 0)
  rcd : s.getReg .x11 = word (dstAddr p k i 0)
  hin : ∀ i' l', (hi' : i' < k) → l' < inputLimbs p →
    s.getMem (word (srcAddr p k i' l')) = signedLimb (basis ⟨i', hi'⟩ ⟨0, pos⟩) l'
  hout : ∀ i' j', (hi' : i' < k) → j' < outputLimbs p gammaNum gammaDen →
    (i' < i ∨ (i' = i ∧ j' < 2)) →
    s.getMem (word (dstAddr p k i' j')) = signedLimb (basis ⟨i', hi'⟩ ⟨0, pos⟩) j'

set_option maxHeartbeats 1600000 in
private theorem enter_IL1 {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {i : Nat} (hi : i < k) {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (hfit : EntriesFit (riscvDimensionEntryBits p) basis) (hIL : inputLimbs p = 1)
    (inv : AtCoord p k basis S pos 4200 i s) :
    ∃ next, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s next 5 5 ∧
      MidCoord p k basis S pos i hi next := by
  set regions := dimensionRegions p k image S gammaNum gammaDen with hregions
  have hk1 : 1 ≤ k := pos
  have hbnds := entrySignBounds (pos := pos) hi hp1 hp hfit
  have h0IL : (0 : Nat) < inputLimbs p := by omega
  have hOL2 : 2 ≤ outputLimbs p gammaNum gammaDen := by
    have h1 := (limbBounds hp1 hp).1; have h2 := (limbBounds hp1 hp).2.2.1; omega
  have pc0 : s.pc = BitVec.ofNat 64 (4096 + 4 * 7) := inv.pc.trans (by rw [if_pos hi])
  let s1 := execInstrBr s (.LD .x8 .x30 0)
  let s2 := execInstrBr s1 (.SD .x11 .x8 0)
  let s3 := execInstrBr s2 (.BEQ .x13 .x5 40)
  let s4 := execInstrBr s3 (.SRAI .x8 .x8 63)
  let next := execInstrBr s4 (.SD .x11 .x8 8)
  have regChain : ∀ r, r ≠ Reg.x8 → s4.getReg r = s.getReg r := by
    intro r hr
    dsimp only [s4, s3, s2, s1, execInstrBr]
    split <;> simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, hr]
  have x30s : s.getReg .x30 = word (srcAddr p k i 0) := inv.rcs
  have x31s4 : s4.getReg .x11 = word (dstAddr p k i 0) := (regChain .x11 (by decide)).trans inv.rcd
  have x31s1 : s1.getReg .x11 = word (dstAddr p k i 0) := by
    rw [show s1.getReg .x11 = s.getReg .x11 from by
      dsimp only [s1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem]]
    exact inv.rcd
  have x8s1 : s1.getReg .x8 = signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) 0 := by
    show s.getMem (s.getReg .x30 + signExtend12 0) = _
    rw [src_off0 x30s]; exact inv.hin i 0 hi h0IL
  have x8s3 : s3.getReg .x8 = signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) (inputLimbs p - 1) := by
    rw [show inputLimbs p - 1 = 0 from by omega,
      show s3.getReg .x8 = s2.getReg .x8 from by
      dsimp only [s3, execInstrBr]; split <;> simp [MachineState.getReg, MachineState.setPC],
      show s2.getReg .x8 = s1.getReg .x8 from by
      dsimp only [s2, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem]]
    exact x8s1
  have x8s4 : ∀ l, inputLimbs p ≤ l → s4.getReg .x8 = signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) l := by
    intro l hl
    have h43 : s4.getReg .x8 = BitVec.sshiftRight (s3.getReg .x8) 63 := by
      dsimp only [s4, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem]
    rw [h43, x8s3]
    exact signExtend_fill h0IL hbnds.1 hbnds.2 hl
  have at1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 8) := by change s.pc + 4 = _; rw [pc0]; rfl
  have at2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 9) := by change s1.pc + 4 = _; rw [at1]; rfl
  have e13s2 : s2.getReg .x13 = word 1 := by
    rw [show s2.getReg .x13 = s1.getReg .x13 from by
      dsimp only [s2, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem],
      show s1.getReg .x13 = s.getReg .x13 from by
      dsimp only [s1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem],
      inv.rIL, hIL]
  have e6s2 : s2.getReg .x5 = word 1 := by
    rw [show s2.getReg .x5 = s1.getReg .x5 from by
      dsimp only [s2, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem],
      show s1.getReg .x5 = s.getReg .x5 from by
      dsimp only [s1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem],
      inv.rone]
  have at3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 19) := by
    have hc : (s2.getReg .x13 == s2.getReg .x5) = true := by rw [e13s2, e6s2]; exact beq_self_eq_true _
    show (execInstrBr s2 (.BEQ .x13 .x5 40)).pc = _
    simp only [execInstrBr, hc, if_true, MachineState.setPC]
    rw [at2, show signExtend13 40 = word 40 from by decide, ← BitVec.ofNat_add]
  have at4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 20) := by change s3.pc + 4 = _; rw [at3]; rfl
  have g1 : GuardedRuns regions image s s1 1 1 := load_step hp1 hp hk hk1 hi h0IL 7 (by decide) pc0
    (src_off0 x30s) rfl
  have g2 : GuardedRuns regions image s1 s2 1 1 := store_step hp1 hp hk hk1 hi (by omega) 8 (by decide) at1
    (dst_off0 x31s1) rfl
  have g3 : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 9 (.base (.BEQ .x13 .x5 40)) (by decide) at2 rfl) rfl rfl
  have g4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 19 (.base (.SRAI .x8 .x8 63)) (by decide) at3 rfl) rfl rfl
  have g5 : GuardedRuns regions image s4 next 1 1 := store_step hp1 hp hk hk1 hi (by omega) 20 (by decide) at4
    (dst_off8 x31s4) rfl
  have m_s1 : ∀ a, s1.getMem a = s.getMem a := by
    intro a; dsimp only [s1, execInstrBr]; simp [MachineState.getMem, MachineState.setReg, MachineState.setPC]
  have m_s4 : ∀ a, s4.getMem a = s2.getMem a := by
    intro a; dsimp only [s4, s3, execInstrBr]
    split <;> simp [MachineState.getMem, MachineState.setReg, MachineState.setPC]
  have nextMem : ∀ a : Word, next.getMem a =
      if a = word (dstAddr p k i 1) then signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) 1
      else if a = word (dstAddr p k i 0) then signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) 0
      else s.getMem a := by
    intro a
    dsimp only [next]
    rw [sd_getMem s4 8 a, dst_off8 x31s4, x8s4 1 (by omega), m_s4,
      show s2.getMem a = (execInstrBr s1 (.SD .x11 .x8 0)).getMem a from rfl,
      sd_getMem s1 0 a, dst_off0 x31s1, x8s1, m_s1]
  have nextRegs : ∀ r, next.getReg r = s4.getReg r := by
    intro r; dsimp only [next, execInstrBr]
    simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem]
  refine ⟨next, g1.thenDo g2 |>.thenDo g3 |>.thenDo g4 |>.thenDo g5,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show next.pc = _; change s4.pc + 4 = _; rw [at4]; rfl
  · intro l hl; rw [nextRegs]; exact x8s4 l hl
  · rw [nextRegs, regChain .x13 (by decide)]; exact inv.rIL
  · rw [nextRegs, regChain .x14 (by decide)]; exact inv.rOL
  · rw [nextRegs, regChain .x5 (by decide)]; exact inv.rone
  · rw [nextRegs, regChain .x7 (by decide)]; exact inv.rthree
  · rw [nextRegs, regChain .x28 (by decide)]; exact inv.rstride
  · rw [nextRegs, regChain .x17 (by decide)]; exact inv.rdstride
  · rw [nextRegs, regChain .x6 (by decide)]; exact inv.rend
  · rw [nextRegs, regChain .x30 (by decide)]; exact inv.rcs
  · rw [nextRegs, x31s4]
  · intro i' l' hi' hl'; rw [nextMem]
    have hne1 : word (srcAddr p k i' l') ≠ word (dstAddr p k i 1) :=
      encoded_ne (by have := src_small hp1 hp hk hk1 hi' hl'; omega)
        (by have := dst_small hp1 hp hk hk1 hi (by omega : (1:Nat) < outputLimbs p gammaNum gammaDen); omega)
        (Nat.ne_of_lt (src_lt_dst hk1 hi' hl' hi (by omega)))
    have hne0 : word (srcAddr p k i' l') ≠ word (dstAddr p k i 0) :=
      encoded_ne (by have := src_small hp1 hp hk hk1 hi' hl'; omega)
        (by have := dst_small hp1 hp hk hk1 hi (by omega : (0:Nat) < outputLimbs p gammaNum gammaDen); omega)
        (Nat.ne_of_lt (src_lt_dst hk1 hi' hl' hi (by omega)))
    rw [if_neg hne1, if_neg hne0]; exact inv.hin i' l' hi' hl'
  · intro i' j' hi' hj' hcond; rw [nextMem]
    have hne01 : dstAddr p k i 0 ≠ dstAddr p k i 1 :=
      Nat.ne_of_lt (dst_lt_cur (by omega) (Or.inr ⟨rfl, by omega⟩))
    rcases hcond with hlt | ⟨hie, hj2⟩
    · have hne1 : word (dstAddr p k i' j') ≠ word (dstAddr p k i 1) :=
        encoded_ne (by have := dst_small hp1 hp hk hk1 hi' hj'; omega)
          (by have := dst_small hp1 hp hk hk1 hi (by omega : (1:Nat) < outputLimbs p gammaNum gammaDen); omega)
          (Nat.ne_of_lt (dst_lt_cur hj' (Or.inl hlt)))
      have hne0 : word (dstAddr p k i' j') ≠ word (dstAddr p k i 0) :=
        encoded_ne (by have := dst_small hp1 hp hk hk1 hi' hj'; omega)
          (by have := dst_small hp1 hp hk hk1 hi (by omega : (0:Nat) < outputLimbs p gammaNum gammaDen); omega)
          (Nat.ne_of_lt (dst_lt_cur hj' (Or.inl hlt)))
      rw [if_neg hne1, if_neg hne0]; exact inv.hout i' j' hi' hj' hlt
    · subst hie
      interval_cases j'
      · rw [if_neg (encoded_ne
              (by have := dst_small hp1 hp hk hk1 hi' (by omega : (0:Nat) < outputLimbs p gammaNum gammaDen); omega)
              (by have := dst_small hp1 hp hk hk1 hi' (by omega : (1:Nat) < outputLimbs p gammaNum gammaDen); omega)
              hne01),
          if_pos rfl]
      · rw [if_pos rfl]

private theorem tail_OL2_v8 {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {i : Nat} {hi : i < k} {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (hOL : outputLimbs p gammaNum gammaDen = 2) (inv : MidCoord p k basis S pos i hi s) :
    ∃ next, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s next 1 1 ∧
      PostFill p k basis S pos 4188 i next := by
  set regions := dimensionRegions p k image S gammaNum gammaDen with hregions
  have pc0 : s.pc = BitVec.ofNat 64 (4096 + 4 * 21) := inv.pc
  let next := execInstrBr s (.BNE .x14 .x7 8)
  have hc : (s.getReg .x14 != s.getReg .x7) = true := by rw [inv.rOL, inv.rthree, hOL]; decide
  have g : GuardedRuns regions image s next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 21 (.base (.BNE .x14 .x7 8)) (by decide) pc0 rfl) rfl rfl
  have nextRegs : ∀ r, next.getReg r = s.getReg r := by
    intro r; dsimp only [next, execInstrBr]; split <;> simp [MachineState.getReg, MachineState.setPC]
  have nextMem : ∀ a, next.getMem a = s.getMem a := by
    intro a; dsimp only [next, execInstrBr]; split <;> simp [MachineState.getMem, MachineState.setPC]
  refine ⟨next, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (execInstrBr s (.BNE .x14 .x7 8)).pc = _
    simp only [execInstrBr, hc, if_true, MachineState.setPC]
    rw [pc0, show signExtend13 8 = word 8 from by decide, ← BitVec.ofNat_add]
  · rw [nextRegs]; exact inv.rIL
  · rw [nextRegs]; exact inv.rOL
  · rw [nextRegs]; exact inv.rone
  · rw [nextRegs]; exact inv.rthree
  · rw [nextRegs]; exact inv.rstride
  · rw [nextRegs]; exact inv.rdstride
  · rw [nextRegs]; exact inv.rend
  · rw [nextRegs]; exact inv.rcs
  · rw [nextRegs]; exact inv.rcd
  · intro i' l' hi' hl'; rw [nextMem]; exact inv.hin i' l' hi' hl'
  · intro i' j' hi' hj' hcond; rw [nextMem]
    exact inv.hout i' j' hi' hj' (by
      rcases hcond with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, by rw [hOL] at hj'; omega⟩)

private theorem tail_OL3_v8 {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {i : Nat} {hi : i < k} {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (hOL : outputLimbs p gammaNum gammaDen = 3) (inv : MidCoord p k basis S pos i hi s) :
    ∃ next, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s next 2 2 ∧
      PostFill p k basis S pos 4188 i next := by
  set regions := dimensionRegions p k image S gammaNum gammaDen with hregions
  have hk1 : 1 ≤ k := pos
  have h2OL : (2 : Nat) < outputLimbs p gammaNum gammaDen := by omega
  have hIL2 : inputLimbs p ≤ 2 := (limbBounds hp1 hp).2.1
  have pc0 : s.pc = BitVec.ofNat 64 (4096 + 4 * 21) := inv.pc
  let s1 := execInstrBr s (.BNE .x14 .x7 8)
  let next := execInstrBr s1 (.SD .x11 .x8 16)
  have hc : (s.getReg .x14 != s.getReg .x7) = false := by rw [inv.rOL, inv.rthree, hOL]; decide
  have at1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 22) := by
    show (execInstrBr s (.BNE .x14 .x7 8)).pc = _
    simp only [execInstrBr, hc, if_false, MachineState.setPC]; rw [pc0]; rfl
  have x31s1 : s1.getReg .x11 = word (dstAddr p k i 0) := by
    rw [show s1.getReg .x11 = s.getReg .x11 from by
      dsimp only [s1, execInstrBr]; split <;> simp [MachineState.getReg, MachineState.setPC]]
    exact inv.rcd
  have x8s1 : s1.getReg .x8 = signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) 2 := by
    rw [show s1.getReg .x8 = s.getReg .x8 from by
      dsimp only [s1, execInstrBr]; split <;> simp [MachineState.getReg, MachineState.setPC]]
    exact inv.hx8 2 (by omega)
  have g1 : GuardedRuns regions image s s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 21 (.base (.BNE .x14 .x7 8)) (by decide) pc0 rfl) rfl rfl
  have g2 : GuardedRuns regions image s1 next 1 1 := store_step hp1 hp hk hk1 hi h2OL 22 (by decide) at1
    (dst_off16 x31s1) rfl
  have nextMem : ∀ a : Word, next.getMem a =
      if a = word (dstAddr p k i 2) then signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) 2 else s.getMem a := by
    intro a
    dsimp only [next]
    rw [sd_getMem s1 16 a, dst_off16 x31s1, x8s1,
      show s1.getMem a = s.getMem a from by
        dsimp only [s1, execInstrBr]; split <;> simp [MachineState.getMem, MachineState.setPC]]
  have nextRegs : ∀ r, next.getReg r = s.getReg r := by
    intro r
    rw [show next.getReg r = s1.getReg r from by
      dsimp only [next, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem],
      show s1.getReg r = s.getReg r from by
      dsimp only [s1, execInstrBr]; split <;> simp [MachineState.getReg, MachineState.setPC]]
  refine ⟨next, g1.thenDo g2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show next.pc = _; change s1.pc + 4 = _; rw [at1]; rfl
  · rw [nextRegs]; exact inv.rIL
  · rw [nextRegs]; exact inv.rOL
  · rw [nextRegs]; exact inv.rone
  · rw [nextRegs]; exact inv.rthree
  · rw [nextRegs]; exact inv.rstride
  · rw [nextRegs]; exact inv.rdstride
  · rw [nextRegs]; exact inv.rend
  · rw [nextRegs]; exact inv.rcs
  · rw [nextRegs]; exact inv.rcd
  · intro i' l' hi' hl'; rw [nextMem]
    rw [if_neg (encoded_ne (by have := src_small hp1 hp hk hk1 hi' hl'; omega)
      (by have := dst_small hp1 hp hk hk1 hi h2OL; omega)
      (Nat.ne_of_lt (src_lt_dst hk1 hi' hl' hi h2OL)))]
    exact inv.hin i' l' hi' hl'
  · intro i' j' hi' hj' hcond; rw [nextMem]
    by_cases hc2 : i' = i ∧ j' = 2
    · obtain ⟨rfl, rfl⟩ := hc2; rw [if_pos rfl]
    · have hcond2 : i' < i ∨ (i' = i ∧ j' < 2) := by
        rcases hcond with h | h
        · exact Or.inl h
        · refine Or.inr ⟨h, ?_⟩
          rcases Nat.lt_or_ge j' 2 with h' | h'
          · exact h'
          · exact absurd (by omega : j' = 2) (fun e => hc2 ⟨h, e⟩)
      rw [if_neg (encoded_ne (by have := dst_small hp1 hp hk hk1 hi' hj'; omega)
        (by have := dst_small hp1 hp hk hk1 hi h2OL; omega)
        (Nat.ne_of_lt (dst_lt_cur hj' (by
          rcases hcond2 with h | ⟨h, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨h, by omega⟩))))]
      exact inv.hout i' j' hi' hj' hcond2

private theorem coord_IL1 {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {i : Nat} (hi : i < k) {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (hfit : EntriesFit (riscvDimensionEntryBits p) basis) (hIL : inputLimbs p = 1)
    (inv : AtCoord p k basis S pos 4200 i s) :
    ∃ next, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s next
        (coordCost p) (coordCost p) ∧ AtCoord p k basis S pos 4200 (i + 1) next := by
  obtain ⟨m, gm, invm⟩ := enter_IL1 hi hp1 hp hk hfit hIL inv
  rcases (show outputLimbs p gammaNum gammaDen = 2 ∨ outputLimbs p gammaNum gammaDen = 3 from by
    have h1 := (limbBounds hp1 hp).2.2.1; have h2 := (limbBounds hp1 hp).2.2.2; omega) with hOL2 | hOL3
  · obtain ⟨pf, gt, invpf⟩ := tail_OL2_v8 hp1 hp hk hOL2 invm
    obtain ⟨nx, gf, an⟩ := finish_IL1 hi hp1 hp hk invpf
    refine ⟨nx, ?_, an⟩
    rw [show coordCost p = 5 + 1 + 3 from by unfold coordCost; omega]
    exact gm.thenDo gt |>.thenDo gf
  · obtain ⟨pf, gt, invpf⟩ := tail_OL3_v8 hp1 hp hk hOL3 invm
    obtain ⟨nx, gf, an⟩ := finish_IL1 hi hp1 hp hk invpf
    refine ⟨nx, ?_, an⟩
    rw [show coordCost p = 5 + 2 + 3 from by unfold coordCost; omega]
    exact gm.thenDo gt |>.thenDo gf

/-- One coordinate: dispatch on `inputLimbs`. -/
private theorem coord_step {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {i : Nat} (hi : i < k) {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (hfit : EntriesFit (riscvDimensionEntryBits p) basis) {ep : Nat}
    (hep : ep = if inputLimbs p = 2 then 4164 else 4200)
    (inv : AtCoord p k basis S pos ep i s) :
    ∃ next, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s next
        (coordCost p) (coordCost p) ∧ AtCoord p k basis S pos ep (i + 1) next := by
  rcases (show inputLimbs p = 1 ∨ inputLimbs p = 2 from by
    have h1 := (limbBounds hp1 hp).2.1; have h2 := (limbBounds hp1 hp).1; omega) with hIL1 | hIL2
  · have hepv : ep = 4200 := by rw [hep, if_neg (by omega)]
    subst hepv
    exact coord_IL1 hi hp1 hp hk hfit hIL1 inv
  · have hepv : ep = 4164 := by rw [hep, if_pos hIL2]
    subst hepv
    exact coord_IL2 hi hp1 hp hk hfit hIL2 inv

/-- Run the outer loop over coordinates `0 … i`. -/
private theorem coords {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (hfit : EntriesFit (riscvDimensionEntryBits p) basis) {ep : Nat}
    (hep : ep = if inputLimbs p = 2 then 4164 else 4200)
    (inv : AtCoord p k basis S pos ep 0 s) (i : Nat) (hik : i ≤ k) :
    ∃ next, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s next
        (i * coordCost p) (i * coordCost p) ∧ AtCoord p k basis S pos ep i next := by
  induction i with
  | zero =>
    refine ⟨s, ?_, inv⟩
    simpa only [Nat.zero_mul] using
      GuardedRuns.zero (dimensionRegions p k image S gammaNum gammaDen) image s
  | succ i ih =>
    obtain ⟨mid, g, am⟩ := ih (by omega)
    obtain ⟨next, g2, an⟩ := coord_step (by omega) hp1 hp hk hfit hep am
    exact ⟨next, by simpa only [Nat.succ_mul] using g.thenDo g2, an⟩

/-! ### Full program execution. -/

private theorem execute_copy {p k : Nat} {basis : Basis k} (pos : 0 < k)
    (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (hfit : EntriesFit (riscvDimensionEntryBits p) basis)
    (S W : Nat) (s : State)
    (enough : 11 + k * coordCost p ≤ W)
    (hpc : s.pc = BitVec.ofNat 64 4096)
    (rx10 : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (rx11 : s.getReg .x11 = word (riscvDimensionOutputBase p k))
    (rx12 : s.getReg .x12 = word k)
    (rx13 : s.getReg .x13 = word (inputLimbs p))
    (rx14 : s.getReg .x14 = word (outputLimbs p gammaNum gammaDen))
    (hmem : ∀ i' l', (hi' : i' < k) → l' < inputLimbs p →
       s.getMem (word (srcAddr p k i' l')) = signedLimb (basis ⟨i', hi'⟩ ⟨0, pos⟩) l') :
    let result := execute image W s (some (dimensionRegions p k image S gammaNum gammaDen))
    result.exit = .success ∧
      (∀ i j, (hi : i < k) → j < outputLimbs p gammaNum gammaDen →
        result.state.getMem (word (dstAddr p k i j)) = signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) j) ∧
      result.cycles ≤ 11 + k * coordCost p := by
  set regions := dimensionRegions p k image S gammaNum gammaDen with hregions
  have hil2 : inputLimbs p ≤ 2 := (limbBounds hp1 hp).2.1
  have hol3 : outputLimbs p gammaNum gammaDen ≤ 3 := (limbBounds hp1 hp).2.2.2
  have hmk : inputLimbs p * k ≤ 512 := Nat.mul_le_mul hil2 hk
  let s0 := execInstrBr s (.MUL .x28 .x13 .x12)
  let s1 := execInstrBr s0 (.SLLI .x28 .x28 3)
  let s2 := execInstrBr s1 (.SLLI .x17 .x14 3)
  let s3 := execInstrBr s2 (.ADDI .x5 .x0 1)
  let s4 := execInstrBr s3 (.ADDI .x7 .x0 3)
  let s5 := execInstrBr s4 (.ADDI .x30 .x10 8)
  let s6 := execInstrBr s5 (.ADDI .x6 .x11 0)
  have p0 : s.pc = BitVec.ofNat 64 (4096 + 4 * 0) := by rw [hpc]
  have a0 : s0.pc = BitVec.ofNat 64 (4096 + 4 * 1) := by change s.pc + 4 = _; rw [hpc]; rfl
  have a1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 2) := by change s0.pc + 4 = _; rw [a0]; rfl
  have a2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 3) := by change s1.pc + 4 = _; rw [a1]; rfl
  have a3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 4) := by change s2.pc + 4 = _; rw [a2]; rfl
  have a4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 5) := by change s3.pc + 4 = _; rw [a3]; rfl
  have a5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 6) := by change s4.pc + 4 = _; rw [a4]; rfl
  have a6 : s6.pc = BitVec.ofNat 64 (4096 + 4 * 7) := by change s5.pc + 4 = _; rw [a5]; rfl
  have gMul : GuardedRuns regions image s s0 1 2 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.MUL .x28 .x13 .x12)) (by decide) p0 rfl) rfl rfl
  have gS1 : GuardedRuns regions image s0 s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s0 1 (.base (.SLLI .x28 .x28 3)) (by decide) a0 rfl) rfl rfl
  have gS2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 2 (.base (.SLLI .x17 .x14 3)) (by decide) a1 rfl) rfl rfl
  have gA3 : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 3 (.base (.ADDI .x5 .x0 1)) (by decide) a2 rfl) rfl rfl
  have gA4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 4 (.base (.ADDI .x7 .x0 3)) (by decide) a3 rfl) rfl rfl
  have gA5 : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 5 (.base (.ADDI .x30 .x10 8)) (by decide) a4 rfl) rfl rfl
  have gAddi6 : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 6 (.base (.ADDI .x6 .x11 0)) (by decide) a5 rfl) rfl rfl
  have hmemEq : ∀ a : Word, s6.getMem a = s.getMem a := by
    intro a; dsimp only [s6, s5, s4, s3, s2, s1, s0, execInstrBr]
    simp [MachineState.getMem, MachineState.setReg, MachineState.setPC]
  -- register values after the preamble
  have r28 : s1.getReg .x28 = word (8 * inputLimbs p * k) := by
    show (s0.getReg .x28) <<< (3 : Nat) = _
    rw [show s0.getReg .x28 = s.getReg .x13 * s.getReg .x12 from by
      dsimp only [s0, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC],
      rx13, rx12, word_mul (by omega), word_shiftLeft3 (by omega)]
    exact congrArg word (by ring)
  have atZero : AtCoord p k basis S pos (if inputLimbs p = 2 then 4164 else 4200) 0 s6 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_pos pos]; exact a6
    · -- x13 unchanged
      rw [show s6.getReg .x13 = s.getReg .x13 from by
        dsimp only [s6, s5, s4, s3, s2, s1, s0, execInstrBr]
        simp [MachineState.getReg, MachineState.setReg, MachineState.setPC]]
      exact rx13
    · rw [show s6.getReg .x14 = s.getReg .x14 from by
        dsimp only [s6, s5, s4, s3, s2, s1, s0, execInstrBr]
        simp [MachineState.getReg, MachineState.setReg, MachineState.setPC]]
      exact rx14
    · -- x5 = 1
      rw [show s6.getReg .x5 = s3.getReg .x5 from by
        dsimp only [s6, s5, s4, execInstrBr]
        simp [MachineState.getReg, MachineState.setReg, MachineState.setPC]]
      show s2.getReg .x0 + signExtend12 1 = word 1
      rw [show s2.getReg .x0 = 0 from rfl]; decide
    · rw [show s6.getReg .x7 = s4.getReg .x7 from by
        dsimp only [s6, s5, execInstrBr]
        simp [MachineState.getReg, MachineState.setReg, MachineState.setPC]]
      show s3.getReg .x0 + signExtend12 3 = word 3
      rw [show s3.getReg .x0 = 0 from rfl]; decide
    · -- x28
      rw [show s6.getReg .x28 = s1.getReg .x28 from by
        dsimp only [s6, s5, s4, s3, s2, execInstrBr]
        simp [MachineState.getReg, MachineState.setReg, MachineState.setPC]]
      exact r28
    · -- x17 = 8*OL
      rw [show s6.getReg .x17 = s2.getReg .x17 from by
        dsimp only [s6, s5, s4, s3, execInstrBr]
        simp [MachineState.getReg, MachineState.setReg, MachineState.setPC]]
      show (s1.getReg .x14) <<< (3 : Nat) = _
      rw [show s1.getReg .x14 = s.getReg .x14 from by
        dsimp only [s1, s0, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC],
        rx14, word_shiftLeft3 (by omega)]
      exact congrArg word (by ring)
    · -- x6 = srcAddr k 0 (= initial out-base, captured before the loop mutates x11)
      show s5.getReg .x11 + signExtend12 0 = word (srcAddr p k k 0)
      rw [show s5.getReg .x11 = s.getReg .x11 from by
        dsimp only [s5, s4, s3, s2, s1, s0, execInstrBr]
        simp [MachineState.getReg, MachineState.setReg, MachineState.setPC],
        rx11, show signExtend12 0 = word 0 from by decide, ← BitVec.ofNat_add]
      exact congrArg word (by
        unfold srcAddr riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE; ring)
    · -- x30 = srcAddr 0 0
      show s6.getReg .x30 = word (srcAddr p k 0 0)
      rw [show s6.getReg .x30 = s5.getReg .x30 from by
            dsimp only [s6, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC]]
      show s4.getReg .x10 + signExtend12 8 = word (srcAddr p k 0 0)
      rw [show s4.getReg .x10 = s.getReg .x10 from by
        dsimp only [s4, s3, s2, s1, s0, execInstrBr]
        simp [MachineState.getReg, MachineState.setReg, MachineState.setPC],
        rx10, show signExtend12 8 = word 8 from by decide, ← BitVec.ofNat_add]
      exact congrArg word (by unfold srcAddr DIMENSION_INPUT_BASE; ring)
    · -- x11 = dstAddr 0 0 (dst pointer reuses the output-base input register)
      show s6.getReg .x11 = word (dstAddr p k 0 0)
      rw [show s6.getReg .x11 = s.getReg .x11 from by
        dsimp only [s6, s5, s4, s3, s2, s1, s0, execInstrBr]
        simp [MachineState.getReg, MachineState.setReg, MachineState.setPC],
        show dstAddr p k 0 0 = riscvDimensionOutputBase p k from by unfold dstAddr; ring, rx11]
    · intro i' l' hi' hl'; rw [hmemEq]; exact hmem i' l' hi' hl'
    · intro i' j' hi' hj' h; exact absurd h (by omega)
  obtain ⟨sfin, loops, atK⟩ := coords hp1 hp hk hfit rfl atZero k le_rfl
  have afterLoops : sfin.pc = BitVec.ofNat 64 (if inputLimbs p = 2 then 4164 else 4200) := by
    have := atK.pc; rwa [if_neg (by omega)] at this
  have hil1 : 1 ≤ inputLimbs p := (limbBounds hp1 hp).1
  rcases (show inputLimbs p = 2 ∨ inputLimbs p = 1 from by omega) with hIL2 | hIL1
  · have afterLoops2 : sfin.pc = BitVec.ofNat 64 (4096 + 4 * 17) := by
      rw [afterLoops, if_pos hIL2]
    let t1 := execInstrBr sfin (.ADDI .x10 .x0 0)
    have b1 : t1.pc = BitVec.ofNat 64 (4096 + 4 * 18) := by
      change sfin.pc + 4 = _; rw [afterLoops2]; rfl
    have gT1 : GuardedRuns regions image sfin t1 1 1 := GuardedRuns.ordinary
      (fetch_of_code image sfin 17 (.base (.ADDI .x10 .x0 0)) (by decide) afterLoops2 rfl) rfl rfl
    have halt5 : t1.getReg .x5 = 1 := by
      rw [show t1.getReg .x5 = sfin.getReg .x5 from by
        dsimp only [t1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC]]
      exact atK.rone
    have body := gMul.thenDo gS1 |>.thenDo gS2 |>.thenDo gA3 |>.thenDo gA4 |>.thenDo gA5
      |>.thenDo gAddi6 |>.thenDo loops |>.thenDo gT1
    have halted := body.halt_success
      (fetch_of_code image t1 18 (.base .ECALL) (by decide) b1 rfl) halt5 rfl (W - 9 - k * coordCost p)
    have hmemT : ∀ a : Word, t1.getMem a = sfin.getMem a := by
      intro a; dsimp only [t1, execInstrBr]
      simp [MachineState.getMem, MachineState.setReg, MachineState.setPC]
    dsimp only
    rw [show W = (1 + 1 + 1 + 1 + 1 + 1 + 1 + k * coordCost p + 1) + ((W - 9 - k * coordCost p) + 1)
        from by omega, halted]
    refine ⟨rfl, ?_, ?_⟩
    · intro i j hi hj; rw [hmemT]; exact atK.hout i j hi hj hi
    · dsimp only; omega
  · have afterLoops1 : sfin.pc = BitVec.ofNat 64 (4096 + 4 * 26) := by
      rw [afterLoops, if_neg (by omega)]
    let sj := execInstrBr sfin (.BEQ .x0 .x0 (-36))
    have bj : sj.pc = BitVec.ofNat 64 (4096 + 4 * 17) := by
      have hc : (sfin.getReg .x0 == sfin.getReg .x0) = true := beq_self_eq_true _
      simp [sj, execInstrBr, hc, MachineState.setPC, afterLoops1, signExtend13]
    have gJ : GuardedRuns regions image sfin sj 1 1 := GuardedRuns.ordinary
      (fetch_of_code image sfin 26 (.base (.BEQ .x0 .x0 (-36))) (by decide) afterLoops1 rfl) rfl rfl
    let t1 := execInstrBr sj (.ADDI .x10 .x0 0)
    have b1 : t1.pc = BitVec.ofNat 64 (4096 + 4 * 18) := by
      change sj.pc + 4 = _; rw [bj]; rfl
    have gT1 : GuardedRuns regions image sj t1 1 1 := GuardedRuns.ordinary
      (fetch_of_code image sj 17 (.base (.ADDI .x10 .x0 0)) (by decide) bj rfl) rfl rfl
    have x5sj : sj.getReg .x5 = word 1 := by
      rw [show sj.getReg .x5 = sfin.getReg .x5 from by
        dsimp only [sj, execInstrBr]; split <;> simp [MachineState.getReg, MachineState.setPC]]
      exact atK.rone
    have halt5 : t1.getReg .x5 = 1 := by
      rw [show t1.getReg .x5 = sj.getReg .x5 from by
        dsimp only [t1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC]]
      exact x5sj
    have body := gMul.thenDo gS1 |>.thenDo gS2 |>.thenDo gA3 |>.thenDo gA4 |>.thenDo gA5
      |>.thenDo gAddi6 |>.thenDo loops |>.thenDo gJ |>.thenDo gT1
    have halted := body.halt_success
      (fetch_of_code image t1 18 (.base .ECALL) (by decide) b1 rfl) halt5 rfl (W - 10 - k * coordCost p)
    have hmemJ : ∀ a : Word, sj.getMem a = sfin.getMem a := by
      intro a; dsimp only [sj, execInstrBr]; split <;> simp [MachineState.getMem, MachineState.setPC]
    have hmemT : ∀ a : Word, t1.getMem a = sfin.getMem a := by
      intro a
      rw [show t1.getMem a = sj.getMem a from by
        dsimp only [t1, execInstrBr]; simp [MachineState.getMem, MachineState.setReg, MachineState.setPC], hmemJ]
    dsimp only
    rw [show W = (1 + 1 + 1 + 1 + 1 + 1 + 1 + k * coordCost p + 1 + 1) + ((W - 10 - k * coordCost p) + 1)
        from by omega, halted]
    refine ⟨rfl, ?_, ?_⟩
    · intro i j hi hj; rw [hmemT]; exact atK.hout i j hi hj hi
    · dsimp only; omega

private theorem decodeSigned_congr : ∀ (limbs : Nat) (f g : Nat → Word),
    (∀ j, j < limbs → f j = g j) → decodeSigned limbs f = decodeSigned limbs g
  | 0, _, _, _ => rfl
  | 1, f, g, h => by simp only [decodeSigned, h 0 (by omega)]
  | (k + 2), f, g, h => by
      simp only [decodeSigned]
      rw [h 0 (by omega),
        decodeSigned_congr (k + 1) (fun i => f (i + 1)) (fun i => g (i + 1))
          (fun j hj => h (j + 1) (by omega))]

theorem run {p k W : Nat} (basis : Basis k) (pos : 0 < k) (hkp : k ≤ p) (hp : p ≤ 256)
    (S : Nat) (enough : 11 + k * coordCost p ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S gammaNum gammaDen)
      (some (dimensionRegions p k image S gammaNum gammaDen))
    result.exit = .success ∧
      riscvDimensionOutput p k gammaNum gammaDen result.state = (fun i : Fin k => basis i ⟨0, pos⟩) ∧
      result.cycles ≤ W := by
  have hp1 : 1 ≤ p := le_trans pos hkp
  have hk : k ≤ 256 := le_trans hkp hp
  have hfit : EntriesFit (riscvDimensionEntryBits p) basis := input.2
  have hOL2 : 2 ≤ outputLimbs p gammaNum gammaDen := by
    have h1 := (limbBounds hp1 hp).1; have h2 := (limbBounds hp1 hp).2.2.1; omega
  obtain ⟨succeeded, outs, cyc⟩ := execute_copy pos hp1 hp hk hfit S W
    (riscvDimensionInitial p image basis S gammaNum gammaDen) enough rfl rfl rfl rfl rfl rfl
    (by
      intro i' l' hi' hl'
      have h := dimensionInitial_limb (by omega) hkp image basis S gammaNum gammaDen
        ⟨i', hi'⟩ ⟨0, pos⟩ l' hl'
      simpa only [srcAddr, word] using h)
  refine ⟨succeeded, ?_, cyc.trans enough⟩
  funext i
  have hb : (basis i ⟨0, pos⟩).natAbs < 2 ^ riscvDimensionEntryBits p := input.2 i ⟨0, pos⟩
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ riscvDimensionEntryBits p := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hb
  have hpow : (2 : Int) ^ riscvDimensionEntryBits p
      ≤ (2 : Int) ^ (64 * outputLimbs p gammaNum gammaDen - 1) := by
    apply pow_le_pow_right₀ (by norm_num)
    have := (entryBits_bounds hp1 hp).2; omega
  have hlo : -(2 : Int) ^ (64 * outputLimbs p gammaNum gammaDen - 1) ≤ basis i ⟨0, pos⟩ := by
    have := (abs_lt.mp habs).1; linarith
  have hhi : basis i ⟨0, pos⟩ < (2 : Int) ^ (64 * outputLimbs p gammaNum gammaDen - 1) := by
    have := (abs_lt.mp habs).2; linarith
  have key : ∀ j, j < outputLimbs p gammaNum gammaDen →
      (execute image W (riscvDimensionInitial p image basis S gammaNum gammaDen)
        (some (dimensionRegions p k image S gammaNum gammaDen))).state.getMem
        (BitVec.ofNat 64 (riscvDimensionOutputBase p k
          + 8 * (i.val * outputLimbs p gammaNum gammaDen + j)))
      = signedLimb (basis i ⟨0, pos⟩) j := by
    intro j hj
    rw [show riscvDimensionOutputBase p k + 8 * (i.val * outputLimbs p gammaNum gammaDen + j)
        = dstAddr p k i.val j from by unfold dstAddr; ring]
    exact outs i.val j i.isLt hj
  simp only [riscvDimensionOutput]
  rw [decodeSigned_congr (outputLimbs p gammaNum gammaDen) _ (signedLimb (basis i ⟨0, pos⟩)) key,
    decodeSigned_signedLimb (by omega) (basis i ⟨0, pos⟩) hlo hhi]

end HermiteSVP.FirstColumnCopy
