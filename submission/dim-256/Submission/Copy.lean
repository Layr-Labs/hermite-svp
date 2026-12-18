import Submission.Loop
import Submission.Bounds
import Submission.SignExt

/-! Execution proof: the submitted RV64IM image copies the first basis column into the
output buffer (sign-extending each coordinate across its full output width) for every
dimension `k`, precision `p ≤ 256`, and multiplier `γ = 2^84`. -/

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- The submitted program: a sign-extending first-column copy driven by `a2=k`,
`a3=inputLimbs`, `a4=outputLimbs`. Word list matches the validated `programs.json`. -/
def image : Image := ⟨[
  46566963,   -- 0  mul  x28, x13, x12   (x28 = IL*k)
  4070931,    -- 1  slli x28, x28, 3     (x28 = 8*IL*k)
  8717587,    -- 2  addi x10, x10, 8     (entry ptr base)
  1087834419, -- 3  sub  x18, x14, x13   (x18 = OL-IL)
  364467,     -- 4  add  x31, x11, x0    (cd = out base)
  331571,     -- 5  add  x30, x10, x0    (cs = entry ptr)
  426803,     -- 6  add  x6,  x13, x0    (copyctr = IL)
  996227,     -- 7  ld   x7, 0(x30)
  8368163,    -- 8  sd   x7, 0(x31)
  9375507,    -- 9  addi x30, x30, 8
  9408403,    -- 10 addi x31, x31, 8
  4294116115, -- 11 addi x6, x6, -1
  4261615331, -- 12 bne  x6, x0, -20
  1140053139, -- 13 srai x9, x7, 63
  590899,     -- 14 add  x8, x18, x0     (fillctr = OL-IL)
  10465315,   -- 15 sd   x9, 0(x31)
  9408403,    -- 16 addi x31, x31, 8
  4294181907, -- 17 addi x8, x8, -1
  4261681891, -- 18 bne  x8, x0, -12
  29689139,   -- 19 add  x10, x10, x28
  4294313491, -- 20 addi x12, x12, -1
  4228255971, -- 21 bne  x12, x0, -64
  1049235,    -- 22 addi x5, x0, 1
  1299,       -- 23 addi x10, x0, 0
  115         -- 24 ecall
], []⟩

/-- Input-limb count. -/
private abbrev IL (p : Nat) : Nat := inputLimbs p
/-- Output-limb count under the submitted multiplier. -/
private abbrev OL (p : Nat) : Nat := outputLimbs p gammaNum gammaDen

/-- Byte address of first-column entry `i`, limb `l`. -/
private def srcAddr (p k i l : Nat) : Nat :=
  DIMENSION_INPUT_BASE + 8 * ((k * i + 0) * inputLimbs p + l + 1)
/-- Byte address of output coordinate `i`, limb `j`. -/
private def dstAddr (p k i j : Nat) : Nat :=
  riscvDimensionOutputBase p k + 8 * (outputLimbs p gammaNum gammaDen * i + j)

private abbrev word := BitVec.ofNat 64

/-- Output base sits above the input buffer. -/
private theorem outBase_eq (p k : Nat) :
    riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + inputBytes p k := rfl

/-- Range facts for a source (input) limb address. -/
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

/-- Range facts for a destination (output) limb address. -/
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

/-- Source and destination addresses are separated (input below output). -/
private theorem src_lt_dst {p k i l i' j' : Nat} (hk : 1 ≤ k) (hi : i < k) (hl : l < inputLimbs p)
    (hi' : i' < k) (hj' : j' < outputLimbs p gammaNum gammaDen) :
    srcAddr p k i l < dstAddr p k i' j' := by
  have h1 := (src_in hk hi hl).2
  have h2 := (dst_in hi' hj').1
  rw [outBase_eq] at h2
  omega

/-- The input buffer is small. -/
private theorem inputBytes_small {p k : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256) :
    inputBytes p k ≤ 8 * (1 + 256 * 256 * 2) := by
  have hil : inputLimbs p ≤ 2 := (limbBounds hp1 hp).2.1
  have hsq : k * k ≤ 256 * 256 := Nat.mul_le_mul hk hk
  have hkk : k * k * inputLimbs p ≤ 256 * 256 * 2 := Nat.mul_le_mul hsq hil
  unfold inputBytes; omega

/-- The output buffer is small. -/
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

/-- Addresses are 8-byte aligned. -/
private theorem src_aligned (p k i l : Nat) : srcAddr p k i l % 8 = 0 := by
  unfold srcAddr DIMENSION_INPUT_BASE; omega
private theorem dst_aligned (p k i j : Nat) : dstAddr p k i j % 8 = 0 := by
  unfold dstAddr riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE; omega

/-- Successive source/destination limbs are eight bytes apart. -/
private theorem srcAddr_succ (p k i l : Nat) : srcAddr p k i (l + 1) = srcAddr p k i l + 8 := by
  unfold srcAddr; ring
private theorem dstAddr_succ (p k i j : Nat) : dstAddr p k i (j + 1) = dstAddr p k i j + 8 := by
  unfold dstAddr; ring
/-- Advancing by the row stride reaches the next coordinate's entry. -/
private theorem srcAddr_stride (p k i : Nat) :
    srcAddr p k i 0 + 8 * inputLimbs p * k = srcAddr p k (i + 1) 0 := by
  unfold srcAddr; ring

/-- A validly-ranged, aligned 64-bit access passes the executor's check. -/
private theorem access_word {address : Nat} (h : address + 8 ≤ 2 ^ 64) (align : address % 8 = 0) :
    accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by omega
  have hnat : (word address).toNat = address :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp only [accessValid, rangeValid, hnat, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, align⟩

/-- `word` is injective on in-range naturals. -/
private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

/-- Loop counter decrement without underflow. -/
private theorem decrement {n i : Nat} (hi : i < n) :
    word (n - i) + signExtend12 (-1) = word (n - (i + 1)) := by
  unfold word
  rw [show n - i = (n - (i + 1)) + 1 by omega, BitVec.ofNat_add]
  rw [BitVec.add_assoc, show BitVec.ofNat 64 1 + signExtend12 (-1) = 0#64 from rfl, BitVec.add_zero]

/-- A previously-written output limb precedes the limb currently being written. -/
private theorem dst_lt_cur {p k i' j' i t : Nat} (hj' : j' < outputLimbs p gammaNum gammaDen)
    (hcond : i' < i ∨ (i' = i ∧ j' < t)) : dstAddr p k i' j' < dstAddr p k i t := by
  have hinner : outputLimbs p gammaNum gammaDen * i' + j' < outputLimbs p gammaNum gammaDen * i + t := by
    rcases hcond with h | ⟨rfl, h⟩
    · have hm : outputLimbs p gammaNum gammaDen * (i' + 1) ≤ outputLimbs p gammaNum gammaDen * i :=
        Nat.mul_le_mul_left _ h
      nlinarith [hm, hj']
    · omega
  unfold dstAddr; omega

/-! ### Copy loop (indices 7–12): copy the `inputLimbs` real limbs of coordinate `i`. -/

/-- Invariant at the top of the copy loop: `t` limbs of coordinate `i` already copied. -/
private structure CopyInv (p k : Nat) (basis : Basis k) (S : Nat) (pos : 0 < k)
    (i t : Nat) (hi : i < k) (s : State) : Prop where
  pc : s.pc = BitVec.ofNat 64 (if t < inputLimbs p then 4124 else 4148)
  rIL : s.getReg .x13 = word (inputLimbs p)
  rOL : s.getReg .x14 = word (outputLimbs p gammaNum gammaDen)
  rsub : s.getReg .x18 = word (outputLimbs p gammaNum gammaDen - inputLimbs p)
  rstride : s.getReg .x28 = word (8 * inputLimbs p * k)
  rcoord : s.getReg .x12 = word (k - i)
  rentry : s.getReg .x10 = word (srcAddr p k i 0)
  rcs : s.getReg .x30 = word (srcAddr p k i t)
  rcd : s.getReg .x31 = word (dstAddr p k i t)
  rctr : s.getReg .x6 = word (inputLimbs p - t)
  rtop : ∀ _ : 0 < t, s.getReg .x7 = signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) (t - 1)
  hin : ∀ i' l', (hi' : i' < k) → l' < inputLimbs p →
    s.getMem (word (srcAddr p k i' l')) = signedLimb (basis ⟨i', hi'⟩ ⟨0, pos⟩) l'
  hout : ∀ i' j', (hi' : i' < k) → j' < outputLimbs p gammaNum gammaDen →
    (i' < i ∨ (i' = i ∧ j' < t)) →
    s.getMem (word (dstAddr p k i' j')) = signedLimb (basis ⟨i', hi'⟩ ⟨0, pos⟩) j'

/-- One copy-loop iteration copies limb `t` and advances. -/
private theorem copy_step {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {i t : Nat} {hi : i < k} {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (ht : t < inputLimbs p) (inv : CopyInv p k basis S pos i t hi s) :
    ∃ next, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s next 6 6 ∧
      CopyInv p k basis S pos i (t + 1) hi next := by
  set regions := dimensionRegions p k image S gammaNum gammaDen with hregions
  have hk1 : 1 ≤ k := pos
  have hil2 : inputLimbs p ≤ 2 := (limbBounds hp1 hp).2.1
  have hol3 : outputLimbs p gammaNum gammaDen ≤ 3 := (limbBounds hp1 hp).2.2.2
  have htOL : t < outputLimbs p gammaNum gammaDen := by
    have := (limbBounds hp1 hp).2.2.1; omega
  -- source and destination addresses for this iteration
  have hsrc8 : s.getReg .x30 + signExtend12 0 = word (srcAddr p k i t) := by
    rw [inv.rcs]; exact BitVec.add_zero _
  have hdst8 : s.getReg .x31 + signExtend12 0 = word (dstAddr p k i t) := by
    rw [inv.rcd]; exact BitVec.add_zero _
  have loadOK : accessValid (s.getReg .x30 + signExtend12 0) 8 = true := by
    rw [hsrc8]; exact access_word (src_small hp1 hp hk hk1 hi ht) (src_aligned p k i t)
  have storeOK : accessValid (s.getReg .x31 + signExtend12 0) 8 = true := by
    rw [hdst8]; exact access_word (dst_small hp1 hp hk hk1 hi htOL) (dst_aligned p k i t)
  have pc0 : s.pc = BitVec.ofNat 64 (4096 + 4 * 7) := inv.pc.trans (by rw [if_pos ht])
  let s1 := execInstrBr s (.LD .x7 .x30 0)
  let s2 := execInstrBr s1 (.SD .x31 .x7 0)
  let s3 := execInstrBr s2 (.ADDI .x30 .x30 8)
  let s4 := execInstrBr s3 (.ADDI .x31 .x31 8)
  let s5 := execInstrBr s4 (.ADDI .x6 .x6 (-1))
  let next := execInstrBr s5 (.BNE .x6 .x0 (-20))
  have at1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 8) := by change s.pc + 4 = _; rw [pc0]; rfl
  have at2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 9) := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 10) := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 11) := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 12) := by change s4.pc + 4 = _; rw [at4]; rfl
  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 7 (.base (.LD .x7 .x30 0)) (by decide) pc0 rfl)
    · change regions.permits image (s.getReg .x30 + signExtend12 0).toNat 8 false = true
      rw [hsrc8]
      have : (word (srcAddr p k i t)).toNat = srcAddr p k i t :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by have := src_small hp1 hp hk hk1 hi ht; omega))
      rw [this]
      have hin := (src_in hk1 hi ht)
      simp only [regions, hregions, MemoryRegions.permits, dimensionRegions, regionContains]
      have : decide (DIMENSION_INPUT_BASE ≤ srcAddr p k i t ∧
          srcAddr p k i t + 8 ≤ DIMENSION_INPUT_BASE + inputBytes p k) = true := by
        rw [decide_eq_true_eq]; exact hin
      rw [this]; rfl
    · change (if accessValid (s.getReg .x30 + signExtend12 0) 8 then some s1 else none) = some s1
      rw [loadOK]; rfl
  have store : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 8 (.base (.SD .x31 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x31 + signExtend12 0).toNat 8 true = true
      have hx31 : s1.getReg .x31 = s.getReg .x31 := by
        dsimp only [s1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC]
      rw [hx31, hdst8]
      have : (word (dstAddr p k i t)).toNat = dstAddr p k i t :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by have := dst_small hp1 hp hk hk1 hi htOL; omega))
      rw [this]
      have hd := (dst_in hi htOL)
      simp only [regions, hregions, MemoryRegions.permits, dimensionRegions, regionContains]
      have hpermit : decide (riscvDimensionOutputBase p k ≤ dstAddr p k i t ∧
          dstAddr p k i t + 8 ≤ riscvDimensionOutputBase p k + outputBytes p k gammaNum gammaDen) = true := by
        rw [decide_eq_true_eq]; exact hd
      rw [hpermit]; simp
    · change (if accessValid (s1.getReg .x31 + signExtend12 0) 8 then some s2 else none) = some s2
      have hx31 : s1.getReg .x31 = s.getReg .x31 := by
        dsimp only [s1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC]
      rw [hx31, storeOK]; rfl
  have advSrc : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 9 (.base (.ADDI .x30 .x30 8)) (by decide) at2 rfl) rfl rfl
  have advDst : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 10 (.base (.ADDI .x31 .x31 8)) (by decide) at3 rfl) rfl rfl
  have countDown : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 11 (.base (.ADDI .x6 .x6 (-1))) (by decide) at4 rfl) rfl rfl
  have branch : GuardedRuns regions image s5 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 12 (.base (.BNE .x6 .x0 (-20))) (by decide) at5 rfl) rfl rfl
  refine ⟨next, load.thenDo store |>.thenDo advSrc |>.thenDo advDst |>.thenDo countDown
    |>.thenDo branch, ?_⟩
  -- BNE changes only the program counter.
  have nextRegs : ∀ r, next.getReg r = s5.getReg r := by
    intro r; dsimp only [next, execInstrBr]; split <;> simp [MachineState.getReg, MachineState.setPC]
  -- the limb loaded this iteration
  have hx7 : next.getReg .x7 = signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) t := by
    rw [nextRegs]
    show s.getMem (s.getReg .x30 + signExtend12 0) = _
    rw [hsrc8]; exact inv.hin i t hi ht
  -- decremented copy counter
  have counter : s5.getReg .x6 = word (inputLimbs p - (t + 1)) := by
    show s.getReg .x6 + signExtend12 (-1) = _
    rw [inv.rctr, decrement ht]
  -- resulting program counter
  have nextPC : next.pc = BitVec.ofNat 64 (if t + 1 < inputLimbs p then 4124 else 4148) := by
    by_cases more : t + 1 < inputLimbs p
    · have ne : word (inputLimbs p - (t + 1)) ≠ (0#64 : Word) :=
        encoded_ne (by have := hil2; omega) (by decide) (by omega)
      rw [if_pos more]
      simp [next, execInstrBr, counter, ne, MachineState.setPC, at5,
        show s5.getReg .x0 = 0 from rfl, signExtend13]
    · have done : inputLimbs p - (t + 1) = 0 := by omega
      rw [if_neg more]
      simp [next, execInstrBr, counter, done, MachineState.setPC, at5,
        show s5.getReg .x0 = 0 from rfl, word]
  -- memory after the store
  have hmem_s2 : ∀ a : Word, next.getMem a = s2.getMem a := by
    intro a; dsimp only [next, s5, s4, s3, execInstrBr]
    split <;> simp [MachineState.getMem, MachineState.setReg, MachineState.setPC]
  have hs1x31 : s1.getReg .x31 = s.getReg .x31 := by
    dsimp only [s1, execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC]
  have hs1x7 : s1.getReg .x7 = signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) t := by
    show s.getMem (s.getReg .x30 + signExtend12 0) = _
    rw [hsrc8]; exact inv.hin i t hi ht
  have hs1mem : ∀ a, s1.getMem a = s.getMem a := by
    intro a; dsimp only [s1, execInstrBr]; simp [MachineState.getMem, MachineState.setReg, MachineState.setPC]
  have nextMem : ∀ a : Word, next.getMem a =
      if a = word (dstAddr p k i t) then signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) t else s.getMem a := by
    intro a
    rw [hmem_s2]
    show (s1.setMem (s1.getReg .x31 + signExtend12 0) (s1.getReg .x7)).getMem a = _
    rw [readMem_writeMem, hs1x31, hs1x7, hs1mem]
    have : s.getReg .x31 + signExtend12 0 = word (dstAddr p k i t) := hdst8
    rw [this]
  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact inv.rIL
  · rw [nextRegs]; exact inv.rOL
  · rw [nextRegs]; exact inv.rsub
  · rw [nextRegs]; exact inv.rstride
  · rw [nextRegs]; exact inv.rcoord
  · rw [nextRegs]; exact inv.rentry
  · rw [nextRegs]; change s.getReg .x30 + word 8 = _
    rw [inv.rcs, ← BitVec.ofNat_add]; apply congrArg word; rw [srcAddr_succ]
  · rw [nextRegs]; change s.getReg .x31 + word 8 = _
    rw [inv.rcd, ← BitVec.ofNat_add]; apply congrArg word; rw [dstAddr_succ]
  · rw [nextRegs]; exact counter
  · intro _; rw [hx7, Nat.add_sub_cancel]
  · intro i' l' hi' hl'; rw [nextMem]
    have hne : word (srcAddr p k i' l') ≠ word (dstAddr p k i t) :=
      encoded_ne (by have := src_small hp1 hp hk hk1 hi' hl'; omega)
        (by have := dst_small hp1 hp hk hk1 hi htOL; omega)
        (Nat.ne_of_lt (src_lt_dst hk1 hi' hl' hi htOL))
    rw [if_neg hne]; exact inv.hin i' l' hi' hl'
  · intro i' j' hi' hj' hcond
    rw [nextMem]
    by_cases heq : i' = i ∧ j' = t
    · obtain ⟨rfl, rfl⟩ := heq
      rw [if_pos rfl]
    · have hcond' : i' < i ∨ (i' = i ∧ j' < t) := by
        rcases hcond with h | ⟨rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨rfl, by omega⟩
      have hne : word (dstAddr p k i' j') ≠ word (dstAddr p k i t) :=
        encoded_ne (by have := dst_small hp1 hp hk hk1 hi' hj'; omega)
          (by have := dst_small hp1 hp hk hk1 hi htOL; omega)
          (Nat.ne_of_lt (dst_lt_cur hj' hcond'))
      rw [if_neg hne]; exact inv.hout i' j' hi' hj' hcond'

/-- Run the whole copy loop: from `t = 0` to `t = inputLimbs p`. -/
private theorem copy_loop {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {i : Nat} {hi : i < k} {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (inv : CopyInv p k basis S pos i 0 hi s) (t : Nat) (ht : t ≤ inputLimbs p) :
    ∃ fin, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s fin (6 * t) (6 * t) ∧
      CopyInv p k basis S pos i t hi fin := by
  induction t with
  | zero => exact ⟨s, GuardedRuns.zero _ _ _, inv⟩
  | succ t ih =>
    obtain ⟨mid, prev, invmid⟩ := ih (by omega)
    obtain ⟨fin, step, invfin⟩ := copy_step hp1 hp hk (by omega) invmid
    exact ⟨fin, by simpa only [Nat.mul_succ] using prev.thenDo step, invfin⟩

/-! ### Fill loop (indices 15–18): sign-extend the remaining output limbs. -/

/-- Invariant at the top of the fill loop: `u` sign-extension limbs already written,
so output limbs `0 … inputLimbs p + u - 1` of coordinate `i` are correct. -/
private structure FillInv (p k : Nat) (basis : Basis k) (S : Nat) (pos : 0 < k)
    (i u : Nat) (hi : i < k) (s : State) : Prop where
  pc : s.pc = BitVec.ofNat 64
    (if u < outputLimbs p gammaNum gammaDen - inputLimbs p then 4156 else 4172)
  hx9 : ∀ l, inputLimbs p ≤ l → s.getReg .x9 = signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) l
  rIL : s.getReg .x13 = word (inputLimbs p)
  rOL : s.getReg .x14 = word (outputLimbs p gammaNum gammaDen)
  rsub : s.getReg .x18 = word (outputLimbs p gammaNum gammaDen - inputLimbs p)
  rstride : s.getReg .x28 = word (8 * inputLimbs p * k)
  rcoord : s.getReg .x12 = word (k - i)
  rentry : s.getReg .x10 = word (srcAddr p k i 0)
  rcd : s.getReg .x31 = word (dstAddr p k i (inputLimbs p + u))
  rctr : s.getReg .x8 = word (outputLimbs p gammaNum gammaDen - inputLimbs p - u)
  hin : ∀ i' l', (hi' : i' < k) → l' < inputLimbs p →
    s.getMem (word (srcAddr p k i' l')) = signedLimb (basis ⟨i', hi'⟩ ⟨0, pos⟩) l'
  hout : ∀ i' j', (hi' : i' < k) → j' < outputLimbs p gammaNum gammaDen →
    (i' < i ∨ (i' = i ∧ j' < inputLimbs p + u)) →
    s.getMem (word (dstAddr p k i' j')) = signedLimb (basis ⟨i', hi'⟩ ⟨0, pos⟩) j'

/-- One fill-loop iteration sign-extends output limb `inputLimbs p + u` and advances. -/
private theorem fill_step {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {i u : Nat} {hi : i < k} {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (hu : u < outputLimbs p gammaNum gammaDen - inputLimbs p)
    (inv : FillInv p k basis S pos i u hi s) :
    ∃ next, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s next 4 4 ∧
      FillInv p k basis S pos i (u + 1) hi next := by
  set regions := dimensionRegions p k image S gammaNum gammaDen with hregions
  have hk1 : 1 ≤ k := pos
  have hol3 : outputLimbs p gammaNum gammaDen ≤ 3 := (limbBounds hp1 hp).2.2.2
  have hil1 : 1 ≤ inputLimbs p := (limbBounds hp1 hp).1
  set j := inputLimbs p + u with hj
  have hjOL : j < outputLimbs p gammaNum gammaDen := by rw [hj]; omega
  have hdst8 : s.getReg .x31 + signExtend12 0 = word (dstAddr p k i j) := by
    rw [inv.rcd]; exact BitVec.add_zero _
  have storeOK : accessValid (s.getReg .x31 + signExtend12 0) 8 = true := by
    rw [hdst8]; exact access_word (dst_small hp1 hp hk hk1 hi hjOL) (dst_aligned p k i j)
  have pc0 : s.pc = BitVec.ofNat 64 (4096 + 4 * 15) := inv.pc.trans (by rw [if_pos hu])
  let s1 := execInstrBr s (.SD .x31 .x9 0)
  let s2 := execInstrBr s1 (.ADDI .x31 .x31 8)
  let s3 := execInstrBr s2 (.ADDI .x8 .x8 (-1))
  let next := execInstrBr s3 (.BNE .x8 .x0 (-12))
  have at1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 16) := by change s.pc + 4 = _; rw [pc0]; rfl
  have at2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 17) := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 18) := by change s2.pc + 4 = _; rw [at2]; rfl
  have store : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 15 (.base (.SD .x31 .x9 0)) (by decide) pc0 rfl)
    · change regions.permits image (s.getReg .x31 + signExtend12 0).toNat 8 true = true
      rw [hdst8]
      have : (word (dstAddr p k i j)).toNat = dstAddr p k i j :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by have := dst_small hp1 hp hk hk1 hi hjOL; omega))
      rw [this]
      have hd := (dst_in hi hjOL)
      simp only [regions, hregions, MemoryRegions.permits, dimensionRegions, regionContains]
      have hpermit : decide (riscvDimensionOutputBase p k ≤ dstAddr p k i j ∧
          dstAddr p k i j + 8 ≤ riscvDimensionOutputBase p k + outputBytes p k gammaNum gammaDen) = true := by
        rw [decide_eq_true_eq]; exact hd
      rw [hpermit]; simp
    · change (if accessValid (s.getReg .x31 + signExtend12 0) 8 then some s1 else none) = some s1
      rw [storeOK]; rfl
  have advDst : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 16 (.base (.ADDI .x31 .x31 8)) (by decide) at1 rfl) rfl rfl
  have countDown : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 17 (.base (.ADDI .x8 .x8 (-1))) (by decide) at2 rfl) rfl rfl
  have branch : GuardedRuns regions image s3 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 18 (.base (.BNE .x8 .x0 (-12))) (by decide) at3 rfl) rfl rfl
  refine ⟨next, store.thenDo advDst |>.thenDo countDown |>.thenDo branch, ?_⟩
  -- BNE changes only the program counter.
  have nextRegs : ∀ r, next.getReg r = s3.getReg r := by
    intro r; dsimp only [next, execInstrBr]; split <;> simp [MachineState.getReg, MachineState.setPC]
  -- the stored sign word
  have hstored : s.getReg .x9 = signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) j := inv.hx9 j (by rw [hj]; omega)
  -- decremented fill counter
  have counter : s3.getReg .x8 = word (outputLimbs p gammaNum gammaDen - inputLimbs p - (u + 1)) := by
    show s.getReg .x8 + signExtend12 (-1) = _
    rw [inv.rctr, decrement hu]
  -- resulting program counter
  have nextPC : next.pc = BitVec.ofNat 64
      (if u + 1 < outputLimbs p gammaNum gammaDen - inputLimbs p then 4156 else 4172) := by
    by_cases more : u + 1 < outputLimbs p gammaNum gammaDen - inputLimbs p
    · have ne : word (outputLimbs p gammaNum gammaDen - inputLimbs p - (u + 1)) ≠ (0#64 : Word) :=
        encoded_ne (by omega) (by decide) (by omega)
      rw [if_pos more]
      simp [next, execInstrBr, counter, ne, MachineState.setPC, at3,
        show s3.getReg .x0 = 0 from rfl, signExtend13]
    · have done : outputLimbs p gammaNum gammaDen - inputLimbs p - (u + 1) = 0 := by omega
      rw [if_neg more]
      simp [next, execInstrBr, counter, done, MachineState.setPC, at3,
        show s3.getReg .x0 = 0 from rfl, word]
  -- memory after the store
  have hmem_s1 : ∀ a : Word, next.getMem a = s1.getMem a := by
    intro a; dsimp only [next, s3, s2, execInstrBr]
    split <;> simp [MachineState.getMem, MachineState.setReg, MachineState.setPC]
  have nextMem : ∀ a : Word, next.getMem a =
      if a = word (dstAddr p k i j) then signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) j else s.getMem a := by
    intro a
    rw [hmem_s1]
    show (s.setMem (s.getReg .x31 + signExtend12 0) (s.getReg .x9)).getMem a = _
    rw [readMem_writeMem, hdst8, hstored]
  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl; rw [nextRegs]; exact inv.hx9 l hl
  · rw [nextRegs]; exact inv.rIL
  · rw [nextRegs]; exact inv.rOL
  · rw [nextRegs]; exact inv.rsub
  · rw [nextRegs]; exact inv.rstride
  · rw [nextRegs]; exact inv.rcoord
  · rw [nextRegs]; exact inv.rentry
  · rw [nextRegs]; change s.getReg .x31 + word 8 = _
    rw [inv.rcd, ← BitVec.ofNat_add]; apply congrArg word
    rw [show inputLimbs p + (u + 1) = j + 1 from by rw [hj]; omega, dstAddr_succ]
  · rw [nextRegs]; exact counter
  · intro i' l' hi' hl'; rw [nextMem]
    have hne : word (srcAddr p k i' l') ≠ word (dstAddr p k i j) :=
      encoded_ne (by have := src_small hp1 hp hk hk1 hi' hl'; omega)
        (by have := dst_small hp1 hp hk hk1 hi hjOL; omega)
        (Nat.ne_of_lt (src_lt_dst hk1 hi' hl' hi hjOL))
    rw [if_neg hne]; exact inv.hin i' l' hi' hl'
  · intro i' j' hi' hj' hcond
    rw [nextMem]
    by_cases heq : i' = i ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := heq
      rw [if_pos rfl]
    · have hcond' : i' < i ∨ (i' = i ∧ j' < inputLimbs p + u) := by
        rcases hcond with h | ⟨rfl, h⟩
        · exact Or.inl h
        · refine Or.inr ⟨rfl, ?_⟩
          rcases Nat.lt_or_ge j' (inputLimbs p + u) with h' | h'
          · exact h'
          · exact absurd (by rw [hj]; omega : j' = j) (fun e => heq ⟨rfl, e⟩)
      have hne : word (dstAddr p k i' j') ≠ word (dstAddr p k i j) :=
        encoded_ne (by have := dst_small hp1 hp hk hk1 hi' hj'; omega)
          (by have := dst_small hp1 hp hk hk1 hi hjOL; omega)
          (Nat.ne_of_lt (dst_lt_cur hj' hcond'))
      rw [if_neg hne]; exact inv.hout i' j' hi' hj' hcond'

/-- Run the whole fill loop: from `u = 0` to `u = outputLimbs - inputLimbs`. -/
private theorem fill_loop {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {i : Nat} {hi : i < k} {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (inv : FillInv p k basis S pos i 0 hi s) (u : Nat)
    (hu : u ≤ outputLimbs p gammaNum gammaDen - inputLimbs p) :
    ∃ fin, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s fin (4 * u) (4 * u) ∧
      FillInv p k basis S pos i u hi fin := by
  induction u with
  | zero => exact ⟨s, GuardedRuns.zero _ _ _, inv⟩
  | succ u ih =>
    obtain ⟨mid, prev, invmid⟩ := ih (by omega)
    obtain ⟨fin, step, invfin⟩ := fill_step hp1 hp hk (by omega) invmid
    exact ⟨fin, by simpa only [Nat.mul_succ] using prev.thenDo step, invfin⟩

/-! ### Outer loop over coordinates. -/

/-- Invariant at the top of the per-coordinate outer loop: coordinates `0 … i-1`
of the output are fully written. -/
private structure AtCoord (p k : Nat) (basis : Basis k) (S : Nat) (pos : 0 < k)
    (i : Nat) (s : State) : Prop where
  pc : s.pc = BitVec.ofNat 64 (if i < k then 4116 else 4184)
  rIL : s.getReg .x13 = word (inputLimbs p)
  rOL : s.getReg .x14 = word (outputLimbs p gammaNum gammaDen)
  rsub : s.getReg .x18 = word (outputLimbs p gammaNum gammaDen - inputLimbs p)
  rstride : s.getReg .x28 = word (8 * inputLimbs p * k)
  rcoord : s.getReg .x12 = word (k - i)
  rentry : s.getReg .x10 = word (srcAddr p k i 0)
  rcd : s.getReg .x31 = word (dstAddr p k i 0)
  hin : ∀ i' l', (hi' : i' < k) → l' < inputLimbs p →
    s.getMem (word (srcAddr p k i' l')) = signedLimb (basis ⟨i', hi'⟩ ⟨0, pos⟩) l'
  hout : ∀ i' j', (hi' : i' < k) → j' < outputLimbs p gammaNum gammaDen → i' < i →
    s.getMem (word (dstAddr p k i' j')) = signedLimb (basis ⟨i', hi'⟩ ⟨0, pos⟩) j'

/-- Preamble of a coordinate (indices 5–6): set the copy source and counter. -/
private theorem enter_copy {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {i : Nat} (hi : i < k) {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (inv : AtCoord p k basis S pos i s) :
    ∃ next, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s next 2 2 ∧
      CopyInv p k basis S pos i 0 hi next := by
  have hil1 : 1 ≤ inputLimbs p := (limbBounds hp1 hp).1
  have pc0 : s.pc = BitVec.ofNat 64 (4096 + 4 * 5) := inv.pc.trans (by rw [if_pos hi])
  let s1 := execInstrBr s (.ADD .x30 .x10 .x0)
  let next := execInstrBr s1 (.ADD .x6 .x13 .x0)
  have at1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 6) := by change s.pc + 4 = _; rw [pc0]; rfl
  have step1 : GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 5 (.base (.ADD .x30 .x10 .x0)) (by decide) pc0 rfl) rfl rfl
  have step2 : GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s1 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 6 (.base (.ADD .x6 .x13 .x0)) (by decide) at1 rfl) rfl rfl
  refine ⟨next, step1.thenDo step2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [if_pos (show 0 < inputLimbs p by omega)]; show s1.pc + 4 = _; rw [at1]; rfl
  · exact inv.rIL
  · exact inv.rOL
  · exact inv.rsub
  · exact inv.rstride
  · exact inv.rcoord
  · exact inv.rentry
  · show s.getReg .x10 + s.getReg .x0 = word (srcAddr p k i 0)
    rw [inv.rentry]; exact BitVec.add_zero _
  · exact inv.rcd
  · rw [Nat.sub_zero]
    show s.getReg .x13 + s.getReg .x0 = word (inputLimbs p)
    rw [inv.rIL]; exact BitVec.add_zero _
  · intro h; exact absurd h (by omega)
  · exact inv.hin
  · intro i' j' hi' hj' hcond
    rcases hcond with h | ⟨_, h⟩
    · exact inv.hout i' j' hi' hj' h
    · exact absurd h (by omega)

/-- Sign bridge (indices 13–14): broadcast the sign word and set the fill counter. -/
private theorem enter_fill {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {i : Nat} {hi : i < k} {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (hfit : EntriesFit (riscvDimensionEntryBits p) basis)
    (inv : CopyInv p k basis S pos i (inputLimbs p) hi s) :
    ∃ next, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s next 2 2 ∧
      FillInv p k basis S pos i 0 hi next := by
  have hil1 : 1 ≤ inputLimbs p := (limbBounds hp1 hp).1
  have hsub1 : 1 ≤ outputLimbs p gammaNum gammaDen - inputLimbs p := by
    have := (limbBounds hp1 hp).2.2.1; omega
  -- basis entry sign-extension bounds
  have hb : (basis ⟨i, hi⟩ ⟨0, pos⟩).natAbs < 2 ^ riscvDimensionEntryBits p := hfit ⟨i, hi⟩ ⟨0, pos⟩
  have habs : |basis ⟨i, hi⟩ ⟨0, pos⟩| < (2 : Int) ^ riscvDimensionEntryBits p := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hb
  have hpow : (2 : Int) ^ riscvDimensionEntryBits p ≤ (2 : Int) ^ (64 * inputLimbs p - 1) := by
    apply pow_le_pow_right₀ (by norm_num)
    have := entrySignBound hp1 hp; omega
  have hlo : -(2 : Int) ^ (64 * inputLimbs p - 1) ≤ basis ⟨i, hi⟩ ⟨0, pos⟩ := by
    have := (abs_lt.mp habs).1; linarith
  have hhi : basis ⟨i, hi⟩ ⟨0, pos⟩ < (2 : Int) ^ (64 * inputLimbs p - 1) := by
    have := (abs_lt.mp habs).2; linarith
  have pc0 : s.pc = BitVec.ofNat 64 (4096 + 4 * 13) :=
    inv.pc.trans (by rw [if_neg (by omega)])
  let s1 := execInstrBr s (.SRAI .x9 .x7 63)
  let next := execInstrBr s1 (.ADD .x8 .x18 .x0)
  have at1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 14) := by change s.pc + 4 = _; rw [pc0]; rfl
  have step1 : GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 13 (.base (.SRAI .x9 .x7 63)) (by decide) pc0 rfl) rfl rfl
  have step2 : GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s1 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 14 (.base (.ADD .x8 .x18 .x0)) (by decide) at1 rfl) rfl rfl
  refine ⟨next, step1.thenDo step2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [if_pos (by omega)]; show s1.pc + 4 = _; rw [at1]; rfl
  · intro l hl
    show BitVec.sshiftRight (s.getReg .x7) 63 = signedLimb (basis ⟨i, hi⟩ ⟨0, pos⟩) l
    rw [inv.rtop hil1]; exact signExtend_fill hil1 hlo hhi hl
  · exact inv.rIL
  · exact inv.rOL
  · exact inv.rsub
  · exact inv.rstride
  · exact inv.rcoord
  · exact inv.rentry
  · exact inv.rcd
  · rw [Nat.sub_zero]
    show s.getReg .x18 + s.getReg .x0 = word (outputLimbs p gammaNum gammaDen - inputLimbs p)
    rw [inv.rsub]; exact BitVec.add_zero _
  · exact inv.hin
  · intro i' j' hi' hj' hcond
    rcases hcond with h | ⟨e, h⟩
    · exact inv.hout i' j' hi' hj' (Or.inl h)
    · exact inv.hout i' j' hi' hj' (Or.inr ⟨e, by omega⟩)

/-- Closing a coordinate (indices 19–21): advance the entry pointer, decrement the
coordinate counter and branch back. -/
private theorem finish_coord {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {i : Nat} (hi : i < k) {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (inv : FillInv p k basis S pos i (outputLimbs p gammaNum gammaDen - inputLimbs p) hi s) :
    ∃ next, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s next 3 3 ∧
      AtCoord p k basis S pos (i + 1) next := by
  have hILOL : inputLimbs p ≤ outputLimbs p gammaNum gammaDen := by
    have := (limbBounds hp1 hp).2.2.1; omega
  have pc0 : s.pc = BitVec.ofNat 64 (4096 + 4 * 19) :=
    inv.pc.trans (by rw [if_neg (by omega)])
  let s1 := execInstrBr s (.ADD .x10 .x10 .x28)
  let s2 := execInstrBr s1 (.ADDI .x12 .x12 (-1))
  let next := execInstrBr s2 (.BNE .x12 .x0 (-64))
  have at1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 20) := by change s.pc + 4 = _; rw [pc0]; rfl
  have at2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 21) := by change s1.pc + 4 = _; rw [at1]; rfl
  have step1 : GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 19 (.base (.ADD .x10 .x10 .x28)) (by decide) pc0 rfl) rfl rfl
  have step2 : GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 20 (.base (.ADDI .x12 .x12 (-1))) (by decide) at1 rfl) rfl rfl
  have step3 : GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s2 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 21 (.base (.BNE .x12 .x0 (-64))) (by decide) at2 rfl) rfl rfl
  have nextRegs : ∀ r, next.getReg r = s2.getReg r := by
    intro r; dsimp only [next, execInstrBr]; split <;> simp [MachineState.getReg, MachineState.setPC]
  have counter : s2.getReg .x12 = word (k - (i + 1)) := by
    show s.getReg .x12 + signExtend12 (-1) = _
    rw [inv.rcoord, decrement hi]
  have nextPC : next.pc = BitVec.ofNat 64 (if i + 1 < k then 4116 else 4184) := by
    by_cases more : i + 1 < k
    · have ne : word (k - (i + 1)) ≠ (0#64 : Word) := encoded_ne (by omega) (by decide) (by omega)
      rw [if_pos more]
      simp [next, execInstrBr, counter, ne, MachineState.setPC, at2,
        show s2.getReg .x0 = 0 from rfl, signExtend13]
    · have done : k - (i + 1) = 0 := by omega
      rw [if_neg more]
      simp [next, execInstrBr, counter, done, MachineState.setPC, at2,
        show s2.getReg .x0 = 0 from rfl, word]
  have hmem : ∀ a : Word, next.getMem a = s.getMem a := by
    intro a; dsimp only [next, s2, s1, execInstrBr]
    split <;> simp [MachineState.getMem, MachineState.setReg, MachineState.setPC]
  refine ⟨next, step1.thenDo step2 |>.thenDo step3, nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact inv.rIL
  · rw [nextRegs]; exact inv.rOL
  · rw [nextRegs]; exact inv.rsub
  · rw [nextRegs]; exact inv.rstride
  · rw [nextRegs]; exact counter
  · rw [nextRegs]; show s.getReg .x10 + s.getReg .x28 = word (srcAddr p k (i + 1) 0)
    rw [inv.rentry, inv.rstride, ← BitVec.ofNat_add]; apply congrArg word; exact srcAddr_stride p k i
  · rw [nextRegs]; show s.getReg .x31 = word (dstAddr p k (i + 1) 0)
    rw [inv.rcd]; apply congrArg word
    unfold dstAddr
    rw [show inputLimbs p + (outputLimbs p gammaNum gammaDen - inputLimbs p)
        = outputLimbs p gammaNum gammaDen from by omega]
    ring
  · intro i' l' hi' hl'; rw [hmem]; exact inv.hin i' l' hi' hl'
  · intro i' j' hi' hj' hlt
    rw [hmem]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact inv.hout i' j' hi' hj' (Or.inl h)
    · subst h; exact inv.hout i' j' hi' hj' (Or.inr ⟨rfl, by omega⟩)

/-- Instructions (equivalently single-cycle cost) spent on one coordinate. -/
def coordCost (p : Nat) : Nat :=
  2 + 6 * inputLimbs p + 2 + 4 * (outputLimbs p gammaNum gammaDen - inputLimbs p) + 3

/-- A coordinate costs at most 23 cycles (two input limbs, three output limbs). -/
theorem coordCost_bound {p : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 256) : coordCost p ≤ 23 := by
  unfold coordCost
  have h1 := (limbBounds hp1 hp).1
  have h2 := (limbBounds hp1 hp).2.1
  have h3 := (limbBounds hp1 hp).2.2.1
  have h4 := (limbBounds hp1 hp).2.2.2
  omega

/-- One full coordinate: preamble, copy loop, sign bridge, fill loop, loop tail. -/
private theorem coord_step {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {i : Nat} (hi : i < k) {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (hfit : EntriesFit (riscvDimensionEntryBits p) basis)
    (inv : AtCoord p k basis S pos i s) :
    ∃ next, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s next
        (coordCost p) (coordCost p) ∧ AtCoord p k basis S pos (i + 1) next := by
  obtain ⟨sa, g1, ic⟩ := enter_copy hi hp1 hp hk inv
  obtain ⟨sb, g2, ic2⟩ := copy_loop hp1 hp hk ic (inputLimbs p) le_rfl
  obtain ⟨sc, g3, if0⟩ := enter_fill hp1 hp hk hfit ic2
  obtain ⟨sd, g4, if1⟩ := fill_loop hp1 hp hk if0 (outputLimbs p gammaNum gammaDen - inputLimbs p) le_rfl
  obtain ⟨se, g5, ac⟩ := finish_coord hi hp1 hp hk if1
  refine ⟨se, ?_, ac⟩
  unfold coordCost
  exact g1.thenDo g2 |>.thenDo g3 |>.thenDo g4 |>.thenDo g5

/-! ### Preamble arithmetic helpers. -/

private theorem word_mul {a b : Nat} (h : a * b < 2 ^ 64) : word a * word b = word (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp [word, BitVec.toNat_mul, Nat.mod_eq_of_lt h, Nat.mul_mod, Nat.mod_mod_of_dvd]
private theorem word_shiftLeft3 {m : Nat} (h : m * 8 < 2 ^ 64) :
    word m <<< (3 : Nat) = word (m * 8) := by
  apply BitVec.eq_of_toNat_eq
  simp [word, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt h]; omega
private theorem word_sub {o l : Nat} (hle : l ≤ o) (h : o < 2 ^ 64) :
    word o - word l = word (o - l) := by
  apply BitVec.eq_of_toNat_eq
  simp [word, BitVec.toNat_sub]; omega

/-- Run the outer loop over coordinates `0 … i`. -/
private theorem coords {p k : Nat} {basis : Basis k} {S : Nat} {pos : 0 < k}
    {s : State} (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (hfit : EntriesFit (riscvDimensionEntryBits p) basis)
    (inv : AtCoord p k basis S pos 0 s) (i : Nat) (hik : i ≤ k) :
    ∃ next, GuardedRuns (dimensionRegions p k image S gammaNum gammaDen) image s next
        (i * coordCost p) (i * coordCost p) ∧ AtCoord p k basis S pos i next := by
  induction i with
  | zero =>
    refine ⟨s, ?_, inv⟩
    simpa only [Nat.zero_mul] using
      GuardedRuns.zero (dimensionRegions p k image S gammaNum gammaDen) image s
  | succ i ih =>
    obtain ⟨mid, g, am⟩ := ih (by omega)
    obtain ⟨next, g2, an⟩ := coord_step (by omega) hp1 hp hk hfit am
    exact ⟨next, by simpa only [Nat.succ_mul] using g.thenDo g2, an⟩

/-! ### Full program execution. -/

private theorem execute_copy {p k : Nat} {basis : Basis k} (pos : 0 < k)
    (hp1 : 1 ≤ p) (hp : p ≤ 256) (hk : k ≤ 256)
    (hfit : EntriesFit (riscvDimensionEntryBits p) basis)
    (S W : Nat) (s : State)
    (enough : 9 + k * coordCost p ≤ W)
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
      result.cycles = 9 + k * coordCost p := by
  set regions := dimensionRegions p k image S gammaNum gammaDen with hregions
  have hil2 : inputLimbs p ≤ 2 := (limbBounds hp1 hp).2.1
  have hol3 : outputLimbs p gammaNum gammaDen ≤ 3 := (limbBounds hp1 hp).2.2.2
  have hILOL : inputLimbs p ≤ outputLimbs p gammaNum gammaDen := by
    have := (limbBounds hp1 hp).2.2.1; omega
  have hmk : inputLimbs p * k ≤ 512 := Nat.mul_le_mul hil2 hk
  -- preamble instructions (indices 0–4)
  let s0 := execInstrBr s (.MUL .x28 .x13 .x12)
  let s1 := execInstrBr s0 (.SLLI .x28 .x28 3)
  let s2 := execInstrBr s1 (.ADDI .x10 .x10 8)
  let s3 := execInstrBr s2 (.SUB .x18 .x14 .x13)
  let s4 := execInstrBr s3 (.ADD .x31 .x11 .x0)
  have p0 : s.pc = BitVec.ofNat 64 (4096 + 4 * 0) := by rw [hpc]
  have a0 : s0.pc = BitVec.ofNat 64 (4096 + 4 * 1) := by change s.pc + 4 = _; rw [hpc]; rfl
  have a1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 2) := by change s0.pc + 4 = _; rw [a0]; rfl
  have a2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 3) := by change s1.pc + 4 = _; rw [a1]; rfl
  have a3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 4) := by change s2.pc + 4 = _; rw [a2]; rfl
  have a4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 5) := by change s3.pc + 4 = _; rw [a3]; rfl
  have gMul : GuardedRuns regions image s s0 1 2 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.MUL .x28 .x13 .x12)) (by decide) p0 rfl) rfl rfl
  have gSlli : GuardedRuns regions image s0 s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s0 1 (.base (.SLLI .x28 .x28 3)) (by decide) a0 rfl) rfl rfl
  have gAddi : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 2 (.base (.ADDI .x10 .x10 8)) (by decide) a1 rfl) rfl rfl
  have gSub : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 3 (.base (.SUB .x18 .x14 .x13)) (by decide) a2 rfl) rfl rfl
  have gAdd : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 4 (.base (.ADD .x31 .x11 .x0)) (by decide) a3 rfl) rfl rfl
  have hmemEq : ∀ a : Word, s4.getMem a = s.getMem a := by
    intro a; dsimp only [s4, s3, s2, s1, s0, execInstrBr]
    simp [MachineState.getMem, MachineState.setReg, MachineState.setPC]
  -- establish the coordinate-loop entry invariant
  have atZero : AtCoord p k basis S pos 0 s4 := by
    refine ⟨?_, rx13, rx14, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_pos pos]; exact a4
    · show s.getReg .x14 - s.getReg .x13 = word (outputLimbs p gammaNum gammaDen - inputLimbs p)
      rw [rx14, rx13]; exact word_sub hILOL (by omega)
    · show (s.getReg .x13 * s.getReg .x12) <<< (3 : Nat) = word (8 * inputLimbs p * k)
      rw [rx13, rx12, word_mul (by omega), word_shiftLeft3 (by omega)]
      congr 1; ring
    · rw [Nat.sub_zero]; exact rx12
    · show s.getReg .x10 + word 8 = word (srcAddr p k 0 0)
      rw [rx10, ← BitVec.ofNat_add]; apply congrArg word; unfold srcAddr; ring
    · show s.getReg .x11 + s.getReg .x0 = word (dstAddr p k 0 0)
      rw [show dstAddr p k 0 0 = riscvDimensionOutputBase p k from by unfold dstAddr; ring, rx11]
      exact BitVec.add_zero _
    · intro i' l' hi' hl'; rw [hmemEq]; exact hmem i' l' hi' hl'
    · intro i' j' hi' hj' h; exact absurd h (by omega)
  obtain ⟨sfin, loops, atK⟩ := coords hp1 hp hk hfit atZero k le_rfl
  have afterLoops : sfin.pc = BitVec.ofNat 64 4184 := by
    have := atK.pc; rwa [if_neg (by omega)] at this
  -- tail instructions (indices 22–23) then ECALL
  let t1 := execInstrBr sfin (.ADDI .x5 .x0 1)
  let t2 := execInstrBr t1 (.ADDI .x10 .x0 0)
  have b1 : t1.pc = BitVec.ofNat 64 (4096 + 4 * 23) := by
    change sfin.pc + 4 = _; rw [afterLoops]; rfl
  have b2 : t2.pc = BitVec.ofNat 64 (4096 + 4 * 24) := by change t1.pc + 4 = _; rw [b1]; rfl
  have gT1 : GuardedRuns regions image sfin t1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image sfin 22 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoops rfl) rfl rfl
  have gT2 : GuardedRuns regions image t1 t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t1 23 (.base (.ADDI .x10 .x0 0)) (by decide) b1 rfl) rfl rfl
  have body := gMul.thenDo gSlli |>.thenDo gAddi |>.thenDo gSub |>.thenDo gAdd
    |>.thenDo loops |>.thenDo gT1 |>.thenDo gT2
  have halted := body.halt_success
    (fetch_of_code image t2 24 (.base .ECALL) (by decide) b2 rfl) rfl rfl (W - 8 - k * coordCost p)
  have hmemT : ∀ a : Word, t2.getMem a = sfin.getMem a := by
    intro a; dsimp only [t2, t1, execInstrBr]
    simp [MachineState.getMem, MachineState.setReg, MachineState.setPC]
  dsimp only
  rw [show W = (1 + 1 + 1 + 1 + 1 + k * coordCost p + 1 + 1) + ((W - 8 - k * coordCost p) + 1)
      from by omega, halted]
  refine ⟨rfl, ?_, ?_⟩
  · intro i j hi hj; rw [hmemT]; exact atK.hout i j hi hj hi
  · dsimp only; omega

/-- `decodeSigned` only inspects the first `limbs` words. -/
private theorem decodeSigned_congr : ∀ (limbs : Nat) (f g : Nat → Word),
    (∀ j, j < limbs → f j = g j) → decodeSigned limbs f = decodeSigned limbs g
  | 0, _, _, _ => rfl
  | 1, f, g, h => by simp only [decodeSigned, h 0 (by omega)]
  | (k + 2), f, g, h => by
      simp only [decodeSigned]
      rw [h 0 (by omega),
        decodeSigned_congr (k + 1) (fun i => f (i + 1)) (fun i => g (i + 1))
          (fun j hj => h (j + 1) (by omega))]

/-- The submitted image solves the deterministic problem: it halts in success, emits
the first basis column, and never exceeds `9 + k · coordCost p` cycles. -/
theorem run {p k W : Nat} (basis : Basis k) (pos : 0 < k) (hkp : k ≤ p) (hp : p ≤ 256)
    (S : Nat) (enough : 9 + k * coordCost p ≤ W) (input : RiscvDimensionInput p basis) :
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
  refine ⟨succeeded, ?_, cyc.le.trans enough⟩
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
