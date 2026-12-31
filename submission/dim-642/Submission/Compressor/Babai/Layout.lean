import Submission.Compressor.Common.StepLib
import Submission.Compressor.Babai.Math

/-!
# Project 3: Babai Compression — RV64IM Memory Layout, State Invariant & Tier-1 Primitives (`Layout`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(base : Nat)`.

Provides:
1. **State Memory Layout (`BabaiState`):**
   - 32-byte header `(d, B, W, P=63)`
   - `d` metadata words (`8*d` bytes): `meta[k] = (m_k << 2) | (cent_k << 1) | mode_k`
   - Strict upper-triangular `int64` matrix `M[j, k]` (`k < j < d`, `8 * d*(d-1)/2` bytes)
   - Exact `stateBits d = 8 * (32 + 8*d + 8*(d*(d-1)/2))` (`133,376` b at `d=64`, `207,616` b at `d=80`).
2. **State & Bitstream Invariants:**
   - `StateValid s statePtr st` linking RV64IM memory to `Compressor.Babai.Babai2MParams d`.
   - `BitsWritten`, `PackedMemEq`, `memBits` linking `W` aligned 64-bit words in memory to
     `packBits B bs`, `unpackBits p`, and `bitVecToWords` (canonical zero-padding).
3. **Variable-Cost & Amortized Loop Induction (`loop_up_budget`, `loop_down_var`):**
   - Clean composition for `O(d^2 + B)` tight cycle bounds without `d * B` blowup.
4. **Verified Relocatable Tier-1 Primitives (Zero `DIVU`/`REMU`, Zero Callee-Saved Clobbers):**
   - `babaiMac63Code` (15 instrs, `13 * count + 5` cycles): native `MUL`+`MULH` 64×64→128 signed
     MAC loop + 3-instruction `P = 63` shift `(acc_hi << 1) | (acc_lo >>u 63)`, matching
     `babaiRoundSumOff M 63 off w k` identically via `rv64_mulh_mul_combine` + `int128_ediv_pow63`.
   - `zigzagCode` (3 instrs, 3 cycles) & `unzigzagCode` (4 instrs, 4 cycles): exact bijections
     matching `zigzag` / `unzigzag` across all `2^64` values of `BitVec 64`.
-/

namespace Compressor.Babai

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: ABI Preservation & Exact Memory Layout
-- =====================================================================

/-- All registers that must be preserved across RV64IM Babai subroutines:
`ra (x1)`, `sp (x2)`, `gp (x3)`, `tp (x4)`, `s0..s11 (x8, x9, x18..x27)`.
Every Babai routine touches ONLY caller-saved registers (`x5..x7, x10..x17, x28..x31`),
so zero stack memory is required. -/
def IsBabaiSaved (r : Reg) : Prop :=
  r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨
  r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨
  r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27

instance instDecIsBabaiSaved (r : Reg) : Decidable (IsBabaiSaved r) := by
  unfold IsBabaiSaved; infer_instance

theorem isBabaiSaved_of_isCalleeSaved {r : Reg} (h : IsCalleeSaved r) : IsBabaiSaved r := by
  unfold IsCalleeSaved at h
  unfold IsBabaiSaved
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- Strict upper-triangular word count `d * (d - 1) / 2`. -/
def triWords (d : Nat) : Nat := d * (d - 1) / 2

/-- Total 64-bit words in a `BabaiState` buffer: 4 header + `d` metadata + `d*(d-1)/2` matrix. -/
def stateWords (d : Nat) : Nat := 4 + d + triWords d

/-- Total bytes in a `BabaiState` buffer (`32 + 8*d + 8*(d*(d-1)/2)`). -/
def stateBytes (d : Nat) : Nat := 8 * stateWords d

/-- Total bits in a `BabaiState` buffer (`8 * stateBytes d`). -/
def stateBits (d : Nat) : Nat := 8 * stateBytes d

/-- Number of 64-bit words in a canonical zero-padded `B`-bit `PackedVec`. -/
def wordsPerVec (B : Nat) : Nat := (B + 63) / 64

/-- Byte address of `meta[k]` inside `BabaiState` at `statePtr`. -/
abbrev metaAddr (statePtr k : Nat) : Nat := statePtr + 32 + 8 * k

/-- Byte base of the strict upper-triangular `M` array inside `BabaiState` at `statePtr`. -/
abbrev mBase (statePtr d : Nat) : Nat := statePtr + 32 + 8 * d

/-- Word offset of row `k` (`M[k+1, k] .. M[d-1, k]`) from `mBase statePtr d`. -/
def rowOff (d k : Nat) : Nat := k * d - k * (k + 1) / 2

/-- Byte address of entry `M[j, k]` (`k < j < d`) inside `BabaiState` at `statePtr`. -/
abbrev mEntryAddr (statePtr d k j : Nat) : Nat :=
  mBase statePtr d + 8 * (rowOff d k + (j - k - 1))

theorem triWords_mul2 (d : Nat) : 2 * triWords d = d * (d - 1) := by
  unfold triWords
  have heven : 2 ∣ d * (d - 1) := by
    rcases Nat.even_or_odd d with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (t + t - 1), by ring⟩
    · refine ⟨(2 * t + 1) * t, ?_⟩
      rw [show 2 * t + 1 - 1 = 2 * t by omega]; ring
  exact Nat.mul_div_cancel' heven

theorem rowOff_zero (d : Nat) : rowOff d 0 = 0 := by
  unfold rowOff; simp only [Nat.zero_mul, Nat.zero_div, Nat.sub_zero]

theorem rowOff_succ {d k : Nat} (hk : k < d) :
    rowOff d (k + 1) = rowOff d k + (d - 1 - k) := by
  unfold rowOff
  have h1 : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (t + t + 1), by ring⟩
    · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
  have h2 : 2 ∣ (k + 1) * (k + 2) := by
    rcases Nat.even_or_odd (k + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨t * (k + 2), ?_⟩; rw [ht]; ring
    · refine ⟨(k + 1) * (t + 1), ?_⟩
      have hkt : k + 2 = 2 * (t + 1) := by omega
      rw [hkt]; ring
  have heq1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' h1
  have heq2 : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) := Nat.mul_div_cancel' h2
  have hle1 : k * (k + 1) / 2 ≤ k * d := by
    have : k * (k + 1) ≤ 2 * (k * d) := by nlinarith
    omega
  have hle2 : (k + 1) * (k + 2) / 2 ≤ (k + 1) * d := by
    have : (k + 1) * (k + 2) ≤ 2 * ((k + 1) * d) := by nlinarith
    omega
  have hdiff : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by nlinarith
  have hmul : (k + 1) * d = k * d + d := by ring
  rw [show k + 1 + 1 = k + 2 by omega]
  omega

theorem rowOff_self (d : Nat) : rowOff d d = triWords d := by
  unfold rowOff triWords
  have h1 : 2 * (d * (d + 1) / 2) = d * (d + 1) := by
    have : 2 ∣ d * (d + 1) := by
      rcases Nat.even_or_odd d with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t + 1), by ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
    exact Nat.mul_div_cancel' this
  have h2 : 2 * (d * (d - 1) / 2) = d * (d - 1) := by
    simpa [triWords] using triWords_mul2 d
  cases d with
  | zero => rfl
  | succ n =>
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub] at h2 ⊢
    have hle : (n + 1) * (n + 1 + 1) / 2 ≤ (n + 1) * (n + 1) := by nlinarith
    have hsum : (n + 1) * (n + 1 + 1) + (n + 1) * n = 2 * ((n + 1) * (n + 1)) := by ring
    omega

theorem rowOff_le_triWords {d k : Nat} (hk : k ≤ d) : rowOff d k ≤ triWords d := by
  induction k with
  | zero => rw [rowOff_zero]; exact Nat.zero_le _
  | succ k ih =>
    have hlt : k < d := hk
    have hle : rowOff d (k + 1) ≤ rowOff d d := by
      clear ih
      suffices ∀ m, k + 1 + m ≤ d → rowOff d (k + 1) ≤ rowOff d (k + 1 + m) by
        have h := this (d - (k + 1)) (by omega)
        rwa [show k + 1 + (d - (k + 1)) = d by omega] at h
      intro m
      induction m with
      | zero => intro _; exact le_rfl
      | succ m ihm =>
        intro hm
        have h1 := ihm (by omega)
        have h2 := rowOff_succ (d := d) (k := k + 1 + m) (by omega)
        rw [show k + 1 + (m + 1) = (k + 1 + m) + 1 by omega, h2]
        omega
    rwa [rowOff_self] at hle

theorem sum_rev_range (d : Nat) :
    ∑ k ∈ Finset.range d, (d - 1 - k) = triWords d := by
  induction d with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, triWords, Nat.zero_mul, Nat.zero_div]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have hcong : ∑ k ∈ Finset.range n, (n - (k + 1)) = ∑ k ∈ Finset.range n, (n - 1 - k) := by
      refine Finset.sum_congr rfl fun k _ => by omega
    rw [hcong, ih]
    have h1 := triWords_mul2 n
    have h2 := triWords_mul2 (n + 1)
    rw [Nat.add_sub_cancel] at h2
    have h3 : (n + 1) * n = n * (n - 1) + 2 * n := by
      cases n with
      | zero => rfl
      | succ m => rw [Nat.add_sub_cancel]; ring
    omega

/-- Pack a `RiceCoordParam` (`shift < 64`) into one 64-bit metadata word:
`(shift << 2) | (centered << 1) | mode`. -/
def packCoordParam (cp : RiceCoordParam) : BitVec 64 :=
  BitVec.ofNat 64
    (4 * cp.shift + (if cp.centered then 2 else 0) + (match cp.mode with | .unary => 0 | .shifted3 => 1))

theorem packCoordParam_srli2 {cp : RiceCoordParam} (hsh : cp.shift < 64) :
    packCoordParam cp >>> (2 : BitVec 6).toNat = BitVec.ofNat 64 cp.shift := by
  unfold packCoordParam
  apply BitVec.eq_of_toNat_eq
  have hlt : 4 * cp.shift + (if cp.centered then 2 else 0) +
      (match cp.mode with | .unary => 0 | .shifted3 => 1) < 2 ^ 64 := by
    cases cp.centered <;> cases cp.mode <;> dsimp <;> omega
  rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hlt, bv64_toNat_eq (by omega),
      show (2 : BitVec 6).toNat = 2 from rfl, Nat.shiftRight_eq_div_pow,
      show (2 ^ 2 : Nat) = 4 from rfl]
  cases cp.centered <;> cases cp.mode <;> dsimp <;> omega

theorem packCoordParam_andi1 {cp : RiceCoordParam} (hsh : cp.shift < 64) :
    packCoordParam cp &&& signExtend12 (BitVec.ofNat 12 1) =
      match cp.mode with | .unary => 0#64 | .shifted3 => 1#64 := by
  rw [sext12_ofNat (by decide)]
  unfold packCoordParam
  apply BitVec.eq_of_toNat_eq
  have hlt : 4 * cp.shift + (if cp.centered then 2 else 0) +
      (match cp.mode with | .unary => 0 | .shifted3 => 1) < 2 ^ 64 := by
    cases cp.centered <;> cases cp.mode <;> dsimp <;> omega
  rw [BitVec.toNat_and, bv64_toNat_eq hlt, show (BitVec.ofNat 64 1).toNat = 1 from rfl,
      Nat.and_one_is_mod]
  cases cp.centered <;> cases cp.mode <;> dsimp <;> omega

theorem packCoordParam_off63 {cp : RiceCoordParam} (hsh : cp.shift < 64) :
    (packCoordParam cp &&& signExtend12 (BitVec.ofNat 12 2)) <<< (61 : BitVec 6).toNat =
      BitVec.ofNat 64 (if cp.centered then 2 ^ 62 else 0) := by
  rw [sext12_ofNat (by decide)]
  unfold packCoordParam
  apply BitVec.eq_of_toNat_eq
  have hlt : 4 * cp.shift + (if cp.centered then 2 else 0) +
      (match cp.mode with | .unary => 0 | .shifted3 => 1) < 2 ^ 64 := by
    cases cp.centered <;> cases cp.mode <;> dsimp <;> omega
  have hand : (4 * cp.shift + (if cp.centered then 2 else 0) +
      (match cp.mode with | .unary => 0 | .shifted3 => 1)) &&& 2 =
      if cp.centered then 2 else 0 := by
    have hmod2 : ∀ a, (a &&& 2) = 2 * ((a / 2) % 2) := fun a => by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      cases i with
      | zero =>
        simp only [Nat.testBit_zero, Nat.mul_mod_right]
        exact Bool.and_false _
      | succ j =>
        cases j with
        | zero =>
          simp only [Nat.testBit_succ, Nat.testBit_zero]
          have hdiv : 2 * (a / 2 % 2) / 2 = a / 2 % 2 := by omega
          rw [hdiv, Nat.mod_mod]
          simp only [decide_true, Bool.and_true]
        | succ k =>
          have h0 : (2 : Nat).testBit (k + 2) = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have : 2 / 2 ^ (k + 2) = 0 := Nat.div_eq_of_lt (by
              have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
              omega)
            rw [this]; rfl
          have h0' : (2 * (a / 2 % 2)).testBit (k + 2) = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hlt4 : 2 * (a / 2 % 2) < 4 := by omega
            have : 2 * (a / 2 % 2) / 2 ^ (k + 2) = 0 := Nat.div_eq_of_lt (by
              have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
              omega)
            rw [this]; rfl
          rw [h0, h0', Bool.and_false]
    rw [hmod2]
    cases cp.centered <;> cases cp.mode <;> dsimp <;> omega
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, bv64_toNat_eq hlt,
      show (BitVec.ofNat 64 2).toNat = 2 from rfl, hand,
      show (61 : BitVec 6).toNat = 61 from rfl, Nat.shiftLeft_eq]
  cases cp.centered
  · decide
  · simp only [↓reduceIte]
    rw [bv64_toNat_eq (by decide : 2 ^ 62 < 2 ^ 64)]
    decide

-- =====================================================================
-- Section 2: `StateValid` & Canonical Zero-Padded Bitstream Invariants
-- =====================================================================

/-- Memory invariant linking a `BabaiState` buffer at `statePtr` to the pure-Mathlib
`Babai2MParams d` (Tier-1 `P = 63` fast path). -/
def StateValid (s : State) (statePtr : Nat) {d : Nat} (st : Babai2MParams d) : Prop :=
  0 < d ∧ d < 2 ^ 20 ∧
  st.P = 63 ∧
  st.B < 2 ^ 58 ∧
  (∀ k, (st.ps k).shift < 64) ∧
  (∀ j k : Fin d, k < j → -(2 ^ 63 : Int) ≤ st.M j k ∧ st.M j k < 2 ^ 63) ∧
  rdW s (statePtr + 0) = BitVec.ofNat 64 d ∧
  rdW s (statePtr + 8) = BitVec.ofNat 64 st.B ∧
  rdW s (statePtr + 16) = BitVec.ofNat 64 st.wordsPerVec ∧
  rdW s (statePtr + 24) = BitVec.ofNat 64 63 ∧
  (∀ k : Fin d, rdW s (metaAddr statePtr k.val) = packCoordParam (st.ps k)) ∧
  (∀ (k j : Fin d), k < j →
    (rdW s (mEntryAddr statePtr d k.val j.val)).toInt = st.M j k)

theorem StateValid.of_mem_eq {s s' : State} {statePtr d : Nat} {st : Babai2MParams d}
    (h : StateValid s statePtr st)
    (hmem : ∀ i, i < stateWords d → rdW s' (statePtr + 8 * i) = rdW s (statePtr + 8 * i)) :
    StateValid s' statePtr st := by
  rcases h with ⟨hd0, hdhi, hP, hB, hsh, hM, h0, h8, h16, h24, hmeta, hmat⟩
  have hge4 : 4 ≤ stateWords d := by unfold stateWords; omega
  refine ⟨hd0, hdhi, hP, hB, hsh, hM, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (hmem 0 (by omega)).trans h0
  · simpa using (hmem 1 (by omega)).trans h8
  · simpa using (hmem 2 (by omega)).trans h16
  · simpa using (hmem 3 (by omega)).trans h24
  · intro k
    have hk := hmem (4 + k.val) (by unfold stateWords; have := k.isLt; omega)
    have haddr : statePtr + 8 * (4 + k.val) = metaAddr statePtr k.val := by
      dsimp only [metaAddr]; omega
    rw [haddr] at hk
    exact hk.trans (hmeta k)
  · intro k j hkj
    have hidx_lt : rowOff d k.val + (j.val - k.val - 1) < triWords d := by
      have hklt : k.val < d := k.isLt
      have hjlt : j.val < d := j.isLt
      have hlt : k.val < j.val := hkj
      have h1 := rowOff_succ hklt
      have h2 := rowOff_le_triWords (d := d) (k := k.val + 1) (by omega)
      omega
    have hm := hmem (4 + d + (rowOff d k.val + (j.val - k.val - 1)))
      (by unfold stateWords; omega)
    have haddr : statePtr + 8 * (4 + d + (rowOff d k.val + (j.val - k.val - 1))) =
        mEntryAddr statePtr d k.val j.val := by
      dsimp only [mEntryAddr, mBase]; omega
    rw [haddr] at hm
    rw [hm]; exact hmat k j hkj

/-- `BitsWritten s ptr W bs`: `W`-word buffer at `ptr` holds the bit-list `bs` LSB-first,
with every remaining bit `[bs.length, 64*W)` canonically zeroed. -/
def BitsWritten (s : State) (ptr W : Nat) (bs : List Bool) : Prop :=
  bs.length ≤ 64 * W ∧
  ∀ i, i < W → ∀ b, b < 64 →
    (rdW s (ptr + 8 * i)).getLsbD b =
      if h : 64 * i + b < bs.length then bs[64 * i + b] else false

/-- `PackedMemEq s ptr B p`: `W = (B + 63)/64` aligned 64-bit words at `ptr` hold the canonical
zero-padded representation of `p : BitVec B` (bits `[B, 64*W)` strictly zero). -/
def PackedMemEq (s : State) (ptr B : Nat) (p : BitVec B) : Prop :=
  ∀ i, i < wordsPerVec B → ∀ b, b < 64 →
    (rdW s (ptr + 8 * i)).getLsbD b =
      if 64 * i + b < B then p.getLsbD (64 * i + b) else false

theorem bitsWritten_nil_of_zero {s : State} {ptr W : Nat}
    (h : ∀ i, i < W → rdW s (ptr + 8 * i) = 0#64) :
    BitsWritten s ptr W [] := by
  refine ⟨Nat.zero_le _, fun i hi b _ => ?_⟩
  rw [h i hi]
  simp only [List.length_nil, Nat.not_lt_zero, ↓reduceDIte, BitVec.getLsbD_zero]

theorem packedMemEq_of_bitsWritten {s : State} {ptr B : Nat} {bs : List Bool}
    (hlen : bs.length ≤ B) (hw : BitsWritten s ptr (wordsPerVec B) bs) :
    PackedMemEq s ptr B (packBits B bs) := by
  intro i hi b hb
  rw [hw.2 i hi b hb]
  by_cases hltB : 64 * i + b < B
  · simp only [hltB, ↓reduceIte, packBits, BitVec.getLsbD_ofNat, decide_true, Bool.true_and,
      bitsToNatLE_testBit]
  · have hnot : ¬(64 * i + b < bs.length) := by omega
    simp only [hltB, hnot, ↓reduceIte, ↓reduceDIte]

/-- Canonical word-array equality iff `BitVec B` equality (for hash-table `memcmp`). -/
theorem packedMemEq_words_eq_iff {s1 s2 : State} {ptr1 ptr2 B : Nat} {p1 p2 : BitVec B}
    (h1 : PackedMemEq s1 ptr1 B p1) (h2 : PackedMemEq s2 ptr2 B p2) :
    (∀ i, i < wordsPerVec B → rdW s1 (ptr1 + 8 * i) = rdW s2 (ptr2 + 8 * i)) ↔ p1 = p2 := by
  constructor
  · intro hw
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hi : k / 64 < wordsPerVec B := by unfold wordsPerVec; omega
    have hb : k % 64 < 64 := Nat.mod_lt k (by decide)
    have hsplit : 64 * (k / 64) + k % 64 = k := by omega
    have e1 := h1 (k / 64) hi (k % 64) hb
    have e2 := h2 (k / 64) hi (k % 64) hb
    rw [hw (k / 64) hi, e2, hsplit] at e1
    simp only [hk, ↓reduceIte] at e1
    exact e1.symm
  · rintro rfl i hi
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [h1 i hi b hb, h2 i hi b hb]

/-- Extract the length-`B` LSB-first bit-list from memory starting at `ptr`. -/
def memBits (s : State) (ptr B : Nat) : List Bool :=
  List.ofFn (fun i : Fin B => (rdW s (ptr + 8 * (i.val / 64))).getLsbD (i.val % 64))

theorem memBits_length (s : State) (ptr B : Nat) : (memBits s ptr B).length = B := by
  simp only [memBits, List.length_ofFn]

theorem memBits_getElem (s : State) (ptr B idx : Nat) (h : idx < B) :
    (memBits s ptr B)[idx]'(by rw [memBits_length]; exact h) =
      (rdW s (ptr + 8 * (idx / 64))).getLsbD (idx % 64) := by
  simp only [memBits, List.getElem_ofFn]

theorem memBits_eq_unpackBits {s : State} {ptr B : Nat} {p : BitVec B}
    (h : PackedMemEq s ptr B p) :
    memBits s ptr B = unpackBits p := by
  apply List.ext_getElem
  · rw [memBits_length, unpackBits_length]
  · intro i hi1 _
    have hiB : i < B := by rwa [memBits_length] at hi1
    rw [memBits_getElem s ptr B i hiB]
    simp only [unpackBits, List.getElem_ofFn]
    have hdiv : i / 64 < wordsPerVec B := by unfold wordsPerVec; omega
    have hmod : i % 64 < 64 := Nat.mod_lt i (by decide)
    have hcomb : 64 * (i / 64) + i % 64 = i := by omega
    rw [h (i / 64) hdiv (i % 64) hmod, hcomb]
    simp only [hiB, ↓reduceIte]

theorem memBits_congr {s s' : State} {ptr B : Nat}
    (h : ∀ i, i < wordsPerVec B → rdW s' (ptr + 8 * i) = rdW s (ptr + 8 * i)) :
    memBits s' ptr B = memBits s ptr B := by
  apply List.ext_getElem
  · rw [memBits_length, memBits_length]
  · intro i hi1 _
    have hiB : i < B := by rwa [memBits_length] at hi1
    rw [memBits_getElem s' ptr B i hiB, memBits_getElem s ptr B i hiB]
    rw [h (i / 64) (by unfold wordsPerVec; omega)]

/-- Signed `int64` vector read from memory buffer `[ptr, ptr + 8 * d)`. -/
def readIntVec (s : State) (ptr d : Nat) : Fin d → Int :=
  fun k => (rdW s (ptr + 8 * k.val)).toInt

-- =====================================================================
-- Section 3: Variable-Cost & Amortized Bounded Loop Induction
-- =====================================================================

/-- Upward loop with per-iteration variable fixed cost `stFixed k`/`cyFixed k`,
amortized monotone potential `pot : State → Nat` (`pot s ≤ pot s' ≤ potMax`),
and optional early exit into `Post`. Gives exact `O(d^2 + B)` cycle bounds! -/
theorem GuardedRunsLe.loop_up_budget {regions : MemoryRegions} {image : Image}
    {Inv : Nat → State → Prop} {Post : State → Prop} {R : State → State → Prop}
    {pot : State → Nat}
    (hR_refl : ∀ s, R s s)
    (hR_trans : ∀ s0 s1 s2, R s0 s1 → R s1 s2 → R s0 s2)
    (stFixed cyFixed : Nat → Nat) (stPerPot cyPerPot stExit cyExit potMax : Nat)
    (N : Nat)
    (hstep : ∀ k s, k < N → Inv k s →
      (∃ sf, GuardedRunsLe regions image s sf stExit cyExit ∧ R s sf ∧ Post sf) ∨
      (∃ s', pot s ≤ pot s' ∧ pot s' ≤ potMax ∧
        GuardedRunsLe regions image s s'
          (stFixed k + stPerPot * (pot s' - pot s))
          (cyFixed k + cyPerPot * (pot s' - pot s)) ∧
        R s s' ∧ Inv (k + 1) s'))
    {s0 : State} (h0 : Inv 0 s0) (hp0 : pot s0 ≤ potMax) :
    (∃ sf, GuardedRunsLe regions image s0 sf
        ((∑ k ∈ Finset.range N, stFixed k) + stPerPot * (potMax - pot s0) + stExit)
        ((∑ k ∈ Finset.range N, cyFixed k) + cyPerPot * (potMax - pot s0) + cyExit) ∧
      R s0 sf ∧ Post sf) ∨
    (∃ sf, pot s0 ≤ pot sf ∧ pot sf ≤ potMax ∧
      GuardedRunsLe regions image s0 sf
        ((∑ k ∈ Finset.range N, stFixed k) + stPerPot * (pot sf - pot s0))
        ((∑ k ∈ Finset.range N, cyFixed k) + cyPerPot * (pot sf - pot s0)) ∧
      R s0 sf ∧ Inv N sf) := by
  suffices h : ∀ n, n ≤ N →
      (∃ sf, GuardedRunsLe regions image s0 sf
          ((∑ k ∈ Finset.range n, stFixed k) + stPerPot * (potMax - pot s0) + stExit)
          ((∑ k ∈ Finset.range n, cyFixed k) + cyPerPot * (potMax - pot s0) + cyExit) ∧
        R s0 sf ∧ Post sf) ∨
      (∃ sf, pot s0 ≤ pot sf ∧ pot sf ≤ potMax ∧
        GuardedRunsLe regions image s0 sf
          ((∑ k ∈ Finset.range n, stFixed k) + stPerPot * (pot sf - pot s0))
          ((∑ k ∈ Finset.range n, cyFixed k) + cyPerPot * (pot sf - pot s0)) ∧
        R s0 sf ∧ Inv n sf) from h N le_rfl
  intro n hn
  induction n with
  | zero =>
    right
    refine ⟨s0, le_rfl, hp0, ?_, hR_refl s0, h0⟩
    rw [Finset.sum_range_zero, Finset.sum_range_zero, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    exact GuardedRunsLe.zero regions image s0
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hn) with ⟨sf, rf, hRf, hPost⟩ | ⟨sm, hpm0, hpmMax, rm, hRm, hInvm⟩
    · left
      refine ⟨sf, rf.mono ?_ ?_, hRf, hPost⟩
      · rw [Finset.sum_range_succ]; omega
      · rw [Finset.sum_range_succ]; omega
    · rcases hstep k sm hn hInvm with ⟨sf, rf, hRf, hPost⟩ | ⟨sf, hpfm, hpfMax, rf, hRf, hInvf⟩
      · left
        refine ⟨sf, (rm.thenDo rf).mono ?_ ?_, hR_trans s0 sm sf hRm hRf, hPost⟩
        · rw [Finset.sum_range_succ]
          have : stPerPot * (pot sm - pot s0) ≤ stPerPot * (potMax - pot s0) :=
            Nat.mul_le_mul_left stPerPot (by omega)
          omega
        · rw [Finset.sum_range_succ]
          have : cyPerPot * (pot sm - pot s0) ≤ cyPerPot * (potMax - pot s0) :=
            Nat.mul_le_mul_left cyPerPot (by omega)
          omega
      · right
        have hdiff : (pot sm - pot s0) + (pot sf - pot sm) = pot sf - pot s0 := by omega
        refine ⟨sf, le_trans hpm0 hpfm, hpfMax, (rm.thenDo rf).mono ?_ ?_,
          hR_trans s0 sm sf hRm hRf, hInvf⟩
        · rw [Finset.sum_range_succ]
          have : stPerPot * (pot sm - pot s0) + stPerPot * (pot sf - pot sm) =
              stPerPot * (pot sf - pot s0) := by rw [← Nat.mul_add, hdiff]
          omega
        · rw [Finset.sum_range_succ]
          have : cyPerPot * (pot sm - pot s0) + cyPerPot * (pot sf - pot sm) =
              cyPerPot * (pot sf - pot s0) := by rw [← Nat.mul_add, hdiff]
          omega

/-- Downward loop (`k = N-1` down to `0`) with variable per-iteration cost `stFixed k`/`cyFixed k`. -/
theorem GuardedRunsLe.loop_down_var {regions : MemoryRegions} {image : Image}
    {Inv : Nat → State → Prop} {R : State → State → Prop}
    (hR_refl : ∀ s, R s s)
    (hR_trans : ∀ s0 s1 s2, R s0 s1 → R s1 s2 → R s0 s2)
    (stFixed cyFixed : Nat → Nat)
    (hstep : ∀ k s, Inv (k + 1) s →
      ∃ s', GuardedRunsLe regions image s s' (stFixed k) (cyFixed k) ∧ R s s' ∧ Inv k s') :
    ∀ N s0, Inv N s0 →
      ∃ sf, GuardedRunsLe regions image s0 sf
          (∑ k ∈ Finset.range N, stFixed k) (∑ k ∈ Finset.range N, cyFixed k) ∧
        R s0 sf ∧ Inv 0 sf := by
  intro N
  induction N with
  | zero =>
    intro s0 h0
    rw [Finset.sum_range_zero, Finset.sum_range_zero]
    exact ⟨s0, GuardedRunsLe.zero regions image s0, hR_refl s0, h0⟩
  | succ k ih =>
    intro s0 h0
    obtain ⟨sm, rm, hRm, hInvm⟩ := hstep k s0 h0
    obtain ⟨sf, rf, hRf, hInvf⟩ := ih sm hInvm
    refine ⟨sf, (rm.thenDo rf).mono ?_ ?_, hR_trans s0 sm sf hRm hRf, hInvf⟩
    · rw [Finset.sum_range_succ]; omega
    · rw [Finset.sum_range_succ]; omega

-- =====================================================================
-- Section 4: Branchless 64-bit Zigzag & Inverse Zigzag (`3` / `4` cycles)
-- =====================================================================

/-- Relocatable 3-instruction branchless zigzag: `x10 := zigzag(x10.toInt)`.
Clobbers only `x5, x6, x10`; preserves memory and all other registers. -/
def zigzagCode : List Instruction :=
  [ .base (.SLLI .x5  .x10 (1#6))
  , .base (.SRAI .x6  .x10 (63#6))
  , .base (.XOR  .x10 .x5  .x6)
  ]

theorem zigzagCode_encodable : zigzagCode.all isEncodable = true := by decide

/-- Exact bitvector identity: `((q <<< 1) ^^^ (q.sshiftRight 63)).toNat = zigzag q.toInt`
for EVERY 64-bit signed integer `q : BitVec 64` (zero overflow across all `2^64` values!). -/
theorem bv64_zigzag_eq (q : BitVec 64) :
    ((q <<< (1 : BitVec 6).toNat) ^^^ BitVec.sshiftRight q (63 : BitVec 6).toNat).toNat =
      zigzag q.toInt := by
  have h1 : (1 : BitVec 6).toNat = 1 := rfl
  have h63 : (63 : BitVec 6).toNat = 63 := rfl
  rw [h1, h63]
  have hq_lt := q.isLt
  have hsra := bv64_srai63_toNat q
  rw [bv64_toInt_eq q]
  unfold zigzag
  by_cases hpos : q.toNat < 2 ^ 63
  · have hge0 : (0 : Int) ≤ (q.toNat : Int) := Int.natCast_nonneg _
    simp only [hpos, hge0, ↓reduceIte] at hsra ⊢
    have hs0 : BitVec.sshiftRight q 63 = 0#64 := BitVec.eq_of_toNat_eq hsra
    rw [hs0, BitVec.xor_zero, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_one,
        Nat.mod_eq_of_lt (by omega)]
    omega
  · have hlt0 : ¬((0 : Int) ≤ (q.toNat : Int) - (2 ^ 64 : Nat)) := by push_cast; omega
    simp only [hpos, hlt0, ↓reduceIte] at hsra ⊢
    have hs1 : BitVec.sshiftRight q 63 = BitVec.allOnes 64 := BitVec.eq_of_toNat_eq (by
      rw [hsra]; rfl)
    rw [hs1, BitVec.xor_allOnes, BitVec.toNat_not, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        pow_one]
    have hmod : q.toNat * 2 % 2 ^ 64 = 2 * q.toNat - 2 ^ 64 := by omega
    rw [hmod]
    have hneg : (-( (q.toNat : Int) - ((2 ^ 64 : Nat) : Int))).toNat = 2 ^ 64 - q.toNat := by omega
    rw [hneg]
    omega

theorem zigzag_spec {regions : MemoryRegions} {image : Image} {base : Nat} {s : State}
    (hslice : SliceAt image base zigzagCode) (hpc : s.pc = pcAt base) :
    ∃ s' : State, GuardedRuns regions image s s' 3 3 ∧
      s'.pc = pcAt (base + 3) ∧ s'.mem = s.mem ∧
      (s'.getReg .x10).toNat = zigzag (s.getReg .x10).toInt ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x10 → s'.getReg r = s.getReg r) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6, hr2⟩ :=
    step_srai_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx10, hr3⟩ :=
    step_xor_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  refine ⟨s3, (r1.thenDo r2).thenDo r3, hpc3, hm3.trans (hm2.trans hm1), ?_, ?_⟩
  · rw [hx10, hr2 .x5 (by decide), hx5, hx6, hr1 .x10 (by decide)]
    exact bv64_zigzag_eq (s.getReg .x10)
  · intro r h5 h6 h10
    rw [hr3 r h10, hr2 r h6, hr1 r h5]

/-- Relocatable 4-instruction branchless inverse zigzag: `x10 := unzigzag(x10.toNat)`.
Clobbers only `x5, x6, x10`; preserves memory and all other registers. -/
def unzigzagCode : List Instruction :=
  [ .base (.SRLI .x5  .x10 (1#6))
  , .base (.ANDI .x6  .x10 (1 : BitVec 12))
  , .base (.SUB  .x6  .x0  .x6)
  , .base (.XOR  .x10 .x5  .x6)
  ]

theorem unzigzagCode_encodable : unzigzagCode.all isEncodable = true := by decide

/-- Exact bitvector identity: `((u >>> 1) ^^^ (0 - (u &&& 1))).toInt = unzigzag u.toNat`
for EVERY `u : BitVec 64`. -/
theorem bv64_unzigzag_eq (u : BitVec 64) :
    ((u >>> (1 : BitVec 6).toNat) ^^^ (0#64 - (u &&& signExtend12 (1 : BitVec 12)))).toInt =
      unzigzag u.toNat := by
  have h1 : (1 : BitVec 6).toNat = 1 := rfl
  rw [h1, sext12_one]
  have hu_lt := u.isLt
  have hand_nat : (u &&& 1#64).toNat = u.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
  unfold unzigzag
  by_cases heven : u.toNat % 2 = 0
  · simp only [heven, ↓reduceIte]
    have ha0 : u &&& 1#64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hand_nat, heven]; rfl)
    rw [ha0, BitVec.sub_zero, BitVec.xor_zero, bv64_toInt_eq, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, pow_one]
    have hlt63 : u.toNat / 2 < 2 ^ 63 := by omega
    simp only [hlt63, ↓reduceIte]
  · simp only [heven, ↓reduceIte]
    have hmod1 : u.toNat % 2 = 1 := by omega
    have ha1 : u &&& 1#64 = 1#64 := BitVec.eq_of_toNat_eq (by rw [hand_nat, hmod1]; rfl)
    have hsub1 : (0#64 - 1#64) = BitVec.allOnes 64 := by decide
    rw [ha1, hsub1, BitVec.xor_allOnes, bv64_toInt_eq, BitVec.toNat_not,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one]
    have hlt63 : u.toNat / 2 < 2 ^ 63 := by omega
    have hge63 : ¬(2 ^ 64 - 1 - u.toNat / 2 < 2 ^ 63) := by omega
    simp only [hge63, ↓reduceIte]
    push_cast
    omega

theorem unzigzag_spec {regions : MemoryRegions} {image : Image} {base : Nat} {s : State}
    (hslice : SliceAt image base unzigzagCode) (hpc : s.pc = pcAt base) :
    ∃ s' : State, GuardedRuns regions image s s' 4 4 ∧
      s'.pc = pcAt (base + 4) ∧ s'.mem = s.mem ∧
      (s'.getReg .x10).toInt = unzigzag (s.getReg .x10).toNat ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x10 → s'.getReg r = s.getReg r) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5, hr1⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx10, hr4⟩ :=
    step_xor_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  refine ⟨s4, ((r1.thenDo r2).thenDo r3).thenDo r4, hpc4, hm4.trans (hm3.trans (hm2.trans hm1)),
    ?_, ?_⟩
  · rw [hx10, hr3 .x5 (by decide), hr2 .x5 (by decide), hx5, hx6_3, getReg_x0, hx6_2,
        hr1 .x10 (by decide)]
    exact bv64_unzigzag_eq (s.getReg .x10)
  · intro r h5 h6 h10
    rw [hr4 r h10, hr3 r h6, hr2 r h6, hr1 r h5]

-- =====================================================================
-- Section 5: Tier-1 `P = 63` Signed MAC + 3-Instruction Shift (`13` cyc/MAC)
-- =====================================================================

/-- Relocatable 15-instruction Tier-1 `P = 63` MAC + shift kernel (ZERO memory writes!):
- Inputs:
  - `x5  = acc_lo` (initial offset `off_k ∈ {0, 2^62}`)
  - `x6  = acc_hi` (initial `0`)
  - `x17 = mPtr` (points to `M[k+1, k]`, advances by `8 * count`!)
  - `x31 = wjPtr` (points to `w[k+1]`, advances to `wEnd`)
  - `x10 = wEnd` (`wPtr + 8 * d`, loop termination sentinel!)
- Output:
  - `x5  = BitVec.ofInt 64 ((sum_{t=0}^{count-1} M_t * w_t + off_k) / 2^63)`
  - `x17 = mPtr + 8 * count`
  - `x31 = wEnd`
- Clobbers ONLY `x5, x6, x7, x17, x28, x29, x30, x31`. Preserves memory and all other registers
  (including `x10..x16` and all `IsBabaiSaved` regs).
- Exact cost: `11 * count + 4` steps, `13 * count + 4` cycles (plus 0 extra when `count = 0`: 4 cycles). -/
def babaiMac63Code : List Instruction :=
  [ .base (.BEQ  .x31 .x10 (relBranchOff 0 12))  -- 0:  if wjPtr == wEnd goto shift (12)
  , .base (.LD   .x7  .x17 (0 : BitVec 12))      -- 1:  m = M[j, k]
  , .base (.LD   .x28 .x31 (0 : BitVec 12))      -- 2:  wj = w[j]
  , .base (.MUL  .x29 .x7  .x28)                 -- 3:  p_lo (2 cyc)
  , .base (.MULH .x30 .x7  .x28)                 -- 4:  p_hi (2 cyc)
  , .base (.ADD  .x5  .x5  .x29)                 -- 5:  acc_lo += p_lo
  , .base (.SLTU .x7  .x5  .x29)                 -- 6:  carry = (acc_lo' < p_lo)
  , .base (.ADD  .x6  .x6  .x30)                 -- 7:  acc_hi += p_hi
  , .base (.ADD  .x6  .x6  .x7)                  -- 8:  acc_hi += carry
  , .base (.ADDI .x17 .x17 (8 : BitVec 12))      -- 9:  mPtr += 8
  , .base (.ADDI .x31 .x31 (8 : BitVec 12))      -- 10: wjPtr += 8
  , .base (.BNE  .x31 .x10 (relBranchOff 11 1))  -- 11: if wjPtr != wEnd goto 1
  , .base (.SRLI .x29 .x5  (63#6))               -- 12: acc_lo >>u 63
  , .base (.SLLI .x30 .x6  (1#6))                -- 13: acc_hi << 1
  , .base (.OR   .x5  .x30 .x29)                 -- 14: result = (acc_hi << 1) | (acc_lo >>u 63)
  ]

theorem babaiMac63Code_encodable : babaiMac63Code.all isEncodable = true := by decide

/-- Registers preserved by `babaiMac63Code`. -/
def Mac63Preserved (r : Reg) : Prop :=
  r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x17 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31

instance instDecMac63Preserved (r : Reg) : Decidable (Mac63Preserved r) := by
  unfold Mac63Preserved; infer_instance

/-- 128-bit modular update step: adding `m * w` to `(acc_lo, acc_hi)` preserves exact
congruence modulo `2^128` unconditionally (zero intermediate range preconditions!). -/
private theorem mac63_step_mod128 (alo ahi m w : BitVec 64) :
    let plo := m * w
    let phi := rv64_mulh m w
    let alo' := alo + plo
    let c := if BitVec.ult alo' plo then 1#64 else 0#64
    let ahi' := ahi + phi + c
    (((ahi'.toNat : Int) * 2 ^ 64 + (alo'.toNat : Int)) -
      (((ahi.toNat : Int) * 2 ^ 64 + (alo.toNat : Int)) + m.toInt * w.toInt)) % (2 ^ 128 : Int) = 0 := by
  dsimp only
  have hmul := rv64_mulh_mul_combine m w
  have hcar : (alo + m * w).toNat +
      (if BitVec.ult (alo + m * w) (m * w) then 1#64 else 0#64).toNat * 2 ^ 64 =
      alo.toNat + (m * w).toNat := by
    have ha := alo.isLt; have hb := (m * w).isLt
    by_cases hc : BitVec.ult (alo + m * w) (m * w) = true
    · simp only [hc, ↓reduceIte]
      have hlt : (alo + m * w).toNat < (m * w).toNat := BitVec.ult_iff_toNat_lt.mp hc
      rw [BitVec.toNat_add] at hlt ⊢
      rw [show (1#64).toNat = 1 from rfl]; omega
    · have hcf : BitVec.ult (alo + m * w) (m * w) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      have hge : (m * w).toNat ≤ (alo + m * w).toNat :=
        Nat.le_of_not_lt fun h => hc (BitVec.ult_iff_toNat_lt.mpr h)
      rw [BitVec.toNat_add] at hge ⊢
      rw [show (0#64).toNat = 0 from rfl]; omega
  set c := if BitVec.ult (alo + m * w) (m * w) then 1#64 else 0#64
  have hphi_mod : ((rv64_mulh m w).toNat : Int) - (rv64_mulh m w).toInt =
      if (rv64_mulh m w).toNat < 2 ^ 63 then 0 else (2 ^ 64 : Int) := by
    rw [bv64_toInt_eq]
    split_ifs <;> [ring; (push_cast; ring)]
  have hahi_nat : ((ahi + rv64_mulh m w + c).toNat : Int) =
      ((ahi.toNat : Int) + ((rv64_mulh m w).toNat : Int) + (c.toNat : Int)) % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_add, BitVec.toNat_add]
    omega
  set S : Int := (ahi.toNat : Int) + ((rv64_mulh m w).toNat : Int) + (c.toNat : Int)
  have hdiv : S % (2 ^ 64 : Int) = S - (2 ^ 64 : Int) * (S / (2 ^ 64 : Int)) := by
    have := Int.mul_ediv_add_emod S (2 ^ 64)
    omega
  rw [hahi_nat, hdiv]
  have hcar_z : ((alo + m * w).toNat : Int) + (c.toNat : Int) * 2 ^ 64 =
      (alo.toNat : Int) + ((m * w).toNat : Int) := by exact_mod_cast hcar
  have hmul' : ((m * w).toNat : Int) = m.toInt * w.toInt - (rv64_mulh m w).toInt * 2 ^ 64 := by
    linarith
  set q := S / (2 ^ 64 : Int)
  set sg : Int := if (rv64_mulh m w).toNat < 2 ^ 63 then 0 else 1
  have hsg : ((rv64_mulh m w).toNat : Int) = (rv64_mulh m w).toInt + sg * 2 ^ 64 := by
    dsimp only [sg]; split_ifs at hphi_mod ⊢ <;> linarith
  have hcomb : (S - 2 ^ 64 * q) * 2 ^ 64 + ((alo + m * w).toNat : Int) -
      ((ahi.toNat : Int) * 2 ^ 64 + (alo.toNat : Int) + m.toInt * w.toInt) =
      (2 ^ 128 : Int) * (sg - q) := by
    dsimp only [S]
    rw [hsg]
    linarith
  rw [hcomb, Int.mul_emod_right]

/-- Exact 3-instruction `P = 63` right-shift soundness: if `(ahi * 2^64 + alo) ≡ val (mod 2^128)`
and `-2^126 ≤ val < 2^126`, then `((ahi <<< 1) ||| (alo >>> 63)).toInt = val / 2^63`! -/
theorem mac63_shift_exact {alo ahi : BitVec 64} {val : Int}
    (hlo : -(2 ^ 126 : Int) ≤ val) (hhi : val < (2 ^ 126 : Int))
    (hmod : (((ahi.toNat : Int) * 2 ^ 64 + (alo.toNat : Int)) - val) % (2 ^ 128 : Int) = 0) :
    ((ahi <<< (1 : BitVec 6).toNat) ||| (alo >>> (63 : BitVec 6).toNat)).toInt =
      val / (2 : Int) ^ 63 := by
  have hval_eq : ahi.toInt * (2 : Int) ^ 64 + (alo.toNat : Int) = val := by
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hmod
    have halo := alo.isLt
    have hahi := ahi.isLt
    rw [bv64_toInt_eq ahi]
    by_cases hs : ahi.toNat < 2 ^ 63
    · simp only [hs, ↓reduceIte]
      have hk0 : k = 0 := by nlinarith
      nlinarith
    · simp only [hs, ↓reduceIte]
      have hk1 : k = 1 := by nlinarith
      push_cast; nlinarith
  rw [← hval_eq, int128_ediv_pow63]
  have hahi_bounds : -(2 ^ 62 : Int) ≤ ahi.toInt ∧ ahi.toInt < (2 ^ 62 : Int) := by
    have halo := alo.isLt
    constructor <;> omega
  have hsrli := bv64_srli63_msb alo
  rw [hsrli, show (1 : BitVec 6).toNat = 1 from rfl]
  have hbit_eq : ((alo.toNat : Int) / (2 : Int) ^ 63) =
      if alo.toNat < 2 ^ 63 then 0 else 1 := by
    have halo := alo.isLt
    split_ifs with h <;> omega
  rw [hbit_eq]
  have hahi_nat_cases : ahi.toNat < 2 ^ 62 ∨ 2 ^ 64 - 2 ^ 62 ≤ ahi.toNat := by
    rw [bv64_toInt_eq ahi] at hahi_bounds
    have hahi := ahi.isLt
    by_cases hs : ahi.toNat < 2 ^ 63
    · simp only [hs, ↓reduceIte] at hahi_bounds; left; omega
    · simp only [hs, ↓reduceIte] at hahi_bounds; push_cast at hahi_bounds; right; omega
  have hor_toNat : ((ahi <<< 1) ||| (if alo.toNat < 2 ^ 63 then 0#64 else 1#64)).toNat =
      (ahi <<< 1).toNat + (if alo.toNat < 2 ^ 63 then 0 else 1) := by
    split_ifs with h
    · rw [BitVec.or_zero, Nat.add_zero]
    · apply Nat.eq_of_testBit_eq; intro i
      rw [BitVec.toNat_or, Nat.testBit_or, show (1#64).toNat = 1 from rfl]
      have h0 : (ahi <<< 1).toNat % 2 = 0 := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_one]
        omega
      cases i with
      | zero =>
        have hmod1 : ((ahi <<< 1).toNat + 1) % 2 = 1 := by omega
        simp only [Nat.testBit_zero, h0, hmod1, show (1 : Nat) % 2 = 1 from rfl, decide_true]
        rfl
      | succ j =>
        have h1 : (1 : Nat).testBit (j + 1) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have : 1 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2)
            (Nat.le_self_pow (Nat.succ_ne_zero j) 2))
          rw [this]; rfl
        have hdiv : ((ahi <<< 1).toNat + 1) / 2 = (ahi <<< 1).toNat / 2 := by omega
        rw [h1, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ, hdiv]
  rw [bv64_toInt_eq, hor_toNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_one]
  rw [bv64_toInt_eq ahi]
  rcases hahi_nat_cases with hpos | hneg
  · have hlt63 : ahi.toNat < 2 ^ 63 := by omega
    have hmod : ahi.toNat * 2 % 2 ^ 64 = 2 * ahi.toNat := by omega
    rw [hmod]
    simp only [hlt63, ↓reduceIte]
    split_ifs <;> push_cast <;> omega
  · have hge63 : ¬(ahi.toNat < 2 ^ 63) := by omega
    have hahi := ahi.isLt
    have hmod : ahi.toNat * 2 % 2 ^ 64 = 2 * ahi.toNat - 2 ^ 64 := by omega
    rw [hmod]
    simp only [hge63, ↓reduceIte]
    split_ifs <;> push_cast <;> omega

/-- One iteration of the inner MAC loop (instructions 1..11, 11 steps, 13 cycles). -/
private theorem babaiMac63_body_step {regions : MemoryRegions} {image : Image} {base : Nat}
    {mBasePtr wBasePtr wEndPtr count idx : Nat} {s : State}
    (hslice : SliceAt image base babaiMac63Code)
    (hmBuf : BufOk regions image mBasePtr count false)
    (hwBuf : BufOk regions image wBasePtr count false)
    (hidx : idx < count) (hwEnd : wEndPtr = wBasePtr + 8 * count)
    (hwEnd_lt : wBasePtr + 8 * count < 2 ^ 64)
    (hpc : s.pc = pcAt (base + 1))
    (hmPtr : s.getReg .x17 = BitVec.ofNat 64 (mBasePtr + 8 * idx))
    (hwPtr : s.getReg .x31 = BitVec.ofNat 64 (wBasePtr + 8 * idx))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 wEndPtr) :
    ∃ s' : State, GuardedRuns regions image s s' 11 13 ∧
      s'.pc = pcAt (base + if idx + 1 < count then 1 else 12) ∧
      s'.mem = s.mem ∧
      s'.getReg .x17 = BitVec.ofNat 64 (mBasePtr + 8 * (idx + 1)) ∧
      s'.getReg .x31 = BitVec.ofNat 64 (wBasePtr + 8 * (idx + 1)) ∧
      (∀ r, Mac63Preserved r → s'.getReg r = s.getReg r) ∧
      ((((s'.getReg .x6).toNat : Int) * 2 ^ 64 + ((s'.getReg .x5).toNat : Int)) -
        ((((s.getReg .x6).toNat : Int) * 2 ^ 64 + ((s.getReg .x5).toNat : Int)) +
          (rdW s (mBasePtr + 8 * idx)).toInt * (rdW s (wBasePtr + 8 * idx)).toInt)) %
        (2 ^ 128 : Int) = 0 := by
  have hm_addr : s.getReg .x17 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (mBasePtr + 8 * idx) := by
    rw [hmPtr, sext12_zero, BitVec.add_zero]
  obtain ⟨s1, r1, hpc1, hm1, hx7_1, hr1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc) hpc
      hmBuf hidx hm_addr (by decide)
  have hw_addr : s1.getReg .x31 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (wBasePtr + 8 * idx) := by
    rw [hr1 .x31 (by decide), hwPtr, sext12_zero, BitVec.add_zero]
  obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc1) hpc1
      hwBuf hidx hw_addr (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx30_4, hr4⟩ :=
    step_mulh_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc7) hpc7 (by decide)
  have h17_8 : s8.getReg .x17 = BitVec.ofNat 64 (mBasePtr + 8 * idx) := by
    rw [hr8 .x17 (by decide), hr7 .x17 (by decide), hr6 .x17 (by decide), hr5 .x17 (by decide),
        hr4 .x17 (by decide), hr3 .x17 (by decide), hr2 .x17 (by decide), hr1 .x17 (by decide), hmPtr]
  obtain ⟨s9, r9, hpc9, hm9, hx17_9, hr9⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc8) hpc8
      (by decide) h17_8 (by decide)
  have h31_9 : s9.getReg .x31 = BitVec.ofNat 64 (wBasePtr + 8 * idx) := by
    rw [hr9 .x31 (by decide), hr8 .x31 (by decide), hr7 .x31 (by decide), hr6 .x31 (by decide),
        hr5 .x31 (by decide), hr4 .x31 (by decide), hr3 .x31 (by decide), hr2 .x31 (by decide),
        hr1 .x31 (by decide), hwPtr]
  obtain ⟨s10, r10, hpc10, hm10, hx31_10, hr10⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc9) hpc9
      (by decide) h31_9 (by decide)
  have hmem10 : s10.mem = s.mem :=
    hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans
      (hm2.trans hm1))))))))
  have hm_val : s2.getReg .x7 = rdW s (mBasePtr + 8 * idx) := by
    rw [hr2 .x7 (by decide), hx7_1]
  have hw_val : s2.getReg .x28 = rdW s (wBasePtr + 8 * idx) := by
    rw [hx28_2]; unfold rdW MachineState.getMem; rw [hm1]
  have hp_lo : s4.getReg .x29 = rdW s (mBasePtr + 8 * idx) * rdW s (wBasePtr + 8 * idx) := by
    rw [hr4 .x29 (by decide), hx29_3, hm_val, hw_val]
  have hp_hi : s4.getReg .x30 = rv64_mulh (rdW s (mBasePtr + 8 * idx)) (rdW s (wBasePtr + 8 * idx)) := by
    rw [hx30_4, hr3 .x7 (by decide), hr3 .x28 (by decide), hm_val, hw_val]
  have halo4 : s4.getReg .x5 = s.getReg .x5 := by
    rw [hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5 (by decide)]
  have hahi6 : s6.getReg .x6 = s.getReg .x6 := by
    rw [hr6 .x6 (by decide), hr5 .x6 (by decide), hr4 .x6 (by decide), hr3 .x6 (by decide),
        hr2 .x6 (by decide), hr1 .x6 (by decide)]
  have hx5_10 : s10.getReg .x5 =
      s.getReg .x5 + rdW s (mBasePtr + 8 * idx) * rdW s (wBasePtr + 8 * idx) := by
    rw [hr10 .x5 (by decide), hr9 .x5 (by decide), hr8 .x5 (by decide), hr7 .x5 (by decide),
        hr6 .x5 (by decide), hx5_5, halo4, hp_lo]
  have hx6_10 : s10.getReg .x6 =
      s.getReg .x6 + rv64_mulh (rdW s (mBasePtr + 8 * idx)) (rdW s (wBasePtr + 8 * idx)) +
        (if BitVec.ult (s.getReg .x5 + rdW s (mBasePtr + 8 * idx) * rdW s (wBasePtr + 8 * idx))
            (rdW s (mBasePtr + 8 * idx) * rdW s (wBasePtr + 8 * idx)) then 1#64 else 0#64) := by
    rw [hr10 .x6 (by decide), hr9 .x6 (by decide), hx6_8, hx6_7, hahi6,
        hr6 .x30 (by decide), hr5 .x30 (by decide), hp_hi,
        hr7 .x7 (by decide), hx7_6, hx5_5, halo4, hr5 .x29 (by decide), hp_lo]
  have h10_10 : s10.getReg .x10 = BitVec.ofNat 64 wEndPtr := by
    rw [hr10 .x10 (by decide), hr9 .x10 (by decide), hr8 .x10 (by decide), hr7 .x10 (by decide),
        hr6 .x10 (by decide), hr5 .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide),
        hr2 .x10 (by decide), hr1 .x10 (by decide), hx10]
  have h17_10 : s10.getReg .x17 = BitVec.ofNat 64 (mBasePtr + 8 * (idx + 1)) := by
    rw [hr10 .x17 (by decide), hx17_9, show mBasePtr + 8 * idx + 8 = mBasePtr + 8 * (idx + 1) by omega]
  have h31_10 : s10.getReg .x31 = BitVec.ofNat 64 (wBasePtr + 8 * (idx + 1)) := by
    rw [hx31_10, show wBasePtr + 8 * idx + 8 = wBasePtr + 8 * (idx + 1) by omega]
  have hpres10 : ∀ r, Mac63Preserved r → s10.getReg r = s.getReg r := by
    intro r ⟨h5, h6, h7, h17, h28, h29, h30, h31⟩
    rw [hr10 r h31, hr9 r h17, hr8 r h6, hr7 r h6, hr6 r h7, hr5 r h5, hr4 r h30, hr3 r h29,
        hr2 r h28, hr1 r h7]
  have r_pre : GuardedRuns regions image s s10 10 12 :=
    (((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10)
  by_cases hmore : idx + 1 < count
  · have hne : s10.getReg .x31 ≠ s10.getReg .x10 := by
      rw [h31_10, h10_10, hwEnd]; intro h
      have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), bv64_toNat_eq hwEnd_lt] at this
      omega
    have hpc10' : s10.pc = pcAt (base + 11) := hpc10
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc10')
        hpc10' hne (pcAt_add_signExtend13_rel (base := base) (fromIdx := 11) (toIdx := 1) (by omega) (by omega))
    refine ⟨s11, r_pre.thenDo r11, by simp only [hmore, ↓reduceIte]; exact hpc11,
      hm11.trans hmem10, (hr11 .x17).trans h17_10, (hr11 .x31).trans h31_10,
      fun r hr => (hr11 r).trans (hpres10 r hr), ?_⟩
    rw [hr11 .x6, hr11 .x5, hx6_10, hx5_10]
    exact mac63_step_mod128 (s.getReg .x5) (s.getReg .x6)
      (rdW s (mBasePtr + 8 * idx)) (rdW s (wBasePtr + 8 * idx))
  · have heq : s10.getReg .x31 = s10.getReg .x10 := by
      rw [h31_10, h10_10, hwEnd, show idx + 1 = count by omega]
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc10)
        hpc10 heq
    refine ⟨s11, r_pre.thenDo r11, by simp only [hmore, ↓reduceIte]; exact hpc11,
      hm11.trans hmem10, (hr11 .x17).trans h17_10, (hr11 .x31).trans h31_10,
      fun r hr => (hr11 r).trans (hpres10 r hr), ?_⟩
    rw [hr11 .x6, hr11 .x5, hx6_10, hx5_10]
    exact mac63_step_mod128 (s.getReg .x5) (s.getReg .x6)
      (rdW s (mBasePtr + 8 * idx)) (rdW s (wBasePtr + 8 * idx))

/-- Master specification of `babaiMac63Code` (exact `11 * count + 4` steps, `13 * count + 4` cycles,
zero memory writes): computes `x5 = BitVec.ofInt 64 ((off + ∑_{i < count} M_i * w_i) / 2^63)`
whenever the exact mathematical sum lies in `[-2^126, 2^126)`. -/
theorem babaiMac63_spec {regions : MemoryRegions} {image : Image} {base : Nat}
    {mBasePtr wBasePtr count off : Nat} {s : State}
    (hslice : SliceAt image base babaiMac63Code)
    (hmBuf : BufOk regions image mBasePtr count false)
    (hwBuf : BufOk regions image wBasePtr count false)
    (hwEnd_lt : wBasePtr + 8 * count < 2 ^ 64)
    (hoff_lt : off < 2 ^ 63)
    (hpc : s.pc = pcAt base)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 off)
    (hx6 : s.getReg .x6 = 0#64)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 mBasePtr)
    (hx31 : s.getReg .x31 = BitVec.ofNat 64 wBasePtr)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (wBasePtr + 8 * count))
    (hsum_lo : -(2 ^ 126 : Int) ≤
      (∑ i ∈ Finset.range count,
        (rdW s (mBasePtr + 8 * i)).toInt * (rdW s (wBasePtr + 8 * i)).toInt) + (off : Int))
    (hsum_hi :
      (∑ i ∈ Finset.range count,
        (rdW s (mBasePtr + 8 * i)).toInt * (rdW s (wBasePtr + 8 * i)).toInt) + (off : Int) <
        (2 ^ 126 : Int)) :
    ∃ s' : State, GuardedRuns regions image s s' (11 * count + 4) (13 * count + 4) ∧
      s'.pc = pcAt (base + 15) ∧ s'.mem = s.mem ∧
      s'.getReg .x17 = BitVec.ofNat 64 (mBasePtr + 8 * count) ∧
      s'.getReg .x31 = BitVec.ofNat 64 (wBasePtr + 8 * count) ∧
      (∀ r, Mac63Preserved r → s'.getReg r = s.getReg r) ∧
      (s'.getReg .x5).toInt =
        ((∑ i ∈ Finset.range count,
          (rdW s (mBasePtr + 8 * i)).toInt * (rdW s (wBasePtr + 8 * i)).toInt) + (off : Int)) /
          (2 : Int) ^ 63 := by
  have hwlt : wBasePtr + 8 * count ≤ 2 ^ 64 := hwBuf.lt_pow64
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  -- Helper for final 3-instruction P=63 shift (instrs 12, 13, 14)
  have hshift : ∀ (st : State), st.pc = pcAt (base + 12) → st.mem = s.mem →
      st.getReg .x17 = BitVec.ofNat 64 (mBasePtr + 8 * count) →
      st.getReg .x31 = BitVec.ofNat 64 (wBasePtr + 8 * count) →
      (∀ r, Mac63Preserved r → st.getReg r = s.getReg r) →
      ((((st.getReg .x6).toNat : Int) * 2 ^ 64 + ((st.getReg .x5).toNat : Int)) -
        ((∑ i ∈ Finset.range count,
          (rdW s (mBasePtr + 8 * i)).toInt * (rdW s (wBasePtr + 8 * i)).toInt) + (off : Int))) %
        (2 ^ 128 : Int) = 0 →
      ∃ sf : State, GuardedRuns regions image st sf 3 3 ∧
        sf.pc = pcAt (base + 15) ∧ sf.mem = s.mem ∧
        sf.getReg .x17 = BitVec.ofNat 64 (mBasePtr + 8 * count) ∧
        sf.getReg .x31 = BitVec.ofNat 64 (wBasePtr + 8 * count) ∧
        (∀ r, Mac63Preserved r → sf.getReg r = s.getReg r) ∧
        (sf.getReg .x5).toInt =
          ((∑ i ∈ Finset.range count,
            (rdW s (mBasePtr + 8 * i)).toInt * (rdW s (wBasePtr + 8 * i)).toInt) + (off : Int)) /
            (2 : Int) ^ 63 := by
    intro st hpc12 hm12 h17_12 h31_12 hpres12 hmod12
    obtain ⟨t1, rt1, hpct1, hmt1, hx29, hrt1⟩ :=
      step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc12)
        hpc12 (by decide)
    obtain ⟨t2, rt2, hpct2, hmt2, hx30, hrt2⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct1)
        hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx5_3, hrt3⟩ :=
      step_or_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct2)
        hpct2 (by decide)
    refine ⟨t3, (rt1.thenDo rt2).thenDo rt3, hpct3, hmt3.trans (hmt2.trans (hmt1.trans hm12)),
      (hrt3 .x17 (by decide)).trans ((hrt2 .x17 (by decide)).trans ((hrt1 .x17 (by decide)).trans h17_12)),
      (hrt3 .x31 (by decide)).trans ((hrt2 .x31 (by decide)).trans ((hrt1 .x31 (by decide)).trans h31_12)),
      fun r hr => (hrt3 r hr.1).trans ((hrt2 r hr.2.2.2.2.2.2.1).trans
        ((hrt1 r hr.2.2.2.2.2.1).trans (hpres12 r hr))), ?_⟩
    rw [hx5_3, hx30, hrt1 .x6 (by decide), hrt2 .x29 (by decide), hx29]
    exact mac63_shift_exact hsum_lo hsum_hi hmod12
  cases count with
  | zero =>
    have heq : s.getReg .x31 = s.getReg .x10 := by
      rw [hx31, hx10, Nat.mul_zero, Nat.add_zero]
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0)
        hpc0 heq (pcAt_add_signExtend13_rel (base := base) (fromIdx := 0) (toIdx := 12) (by omega) (by omega))
    have hmod0 : ((((s1.getReg .x6).toNat : Int) * 2 ^ 64 + ((s1.getReg .x5).toNat : Int)) -
        ((∑ i ∈ Finset.range 0,
          (rdW s (mBasePtr + 8 * i)).toInt * (rdW s (wBasePtr + 8 * i)).toInt) + (off : Int))) %
        (2 ^ 128 : Int) = 0 := by
      rw [hr1 .x6, hr1 .x5, hx6, hx5, bv64_toNat_eq (by decide : 0 < 2 ^ 64),
          bv64_toNat_eq (by omega : off < 2 ^ 64), Finset.sum_range_zero]
      simp only [Int.natCast_zero, Int.zero_mul, Int.zero_add, Int.sub_self, Int.zero_emod]
    obtain ⟨sf, rf, hpcf, hmf, h17f, h31f, hpresf, hx5f⟩ :=
      hshift s1 hpc1 hm1 (by rw [hr1 .x17, hx17, Nat.mul_zero, Nat.add_zero])
        (by rw [hr1 .x31, hx31, Nat.mul_zero, Nat.add_zero])
        (fun r _ => hr1 r) hmod0
    exact ⟨sf, r1.thenDo rf, hpcf, hmf, h17f, h31f, hpresf, hx5f⟩
  | succ n =>
    have hne : s.getReg .x31 ≠ s.getReg .x10 := by
      rw [hx31, hx10]; intro h
      have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), bv64_toNat_eq hwEnd_lt] at this
      omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 hne
    -- Run exact loop `idx = 0 .. n`
    let Inv : Nat → State → Prop := fun idx st =>
      st.pc = pcAt (base + if idx < n + 1 then 1 else 12) ∧
      st.mem = s.mem ∧
      st.getReg .x17 = BitVec.ofNat 64 (mBasePtr + 8 * idx) ∧
      st.getReg .x31 = BitVec.ofNat 64 (wBasePtr + 8 * idx) ∧
      (∀ r, Mac63Preserved r → st.getReg r = s.getReg r) ∧
      ((((st.getReg .x6).toNat : Int) * 2 ^ 64 + ((st.getReg .x5).toNat : Int)) -
        ((∑ i ∈ Finset.range idx,
          (rdW s (mBasePtr + 8 * i)).toInt * (rdW s (wBasePtr + 8 * i)).toInt) + (off : Int))) %
        (2 ^ 128 : Int) = 0
    have hloop : ∀ k, k ≤ n + 1 →
        ∃ sm, GuardedRuns regions image s1 sm (11 * k) (13 * k) ∧ Inv k sm := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨s1, GuardedRuns.zero regions image s1,
          by simp only [Nat.zero_lt_succ, ↓reduceIte]; exact hpc1, hm1,
          by rw [hr1 .x17, hx17, Nat.mul_zero, Nat.add_zero],
          by rw [hr1 .x31, hx31, Nat.mul_zero, Nat.add_zero],
          fun r _ => hr1 r, ?_⟩
        rw [hr1 .x6, hr1 .x5, hx6, hx5, bv64_toNat_eq (by decide : 0 < 2 ^ 64),
            bv64_toNat_eq (by omega : off < 2 ^ 64), Finset.sum_range_zero]
        simp only [Int.natCast_zero, Int.zero_mul, Int.zero_add, Int.sub_self, Int.zero_emod]
      | succ k ih =>
        obtain ⟨sm, rm, hpcm, hmm, h17m, h31m, hpresm, hmodm⟩ := ih (Nat.le_of_succ_le hk)
        have hpc_m : sm.pc = pcAt (base + 1) := by
          have hlt : k < n + 1 := hk
          simpa only [hlt, ↓reduceIte] using hpcm
        have hx10_m : sm.getReg .x10 = BitVec.ofNat 64 (wBasePtr + 8 * (n + 1)) := by
          rw [hpresm .x10 (by decide), hx10]
        obtain ⟨sm', rm', hpcm', hmm', h17m', h31m', hpresm', hstepmod⟩ :=
          babaiMac63_body_step hslice hmBuf hwBuf hk rfl hwEnd_lt hpc_m h17m h31m hx10_m
        have hmem_m' : sm'.mem = s.mem := hmm'.trans hmm
        have hrd_m : rdW sm (mBasePtr + 8 * k) = rdW s (mBasePtr + 8 * k) := by
          unfold rdW MachineState.getMem; rw [hmm]
        have hrd_w : rdW sm (wBasePtr + 8 * k) = rdW s (wBasePtr + 8 * k) := by
          unfold rdW MachineState.getMem; rw [hmm]
        rw [hrd_m, hrd_w] at hstepmod
        have hmod_new : ((((sm'.getReg .x6).toNat : Int) * 2 ^ 64 + ((sm'.getReg .x5).toNat : Int)) -
            ((∑ i ∈ Finset.range (k + 1),
              (rdW s (mBasePtr + 8 * i)).toInt * (rdW s (wBasePtr + 8 * i)).toInt) + (off : Int))) %
            (2 ^ 128 : Int) = 0 := by
          rw [Finset.sum_range_succ]
          obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero hmodm
          obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero hstepmod
          have hcomb : (((sm'.getReg .x6).toNat : Int) * 2 ^ 64 + ((sm'.getReg .x5).toNat : Int)) -
              ((∑ i ∈ Finset.range k,
                  (rdW s (mBasePtr + 8 * i)).toInt * (rdW s (wBasePtr + 8 * i)).toInt) +
                (rdW s (mBasePtr + 8 * k)).toInt * (rdW s (wBasePtr + 8 * k)).toInt + (off : Int)) =
              (2 ^ 128 : Int) * (q1 + q2) := by linarith
          rw [hcomb, Int.mul_emod_right]
        have hst_eq : 11 * k + 11 = 11 * (k + 1) := by omega
        have hcy_eq : 13 * k + 13 = 13 * (k + 1) := by omega
        refine ⟨sm', hst_eq ▸ hcy_eq ▸ rm.thenDo rm', hpcm', hmem_m', h17m', h31m',
          fun r hr => (hpresm' r hr).trans (hpresm r hr), hmod_new⟩
    obtain ⟨sm, rm, hpcm, hmm, h17m, h31m, hpresm, hmodm⟩ := hloop (n + 1) le_rfl
    have hpc12 : sm.pc = pcAt (base + 12) := by
      simpa only [Nat.lt_irrefl, ↓reduceIte] using hpcm
    obtain ⟨sf, rf, hpcf, hmf, h17f, h31f, hpresf, hx5f⟩ :=
      hshift sm hpc12 hmm h17m h31m hpresm hmodm
    have hst_tot : 1 + 11 * (n + 1) + 3 = 11 * (n + 1) + 4 := by omega
    have hcy_tot : 1 + 13 * (n + 1) + 3 = 13 * (n + 1) + 4 := by omega
    exact ⟨sf, hst_tot ▸ hcy_tot ▸ (r1.thenDo rm).thenDo rf, hpcf, hmf, h17f, h31f, hpresf, hx5f⟩

end Compressor.Babai
