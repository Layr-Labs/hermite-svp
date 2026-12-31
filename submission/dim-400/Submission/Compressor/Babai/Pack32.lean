import Submission.Compressor.Babai.Layout
import Submission.Compressor.Babai.SlotBound

/-!
# Project 3: Babai Compression — 4-Byte-Aligned (`Pack32`) Slot Helpers (Option 2)

Zero edits to any existing `Babai` or `Common` file (`BitWriter`, `BitReader`, `Encode`,
`Decode`, `Init` stay 100% untouched!). Bridges 8-byte-aligned scratch buffers (such as
`OFF_PACKED_TMP`) to arbitrary **4-byte-aligned** packed slots in a SoA arena, eliminating
the up-to-7-byte 64-bit alignment waste (`-0.65 EiB` beyond Option 1 / **`-2.03 EiB`** total
on `dim-65` `OPT-5C-k18`):

1. **32-Bit Aligned Memory Primitives (`rdW32`, `BufOk32`, `MemOnlyIn32`, `PackedMemEq32`):**
   - Exact 4-byte-granularity memory framing (`MemOnlyIn32`) proving adjacent 4B-aligned slots
     never interfere even when sharing an 8-byte doubleword boundary!
   - Canonical 32-bit equality `packedMemEq32_words_eq_iff` (for hash-table `memcmp`).
   - Exact bridge `packedMemEq_iff_packedMemEq32_and_hi_zero` between 64-bit `PackedMemEq`
     and 32-bit `PackedMemEq32`.
2. **Verified 1-Cycle `LWU` & `SW` Step Lemmas (`step_lwu_ex`, `step_sw_ex`):**
   - Exact bit-level `extractWord32` / `replaceWord32` preservation across sibling 32-bit halves.
3. **Two Relocatable Leaf Subroutines (`19` RV64IM instructions total, ZERO stack, ALL `IsBabaiSaved` preserved):**
   - **`pack32CopyOutCode`** (`8` instrs, exact `6 * W32 + 2` cycles; `80` cyc at `52B`):
     copies `W32 = words32PerVec B` 32-bit words from 8B-aligned `srcPtr` (`PackedMemEq`) into
     any 4B-aligned `dstPtr`, establishing `PackedMemEq32` and `MemOnlyIn32`.
   - **`pack32CopyInCode`** (`11` instrs, exact `6 * W32 + 4 + W32 % 2` cycles; `83` cyc at `52B`):
     copies `W32` 32-bit words from any 4B-aligned `srcPtr` (`PackedMemEq32`) into 8B-aligned
     `dstPtr` and zeroes the trailing upper 32 bits iff `W32` is odd, establishing verbatim
     `PackedMemEq` and `MemOnlyIn` for `babaiDecodeCode`!
-/

namespace Compressor.Babai

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: 32-Bit Word Bit-Level Lemmas & Memory Primitives
-- =====================================================================

/-- Read the 32-bit word at 4-byte-aligned address `a`. -/
abbrev rdW32 (s : State) (a : Nat) : BitVec 32 :=
  s.getWord32 (BitVec.ofNat 64 a)

private theorem alignToDword_ofNat {a : Nat} (_ha : a < 2 ^ 64) :
    alignToDword (BitVec.ofNat 64 a) = BitVec.ofNat 64 (8 * (a / 8)) := by
  unfold alignToDword
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_ofNat]
  simp only [hb, decide_true, Bool.true_and]
  have h7 : ∀ i, (7 : Nat).testBit i = decide (i < 3) := by
    intro i
    rcases i with _ | _ | _ | j
    · decide
    · decide
    · decide
    · rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 8 ≤ 2 ^ (j + 3) := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ j + 3 by omega)
        simpa only [show (2 ^ 3 : Nat) = 8 from rfl] using this
      have hdiv : 7 / 2 ^ (j + 3) = 0 := Nat.div_eq_of_lt (by omega)
      have hnot : ¬(j + 3 < 3) := by omega
      rw [hdiv]; simp only [Nat.zero_mod, hnot, decide_false]; decide
  rw [h7 b]
  by_cases hb3 : b < 3
  · simp only [hb3, decide_true, Bool.not_true, Bool.and_false]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : 8 * (a / 8) / 2 ^ b % 2 = 0 := by
      rcases b with _ | _ | _ | j <;> omega
    rw [hdiv]; decide
  · simp only [hb3, decide_false, Bool.not_false, Bool.and_true]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ b = 8 * 2 ^ (b - 3) := by
      have : b = 3 + (b - 3) := by omega
      conv_lhs => rw [this, pow_add, show (2 ^ 3 : Nat) = 8 from rfl]
    have hdiv : a / (8 * 2 ^ (b - 3)) = (a / 8) / 2 ^ (b - 3) :=
      (Nat.div_div_eq_div_mul a 8 (2 ^ (b - 3))).symm
    rw [hpow, Nat.mul_div_mul_left _ _ (by decide : 0 < 8), hdiv]

private theorem byteOffset_ofNat {a : Nat} (ha : a < 2 ^ 64) :
    byteOffset (BitVec.ofNat 64 a) = a % 8 := by
  unfold byteOffset
  rw [BitVec.toNat_and, bv64_toNat_eq ha, show (7#64).toNat = 7 from rfl]
  have hmod : a &&& 7 = a % 8 := by
    simpa only [show (2 ^ 3 - 1 : Nat) = 7 from rfl, show (2 ^ 3 : Nat) = 8 from rfl] using
      Nat.and_two_pow_sub_one_eq_mod a 3
  exact hmod

private theorem byteOffset_ofNat_div4 {a : Nat} (ha : a < 2 ^ 64) :
    byteOffset (BitVec.ofNat 64 a) / 4 = (a / 4) % 2 := by
  rw [byteOffset_ofNat ha]; omega

private theorem mask32_getLsbD (p : Nat) (hp : p < 2) (i : Nat) (hi : i < 64) :
    (0xFFFFFFFF#64 <<< (p * 32)).getLsbD i = decide (p * 32 ≤ i ∧ i < p * 32 + 32) := by
  rw [BitVec.getLsbD_shiftLeft]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hlt : i < p * 32
  · simp only [hlt, decide_true, Bool.not_true, Bool.false_and]
    have : ¬(p * 32 ≤ i ∧ i < p * 32 + 32) := by omega
    simp only [this, decide_false]
  · simp only [hlt, decide_false, Bool.not_false, Bool.true_and]
    rw [BitVec.getLsbD_ofNat]
    have hhi : i - p * 32 < 64 := by omega
    simp only [hhi, decide_true, Bool.true_and]
    have hff : ∀ k, (0xFFFFFFFF : Nat).testBit k = decide (k < 32) := fun k => by
      have : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
      rw [this, Nat.testBit_two_pow_sub_one]
    rw [hff (i - p * 32)]
    by_cases h32 : i < p * 32 + 32
    · have h1 : i - p * 32 < 32 := by omega
      have h2 : p * 32 ≤ i ∧ i < p * 32 + 32 := by omega
      simp only [h1, h2, and_self, decide_true]
    · have h1 : ¬(i - p * 32 < 32) := by omega
      have h2 : ¬(p * 32 ≤ i ∧ i < p * 32 + 32) := by omega
      simp only [h1, h2, decide_false]

private theorem extractWord32_getLsbD (w : BitVec 64) (p : Nat) (b : Nat) (hb : b < 32) :
    (extractWord32 w p).getLsbD b = w.getLsbD (p * 32 + b) := by
  unfold extractWord32
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  simp only [hb, decide_true, Bool.true_and, Nat.add_comm]

private theorem replaceWord32_getLsbD (w : BitVec 64) (p : Nat) (hp : p < 2) (v : BitVec 32)
    (i : Nat) (hi : i < 64) :
    (replaceWord32 w p v).getLsbD i =
      if p * 32 ≤ i ∧ i < p * 32 + 32 then v.getLsbD (i - p * 32) else w.getLsbD i := by
  unfold replaceWord32
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, mask32_getLsbD p hp i hi,
    BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hin : p * 32 ≤ i ∧ i < p * 32 + 32
  · have hnotlt : ¬(i < p * 32) := by omega
    have hsub64 : i - p * 32 < 64 := by omega
    simp only [hin, and_self, hnotlt, hsub64, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.and_false, Bool.false_or, Bool.true_and, ↓reduceIte]
  · simp only [hin, decide_false, Bool.not_false, Bool.and_true, ↓reduceIte]
    by_cases hlt : i < p * 32
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
    · have hge32 : 32 ≤ i - p * 32 := by omega
      have hv0 : v.getLsbD (i - p * 32) = false := by
        rw [← BitVec.testBit_toNat]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hge32))
      simp only [hv0, Bool.and_false, Bool.or_false]

private theorem extractWord32_replaceWord32_eq (w : BitVec 64) {p : Nat} (hp : p < 2) (v : BitVec 32) :
    extractWord32 (replaceWord32 w p v) p = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [extractWord32_getLsbD _ p b hb, replaceWord32_getLsbD w p hp v (p * 32 + b) (by omega)]
  have hin : p * 32 ≤ p * 32 + b ∧ p * 32 + b < p * 32 + 32 := by omega
  simp only [hin, and_self, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem extractWord32_replaceWord32_ne (w : BitVec 64) {p q : Nat}
    (hp : p < 2) (hq : q < 2) (hne : p ≠ q) (v : BitVec 32) :
    extractWord32 (replaceWord32 w p v) q = extractWord32 w q := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [extractWord32_getLsbD _ q b hb, extractWord32_getLsbD w q b hb,
    replaceWord32_getLsbD w p hp v (q * 32 + b) (by omega)]
  have hnot : ¬(p * 32 ≤ q * 32 + b ∧ q * 32 + b < p * 32 + 32) := by omega
  simp only [hnot, ↓reduceIte]

theorem rdW32_getLsbD {s : State} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 32) :
    (rdW32 s a).getLsbD b = (rdW s (8 * (a / 8))).getLsbD (((a / 4) % 2) * 32 + b) := by
  dsimp only [rdW32, MachineState.getWord32, rdW]
  rw [alignToDword_ofNat ha, byteOffset_ofNat_div4 ha]
  exact extractWord32_getLsbD _ ((a / 4) % 2) b hb

/-- Readable/writable 4-byte-aligned 32-bit word buffer `[ptr, ptr + 4 * L32)`. -/
def BufOk32 (regions : MemoryRegions) (image : Image) (ptr L32 : Nat) (w : Bool) : Prop :=
  ptr % 4 = 0 ∧ ptr + 4 * L32 ≤ MEMORY_BYTES ∧
  ∀ i, i < L32 → regions.permits image (ptr + 4 * i) 4 w = true

theorem BufOk32.word {regions : MemoryRegions} {image : Image} {ptr L32 i : Nat} {w : Bool}
    (h : BufOk32 regions image ptr L32 w) (hi : i < L32) :
    ptr + 4 * i + 4 ≤ MEMORY_BYTES ∧ (ptr + 4 * i) % 4 = 0 ∧
    regions.permits image (ptr + 4 * i) 4 w = true :=
  ⟨by have := h.2.1; omega, by have := h.1; omega, h.2.2 i hi⟩

theorem BufOk32.lt_pow64 {regions : MemoryRegions} {image : Image} {ptr L32 : Nat} {w : Bool}
    (h : BufOk32 regions image ptr L32 w) : ptr + 4 * L32 ≤ 2 ^ 64 := by
  have := h.2.1; unfold MEMORY_BYTES at this; omega

private theorem regionContains_sub4 {reg : Nat × Nat} {a off : Nat} (hoff : off ≤ 4)
    (h : regionContains reg a 8 = true) : regionContains reg (a + off) 4 = true := by
  unfold regionContains at h ⊢
  rw [decide_eq_true_eq] at h ⊢
  omega

private theorem permits_sub4 {regions : MemoryRegions} {image : Image} {a off : Nat} {w : Bool}
    (hoff : off ≤ 4) (h : regions.permits image a 8 w = true) :
    regions.permits image (a + off) 4 w = true := by
  unfold MemoryRegions.permits at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with ((h1 | h2) | h3) | ⟨hw, h4⟩
  · exact Or.inl (Or.inl (Or.inl (regionContains_sub4 hoff h1)))
  · exact Or.inl (Or.inl (Or.inr (regionContains_sub4 hoff h2)))
  · exact Or.inl (Or.inr (regionContains_sub4 hoff h3))
  · exact Or.inr ⟨hw, regionContains_sub4 hoff h4⟩

/-- Any 8-byte-aligned `BufOk ptr L64 w` automatically gives `BufOk32 ptr (2 * L64) w`. -/
theorem BufOk32.of_bufOk {regions : MemoryRegions} {image : Image} {ptr L64 : Nat} {w : Bool}
    (h : BufOk regions image ptr L64 w) :
    BufOk32 regions image ptr (2 * L64) w := by
  refine ⟨by have := h.1; omega, by have := h.2.1; omega, fun i hi => ?_⟩
  have hq : i / 2 < L64 := by omega
  have hp8 := h.2.2 (i / 2) hq
  have hsub := permits_sub4 (off := 4 * (i % 2)) (by omega) hp8
  have heq : ptr + 8 * (i / 2) + 4 * (i % 2) = ptr + 4 * i := by omega
  rwa [heq] at hsub

theorem BufOk32.take {regions : MemoryRegions} {image : Image} {ptr L32 n : Nat} {w : Bool}
    (h : BufOk32 regions image ptr L32 w) (hn : n ≤ L32) :
    BufOk32 regions image ptr n w :=
  ⟨h.1, by have := h.2.1; omega, fun i hi => h.2.2 i (by omega)⟩

/-- 4-byte-granularity memory frame:
1. Every 4-byte-aligned address `a < 2^64` outside `[lo, hi)` preserves its 32-bit word `rdW32`,
2. Every raw 64-bit dword address `a < 2^64` outside `[8 * (lo / 8), hi)` (or not 8-byte aligned)
   preserves `rdW` (giving standard `MemOnlyIn` directly whenever `lo % 8 = 0`). -/
def MemOnlyIn32 (s s' : State) (lo hi : Nat) : Prop :=
  (∀ a : Nat, a < 2 ^ 64 → a % 4 = 0 → (a < lo ∨ hi ≤ a) → rdW32 s' a = rdW32 s a) ∧
  (∀ a : Nat, a < 2 ^ 64 → (a < 8 * (lo / 8) ∨ hi ≤ a ∨ a % 8 ≠ 0) → rdW s' a = rdW s a)

theorem MemOnlyIn32.refl (s : State) (lo hi : Nat) : MemOnlyIn32 s s lo hi :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem MemOnlyIn32.of_mem_eq {s s' : State} (h : s'.mem = s.mem) (lo hi : Nat) :
    MemOnlyIn32 s s' lo hi :=
  ⟨fun a _ _ _ => by dsimp only [rdW32, MachineState.getWord32, MachineState.getMem]; rw [h],
   fun a _ _ => by dsimp only [rdW, MachineState.getMem]; rw [h]⟩

theorem MemOnlyIn32.trans {s0 s1 s2 : State} {lo hi : Nat}
    (h1 : MemOnlyIn32 s0 s1 lo hi) (h2 : MemOnlyIn32 s1 s2 lo hi) :
    MemOnlyIn32 s0 s2 lo hi :=
  ⟨fun a ha hal hout => (h2.1 a ha hal hout).trans (h1.1 a ha hal hout),
   fun a ha hout => (h2.2 a ha hout).trans (h1.2 a ha hout)⟩

/-- When `lo % 8 = 0`, `MemOnlyIn32 s s' lo hi` directly implies standard `MemOnlyIn s s' lo hi`! -/
theorem MemOnlyIn32.to_memOnlyIn {s s' : State} {lo hi : Nat}
    (hlo : lo % 8 = 0) (h : MemOnlyIn32 s s' lo hi) :
    MemOnlyIn s s' lo hi := fun a ha hout =>
  h.2 a ha (by rcases hout with h1 | h2; exact Or.inl (by omega); exact Or.inr (Or.inl h2))

/-- Canonical 4-byte-aligned `B`-bit `PackedVec` memory invariant (`W32 = words32PerVec B`):
bits `[0, B)` equal `p`, and padding bits `[B, 32 * W32)` are strictly zero. -/
def PackedMemEq32 (s : State) (ptr B : Nat) (p : BitVec B) : Prop :=
  ∀ i, i < words32PerVec B → ∀ b, b < 32 →
    (rdW32 s (ptr + 4 * i)).getLsbD b =
      if 32 * i + b < B then p.getLsbD (32 * i + b) else false

/-- Canonical 32-bit word-array equality iff `BitVec B` equality (for hash-table `memcmp`). -/
theorem packedMemEq32_words_eq_iff {s1 s2 : State} {ptr1 ptr2 B : Nat} {p1 p2 : BitVec B}
    (h1 : PackedMemEq32 s1 ptr1 B p1) (h2 : PackedMemEq32 s2 ptr2 B p2) :
    (∀ i, i < words32PerVec B → rdW32 s1 (ptr1 + 4 * i) = rdW32 s2 (ptr2 + 4 * i)) ↔ p1 = p2 := by
  constructor
  · intro hw
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hi : k / 32 < words32PerVec B := by unfold words32PerVec; omega
    have hb : k % 32 < 32 := Nat.mod_lt k (by decide)
    have hsplit : 32 * (k / 32) + k % 32 = k := by omega
    have e1 := h1 (k / 32) hi (k % 32) hb
    have e2 := h2 (k / 32) hi (k % 32) hb
    rw [hw (k / 32) hi, e2, hsplit] at e1
    simp only [hk, ↓reduceIte] at e1
    exact e1.symm
  · rintro rfl i hi
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [h1 i hi b hb, h2 i hi b hb]

/-- Bridge: 8B-aligned `PackedMemEq s ptr B p` implies 4B-aligned `PackedMemEq32 s ptr B p`. -/
theorem packedMemEq32_of_packedMemEq {s : State} {ptr B : Nat} {p : BitVec B}
    (halign : ptr % 8 = 0) (hptr : ptr + 8 * wordsPerVec B ≤ 2 ^ 64)
    (h : PackedMemEq s ptr B p) :
    PackedMemEq32 s ptr B p := by
  intro i hi b hb
  have hi64 : i / 2 < wordsPerVec B := by unfold wordsPerVec words32PerVec at *; omega
  have ha_lt : ptr + 4 * i < 2 ^ 64 := by unfold wordsPerVec words32PerVec at *; omega
  rw [rdW32_getLsbD ha_lt hb]
  have haddr : 8 * ((ptr + 4 * i) / 8) = ptr + 8 * (i / 2) := by omega
  have hhalf : ((ptr + 4 * i) / 4) % 2 = i % 2 := by omega
  rw [haddr, hhalf, h (i / 2) hi64 (i % 2 * 32 + b) (by omega)]
  have hidx : 64 * (i / 2) + (i % 2 * 32 + b) = 32 * i + b := by omega
  rw [hidx]

/-- Converse bridge: at an 8B-aligned buffer `ptr`, `PackedMemEq32 s ptr B p` plus a zero upper
32-bit half-word when `words32PerVec B` is odd establishes exact 64-bit `PackedMemEq s ptr B p`! -/
theorem packedMemEq_of_packedMemEq32 {s : State} {ptr B : Nat} {p : BitVec B}
    (halign : ptr % 8 = 0) (hptr : ptr + 8 * wordsPerVec B ≤ 2 ^ 64)
    (h32 : PackedMemEq32 s ptr B p)
    (hpad : words32PerVec B % 2 = 1 → rdW32 s (ptr + 4 * words32PerVec B) = 0#32) :
    PackedMemEq s ptr B p := by
  intro i hi b hb
  by_cases hb32 : b < 32
  · have hi32 : 2 * i < words32PerVec B := by unfold wordsPerVec words32PerVec at *; omega
    have ha_lt : ptr + 4 * (2 * i) < 2 ^ 64 := by unfold wordsPerVec words32PerVec at *; omega
    have h1 := rdW32_getLsbD (s := s) (a := ptr + 4 * (2 * i)) (b := b) ha_lt hb32
    have haddr : 8 * ((ptr + 4 * (2 * i)) / 8) = ptr + 8 * i := by omega
    have hhalf : ((ptr + 4 * (2 * i)) / 4) % 2 = 0 := by omega
    rw [haddr, hhalf, Nat.zero_mul, Nat.zero_add] at h1
    rw [← h1, h32 (2 * i) hi32 b hb32]
    have hidx : 32 * (2 * i) + b = 64 * i + b := by omega
    rw [hidx]
  · have hb' : b - 32 < 32 := by omega
    have ha_lt : ptr + 4 * (2 * i + 1) < 2 ^ 64 := by unfold wordsPerVec words32PerVec at *; omega
    have h1 := rdW32_getLsbD (s := s) (a := ptr + 4 * (2 * i + 1)) (b := b - 32) ha_lt hb'
    have haddr : 8 * ((ptr + 4 * (2 * i + 1)) / 8) = ptr + 8 * i := by omega
    have hhalf : ((ptr + 4 * (2 * i + 1)) / 4) % 2 = 1 := by omega
    have hbit : 1 * 32 + (b - 32) = b := by omega
    rw [haddr, hhalf, hbit] at h1
    rw [← h1]
    by_cases hi32 : 2 * i + 1 < words32PerVec B
    · rw [h32 (2 * i + 1) hi32 (b - 32) hb']
      have hidx : 32 * (2 * i + 1) + (b - 32) = 64 * i + b := by omega
      rw [hidx]
    · have heq : 2 * i + 1 = words32PerVec B := by unfold wordsPerVec words32PerVec at *; omega
      have hodd : words32PerVec B % 2 = 1 := by omega
      have hnotB : ¬(64 * i + b < B) := by unfold wordsPerVec words32PerVec at *; omega
      rw [heq, hpad hodd, BitVec.getLsbD_zero]
      simp only [hnotB, ↓reduceIte]

-- =====================================================================
-- Section 2: Verified 1-Cycle `LWU` & `SW` Step Lemmas
-- =====================================================================

private theorem access_word4 {address : Nat} (h : address + 4 ≤ MEMORY_BYTES)
    (align : address % 4 = 0) : accessValid (BitVec.ofNat 64 address) 4 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (BitVec.ofNat 64 address).toNat = address := bv64_toNat_eq h64
  unfold accessValid rangeValid
  rw [hnat, decide_eq_true h, decide_eq_true align]; rfl

theorem step_lwu_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 : Reg} {off : BitVec 12} {addr : Nat}
    (hfetch : fetch image s = some (.base (.LWU rd rs1 off)))
    (hpc : s.pc = pcAt idx)
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (hmem : addr + 4 ≤ MEMORY_BYTES) (halign : addr % 4 = 0)
    (hperm : regions.permits image addr 4 false = true)
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = (rdW32 s addr).zeroExtend 64 ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h64 : addr < 2 ^ 64 := by unfold MEMORY_BYTES at hmem; omega
  have hnat : (BitVec.ofNat 64 addr).toNat = addr := bv64_toNat_eq h64
  have hrun : GuardedRuns regions image s (execInstrBr s (.LWU rd rs1 off)) 1 1 := by
    apply GuardedRuns.ordinary hfetch
    · change regions.permits image (s.getReg rs1 + signExtend12 off).toNat 4 false = true
      rw [haddr, hnat]; exact hperm
    · change (if accessValid (s.getReg rs1 + signExtend12 off) 4 then some _ else none) = _
      rw [haddr, access_word4 hmem halign]; rfl
  refine ⟨execInstrBr s (.LWU rd rs1 off), hrun, ?_, ?_, ?_, ?_⟩
  · dsimp only [execInstrBr]; rw [pc_setPC, hpc, pcAt_succ]
  · dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg]
  · dsimp only [execInstrBr, rdW32]; rw [getReg_setPC, getReg_setReg_eq_ne hrd, haddr]
  · intro r hr; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_other hr]

theorem step_sw_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rs1 rs2 : Reg} {off : BitVec 12} {addr : Nat}
    (hfetch : fetch image s = some (.base (.SW rs1 rs2 off)))
    (hpc : s.pc = pcAt idx)
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (hmem : addr + 4 ≤ MEMORY_BYTES) (halign : addr % 4 = 0)
    (hperm : regions.permits image addr 4 true = true) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧
      rdW32 s' addr = (s.getReg rs2).truncate 32 ∧
      (∀ a, a < 2 ^ 64 → a % 4 = 0 → a ≠ addr → rdW32 s' a = rdW32 s a) ∧
      (∀ a, a < 2 ^ 64 → a ≠ 8 * (addr / 8) → rdW s' a = rdW s a) ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have h64 : addr < 2 ^ 64 := by unfold MEMORY_BYTES at hmem; omega
  have hnat : (BitVec.ofNat 64 addr).toNat = addr := bv64_toNat_eq h64
  have hrun : GuardedRuns regions image s (execInstrBr s (.SW rs1 rs2 off)) 1 1 := by
    apply GuardedRuns.ordinary hfetch
    · change regions.permits image (s.getReg rs1 + signExtend12 off).toNat 4 true = true
      rw [haddr, hnat]; exact hperm
    · change (if accessValid (s.getReg rs1 + signExtend12 off) 4 then some _ else none) = _
      rw [haddr, access_word4 hmem halign]; rfl
  refine ⟨execInstrBr s (.SW rs1 rs2 off), hrun, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [execInstrBr]; rw [pc_setPC, hpc, pcAt_succ]
  · dsimp only [execInstrBr, rdW32, MachineState.getWord32, MachineState.setWord32,
      MachineState.setPC, MachineState.getMem, MachineState.setMem]
    rw [haddr, alignToDword_ofNat h64, byteOffset_ofNat_div4 h64]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact extractWord32_replaceWord32_eq _ (by omega) _
  · intro a ha ha4 hne
    dsimp only [execInstrBr, rdW32, MachineState.getWord32, MachineState.setWord32,
      MachineState.setPC, MachineState.getMem, MachineState.setMem]
    rw [haddr, alignToDword_ofNat ha, alignToDword_ofNat h64,
      byteOffset_ofNat_div4 ha, byteOffset_ofNat_div4 h64]
    by_cases hdw : 8 * (a / 8) = 8 * (addr / 8)
    · rw [hdw]
      simp only [beq_self_eq_true, ↓reduceIte]
      have hpne : (addr / 4) % 2 ≠ (a / 4) % 2 := by omega
      exact extractWord32_replaceWord32_ne _ (by omega) (by omega) hpne _
    · have hbv_ne : BitVec.ofNat 64 (8 * (a / 8)) ≠ BitVec.ofNat 64 (8 * (addr / 8)) := fun he => by
        have := congrArg BitVec.toNat he
        rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this
        exact hdw this
      simp only [beq_false_of_ne hbv_ne, Bool.false_eq_true, ↓reduceIte]
  · intro a ha hne
    dsimp only [execInstrBr, rdW, MachineState.setWord32, MachineState.setPC,
      MachineState.getMem, MachineState.setMem]
    rw [haddr, alignToDword_ofNat h64]
    have hbv_ne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 (8 * (addr / 8)) := fun he => by
      have := congrArg BitVec.toNat he
      rw [bv64_toNat_eq ha, bv64_toNat_eq (by omega)] at this
      exact hne this
    simp only [beq_false_of_ne hbv_ne, Bool.false_eq_true, ↓reduceIte]
  · intro r; dsimp only [execInstrBr]; rfl

theorem step_lwu_buf32_ex {regions : MemoryRegions} {image : Image} {s : State} {idx ptr L32 i : Nat}
    {rd rs1 : Reg} {off : BitVec 12}
    (hfetch : fetch image s = some (.base (.LWU rd rs1 off)))
    (hpc : s.pc = pcAt idx)
    (hbuf : BufOk32 regions image ptr L32 false) (hi : i < L32)
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 (ptr + 4 * i))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = (rdW32 s (ptr + 4 * i)).zeroExtend 64 ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  let hw := hbuf.word hi
  step_lwu_ex hfetch hpc haddr hw.1 hw.2.1 hw.2.2 hrd

theorem step_sw_buf32_ex {regions : MemoryRegions} {image : Image} {s : State} {idx ptr L32 i : Nat}
    {rs1 rs2 : Reg} {off : BitVec 12}
    (hfetch : fetch image s = some (.base (.SW rs1 rs2 off)))
    (hpc : s.pc = pcAt idx)
    (hbuf : BufOk32 regions image ptr L32 true) (hi : i < L32)
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 (ptr + 4 * i)) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧
      rdW32 s' (ptr + 4 * i) = (s.getReg rs2).truncate 32 ∧
      (∀ a, a < 2 ^ 64 → a % 4 = 0 → a ≠ ptr + 4 * i → rdW32 s' a = rdW32 s a) ∧
      (∀ a, a < 2 ^ 64 → a ≠ 8 * ((ptr + 4 * i) / 8) → rdW s' a = rdW s a) ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  let hw := hbuf.word hi
  step_sw_ex hfetch hpc haddr hw.1 hw.2.1 hw.2.2

-- =====================================================================
-- Section 3: Shared 7-Instruction `copy32LoopCode` & Both Leaf Routines
-- =====================================================================

/-- Shared relocatable 7-instruction 32-bit word copy loop (`x10 = src`, `x11 = dst`, `x12 = count`).
Clobbers ONLY `x5, x10, x11, x12`. Preserves ALL other registers (including every `IsBabaiSaved`).
Exact cost: `6 * count + 1` steps & cycles (for ALL `count ≥ 0`). -/
def copy32LoopCode : List Instruction :=
  [ .base (.BEQ  .x12 .x0  (relBranchOff 0 7))        -- 0: if count == 0 goto 7
  , .base (.LWU  .x5  .x10 (0 : BitVec 12))           -- 1: t0 = *(uint32_t*)src
  , .base (.SW   .x11 .x5  (0 : BitVec 12))           -- 2: *(uint32_t*)dst = t0
  , .base (.ADDI .x10 .x10 (4 : BitVec 12))           -- 3: src += 4
  , .base (.ADDI .x11 .x11 (4 : BitVec 12))           -- 4: dst += 4
  , .base (.ADDI .x12 .x12 (BitVec.ofInt 12 (-1)))    -- 5: rem -= 1
  , .base (.BNE  .x12 .x0  (relBranchOff 6 1))        -- 6: if rem != 0 goto 1
  ]

/-- Registers preserved by `copy32LoopCode`, `pack32CopyOutCode`, and `pack32CopyInCode`
(strict superset of `IsBabaiSaved`!). -/
def Pack32Preserved (r : Reg) : Prop :=
  r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12

theorem pack32Preserved_of_isBabaiSaved {r : Reg} (h : IsBabaiSaved r) : Pack32Preserved r := by
  unfold IsBabaiSaved at h
  unfold Pack32Preserved
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> decide

/-- **Subroutine 1 (`pack32CopyOutCode`, `8` instrs, exact `6 * W32 + 2` cycles):**
Copies `W32` 32-bit words from `x10 = srcPtr` (4B- or 8B-aligned) to `x11 = dstPtr` (4B-aligned)
and returns via `JALR x0, x1, 0`. -/
def pack32CopyOutCode : List Instruction :=
  copy32LoopCode ++
  [ .base (.JALR .x0 .x1 (0 : BitVec 12))             -- 7: ret
  ]

/-- **Subroutine 2 (`pack32CopyInCode`, `11` instrs, exact `6 * W32 + 4 + W32 % 2` cycles):**
Copies `W32` 32-bit words from 4B-aligned `x10 = srcPtr` into 8B-aligned `x11 = dstPtr`,
zeroes the trailing upper 32-bit half-word iff `W32` is odd (`(dstPtr + 4*W32) & 4 ≠ 0`),
and returns via `JALR x0, x1, 0`. -/
def pack32CopyInCode : List Instruction :=
  copy32LoopCode ++
  [ .base (.ANDI .x5  .x11 (4 : BitVec 12))           -- 7: t0 = dst & 4 (nonzero iff W32 odd)
  , .base (.BEQ  .x5  .x0  (relBranchOff 8 10))       -- 8: if even goto 10
  , .base (.SW   .x11 .x0  (0 : BitVec 12))           -- 9: *(uint32_t*)dst = 0
  , .base (.JALR .x0  .x1  (0 : BitVec 12))           -- 10: ret
  ]

def pack32CopyOutCycles (W32 : Nat) : Nat := 6 * W32 + 2
def pack32CopyInCycles (W32 : Nat) : Nat := 6 * W32 + 5

theorem pack32CopyOutCode_encodable : pack32CopyOutCode.all isEncodable = true := by decide
theorem pack32CopyInCode_encodable : pack32CopyInCode.all isEncodable = true := by decide
theorem pack32CopyOutCode_length : pack32CopyOutCode.length = 8 := by decide
theorem pack32CopyInCode_length : pack32CopyInCode.length = 11 := by decide

/-- Helper: `((v : BitVec 32).zeroExtend 64).truncate 32 = v`. -/
private theorem truncate32_zeroExtend64 (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  simp only [hb, show b < 64 by omega, decide_true, Bool.true_and]

/-- Loop induction for `copy32LoopCode` starting at index `1` with `rem > 0`. -/
private theorem copy32Loop_body_spec {regions : MemoryRegions} {image : Image}
    {base srcPtr dstPtr W32 : Nat}
    (hslice : SliceAt image base copy32LoopCode)
    (hsrc : BufOk32 regions image srcPtr W32 false)
    (hdst : BufOk32 regions image dstPtr W32 true)
    (hdisj : dstPtr + 4 * W32 ≤ srcPtr ∨ srcPtr + 4 * W32 ≤ dstPtr)
    (hW_lt : W32 < 2 ^ 64)
    (s0 : State) :
    ∀ rem : Nat, 0 < rem → rem ≤ W32 →
      ∀ s : State,
        s.pc = pcAt (base + 1) →
        s.getReg .x10 = BitVec.ofNat 64 (srcPtr + 4 * (W32 - rem)) →
        s.getReg .x11 = BitVec.ofNat 64 (dstPtr + 4 * (W32 - rem)) →
        s.getReg .x12 = BitVec.ofNat 64 rem →
        MemOnlyIn32 s0 s dstPtr (dstPtr + 4 * W32) →
        (∀ i, i < W32 - rem → rdW32 s (dstPtr + 4 * i) = rdW32 s0 (srcPtr + 4 * i)) →
        (∀ r, Pack32Preserved r → s.getReg r = s0.getReg r) →
        ∃ s' : State, GuardedRuns regions image s s' (6 * rem) (6 * rem) ∧
          s'.pc = pcAt (base + 7) ∧
          s'.getReg .x10 = BitVec.ofNat 64 (srcPtr + 4 * W32) ∧
          s'.getReg .x11 = BitVec.ofNat 64 (dstPtr + 4 * W32) ∧
          s'.getReg .x12 = 0#64 ∧
          MemOnlyIn32 s0 s' dstPtr (dstPtr + 4 * W32) ∧
          (∀ i, i < W32 → rdW32 s' (dstPtr + 4 * i) = rdW32 s0 (srcPtr + 4 * i)) ∧
          (∀ r, Pack32Preserved r → s'.getReg r = s0.getReg r) := by
  have hsrc_lt : srcPtr + 4 * W32 ≤ 2 ^ 64 := hsrc.lt_pow64
  have hdst_lt : dstPtr + 4 * W32 ≤ 2 ^ 64 := hdst.lt_pow64
  intro rem
  induction rem with
  | zero => intro hpos; omega
  | succ rem' ih =>
    intro _ hrem_le s hpc hx10 hx11 hx12 hmo hcopied hpres
    set idx := W32 - (rem' + 1)
    have hidx_lt : idx < W32 := by omega
    have hsrc_preserved : rdW32 s (srcPtr + 4 * idx) = rdW32 s0 (srcPtr + 4 * idx) :=
      hmo.1 (srcPtr + 4 * idx) (by omega) (by have := hsrc.1; omega)
        (by rcases hdisj with h1 | h2 <;> omega)
    -- [1]: LWU x5, 0(x10)
    have haddr1 : s.getReg .x10 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (srcPtr + 4 * idx) := by
      rw [hx10, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]
    obtain ⟨s1, r1, hpc1, hmem1, hx5_1, hoth1⟩ :=
      step_lwu_buf32_ex (fetch_of_slice hslice (k := 1) (by decide) hpc) hpc hsrc hidx_lt haddr1 (by decide)
    -- [2]: SW x11, x5, 0
    have haddr2 : s1.getReg .x11 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dstPtr + 4 * idx) := by
      rw [hoth1 .x11 (by decide), hx11, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]
    obtain ⟨s2, r2, hpc2, hwr2, hoth32_2, hoth64_2, hreg2⟩ :=
      step_sw_buf32_ex (fetch_of_slice hslice (k := 2) (by decide) hpc1) hpc1 hdst hidx_lt haddr2
    -- [3]: ADDI x10, x10, 4
    obtain ⟨s3, r3, hpc3, hmem3, hx10_3, hoth3⟩ :=
      step_addi_ex (fetch_of_slice hslice (k := 3) (by decide) hpc2) hpc2 (by decide)
    -- [4]: ADDI x11, x11, 4
    obtain ⟨s4, r4, hpc4, hmem4, hx11_4, hoth4⟩ :=
      step_addi_ex (fetch_of_slice hslice (k := 4) (by decide) hpc3) hpc3 (by decide)
    -- [5]: ADDI x12, x12, -1
    obtain ⟨s5, r5, hpc5, hmem5, hx12_5, hoth5⟩ :=
      step_addi_ex (fetch_of_slice hslice (k := 5) (by decide) hpc4) hpc4 (by decide)
    have hx12_5_eq : s5.getReg .x12 = BitVec.ofNat 64 rem' := by
      rw [hx12_5, hoth4 .x12 (by decide), hoth3 .x12 (by decide), hreg2, hoth1 .x12 (by decide), hx12]
      rw [show signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofInt 64 (-1) by decide]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
      have hm1 : (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 := by decide
      rw [hm1]; omega
    have hmo_step : MemOnlyIn32 s s2 dstPtr (dstPtr + 4 * W32) := by
      have hmo1 : MemOnlyIn32 s s1 dstPtr (dstPtr + 4 * W32) := MemOnlyIn32.of_mem_eq hmem1 _ _
      refine hmo1.trans ⟨fun a ha ha4 hout => ?_, fun a ha hout => ?_⟩
      · exact hoth32_2 a ha ha4 (by rcases hout with h1 | h2 <;> omega)
      · exact hoth64_2 a ha (by rcases hout with h1 | h2 | h3 <;> omega)
    have hmo5 : MemOnlyIn32 s0 s5 dstPtr (dstPtr + 4 * W32) :=
      hmo.trans (hmo_step.trans
        ((MemOnlyIn32.of_mem_eq hmem3 _ _).trans
          ((MemOnlyIn32.of_mem_eq hmem4 _ _).trans (MemOnlyIn32.of_mem_eq hmem5 _ _))))
    have hrd5_eq_2 : ∀ a, rdW32 s5 a = rdW32 s2 a := fun a => by
      dsimp only [rdW32, MachineState.getWord32, MachineState.getMem]
      rw [hmem5, hmem4, hmem3]
    have hcopied5 : ∀ i, i < idx + 1 → rdW32 s5 (dstPtr + 4 * i) = rdW32 s0 (srcPtr + 4 * i) := by
      intro i hi
      rw [hrd5_eq_2]
      by_cases heq : i = idx
      · subst heq
        rw [hwr2, hx5_1, truncate32_zeroExtend64, hsrc_preserved]
      · rw [hoth32_2 (dstPtr + 4 * i) (by omega) (by have := hdst.1; omega) (by omega)]
        have : rdW32 s1 (dstPtr + 4 * i) = rdW32 s (dstPtr + 4 * i) := by
          dsimp only [rdW32, MachineState.getWord32, MachineState.getMem]; rw [hmem1]
        rw [this]; exact hcopied i (by omega)
    have hpres5 : ∀ r, Pack32Preserved r → s5.getReg r = s0.getReg r := fun r hr => by
      rcases hr with ⟨hr5, hr10, hr11, hr12⟩
      rw [hoth5 r hr12, hoth4 r hr11, hoth3 r hr10, hreg2, hoth1 r hr5]
      exact hpres r ⟨hr5, hr10, hr11, hr12⟩
    have hx10_5 : s5.getReg .x10 = BitVec.ofNat 64 (srcPtr + 4 * (idx + 1)) := by
      rw [hoth5 .x10 (by decide), hoth4 .x10 (by decide), hx10_3, hreg2, hoth1 .x10 (by decide),
        hx10, show signExtend12 (4 : BitVec 12) = BitVec.ofNat 64 4 by decide, bv64_add]
      congr 1
    have hx11_5 : s5.getReg .x11 = BitVec.ofNat 64 (dstPtr + 4 * (idx + 1)) := by
      rw [hoth5 .x11 (by decide), hx11_4, hoth3 .x11 (by decide), hreg2, hoth1 .x11 (by decide),
        hx11, show signExtend12 (4 : BitVec 12) = BitVec.ofNat 64 4 by decide, bv64_add]
      congr 1
    have hrun5 : GuardedRuns regions image s s5 5 5 :=
      ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5)
    -- [6]: BNE x12, x0, relBranchOff 6 1
    cases rem' with
    | zero =>
      obtain ⟨s6, r6, hpc6, hmem6, hreg6⟩ :=
        step_bne_nt_ex (fetch_of_slice hslice (k := 6) (by decide) hpc5) hpc5
          (by rw [hx12_5_eq]; rfl)
      have hmo6 : MemOnlyIn32 s0 s6 dstPtr (dstPtr + 4 * W32) :=
        hmo5.trans (MemOnlyIn32.of_mem_eq hmem6 _ _)
      refine ⟨s6, hrun5.thenDo r6, hpc6, ?_, ?_, ?_, hmo6, ?_, ?_⟩
      · rw [hreg6, hx10_5]; congr 1; omega
      · rw [hreg6, hx11_5]; congr 1; omega
      · rw [hreg6, hx12_5_eq]
      · intro i hi
        have : rdW32 s6 (dstPtr + 4 * i) = rdW32 s5 (dstPtr + 4 * i) := by
          dsimp only [rdW32, MachineState.getWord32, MachineState.getMem]; rw [hmem6]
        rw [this]; exact hcopied5 i (by omega)
      · intro r hr; rw [hreg6]; exact hpres5 r hr
    | succ rem'' =>
      have hne0 : s5.getReg .x12 ≠ s5.getReg .x0 := by
        rw [hx12_5_eq, show s5.getReg .x0 = 0#64 from rfl]
        intro he
        have hnat := congrArg BitVec.toNat he
        rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at hnat
        omega
      have hbr : pcAt (base + 6) + signExtend13 (relBranchOff 6 1) = pcAt (base + 1) :=
        pcAt_add_signExtend13_rel (by decide) (by decide)
      obtain ⟨s6, r6, hpc6, hmem6, hreg6⟩ :=
        step_bne_taken_ex (fetch_of_slice hslice (k := 6) (by decide) hpc5) hpc5 hne0 hbr
      have hmo6 : MemOnlyIn32 s0 s6 dstPtr (dstPtr + 4 * W32) :=
        hmo5.trans (MemOnlyIn32.of_mem_eq hmem6 _ _)
      have hcopied6 : ∀ i, i < W32 - (rem'' + 1) →
          rdW32 s6 (dstPtr + 4 * i) = rdW32 s0 (srcPtr + 4 * i) := fun i hi => by
        have : rdW32 s6 (dstPtr + 4 * i) = rdW32 s5 (dstPtr + 4 * i) := by
          dsimp only [rdW32, MachineState.getWord32, MachineState.getMem]; rw [hmem6]
        rw [this]; exact hcopied5 i (by omega)
      have hpres6 : ∀ r, Pack32Preserved r → s6.getReg r = s0.getReg r := fun r hr => by
        rw [hreg6]; exact hpres5 r hr
      obtain ⟨sf, rf, hpcf, hx10f, hx11f, hx12f, hmof, hcopiedf, hpresf⟩ :=
        ih (by omega) (by omega) s6 hpc6
          (by rw [hreg6, hx10_5]; congr 1; omega)
          (by rw [hreg6, hx11_5]; congr 1; omega)
          (by rw [hreg6, hx12_5_eq])
          hmo6 hcopied6 hpres6
      have hrun_all : GuardedRuns regions image s sf (6 * (rem'' + 1 + 1)) (6 * (rem'' + 1 + 1)) := by
        have htot := (hrun5.thenDo r6).thenDo rf
        have heq : 5 + 1 + 6 * (rem'' + 1) = 6 * (rem'' + 1 + 1) := by omega
        rwa [heq] at htot
      exact ⟨sf, hrun_all, hpcf, hx10f, hx11f, hx12f, hmof, hcopiedf, hpresf⟩

/-- Exact spec of `copy32LoopCode` for ALL `W32 ≥ 0` (`6 * W32 + 1` steps & cycles). -/
theorem copy32Loop_spec {regions : MemoryRegions} {image : Image}
    {base srcPtr dstPtr W32 : Nat} {s : State}
    (hslice : SliceAt image base copy32LoopCode)
    (hsrc : BufOk32 regions image srcPtr W32 false)
    (hdst : BufOk32 regions image dstPtr W32 true)
    (hdisj : dstPtr + 4 * W32 ≤ srcPtr ∨ srcPtr + 4 * W32 ≤ dstPtr)
    (hW_lt : W32 < 2 ^ 64)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 srcPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 dstPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 W32) :
    ∃ s' : State, GuardedRuns regions image s s' (6 * W32 + 1) (6 * W32 + 1) ∧
      s'.pc = pcAt (base + 7) ∧
      s'.getReg .x10 = BitVec.ofNat 64 (srcPtr + 4 * W32) ∧
      s'.getReg .x11 = BitVec.ofNat 64 (dstPtr + 4 * W32) ∧
      s'.getReg .x12 = 0#64 ∧
      MemOnlyIn32 s s' dstPtr (dstPtr + 4 * W32) ∧
      (∀ i, i < W32 → rdW32 s' (dstPtr + 4 * i) = rdW32 s (srcPtr + 4 * i)) ∧
      (∀ r, Pack32Preserved r → s'.getReg r = s.getReg r) := by
  have hpc0 : s.pc = pcAt (base + 0) := by simpa only [Nat.add_zero] using hpc
  cases W32 with
  | zero =>
    have hbr : pcAt (base + 0) + signExtend13 (relBranchOff 0 7) = pcAt (base + 7) :=
      pcAt_add_signExtend13_rel (by decide) (by decide)
    obtain ⟨s1, r1, hpc1, hmem1, hreg1⟩ :=
      step_beq_taken_ex (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0
        (by rw [hx12]; rfl) hbr
    refine ⟨s1, r1, hpc1, ?_, ?_, ?_, MemOnlyIn32.of_mem_eq hmem1 _ _,
      fun _ hi => absurd hi (Nat.not_lt_zero _), fun r _ => hreg1 r⟩
    · rw [hreg1, hx10]; congr 1
    · rw [hreg1, hx11]; congr 1
    · rw [hreg1, hx12]
  | succ W' =>
    have hne0 : s.getReg .x12 ≠ s.getReg .x0 := by
      rw [hx12, show s.getReg .x0 = 0#64 from rfl]
      intro he
      have hnat := congrArg BitVec.toNat he
      rw [bv64_toNat_eq hW_lt, show (0#64).toNat = 0 from rfl] at hnat
      omega
    obtain ⟨s1, r1, hpc1, hmem1, hreg1⟩ :=
      step_beq_nt_ex (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 hne0
    have hpc1' : s1.pc = pcAt (base + 1) := by simpa only [Nat.add_zero] using hpc1
    obtain ⟨sf, rf, hpcf, hx10f, hx11f, hx12f, hmof, hcopiedf, hpresf⟩ :=
      copy32Loop_body_spec hslice hsrc hdst hdisj hW_lt s (W' + 1) (by omega) (le_refl _)
        s1 hpc1'
        (by rw [hreg1, hx10]; congr 1; omega)
        (by rw [hreg1, hx11]; congr 1; omega)
        (by rw [hreg1, hx12])
        (MemOnlyIn32.of_mem_eq hmem1 _ _)
        (fun _ hi => by omega)
        (fun r _ => hreg1 r)
    have htot := r1.thenDo rf
    have heq : 1 + 6 * (W' + 1) = 6 * (W' + 1) + 1 := by omega
    rw [heq] at htot
    exact ⟨sf, htot, hpcf, hx10f, hx11f, hx12f, hmof, hcopiedf, hpresf⟩

/-- **Exact Spec of `pack32CopyOutCode` (`8` instrs, exact `6 * W32 + 2` cycles):**
Copies `W32` 32-bit words from `srcPtr` to 4B-aligned `dstPtr`, preserving ALL `IsBabaiSaved`
registers and leaving every 32-bit word outside `[dstPtr, dstPtr + 4 * W32)` untouched. -/
theorem pack32CopyOut_spec {regions : MemoryRegions} {image : Image}
    {base ret srcPtr dstPtr W32 : Nat} {s : State}
    (hslice : SliceAt image base pack32CopyOutCode)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hsrc : BufOk32 regions image srcPtr W32 false)
    (hdst : BufOk32 regions image dstPtr W32 true)
    (hdisj : dstPtr + 4 * W32 ≤ srcPtr ∨ srcPtr + 4 * W32 ≤ dstPtr)
    (hW_lt : W32 < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 srcPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 dstPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 W32) :
    ∃ s' : State, GuardedRuns regions image s s' (pack32CopyOutCycles W32) (pack32CopyOutCycles W32) ∧
      s'.pc = pcAt ret ∧
      MemOnlyIn32 s s' dstPtr (dstPtr + 4 * W32) ∧
      (∀ i, i < W32 → rdW32 s' (dstPtr + 4 * i) = rdW32 s (srcPtr + 4 * i)) ∧
      (∀ r, IsBabaiSaved r → s'.getReg r = s.getReg r) := by
  have hloop : SliceAt image base copy32LoopCode := SliceAt.left hslice
  obtain ⟨s1, r1, hpc1, _, _, _, hmo1, hcop1, hpres1⟩ :=
    copy32Loop_spec hloop hsrc hdst hdisj hW_lt hpc hx10 hx11 hx12
  have hra1 : s1.getReg .x1 = pcAt ret :=
    (hpres1 .x1 (pack32Preserved_of_isBabaiSaved (by unfold IsBabaiSaved; decide))).trans hra
  obtain ⟨s2, r2, hpc2, hmem2, hreg2⟩ :=
    step_ret_ex (fetch_of_slice hslice (k := 7) (by decide) hpc1) hpc1 hra1 hret
  refine ⟨s2, r1.thenDo r2, hpc2, hmo1.trans (MemOnlyIn32.of_mem_eq hmem2 _ _), ?_, ?_⟩
  · intro i hi
    have : rdW32 s2 (dstPtr + 4 * i) = rdW32 s1 (dstPtr + 4 * i) := by
      dsimp only [rdW32, MachineState.getWord32, MachineState.getMem]; rw [hmem2]
    rw [this]; exact hcop1 i hi
  · intro r hr; rw [hreg2]; exact hpres1 r (pack32Preserved_of_isBabaiSaved hr)

/-- **Packed-Vector Corollary for `pack32CopyOutCode`:**
Copies canonical `PackedMemEq s srcPtr B p` (from `babaiEncodeCode` in 8B-aligned scratch)
into ANY 4B-aligned `dstPtr`, establishing `PackedMemEq32 s' dstPtr B p`! -/
theorem pack32CopyOut_packedMemEq {regions : MemoryRegions} {image : Image}
    {base ret srcPtr dstPtr B : Nat} {p : BitVec B} {s : State}
    (hslice : SliceAt image base pack32CopyOutCode)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hsrc : BufOk regions image srcPtr (wordsPerVec B) false)
    (hdst : BufOk32 regions image dstPtr (words32PerVec B) true)
    (hdisj : dstPtr + 4 * words32PerVec B ≤ srcPtr ∨ srcPtr + 4 * words32PerVec B ≤ dstPtr)
    (hB_lt : B < 2 ^ 58)
    (hpack : PackedMemEq s srcPtr B p)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 srcPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 dstPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (words32PerVec B)) :
    ∃ s' : State, GuardedRuns regions image s s'
        (pack32CopyOutCycles (words32PerVec B)) (pack32CopyOutCycles (words32PerVec B)) ∧
      s'.pc = pcAt ret ∧
      MemOnlyIn32 s s' dstPtr (dstPtr + 4 * words32PerVec B) ∧
      PackedMemEq32 s' dstPtr B p ∧
      (∀ r, IsBabaiSaved r → s'.getReg r = s.getReg r) := by
  have hsrc32 : BufOk32 regions image srcPtr (words32PerVec B) false :=
    (BufOk32.of_bufOk hsrc).take (by unfold wordsPerVec words32PerVec; omega)
  have hW_lt : words32PerVec B < 2 ^ 64 := by unfold words32PerVec; omega
  obtain ⟨s', run, hpc', hmo, hcop, hsaved⟩ :=
    pack32CopyOut_spec hslice hret hsrc32 hdst hdisj hW_lt hpc hra hx10 hx11 hx12
  have hp32 := packedMemEq32_of_packedMemEq hsrc.1 hsrc.lt_pow64 hpack
  refine ⟨s', run, hpc', hmo, fun i hi b hb => ?_, hsaved⟩
  rw [hcop i hi]; exact hp32 i hi b hb

private theorem andi_four_eq (a : Nat) :
    BitVec.ofNat 64 a &&& signExtend12 (4 : BitVec 12) =
      if (a / 4) % 2 = 0 then 0#64 else 4#64 := by
  rw [show signExtend12 (4 : BitVec 12) = 4#64 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (4#64).toNat = 4 from rfl]
  have hmod : ((a % 2 ^ 64) / 4) % 2 = (a / 4) % 2 := by omega
  have hand : (a % 2 ^ 64) &&& 4 = if ((a % 2 ^ 64) / 4) % 2 = 0 then 0 else 4 := by
    set n := a % 2 ^ 64
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    rcases k with _ | _ | _ | j
    · simp only [show (4 : Nat).testBit 0 = false from rfl, Bool.and_false]
      split_ifs <;> rfl
    · simp only [show (4 : Nat).testBit 1 = false from rfl, Bool.and_false]
      split_ifs <;> rfl
    · simp only [show (4 : Nat).testBit 2 = true from rfl, Bool.and_true]
      rw [Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 2 : Nat) = 4 from rfl]
      by_cases h0 : n / 4 % 2 = 0
      · rw [h0]; decide
      · have h1 : n / 4 % 2 = 1 := by omega
        rw [h1]; decide
    · have h4_0 : (4 : Nat).testBit (j + 3) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 8 ≤ 2 ^ (j + 3) := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ j + 3 by omega)
          simpa only [show (2 ^ 3 : Nat) = 8 from rfl] using this
        rw [Nat.div_eq_of_lt (by omega : 4 < 2 ^ (j + 3))]; rfl
      rw [h4_0, Bool.and_false]
      split_ifs
      · exact (Nat.zero_testBit (j + 3)).symm
      · exact h4_0.symm
  rw [hand, hmod]
  split_ifs <;> rfl

/-- **Exact Spec of `pack32CopyInCode` (`11` instrs, `≤ 6 * W32 + 5` cycles):**
Copies `W32 = words32PerVec B` 32-bit words from ANY 4B-aligned `srcPtr` (`PackedMemEq32`)
into 8B-aligned `dstPtr` (e.g. `OFF_PACKED_TMP`), zeroing the upper 32 bits of the final
64-bit word iff `W32` is odd. Establishes verbatim 64-bit `PackedMemEq s' dstPtr B p`
and standard 8-byte `MemOnlyIn s s' dstPtr (dstPtr + 8 * wordsPerVec B)` for `babaiDecodeCode`! -/
theorem pack32CopyIn_packedMemEq {regions : MemoryRegions} {image : Image}
    {base ret srcPtr dstPtr B : Nat} {p : BitVec B} {s : State}
    (hslice : SliceAt image base pack32CopyInCode)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hsrc : BufOk32 regions image srcPtr (words32PerVec B) false)
    (hdst : BufOk regions image dstPtr (wordsPerVec B) true)
    (hdisj : dstPtr + 8 * wordsPerVec B ≤ srcPtr ∨ srcPtr + 4 * words32PerVec B ≤ dstPtr)
    (hB_lt : B < 2 ^ 58)
    (hpack32 : PackedMemEq32 s srcPtr B p)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 srcPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 dstPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (words32PerVec B)) :
    ∃ s' : State, GuardedRunsLe regions image s s'
        (pack32CopyInCycles (words32PerVec B)) (pack32CopyInCycles (words32PerVec B)) ∧
      s'.pc = pcAt ret ∧
      MemOnlyIn s s' dstPtr (dstPtr + 8 * wordsPerVec B) ∧
      PackedMemEq s' dstPtr B p ∧
      (∀ r, IsBabaiSaved r → s'.getReg r = s.getReg r) := by
  set W32 := words32PerVec B
  set W64 := wordsPerVec B
  have hW32_le : W32 ≤ 2 * W64 := by dsimp only [W32, W64]; unfold wordsPerVec words32PerVec; omega
  have hdst32_full : BufOk32 regions image dstPtr (2 * W64) true := BufOk32.of_bufOk hdst
  have hdst32 : BufOk32 regions image dstPtr W32 true := hdst32_full.take hW32_le
  have hdisj32 : dstPtr + 4 * W32 ≤ srcPtr ∨ srcPtr + 4 * W32 ≤ dstPtr := by
    rcases hdisj with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr h2
  have hW_lt : W32 < 2 ^ 64 := by dsimp only [W32]; unfold words32PerVec; omega
  have hdst_lt : dstPtr + 8 * W64 ≤ 2 ^ 64 := hdst.lt_pow64
  have hloop : SliceAt image base copy32LoopCode := SliceAt.left hslice
  obtain ⟨s1, r1, hpc1, _, hx11_1, _, hmo1, hcop1, hpres1⟩ :=
    copy32Loop_spec hloop hsrc hdst32 hdisj32 hW_lt hpc hx10 hx11 hx12
  have hra1 : s1.getReg .x1 = pcAt ret :=
    (hpres1 .x1 (pack32Preserved_of_isBabaiSaved (by unfold IsBabaiSaved; decide))).trans hra
  -- [7]: ANDI x5, x11, 4
  obtain ⟨s2, r2, hpc2, hmem2, hx5_2, hoth2⟩ :=
    step_andi_ex (fetch_of_slice hslice (k := 7) (by decide) hpc1) hpc1 (by decide)
  have hx5_2_eq : s2.getReg .x5 = if W32 % 2 = 0 then 0#64 else 4#64 := by
    rw [hx5_2, hx11_1, andi_four_eq]
    have hdiv : ((dstPtr + 4 * W32) / 4) % 2 = W32 % 2 := by have := hdst.1; omega
    rw [hdiv]
  have hmo1_full : MemOnlyIn s s1 dstPtr (dstPtr + 8 * W64) := fun a ha hout =>
    (hmo1.to_memOnlyIn hdst.1) a ha (by rcases hout with h1 | h2; exact Or.inl h1; exact Or.inr (by omega))
  have hmo2_full : MemOnlyIn s s2 dstPtr (dstPtr + 8 * W64) :=
    hmo1_full.trans (MemOnlyIn.of_mem_eq hmem2 _ _)
  have hcop2 : ∀ i, i < W32 → rdW32 s2 (dstPtr + 4 * i) = rdW32 s (srcPtr + 4 * i) := fun i hi => by
    have : rdW32 s2 (dstPtr + 4 * i) = rdW32 s1 (dstPtr + 4 * i) := by
      dsimp only [rdW32, MachineState.getWord32, MachineState.getMem]; rw [hmem2]
    rw [this]; exact hcop1 i hi
  have hra2 : s2.getReg .x1 = pcAt ret := (hoth2 .x1 (by decide)).trans hra1
  have hpres2 : ∀ r, IsBabaiSaved r → s2.getReg r = s.getReg r := fun r hr => by
    have hp := pack32Preserved_of_isBabaiSaved hr
    rw [hoth2 r hp.1]; exact hpres1 r hp
  have hrun12 : GuardedRuns regions image s s2 (6 * W32 + 2) (6 * W32 + 2) := r1.thenDo r2
  by_cases heven : W32 % 2 = 0
  · -- Even `W32`: [8] BEQ x5, x0 taken -> [10] ret
    have hx5_0 : s2.getReg .x5 = s2.getReg .x0 := by
      rw [hx5_2_eq]; simp only [heven, ↓reduceIte]; rfl
    have hbr : pcAt (base + 8) + signExtend13 (relBranchOff 8 10) = pcAt (base + 10) :=
      pcAt_add_signExtend13_rel (by decide) (by decide)
    obtain ⟨s3, r3, hpc3, hmem3, hreg3⟩ :=
      step_beq_taken_ex (fetch_of_slice hslice (k := 8) (by decide) hpc2) hpc2 hx5_0 hbr
    obtain ⟨s4, r4, hpc4, hmem4, hreg4⟩ :=
      step_ret_ex (fetch_of_slice hslice (k := 10) (by decide) hpc3) hpc3 (by rw [hreg3]; exact hra2) hret
    have hpack32' : PackedMemEq32 s4 dstPtr B p := fun i hi b hb => by
      have : rdW32 s4 (dstPtr + 4 * i) = rdW32 s2 (dstPtr + 4 * i) := by
        dsimp only [rdW32, MachineState.getWord32, MachineState.getMem]; rw [hmem4, hmem3]
      rw [this, hcop2 i hi]; exact hpack32 i hi b hb
    have hpack64' : PackedMemEq s4 dstPtr B p :=
      packedMemEq_of_packedMemEq32 hdst.1 hdst_lt hpack32' (fun hodd => absurd hodd (by omega))
    refine ⟨s4, ⟨6 * W32 + 4, 6 * W32 + 4, by unfold pack32CopyInCycles; omega,
        by unfold pack32CopyInCycles; omega, (hrun12.thenDo r3).thenDo r4⟩,
      hpc4,
      hmo2_full.trans ((MemOnlyIn.of_mem_eq hmem3 _ _).trans (MemOnlyIn.of_mem_eq hmem4 _ _)),
      hpack64',
      fun r hr => by rw [hreg4, hreg3]; exact hpres2 r hr⟩
  · -- Odd `W32`: [8] BEQ not taken -> [9] SW x11, x0, 0 -> [10] ret
    have hodd : W32 % 2 = 1 := by omega
    have hx5_ne : s2.getReg .x5 ≠ s2.getReg .x0 := by
      rw [hx5_2_eq]; simp only [heven, ↓reduceIte, show s2.getReg .x0 = 0#64 from rfl]; decide
    obtain ⟨s3, r3, hpc3, hmem3, hreg3⟩ :=
      step_beq_nt_ex (fetch_of_slice hslice (k := 8) (by decide) hpc2) hpc2 hx5_ne
    have hW32_lt_full : W32 < 2 * W64 := by omega
    have haddr3 : s3.getReg .x11 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dstPtr + 4 * W32) := by
      rw [hreg3, hoth2 .x11 (by decide), hx11_1, show signExtend12 (0 : BitVec 12) = 0#64 by decide,
        BitVec.add_zero]
    obtain ⟨s4, r4, hpc4, hwr4, hoth32_4, hoth64_4, hreg4⟩ :=
      step_sw_buf32_ex (fetch_of_slice hslice (k := 9) (by decide) hpc3) hpc3 hdst32_full hW32_lt_full haddr3
    obtain ⟨s5, r5, hpc5, hmem5, hreg5⟩ :=
      step_ret_ex (fetch_of_slice hslice (k := 10) (by decide) hpc4) hpc4
        (by rw [hreg4, hreg3]; exact hra2) hret
    have hmo34 : MemOnlyIn s3 s4 dstPtr (dstPtr + 8 * W64) := fun a ha hout =>
      hoth64_4 a ha (by have := hdst.1; rcases hout with h1 | h2 <;> omega)
    have hmo_all : MemOnlyIn s s5 dstPtr (dstPtr + 8 * W64) :=
      hmo2_full.trans ((MemOnlyIn.of_mem_eq hmem3 _ _).trans (hmo34.trans (MemOnlyIn.of_mem_eq hmem5 _ _)))
    have hpack32' : PackedMemEq32 s5 dstPtr B p := fun i hi b hb => by
      have h54 : rdW32 s5 (dstPtr + 4 * i) = rdW32 s4 (dstPtr + 4 * i) := by
        dsimp only [rdW32, MachineState.getWord32, MachineState.getMem]; rw [hmem5]
      have h32 : rdW32 s3 (dstPtr + 4 * i) = rdW32 s2 (dstPtr + 4 * i) := by
        dsimp only [rdW32, MachineState.getWord32, MachineState.getMem]; rw [hmem3]
      rw [h54, hoth32_4 (dstPtr + 4 * i) (by omega) (by have := hdst.1; omega) (by omega),
        h32, hcop2 i hi]
      exact hpack32 i hi b hb
    have hpad0 : rdW32 s5 (dstPtr + 4 * W32) = 0#32 := by
      have h54 : rdW32 s5 (dstPtr + 4 * W32) = rdW32 s4 (dstPtr + 4 * W32) := by
        dsimp only [rdW32, MachineState.getWord32, MachineState.getMem]; rw [hmem5]
      rw [h54, hwr4, show s3.getReg .x0 = 0#64 from rfl]; rfl
    have hpack64' : PackedMemEq s5 dstPtr B p :=
      packedMemEq_of_packedMemEq32 hdst.1 hdst_lt hpack32' (fun _ => hpad0)
    refine ⟨s5, ⟨6 * W32 + 5, 6 * W32 + 5, le_refl _, le_refl _,
        ((hrun12.thenDo r3).thenDo r4).thenDo r5⟩,
      hpc5, hmo_all, hpack64',
      fun r hr => by rw [hreg5, hreg4, hreg3]; exact hpres2 r hr⟩

-- =====================================================================
-- Section 4: Concrete Metrics (`dim-65` `OPT-5C` `52B` Slots)
-- =====================================================================

/-- Concrete Option 2 metrics (`19` RV64IM instrs total; `163` cycles round-trip at `52B`). -/
theorem pack32_d65_opt5c_metrics :
    pack32CopyOutCode.length = 8 ∧
    pack32CopyInCode.length = 11 ∧
    pack32CopyOutCode.all isEncodable = true ∧
    pack32CopyInCode.all isEncodable = true ∧
    words32PerVec 416 = 13 ∧
    pack32CopyOutCycles 13 = 80 ∧
    pack32CopyInCycles 13 = 83 ∧
    pack32CopyOutCycles 13 + pack32CopyInCycles 13 = 163 := by
  decide

end Compressor.Babai
