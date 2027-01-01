import Submission.Compressor.Common.StepLib
import Submission.Compressor.Dual.Math

/-!
# Project 2: Dual Basis Compression — Configuration, Memory Layouts & Halfword Helpers

Provides:
1. `DualCompressCfg`: parameterized configuration for Mode A (Dual-to-Dual),
   Mode B (Dual-to-Primal, incl. compact `int16_t` `U` table), and Mode C (Self-Dual).
2. Packed column-major upper-triangular indexing (`colUpperIdx`, `upperTriIdx`)
   with exact bounds and injectivity lemmas.
3. Native 1-cycle RV64I halfword (`LH`/`SH`) step & framing lemmas (`rdH`, `getH16`,
   `HalfBufOk`, `step_lh_ex`, `step_sh_ex`) for the `int16_t` unimodular `U` table.
4. `DualLayoutA`, `DualLayoutB`, `DualLayoutC` memory buffer layouts (`BufOk` +
   disjointness + scratch byte formulas) and memory-to-`Compressor.Dual` bridges.
-/

namespace Compressor.Dual

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: Dual Compression Configuration & Mode Selector
-- =====================================================================

/-- Operating mode of the Dual Basis Compressor. -/
inductive DualMode where
  | modeA              -- Dual-to-Dual (zero matrix inversion)
  | modeB              -- Dual-to-Primal (on-the-fly size-reduced W * T = U)
  | modeCFullSelfDual  -- Mode C full self-dual single basis (k_pref = t ∧ s0 = 0)
  | modeCDisjointSplit -- Mode C disjoint prefix/suffix split (k_pref ≤ s0)
  deriving DecidableEq, Repr

/-- Parameterized configuration matching `dual-design.md` Table 4 & `dual_params.py`. -/
structure DualCompressCfg where
  /-- Ambient reduced basis rank `t` (`1 ≤ t ≤ 1024`). -/
  t : Nat
  /-- Compressed output magnitude cap `b_out` (`|Z_{ij}| ≤ H = 2^b_out - 1 < 2^b_out`). -/
  bOut : Nat
  /-- Output compressed entry limb width `L_out = ceil((bOut + 1) / 64)`. -/
  L_out : Nat
  /-- Cholesky squared diagonal `D[i]` limb width. -/
  L_D : Nat
  /-- Scaling `isqrt` fractional precision `P_sqrt` and limb width `L_sqrt`. -/
  P_sqrt : Nat
  L_sqrt : Nat
  /-- High/Low split `comp_round_tri` low precision `P_round`, limbs `L_round`,
      inner accumulator `L_acc`, and `u0` limbs `L_u0`. -/
  P_round : Nat
  L_round : Nat
  L_acc : Nat
  L_u0 : Nat
  /-- High-precision upper-triangular input precision `P_hi` and limb width `L_hi`. -/
  P_hi : Nat
  L_hi : Nat
  /-- Mode B `W * T_hat = U` precision `P_inv`, entry limbs `L_inv`, accumulator `L_inv_acc`. -/
  P_inv : Nat
  L_inv : Nat
  L_inv_acc : Nat
  /-- Dual coordinate vector `y` limb width and Mode B primal vector `z` limb width. -/
  L_y : Nat
  L_z : Nat
  /-- Dual diagonal capping bit cap (`0` disables capping; `> 0` caps spread to `2^capRhoBits`). -/
  capRhoBits : Nat := 0
  deriving DecidableEq, Repr

/-- Integer magnitude cap `H = 2^bOut - 1`. -/
def DualCompressCfg.H (cfg : DualCompressCfg) : Nat := 2 ^ cfg.bOut - 1

/-- Basic validity of a `DualCompressCfg`. -/
def DualCompressCfg.Valid (cfg : DualCompressCfg) : Prop :=
  0 < cfg.t ∧ cfg.t ≤ 1024 ∧
  0 < cfg.bOut ∧ 0 < cfg.L_out ∧ cfg.bOut + 1 ≤ 64 * cfg.L_out ∧
  0 < cfg.L_D ∧ 0 < cfg.L_sqrt ∧ 0 < cfg.P_sqrt ∧
  cfg.P_sqrt ≤ cfg.P_round ∧ cfg.P_round ≤ cfg.P_hi ∧
  0 < cfg.L_round ∧ 0 < cfg.L_acc ∧ 0 < cfg.L_u0 ∧ 0 < cfg.L_hi ∧
  0 < cfg.P_inv ∧ 0 < cfg.L_inv ∧ 0 < cfg.L_inv_acc ∧
  0 < cfg.L_y ∧ 0 < cfg.L_z

-- =====================================================================
-- Section 2: Packed Column-Major Upper-Triangular Indexing
-- =====================================================================

/-- Number of strictly upper-triangular entries `(i < j)` in a `k × k` matrix: `k*(k-1)/2`. -/
def colUpperCount (k : Nat) : Nat := k * (k - 1) / 2

/-- Column-major packed index of strictly upper entry `(i, j)` (`i < j`): `j*(j-1)/2 + i`. -/
def colUpperIdx (i j : Nat) : Nat := j * (j - 1) / 2 + i

/-- Number of inclusive upper-triangular entries `(i ≤ j)` in a `k × k` matrix: `k*(k+1)/2`. -/
def upperTriCount (k : Nat) : Nat := k * (k + 1) / 2

/-- Column-major packed index of inclusive upper entry `(i, j)` (`i ≤ j`): `j*(j+1)/2 + i`. -/
def upperTriIdx (i j : Nat) : Nat := j * (j + 1) / 2 + i

/-- Number of 8-byte words needed to store `nHalfs` packed `int16_t` entries. -/
def halfWordsFor (nHalfs : Nat) : Nat := (nHalfs + 3) / 4

theorem colUpperCount_succ (k : Nat) :
    colUpperCount (k + 1) = colUpperCount k + k := by
  unfold colUpperCount
  cases k with
  | zero => rfl
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h2 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [h2, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

theorem colUpperCount_mono {a b : Nat} (h : a ≤ b) : colUpperCount a ≤ colUpperCount b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [colUpperCount_succ]; omega

theorem colUpperIdx_lt {k i j : Nat} (hij : i < j) (hjk : j < k) :
    colUpperIdx i j < colUpperCount k := by
  unfold colUpperIdx
  have hle : colUpperCount (j + 1) ≤ colUpperCount k := colUpperCount_mono (by omega)
  rw [colUpperCount_succ] at hle
  unfold colUpperCount at hle
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hij _) hle

theorem colUpperIdx_inj {i₁ j₁ i₂ j₂ : Nat} (h1 : i₁ < j₁) (h2 : i₂ < j₂)
    (heq : colUpperIdx i₁ j₁ = colUpperIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : colUpperIdx i₁ j₁ < colUpperCount j₂ := colUpperIdx_lt h1 hlt
      have hge : colUpperCount j₂ ≤ colUpperIdx i₂ j₂ := Nat.le_add_right _ _
      omega
    · have hlt' : colUpperIdx i₂ j₂ < colUpperCount j₁ := colUpperIdx_lt h2 hgt
      have hge : colUpperCount j₁ ≤ colUpperIdx i₁ j₁ := Nat.le_add_right _ _
      omega
  subst hj
  unfold colUpperIdx at heq
  exact ⟨by omega, rfl⟩

theorem upperTriCount_succ (k : Nat) :
    upperTriCount (k + 1) = upperTriCount k + (k + 1) := by
  unfold upperTriCount
  have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

theorem upperTriCount_mono {a b : Nat} (h : a ≤ b) : upperTriCount a ≤ upperTriCount b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [upperTriCount_succ]; omega

theorem upperTriIdx_lt {k i j : Nat} (hij : i ≤ j) (hjk : j < k) :
    upperTriIdx i j < upperTriCount k := by
  unfold upperTriIdx
  have hle : upperTriCount (j + 1) ≤ upperTriCount k := upperTriCount_mono (by omega)
  rw [upperTriCount_succ] at hle
  unfold upperTriCount at hle
  have hlt : j * (j + 1) / 2 + i < j * (j + 1) / 2 + (j + 1) := Nat.add_lt_add_left (by omega) _
  exact Nat.lt_of_lt_of_le hlt hle

theorem upperTriIdx_inj {i₁ j₁ i₂ j₂ : Nat} (h1 : i₁ ≤ j₁) (h2 : i₂ ≤ j₂)
    (heq : upperTriIdx i₁ j₁ = upperTriIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : upperTriIdx i₁ j₁ < upperTriCount j₂ := upperTriIdx_lt h1 hlt
      have hge : upperTriCount j₂ ≤ upperTriIdx i₂ j₂ := Nat.le_add_right _ _
      omega
    · have hlt' : upperTriIdx i₂ j₂ < upperTriCount j₁ := upperTriIdx_lt h2 hgt
      have hge : upperTriCount j₁ ≤ upperTriIdx i₁ j₁ := Nat.le_add_right _ _
      omega
  subst hj
  unfold upperTriIdx at heq
  exact ⟨by omega, rfl⟩

/-- Exact Mode A scratch footprint in bytes (matching `dual_params.py:722`). -/
def modeAScratchBytes (cfg : DualCompressCfg) (k : Nat) : Nat :=
  let L_Ha := (cfg.bOut + cfg.P_sqrt + 64) / 64
  let L_u0_mul := max L_Ha cfg.L_hi
  8 * (k * cfg.L_sqrt + k * cfg.L_round + upperTriCount k * cfg.L_out +
       32 * max cfg.L_acc (max (2 * L_u0_mul) cfg.L_u0))

/-- Exact Mode B scratch footprint in bytes (incl. compact `int16_t` `U`, matching `dual_params.py:729`). -/
def modeBScratchBytes (cfg : DualCompressCfg) (k : Nat) : Nat :=
  let L_Ha := (cfg.bOut + cfg.P_sqrt + 64) / 64
  let L_u0_mul := max L_Ha cfg.L_inv
  8 * (k * cfg.L_sqrt + k * cfg.L_round + upperTriCount k * cfg.L_out +
       colUpperCount k * cfg.L_inv +
       32 * max cfg.L_acc (max cfg.L_inv_acc (max (2 * L_u0_mul) cfg.L_u0))) +
  8 * halfWordsFor (colUpperCount k)

-- =====================================================================
-- Section 3: Native Halfword (`LH`/`SH`) Step & Framing Helpers (`int16_t` U)
-- =====================================================================

/-- Read signed 16-bit halfword (`BitVec 16`) at 2-byte aligned address `a`. -/
abbrev rdH (s : State) (a : Nat) : BitVec 16 := s.getHalfword (BitVec.ofNat 64 a)

/-- Signed integer interpretation of the 16-bit halfword at address `a`. -/
def getH16 (s : State) (a : Nat) : Int := (rdH s a).toInt

/-- Readable/writable 8-byte-aligned backing buffer for `nHalfs` `int16_t` entries. -/
def HalfBufOk (regions : MemoryRegions) (image : Image) (ptr nHalfs : Nat) (w : Bool) : Prop :=
  ptr % 8 = 0 ∧ ptr + 8 * halfWordsFor nHalfs ≤ MEMORY_BYTES ∧
  ∀ i, i < nHalfs → regions.permits image (ptr + 2 * i) 2 w = true

private theorem regionContains_sub {reg : Nat × Nat} {a1 a2 w1 w2 : Nat}
    (h : regionContains reg a1 w1 = true) (hlo : a1 ≤ a2) (hhi : a2 + w2 ≤ a1 + w1) :
    regionContains reg a2 w2 = true := by
  unfold regionContains at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  exact ⟨by omega, by omega⟩

private theorem permits_sub {regions : MemoryRegions} {image : Image}
    {a1 a2 w1 w2 : Nat} {w : Bool}
    (h : regions.permits image a1 w1 w = true) (hlo : a1 ≤ a2) (hhi : a2 + w2 ≤ a1 + w1) :
    regions.permits image a2 w2 w = true := by
  unfold MemoryRegions.permits at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with ((h1 | h2) | h3) | ⟨h4, h5⟩
  · exact Or.inl (Or.inl (Or.inl (regionContains_sub h1 hlo hhi)))
  · exact Or.inl (Or.inl (Or.inr (regionContains_sub h2 hlo hhi)))
  · exact Or.inl (Or.inr (regionContains_sub h3 hlo hhi))
  · exact Or.inr ⟨h4, regionContains_sub h5 hlo hhi⟩

/-- Any 8-byte word `BufOk` of size `halfWordsFor nHalfs` yields `HalfBufOk` for `nHalfs` halfwords. -/
theorem BufOk.toHalfBuf {regions : MemoryRegions} {image : Image} {ptr nHalfs : Nat} {w : Bool}
    (h : BufOk regions image ptr (halfWordsFor nHalfs) w) :
    HalfBufOk regions image ptr nHalfs w := by
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  have hd : i / 4 < halfWordsFor nHalfs := by unfold halfWordsFor; omega
  have hp := h.2.2 (i / 4) hd
  exact permits_sub hp (by omega) (by omega)

theorem HalfBufOk.toRead {regions : MemoryRegions} {image : Image} {ptr nHalfs : Nat}
    (h : HalfBufOk regions image ptr nHalfs true) :
    HalfBufOk regions image ptr nHalfs false :=
  ⟨h.1, h.2.1, fun i hi => by
    have hp := h.2.2 i hi
    simp only [MemoryRegions.permits, Bool.or_eq_true, Bool.not_true, Bool.false_and,
      Bool.or_false, Bool.not_false, Bool.true_and] at hp ⊢
    exact Or.inl hp⟩

theorem HalfBufOk.half {regions : MemoryRegions} {image : Image} {ptr nHalfs i : Nat} {w : Bool}
    (h : HalfBufOk regions image ptr nHalfs w) (hi : i < nHalfs) :
    ptr + 2 * i + 2 ≤ MEMORY_BYTES ∧ (ptr + 2 * i) % 2 = 0 ∧
    regions.permits image (ptr + 2 * i) 2 w = true := by
  have h1 := h.1; have h2 := h.2.1
  unfold halfWordsFor at h2
  exact ⟨by omega, by omega, h.2.2 i hi⟩

theorem HalfBufOk.lt_pow64 {regions : MemoryRegions} {image : Image} {ptr nHalfs : Nat} {w : Bool}
    (h : HalfBufOk regions image ptr nHalfs w) : ptr + 8 * halfWordsFor nHalfs ≤ 2 ^ 64 := by
  have := h.2.1; unfold MEMORY_BYTES at this; omega

private theorem access_half2 {address : Nat} (h : address + 2 ≤ MEMORY_BYTES)
    (align : address % 2 = 0) : accessValid (BitVec.ofNat 64 address) 2 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (BitVec.ofNat 64 address).toNat = address := bv64_toNat_eq h64
  unfold accessValid rangeValid
  rw [hnat, decide_eq_true h, decide_eq_true align]; rfl

private theorem alignToDword_ofNat {a : Nat} (_ha : a < 2 ^ 64) :
    alignToDword (BitVec.ofNat 64 a) = BitVec.ofNat 64 ((a / 8) * 8) := by
  unfold alignToDword
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
      BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · have ht7 : Nat.testBit 7 i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    rw [ht7, Bool.not_true, Bool.and_false, Nat.testBit_eq_decide_div_mod_eq]
    have hmul : ((a / 8) * 8) / 2 ^ i % 2 = 0 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    exact (decide_eq_false (by omega)).symm
  · have ht7 : Nat.testBit 7 i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 8 ≤ 2 ^ i := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt (by omega)]; decide
    rw [ht7, Bool.not_false, Bool.and_true,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 8 * 2 ^ (i - 3) := by
      rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, show 3 + (i - 3) = i by omega]
    have hd1 : a / 2 ^ i = (a / 8) / 2 ^ (i - 3) := by rw [hpow, Nat.div_div_eq_div_mul]
    have hd2 : ((a / 8) * 8) / 2 ^ i = (a / 8) / 2 ^ (i - 3) := by
      rw [hpow, Nat.mul_comm (a / 8) 8, Nat.mul_div_mul_left _ _ (by decide : 0 < 8)]
    rw [hd1, hd2]

private theorem byteOffset_ofNat {a : Nat} (_ha : a < 2 ^ 64) :
    byteOffset (BitVec.ofNat 64 a) = a % 8 := by
  unfold byteOffset
  have h : BitVec.ofNat 64 a &&& 7#64 = BitVec.ofNat 64 (a % 8) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and]
    by_cases h3 : i < 3
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp only [Nat.testBit_zero, decide_true, Bool.and_true]; exact decide_eq_decide.mpr (by omega)
      · simp only [Nat.testBit_eq_decide_div_mod_eq, decide_true, Bool.and_true]; exact decide_eq_decide.mpr (by omega)
      · simp only [Nat.testBit_eq_decide_div_mod_eq, decide_true, Bool.and_true]; exact decide_eq_decide.mpr (by omega)
    · have hpow : 8 ≤ 2 ^ i := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h7 : Nat.testBit 7 i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; decide
      have hm : Nat.testBit (a % 8) i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; decide
      rw [h7, hm, Bool.and_false]
  rw [h, bv64_toNat_eq (by omega)]

private theorem testBit_0xFFFF_lt16 {i : Nat} (hi : i < 16) : (0xFFFF#64).getLsbD i = true := by
  rw [BitVec.getLsbD_ofNat, decide_eq_true (by omega), Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
         i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem testBit_0xFFFF_ge16 {k : Nat} (hk : 16 ≤ k) : (0xFFFF#64).getLsbD k = false := by
  rw [BitVec.getLsbD_ofNat]
  by_cases h64 : k < 64
  · rw [decide_eq_true h64, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 0x10000 ≤ 2 ^ k := by
      calc 0x10000 = 2 ^ 16 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    rw [Nat.div_eq_of_lt (by omega)]; decide
  · rw [decide_eq_false h64, Bool.false_and]

private theorem extractHalfword_replaceHalfword_eq (w : BitVec 64) (pos : Nat) (hpos : pos < 4)
    (h : BitVec 16) :
    extractHalfword (replaceHalfword w pos h) pos = h := by
  unfold extractHalfword replaceHalfword
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have hlt64 : pos * 16 + i < 64 := by omega
  have hnotlt : ¬(pos * 16 + i < pos * 16) := by omega
  have hsub : pos * 16 + i - pos * 16 = i := by omega
  rw [decide_eq_true hi, Bool.true_and, decide_eq_true hlt64,
      decide_eq_false hnotlt, hsub, testBit_0xFFFF_lt16 hi, decide_eq_true (by omega : i < 64)]
  simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.and_false, Bool.false_or]

private theorem extractHalfword_replaceHalfword_ne (w : BitVec 64) {p1 p2 : Nat}
    (_hp1 : p1 < 4) (hp2 : p2 < 4) (hne : p1 ≠ p2) (h : BitVec 16) :
    extractHalfword (replaceHalfword w p1 h) p2 = extractHalfword w p2 := by
  unfold extractHalfword replaceHalfword
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have hlt64 : p2 * 16 + i < 64 := by omega
  rw [decide_eq_true hi, Bool.true_and, Bool.true_and, decide_eq_true hlt64]
  by_cases hlt1 : p2 * 16 + i < p1 * 16
  · rw [decide_eq_true hlt1]
    simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.not_false,
      Bool.and_true, Bool.or_false]
  · rw [decide_eq_false hlt1]
    have hge16 : 16 ≤ p2 * 16 + i - p1 * 16 := by omega
    have hh0 : h.getLsbD (p2 * 16 + i - p1 * 16) = false :=
      BitVec.getLsbD_of_ge h (p2 * 16 + i - p1 * 16) hge16
    rw [testBit_0xFFFF_ge16 hge16, hh0]
    simp only [Bool.not_false, Bool.and_false, Bool.or_false, Bool.and_true]

/-- Fast 1-step lemma for RV64I `LH` (16-bit signed load, 1 cycle). -/
theorem step_lh_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 : Reg} {off : BitVec 12} {addr : Nat}
    (hfetch : fetch image s = some (.base (.LH rd rs1 off)))
    (hpc : s.pc = pcAt idx)
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (hmem : addr + 2 ≤ MEMORY_BYTES) (halign : addr % 2 = 0)
    (hperm : regions.permits image addr 2 false = true)
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = (rdH s addr).signExtend 64 ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h64 : addr < 2 ^ 64 := by unfold MEMORY_BYTES at hmem; omega
  have hnat : (BitVec.ofNat 64 addr).toNat = addr := bv64_toNat_eq h64
  have hrun : GuardedRuns regions image s (execInstrBr s (.LH rd rs1 off)) 1 1 := by
    apply GuardedRuns.ordinary hfetch
    · change regions.permits image (s.getReg rs1 + signExtend12 off).toNat 2 false = true
      rw [haddr, hnat]; exact hperm
    · change (if accessValid (s.getReg rs1 + signExtend12 off) 2 then some _ else none) = _
      rw [haddr, access_half2 hmem halign]; rfl
  refine ⟨execInstrBr s (.LH rd rs1 off), hrun, ?_, ?_, ?_, ?_⟩
  · dsimp only [execInstrBr]; rw [pc_setPC, hpc, pcAt_succ]
  · dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg]
  · dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq_ne hrd, haddr]
  · intro r hr; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_other hr]

/-- Fast 1-step lemma for RV64I `SH` (16-bit halfword store, 1 cycle) with exact halfword
and dword framing. -/
theorem step_sh_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rs1 rs2 : Reg} {off : BitVec 12} {addr : Nat}
    (hfetch : fetch image s = some (.base (.SH rs1 rs2 off)))
    (hpc : s.pc = pcAt idx)
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (hmem : addr + 2 ≤ MEMORY_BYTES) (halign : addr % 2 = 0)
    (hperm : regions.permits image addr 2 true = true) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧
      rdH s' addr = (s.getReg rs2).truncate 16 ∧
      (∀ a, a < 2 ^ 64 → a % 2 = 0 → a ≠ addr → rdH s' a = rdH s a) ∧
      (∀ a, a < 2 ^ 64 → a ≠ (addr / 8) * 8 → rdW s' a = rdW s a) ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have h64 : addr < 2 ^ 64 := by unfold MEMORY_BYTES at hmem; omega
  have hnat : (BitVec.ofNat 64 addr).toNat = addr := bv64_toNat_eq h64
  have hrun : GuardedRuns regions image s (execInstrBr s (.SH rs1 rs2 off)) 1 1 := by
    apply GuardedRuns.ordinary hfetch
    · change regions.permits image (s.getReg rs1 + signExtend12 off).toNat 2 true = true
      rw [haddr, hnat]; exact hperm
    · change (if accessValid (s.getReg rs1 + signExtend12 off) 2 then some _ else none) = _
      rw [haddr, access_half2 hmem halign]; rfl
  set s' := execInstrBr s (.SH rs1 rs2 off)
  have hs'_mem : ∀ w : BitVec 64,
      s'.getMem w = if w == BitVec.ofNat 64 ((addr / 8) * 8) then
        replaceHalfword (s.getMem (BitVec.ofNat 64 ((addr / 8) * 8))) ((addr % 8) / 2)
          ((s.getReg rs2).truncate 16)
      else s.getMem w := fun w => by
    dsimp only [s', execInstrBr, MachineState.setPC, MachineState.setHalfword,
      MachineState.setMem, MachineState.getMem]
    rw [haddr, alignToDword_ofNat h64, byteOffset_ofNat h64]
  refine ⟨s', hrun, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s', execInstrBr, MachineState.setPC]
    rw [hpc, pcAt_succ]
  · unfold rdH MachineState.getHalfword
    rw [alignToDword_ofNat h64, byteOffset_ofNat h64, hs'_mem]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact extractHalfword_replaceHalfword_eq _ _ (by omega) _
  · intro a ha ha2 hne
    unfold rdH MachineState.getHalfword
    rw [alignToDword_ofNat ha, byteOffset_ofNat ha, hs'_mem]
    by_cases hdw : (a / 8) * 8 = (addr / 8) * 8
    · rw [hdw]
      simp only [beq_self_eq_true, ↓reduceIte]
      have hpos_ne : (addr % 8) / 2 ≠ (a % 8) / 2 := by omega
      exact extractHalfword_replaceHalfword_ne _ (by omega) (by omega) hpos_ne _
    · have hbv_ne : BitVec.ofNat 64 ((a / 8) * 8) ≠ BitVec.ofNat 64 ((addr / 8) * 8) := fun he => by
        have := congrArg BitVec.toNat he
        rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this
        exact hdw this
      simp only [beq_false_of_ne hbv_ne, Bool.false_eq_true, ↓reduceIte]
  · intro a ha hne
    unfold rdW
    rw [hs'_mem]
    have hbv_ne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 ((addr / 8) * 8) := fun he => by
      have := congrArg BitVec.toNat he
      rw [bv64_toNat_eq ha, bv64_toNat_eq (by omega)] at this
      exact hne this
    simp only [beq_false_of_ne hbv_ne, Bool.false_eq_true, ↓reduceIte]
  · intro r
    dsimp only [s', execInstrBr, MachineState.setPC, MachineState.setHalfword, MachineState.setMem]
    cases r <;> rfl

/-- Sign-extending a 16-bit halfword to 64 bits preserves its signed integer value. -/
theorem signExtend64_toInt_eq_toInt16 (h : BitVec 16) :
    (h.signExtend 64).toInt = h.toInt := by
  rw [BitVec.toInt_signExtend, show min 64 16 = 16 from rfl]
  have hlo : -(2 ^ 15 : Int) ≤ h.toInt := by simpa using h.le_toInt
  have hhi : h.toInt < (2 ^ 15 : Int) := by simpa using h.toInt_lt
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Truncating a 64-bit word holding `v ∈ [-2^15, 2^15)` to 16 bits preserves `.toInt`. -/
theorem truncate16_toInt_eq {w : BitVec 64}
    (hlo : -(2 ^ 15 : Int) ≤ w.toInt) (hhi : w.toInt < (2 ^ 15 : Int)) :
    (w.truncate 16).toInt = w.toInt := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [bv64_toInt_eq] at hlo hhi ⊢
  have hw := w.isLt
  by_cases h : w.toNat < 2 ^ 63
  · simp only [h, ↓reduceIte] at hlo hhi ⊢
    have hlt16 : w.toNat < 2 ^ 15 := by omega
    rw [Nat.mod_eq_of_lt (by omega)]
    simp only [show 2 * w.toNat < 2 ^ 16 by omega, ↓reduceIte]
  · simp only [h, ↓reduceIte] at hlo hhi ⊢
    have hge : 2 ^ 64 - 2 ^ 15 ≤ w.toNat := by omega
    have hmod : w.toNat % 2 ^ 16 = w.toNat - (2 ^ 64 - 2 ^ 16) := by omega
    rw [hmod]
    simp only [show ¬(2 * (w.toNat - (2 ^ 64 - 2 ^ 16)) < 2 ^ 16) by omega, ↓reduceIte]
    omega

-- =====================================================================
-- Section 4: Memory-to-Matrix / Vector Interpretation Predicates
-- =====================================================================

/-- Read unsigned vector of `k` elements (`L` limbs each) starting at `ptr`. -/
def readVecU (s : State) (ptr L k : Nat) : Fin k → Nat :=
  fun i => getU s (ptr + 8 * L * i.val) L

/-- Read signed integer vector of `k` elements (`L` limbs each) starting at `ptr`. -/
def readVecS (s : State) (ptr L k : Nat) : IntVec k :=
  fun i => getS s (ptr + 8 * L * i.val) L

/-- Read packed column-major upper-triangular signed integer matrix (`k × k`, `L` limbs/entry). -/
def readUpperIntMat (s : State) (ptr L k : Nat) : IntMat k :=
  Matrix.of fun i j =>
    if i.val ≤ j.val then getS s (ptr + 8 * L * upperTriIdx i.val j.val) L else 0

/-- Read packed column-major strictly upper-triangular `int16_t` unit matrix `U ∈ SL_k(ℤ)`. -/
def readUnitUpperH16Mat (s : State) (ptr k : Nat) : IntMat k :=
  Matrix.of fun i j =>
    if i.val = j.val then 1
    else if i.val < j.val then getH16 s (ptr + 2 * colUpperIdx i.val j.val)
    else 0

theorem readUnitUpperH16Mat_isUpperTriangular (s : State) (ptr k : Nat) :
    (readUnitUpperH16Mat s ptr k).IsUpperTriangular := by
  intro i j hij
  have hji : j.val < i.val := hij
  dsimp only [readUnitUpperH16Mat, Matrix.of_apply]
  have h1 : i.val ≠ j.val := by omega
  have h2 : ¬(i.val < j.val) := by omega
  simp only [h1, h2, ↓reduceIte]

theorem readUnitUpperH16Mat_diag (s : State) (ptr k : Nat) (i : Fin k) :
    readUnitUpperH16Mat s ptr k i i = 1 := by
  dsimp only [readUnitUpperH16Mat, Matrix.of_apply]
  simp only [↓reduceIte]

theorem readUnitUpperH16Mat_det (s : State) (ptr k : Nat) :
    (readUnitUpperH16Mat s ptr k).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (readUnitUpperH16Mat_isUpperTriangular s ptr k)]
  simp only [readUnitUpperH16Mat_diag, Finset.prod_const_one]

theorem readUpperIntMat_isUpperTriangular (s : State) (ptr L k : Nat) :
    (readUpperIntMat s ptr L k).IsUpperTriangular := by
  intro i j hij
  have hji : j.val < i.val := hij
  dsimp only [readUpperIntMat, Matrix.of_apply]
  have hle : ¬(i.val ≤ j.val) := by omega
  simp only [hle, ↓reduceIte]

-- =====================================================================
-- Section 5: Structured Memory Layouts for Mode A, Mode B, Mode C
-- =====================================================================

/-- Disjointness helper for two half-open byte buffers `[a, a + na)` and `[b, b + nb)`. -/
def DisjointBuf (a na b nb : Nat) : Prop :=
  a + na ≤ b ∨ b + nb ≤ a

/-- Memory layout for Mode A (Dual-to-Dual compression + zero-padded / `Z^T u` lift). -/
structure DualLayoutA where
  D_ptr      : Nat  -- Input Cholesky squared diagonals `D[0..t-1]` (`L_D` limbs each)
  MU_ptr     : Nat  -- Input Cholesky upper-tri `MU[i<j]` (`L_hi` limbs each)
  log_ptr    : Nat  -- Scratch `u64` log2 table `logs[0..t-1]` (`t` words)
  R_cap_ptr  : Nat  -- Scratch capped diagonals `R[0..k-1]` (`L_D` limbs each)
  tau_ptr    : Nat  -- Input cap threshold `tau` (`L_D` limbs)
  alpha_ptr  : Nat  -- Scratch normalized scales `alpha[0..k-1]` (`L_sqrt` limbs each)
  U_lo_ptr   : Nat  -- Scratch low-precision `U_lo[i<j]` (`L_round` limbs each)
  Z_ptr      : Nat  -- Output compressed upper-tri `Z[i≤j]` (`L_out` limbs each)
  y_in_ptr   : Nat  -- Input dual vector `y[0..k-1]` (`L_y` limbs each)
  y_pad_ptr  : Nat  -- Output zero-padded `(0_{s0}, y)[0..t-1]` (`L_y` limbs each)
  scratch    : Nat  -- General multi-limb scratch (`scratchWords` words)
  scratchWords : Nat

/-- Memory layout for Mode B (Dual-to-Primal `W T = U` + `CompRound` + `P (U z)` lift). -/
structure DualLayoutB extends DualLayoutA where
  W_ptr      : Nat  -- Input/scratch reversed `W[i<j]` (`L_inv` limbs each)
  T_ptr      : Nat  -- Output/scratch size-reduced `T_hat[i<j]` (`L_inv` limbs each)
  U_ptr      : Nat  -- Output compact `int16_t` `U[i<j]` (`halfWordsFor (colUpperCount k)` words)
  z_in_ptr   : Nat  -- Input primal HSVP coords `z[0..k-1]` (`L_z` limbs each)
  y_lift_ptr : Nat  -- Output lifted dual coords `y = P(U z)[0..k-1]` (`L_z + 1` limbs each)

/-- Memory layout for Mode C (Self-Dual selector + adaptive dispatch). -/
structure DualLayoutC where
  D_ptr      : Nat  -- Input Cholesky squared diagonals `D[0..t-1]` (`L_D` limbs each)
  log_ptr    : Nat  -- Scratch `u64` log2 table `logs[0..t-1]` (`t` words)

end Compressor.Dual
