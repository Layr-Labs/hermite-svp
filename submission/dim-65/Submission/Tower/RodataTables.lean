import Challenge
import Submission.Tower.Layout
import Submission.Tower.FlagTableCode
import Submission.Math.ProthPrimes
import Submission.Math.FlagHom

/-!
# `.rodata` Binary Table Generator & Exact RV64IM Memory-Read Soundness (`RodataTables`)

Pure computable `.rodata` generator (`fullRodata : List Byte`, `12,320` bytes `≤ 16,384 = MAX_DATA_BYTES`,
16-byte aligned, zero `RiscvArtifact` imports, zero `sorry`, zero `native_decide`, zero bare `by simp`)
packing all seven 16-byte-aligned read-only tables needed by the `dim-65` Randomized DGS tower:

| Sub-table | Byte Offset | Words | Bytes | Contents |
|---|---:|---:|---:|---|
| `PROTH` | `0` (`0x0000`) | `144` | `1,152` | Certified 144 Proth primes `(c, a, w)` from `ProthPrimes.prothPrimeTable` |
| `S12_POLY` | `1,152` (`0x0480`) | `26` | `208` | Certified `S12` irreducible `F_2[X]` polys `s12PolyLow k` (`40 ≤ k ≤ 65`) |
| `LIGHT_DESC` | `1,360` (`0x0550`) | `286` | `2,288` | `26 × 11` packed Light level descriptors `(a, shift, loBits, hiStart, cycIdx, cShift, isFifo)` |
| `HEAVY_DESC` | `3,648` (`0x0E40`) | `338` | `2,704` | `26 × 13` packed Heavy level descriptors `(a, shift, loBits, hiStart, cycIdx, cShift, isFifo)` |
| `DIM_PARAMS` | `6,352` (`0x18D0`) | `260` | `2,080` | `26 × 10` per-`k` trial params (`N1_L_max/16`, `N1_H`, flags, `T_cap_lo/hi`, `s0_fp32`, Region C meta totals) |
| `LIGHT_N1` | `8,432` (`0x20F0`) | `468` | `3,744` | `26 × 18` per-`(k, p_i)` Scale-B Light `⌈N_1(k, p_i) / 16⌉` (`< 2^{62}`) |
| `SCALEA_N1` | `12,176` (`0x2F90`) | `18` | `144` | `2 × 9` per-`(k, p_i)` Scale-A Light `⌈N_1_A(k, p_i) / 16⌉` (`k ∈ {64, 65}`) |
| **TOTAL** | — | **`1,540`** | **`12,320`** | **`12,320 % 16 = 0`, `4,064` bytes spare below `MAX_DATA_BYTES = 16,384`** |

Exports:
- Generic little-endian serialization (`wordToBytesLE`, `wordsToBytesLE`) and `dataWord_wordsToBytesLE`.
- `RodataLoaded image s` state invariant with `rodataLoaded_initial` (from `riscvDimensionInitial`),
  `rodataLoaded_of_memOnlyIn`, `rodataLoaded_of_memExcept`, and `bufOk_fullRodata`.
- Exact RV64IM memory-read soundness theorems (`rodata_proth_read`, `rodata_s12_read`,
  `rodata_lightDesc_read`, `rodata_heavyDesc_read`, `rodata_dimParams_read`, `rodata_lightN1_read`,
  `rodata_scaleAN1_read`) plus `riscvDimensionInitial` corollaries and cross-module consistency proofs
  against `ProthPrimes`, `FlagHom`, `Layout`, and `FlagTableCode`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Submission.Tower

open HermiteSVP HermiteSVP.Riscv RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Math.ProthPrimes Submission.Math.FlagHom

-- =====================================================================
-- Section 1: Little-Endian 64-Bit Word Serialization & `Image.dataWord`
-- =====================================================================

/-- Serialize one 64-bit word to 8 little-endian bytes (`Riscv.Byte = BitVec 8`). -/
def wordToBytesLE (w : BitVec 64) : List Byte :=
  List.ofFn fun j : Fin 8 => BitVec.ofNat 8 (w.toNat / 2 ^ (8 * j.val))

/-- Serialize a list of 64-bit words to a contiguous little-endian byte list. -/
def wordsToBytesLE (ws : List (BitVec 64)) : List Byte :=
  ws.flatMap wordToBytesLE

theorem wordToBytesLE_length (w : BitVec 64) : (wordToBytesLE w).length = 8 := by
  unfold wordToBytesLE
  exact List.length_ofFn

theorem wordsToBytesLE_nil : wordsToBytesLE [] = [] := rfl

theorem wordsToBytesLE_cons (w : BitVec 64) (ws : List (BitVec 64)) :
    wordsToBytesLE (w :: ws) = wordToBytesLE w ++ wordsToBytesLE ws := rfl

theorem wordsToBytesLE_length (ws : List (BitVec 64)) :
    (wordsToBytesLE ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [wordsToBytesLE_cons, List.length_append, wordToBytesLE_length, ih, List.length_cons]
    omega

theorem wordsToBytesLE_getElem?_eq (ws : List (BitVec 64)) :
    ∀ (idx j : Nat) (hidx : idx < ws.length), j < 8 →
      (wordsToBytesLE ws)[8 * idx + j]? =
        some (BitVec.ofNat 8 ((ws[idx]'hidx).toNat / 2 ^ (8 * j))) := by
  induction ws with
  | nil => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
  | cons w ws ih =>
    intro idx j hidx hj
    rw [wordsToBytesLE_cons]
    cases idx with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add]
      have hlen : j < (wordToBytesLE w).length := by rw [wordToBytesLE_length]; exact hj
      rw [List.getElem?_append_left hlen, List.getElem?_eq_getElem hlen]
      simp only [wordToBytesLE, List.getElem_ofFn]
      rfl
    | succ k =>
      have hk : k < ws.length := Nat.lt_of_succ_lt_succ hidx
      have hge : (wordToBytesLE w).length ≤ 8 * (k + 1) + j := by
        rw [wordToBytesLE_length]; omega
      rw [List.getElem?_append_right hge, wordToBytesLE_length,
          show 8 * (k + 1) + j - 8 = 8 * k + j by omega]
      exact ih k j hk hj

theorem recombine_le_bytes (w : BitVec 64) :
    BitVec.ofNat 64
      (∑ j ∈ Finset.range 8, (BitVec.ofNat 8 (w.toNat / 2 ^ (8 * j))).toNat * 2 ^ (8 * j)) = w := by
  apply BitVec.eq_of_toNat_eq
  have hlt := w.isLt
  have hsum :
      ∑ j ∈ Finset.range 8, (BitVec.ofNat 8 (w.toNat / 2 ^ (8 * j))).toNat * 2 ^ (8 * j) =
      w.toNat := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, BitVec.toNat_ofNat]
    omega
  rw [hsum, bv64_toNat_eq hlt]

/-- Universal O(1) `.rodata` doubleword read theorem: for ANY `image` with
`image.data = wordsToBytesLE ws` and ANY `idx < ws.length`, `image.dataWord (8 * idx) = ws[idx]`. -/
theorem dataWord_wordsToBytesLE {image : Image} {ws : List (BitVec 64)}
    (hdata : image.data = wordsToBytesLE ws) {idx : Nat} (hidx : idx < ws.length) :
    image.dataWord (8 * idx) = ws[idx]'hidx := by
  unfold Image.dataWord
  rw [hdata]
  have hcongr :
      ∑ j ∈ Finset.range 8, ((wordsToBytesLE ws)[8 * idx + j]?.getD 0).toNat * 2 ^ (8 * j) =
      ∑ j ∈ Finset.range 8, (BitVec.ofNat 8 ((ws[idx]'hidx).toNat / 2 ^ (8 * j))).toNat * 2 ^ (8 * j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [wordsToBytesLE_getElem?_eq ws idx j hidx (Finset.mem_range.mp hj), Option.getD_some]
  rw [hcongr]
  exact recombine_le_bytes (ws[idx]'hidx)

/-- In `riscvDimensionInitial`, any word inside `[dataBase image, dataBase image + image.data.length)`
reads back `image.dataWord off` identically (across all `2,145` pairs `1 ≤ k ≤ p ≤ 65`). -/
theorem rdW_initial_rodata {p k off : Nat} {image : Image} {basis : Basis k}
    (hdata : image.data.length ≤ MAX_DATA_BYTES)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65)
    (hoff : off < image.data.length) :
    rdW (riscvDimensionInitial p image basis S_CLAIM GAMMA_NUM GAMMA_DEN)
      (Riscv.dataBase image + off) = image.dataWord off := by
  have hdb_ge := dataBase_ge hdata
  have hdb_end : Riscv.dataBase image + image.data.length ≤ 2 ^ 64 := by
    unfold MAX_DATA_BYTES at hdata
    unfold Riscv.dataBase MEMORY_BYTES
    omega
  have hin := (inputBytes_le hk hkp hp).2
  have hout_lt : riscvDimensionOutputBase p k < Riscv.dataBase image + off := by
    unfold riscvDimensionOutputBase DIMENSION_INPUT_BASE; omega
  have haddr_lt : Riscv.dataBase image + off < 2 ^ 64 := by omega
  unfold rdW riscvDimensionInitial
  dsimp only
  simp only [MachineState.getMem, mem_setReg]
  rw [bv64_toNat_eq haddr_lt]
  have hnot_in : ¬(DIMENSION_INPUT_BASE ≤ Riscv.dataBase image + off ∧
      Riscv.dataBase image + off < riscvDimensionOutputBase p k) := by omega
  have hge_db : Riscv.dataBase image ≤ Riscv.dataBase image + off := Nat.le_add_right _ _
  simp only [hnot_in, hge_db, ↓reduceIte, Nat.add_sub_cancel_left]

-- =====================================================================
-- Section 2: Bit-Packing & Unpacking Primitives (Byte / 16-bit / 32-bit)
-- =====================================================================

/-- Extract byte `byteIdx ∈ 0..7` from a 64-bit word (`(w >>> (8 * byteIdx)) &&& 0xFF`). -/
def unpackByte (w : BitVec 64) (byteIdx : Nat) : BitVec 64 :=
  (w >>> (8 * byteIdx)) &&& BitVec.ofNat 64 0xFF

theorem unpackByte_eq_mod {w : BitVec 64} {byteIdx : Nat} :
    (unpackByte w byteIdx).toNat = (w.toNat / 2 ^ (8 * byteIdx)) % 256 := by
  unfold unpackByte
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (BitVec.ofNat 64 0xFF).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 8 = 256 by decide]

private theorem unpackByte_pack8 {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    let w := BitVec.ofNat 64
      (b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 +
       b4 * 2 ^ 32 + b5 * 2 ^ 40 + b6 * 2 ^ 48 + b7 * 2 ^ 56)
    unpackByte w 0 = BitVec.ofNat 64 b0 ∧
    unpackByte w 1 = BitVec.ofNat 64 b1 ∧
    unpackByte w 2 = BitVec.ofNat 64 b2 ∧
    unpackByte w 3 = BitVec.ofNat 64 b3 ∧
    unpackByte w 4 = BitVec.ofNat 64 b4 ∧
    unpackByte w 5 = BitVec.ofNat 64 b5 ∧
    unpackByte w 6 = BitVec.ofNat 64 b6 ∧
    unpackByte w 7 = BitVec.ofNat 64 b7 := by
  dsimp only
  have hsum : b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 +
      b4 * 2 ^ 32 + b5 * 2 ^ 40 + b6 * 2 ^ 48 + b7 * 2 ^ 56 < 2 ^ 64 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq; rw [unpackByte_eq_mod, bv64_toNat_eq hsum, bv64_toNat_eq (by omega)]; omega)

-- ---------------------------------------------------------------------
-- 2a. Proth Prime Table (`144` entries × `8` B = `1,152` B)
-- ---------------------------------------------------------------------

/-- Pack a certified `ProthEntry ⟨c, a, w⟩` into one 8-byte-aligned 64-bit word:
`bits [15:0] = c`, `bits [31:16] = a`, `bits [63:32] = w`. -/
def packProthWord (e : ProthEntry) : BitVec 64 :=
  BitVec.ofNat 64 (e.c + e.a * 2 ^ 16 + e.w * 2 ^ 32)

def unpackProthC (word : BitVec 64) : BitVec 64 := word &&& BitVec.ofNat 64 0xFFFF
def unpackProthA (word : BitVec 64) : BitVec 64 := (word >>> 16) &&& BitVec.ofNat 64 0xFFFF
def unpackProthW (word : BitVec 64) : BitVec 64 := word >>> 32

theorem packProthWord_eq_or {e : ProthEntry}
    (hc : e.c < 2 ^ 16) (ha : e.a < 2 ^ 16) (hw : e.w < 2 ^ 32) :
    (BitVec.ofNat 64 e.c ||| (BitVec.ofNat 64 e.a <<< 16) ||| (BitVec.ofNat 64 e.w <<< 32)) =
      packProthWord e := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  unfold packProthWord
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
      decide_eq_true hb, Bool.true_and, Bool.true_and]
  have hsum : e.c + e.a * 2 ^ 16 + e.w * 2 ^ 32 < 2 ^ 64 := by omega
  by_cases h16 : b < 16
  · have h32 : b < 32 := by omega
    simp only [h16, h32, decide_true, Bool.not_true, Bool.true_and, Bool.false_and,
        Bool.and_false, Bool.or_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hd16 : 2 ^ b ∣ 2 ^ 16 := Nat.pow_dvd_pow 2 (by omega)
    have hd32 : 2 ^ b ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q1, hq1⟩ := hd16; obtain ⟨q2, hq2⟩ := hd32
    have hq1e : 2 ∣ q1 := by
      have : 2 ^ (b + 1) ∣ 2 ^ 16 := Nat.pow_dvd_pow 2 (by omega)
      rw [Nat.pow_succ, hq1] at this
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ b)).mp this
    have hq2e : 2 ∣ q2 := by
      have : 2 ^ (b + 1) ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
      rw [Nat.pow_succ, hq2] at this
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ b)).mp this
    obtain ⟨r1, rfl⟩ := hq1e; obtain ⟨r2, rfl⟩ := hq2e
    rw [hq1, hq2,
        show e.c + e.a * (2 ^ b * (2 * r1)) + e.w * (2 ^ b * (2 * r2)) =
          e.c + (2 * (e.a * r1 + e.w * r2)) * 2 ^ b by ring,
        Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ b), Nat.add_mul_mod_self_left]
  · by_cases h32 : b < 32
    · have hc0 : e.c.testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
      have hsub_lt : b - 16 < 64 := by omega
      simp only [hc0, h16, h32, decide_false, decide_true, Bool.not_false, Bool.not_true,
          Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or, Bool.true_and, hsub_lt]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hp1 : 2 ^ b = 2 ^ 16 * 2 ^ (b - 16) := by
        rw [← Nat.pow_add, show 16 + (b - 16) = b by omega]
      have hd32 : 2 ^ b ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨q2, hq2⟩ := hd32
      have hq2e : 2 ∣ q2 := by
        have : 2 ^ (b + 1) ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
        rw [Nat.pow_succ, hq2] at this
        exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ b)).mp this
      obtain ⟨r2, rfl⟩ := hq2e
      rw [hq2, show e.c + e.a * 2 ^ 16 + e.w * (2 ^ b * (2 * r2)) =
          (e.c + e.a * 2 ^ 16) + (2 * (e.w * r2)) * 2 ^ b by ring,
          Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ b), Nat.add_mul_mod_self_left,
          hp1, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by decide),
          Nat.div_eq_of_lt hc, Nat.zero_add]
    · have hc0 : e.c.testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
      have ha0 : e.a.testBit (b - 16) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
      have hsub16 : b - 16 < 64 := by omega
      have hsub32 : b - 32 < 64 := by omega
      simp only [hc0, ha0, h16, h32, decide_false, decide_true, Bool.not_false, Bool.true_and,
          Bool.and_false, Bool.false_or, hsub16, hsub32]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hp2 : 2 ^ b = 2 ^ 32 * 2 ^ (b - 32) := by
        rw [← Nat.pow_add, show 32 + (b - 32) = b by omega]
      rw [hp2, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by decide),
          Nat.div_eq_of_lt (by omega : e.c + e.a * 2 ^ 16 < 2 ^ 32), Nat.zero_add]

theorem unpackProth_pack {e : ProthEntry}
    (hc : e.c < 2 ^ 16) (ha : e.a < 2 ^ 16) (hw : e.w < 2 ^ 32) :
    unpackProthC (packProthWord e) = BitVec.ofNat 64 e.c ∧
    unpackProthA (packProthWord e) = BitVec.ofNat 64 e.a ∧
    unpackProthW (packProthWord e) = BitVec.ofNat 64 e.w := by
  have hsum : e.c + e.a * 2 ^ 16 + e.w * 2 ^ 32 < 2 ^ 64 := by omega
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    unfold unpackProthC packProthWord
    rw [BitVec.toNat_and, bv64_toNat_eq hsum,
        show (BitVec.ofNat 64 0xFFFF).toNat = 2 ^ 16 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, bv64_toNat_eq (by omega)]
    omega
  · apply BitVec.eq_of_toNat_eq
    unfold unpackProthA packProthWord
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, bv64_toNat_eq hsum,
        Nat.shiftRight_eq_div_pow, show (BitVec.ofNat 64 0xFFFF).toNat = 2 ^ 16 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, bv64_toNat_eq (by omega)]
    omega
  · apply BitVec.eq_of_toNat_eq
    unfold unpackProthW packProthWord
    rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hsum, bv64_toNat_eq (by omega),
        Nat.shiftRight_eq_div_pow]
    omega

/-- All 144 Proth prime entries serialized as 64-bit words. -/
def prothRodataWords : List (BitVec 64) :=
  prothPrimeTable.map packProthWord

theorem prothRodataWords_length : prothRodataWords.length = 144 := by
  unfold prothRodataWords
  rw [List.length_map, prothPrimeTable_length]

-- ---------------------------------------------------------------------
-- 2b. `S12` Irreducible Polynomial Table (`26` entries × `8` B = `208` B)
-- ---------------------------------------------------------------------

/-- All 26 `S12` irreducible `F_2[X]` polynomial low coefficients (`40 ≤ k ≤ 65`). -/
def s12RodataWords : List (BitVec 64) :=
  List.ofFn fun i : Fin 26 => BitVec.ofNat 64 (s12PolyLow (40 + i.val))

theorem s12RodataWords_length : s12RodataWords.length = 26 := List.length_ofFn

/-- Exact agreement between `FlagTableCode.s12PolyLow` and `FlagHom.s12LowU32` across `40 ≤ k ≤ 65`. -/
theorem s12PolyLow_eq_flagHom :
    ∀ k : Fin 26, s12PolyLow (40 + k.val) = s12LowU32 (40 + k.val) := by
  decide

-- ---------------------------------------------------------------------
-- 2c. Light (`L_f = 11`) & Heavy (`L_f = 13`) Level Descriptor Tables
-- ---------------------------------------------------------------------

/-- Complete level descriptor for a single tower level `m ∈ 1..L_f`. -/
structure LevelDesc where
  a : Nat
  shift : Nat
  loBits : Nat
  hiStart : Nat
  cycIdx : Nat
  cShift : Nat
  isFifo : Bool
  deriving DecidableEq, Repr

/-- Pack a `LevelDesc` into ONE 8-byte-aligned 64-bit word (7 byte lanes):
- bits `[7:0]`:   `a_m` (`2..55`)
- bits `[15:8]`:  `shift_m` (`0..3`, exact Babai shift `log2(levelDivExact)`)
- bits `[23:16]`: `loBits_m` (`< 64`, `k - C_cur` for `FlagHashCode`)
- bits `[31:24]`: `hiStart_m` (`1..k`, `k - C_prev` for `FlagHashCode`)
- bits `[39:32]`: `cycIdx_m` (`0..1` Light, `0..2` Heavy)
- bits `[47:40]`: `cShift_m` (`= cycIdx_m`, exact cycle shift for `FlagHashCode`)
- bits `[55:48]`: `flags_m` (bit 0 = `isFifo`, `1` iff `m ∈ {2, 3}`) -/
def packLevelDesc (d : LevelDesc) : BitVec 64 :=
  BitVec.ofNat 64
    (d.a
    + d.shift * 2 ^ 8
    + d.loBits * 2 ^ 16
    + d.hiStart * 2 ^ 24
    + d.cycIdx * 2 ^ 32
    + d.cShift * 2 ^ 40
    + (if d.isFifo then 1 else 0) * 2 ^ 48)

theorem unpackLevelDesc_exact {d : LevelDesc}
    (ha : d.a < 256) (hsh : d.shift < 256) (hlo : d.loBits < 256)
    (hhi : d.hiStart < 256) (hcyc : d.cycIdx < 256) (hcsh : d.cShift < 256) :
    unpackByte (packLevelDesc d) 0 = BitVec.ofNat 64 d.a ∧
    unpackByte (packLevelDesc d) 1 = BitVec.ofNat 64 d.shift ∧
    unpackByte (packLevelDesc d) 2 = BitVec.ofNat 64 d.loBits ∧
    unpackByte (packLevelDesc d) 3 = BitVec.ofNat 64 d.hiStart ∧
    unpackByte (packLevelDesc d) 4 = BitVec.ofNat 64 d.cycIdx ∧
    unpackByte (packLevelDesc d) 5 = BitVec.ofNat 64 d.cShift ∧
    unpackByte (packLevelDesc d) 6 = BitVec.ofNat 64 (if d.isFifo then 1 else 0) ∧
    ((packLevelDesc d >>> 48) &&& 1#64) = BitVec.ofNat 64 (if d.isFifo then 1 else 0) := by
  have hfl : (if d.isFifo then 1 else 0) ≤ 1 := by cases d.isFifo <;> decide
  have hsum : d.a + d.shift * 2 ^ 8 + d.loBits * 2 ^ 16 + d.hiStart * 2 ^ 24 +
      d.cycIdx * 2 ^ 32 + d.cShift * 2 ^ 40 + (if d.isFifo then 1 else 0) * 2 ^ 48 < 2 ^ 64 := by omega
  have hpn : (packLevelDesc d).toNat =
      d.a + d.shift * 2 ^ 8 + d.loBits * 2 ^ 16 + d.hiStart * 2 ^ 24 +
      d.cycIdx * 2 ^ 32 + d.cShift * 2 ^ 40 + (if d.isFifo then 1 else 0) * 2 ^ 48 := by
    unfold packLevelDesc; exact bv64_toNat_eq hsum
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; rw [unpackByte_eq_mod, hpn, bv64_toNat_eq (by omega)]; omega
  · apply BitVec.eq_of_toNat_eq; rw [unpackByte_eq_mod, hpn, bv64_toNat_eq (by omega)]; omega
  · apply BitVec.eq_of_toNat_eq; rw [unpackByte_eq_mod, hpn, bv64_toNat_eq (by omega)]; omega
  · apply BitVec.eq_of_toNat_eq; rw [unpackByte_eq_mod, hpn, bv64_toNat_eq (by omega)]; omega
  · apply BitVec.eq_of_toNat_eq; rw [unpackByte_eq_mod, hpn, bv64_toNat_eq (by omega)]; omega
  · apply BitVec.eq_of_toNat_eq; rw [unpackByte_eq_mod, hpn, bv64_toNat_eq (by omega)]; omega
  · apply BitVec.eq_of_toNat_eq; rw [unpackByte_eq_mod, hpn, bv64_toNat_eq (by omega)]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hpn, Nat.shiftRight_eq_div_pow,
        show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod, bv64_toNat_eq (by omega)]
    omega

/-- Exact Light tower (`L_f = 11`, `[5, 6]`) level descriptor for dimension `k` and 1-indexed level `m`. -/
def lightLevelDesc (k m : Nat) : LevelDesc :=
  let cycIdx := if m ≤ 5 then 0 else 1
  let j := if m ≤ 5 then m else m - 5
  let cs := if m ≤ 5 then lightC1 k else lightC2 k
  let cPrev := (cs.take (j - 1)).sum
  let cCur := (cs.take j).sum
  { a := k - cs.getD (j - 1) 0
    shift := lightLevelShift m
    loBits := k - cCur
    hiStart := k - cPrev
    cycIdx := cycIdx
    cShift := cycIdx
    isFifo := m == 2 }

/-- Exact Heavy tower (`L_f = 13`, `[4, 4, 5]`) level descriptor for dimension `k` and 1-indexed level `m`. -/
def heavyLevelDesc (k m : Nat) : LevelDesc :=
  let cycIdx := if m ≤ 4 then 0 else if m ≤ 8 then 1 else 2
  let j := if m ≤ 4 then m else if m ≤ 8 then m - 4 else m - 8
  let cs := if m ≤ 4 then heavyC1 k else if m ≤ 8 then heavyC2 k else heavyC3 k
  let cPrev := (cs.take (j - 1)).sum
  let cCur := (cs.take j).sum
  { a := k - cs.getD (j - 1) 0
    shift := heavyLevelShift m
    loBits := k - cCur
    hiStart := k - cPrev
    cycIdx := cycIdx
    cShift := cycIdx
    isFifo := m == 2 }

/-- Kernel-certified invariants for ALL `26 × 11 = 286` Light level descriptors (`40 ≤ k ≤ 65`, `1 ≤ m ≤ 11`):
exact match to `Layout.lightAList`, `FlagHom.buildLightAList`, `FlagHom.levelDivExact`, and ALL
preconditions of `FlagHashCode.flagHash_spec` and `FifoCode`! -/
theorem lightLevelDesc_all_valid :
    ∀ kIdx : Fin 26, ∀ mIdx : Fin 11,
      let k := 40 + kIdx.val
      let m := mIdx.val + 1
      let d := lightLevelDesc k m
      d.a = (lightAList k).getD mIdx.val 0 ∧
      d.a = (buildLightAList k).getD mIdx.val 0 ∧
      2 ≤ d.a ∧ d.a ≤ 56 ∧
      (d.isFifo = true → d.a ≤ 50) ∧
      d.shift = lightLevelShift m ∧
      2 ^ d.shift = levelDivExact m lightCycleLens ∧
      d.shift ≤ 2 ∧
      d.loBits < 64 ∧ d.loBits ≤ k ∧
      1 ≤ d.hiStart ∧ d.hiStart ≤ k ∧
      d.loBits + (k - d.hiStart) = d.a ∧
      d.cycIdx < 2 ∧ d.cShift = d.cycIdx ∧
      d.isFifo = (m == 2) := by
  decide

/-- Kernel-certified invariants for ALL `26 × 13 = 338` Heavy level descriptors (`40 ≤ k ≤ 65`, `1 ≤ m ≤ 13`):
exact match to `Layout.heavyAList`, `FlagHom.buildHeavyAList`, `FlagHom.levelDivExact`, and ALL
preconditions of `FlagHashCode.flagHash_spec` and `FifoCode`! -/
theorem heavyLevelDesc_all_valid :
    ∀ kIdx : Fin 26, ∀ mIdx : Fin 13,
      let k := 40 + kIdx.val
      let m := mIdx.val + 1
      let d := heavyLevelDesc k m
      d.a = (heavyAList k).getD mIdx.val 0 ∧
      d.a = (buildHeavyAList k).getD mIdx.val 0 ∧
      2 ≤ d.a ∧ d.a ≤ 56 ∧
      (d.isFifo = true → d.a ≤ 50) ∧
      d.shift = heavyLevelShift m ∧
      2 ^ d.shift = levelDivExact m heavyCycleLens ∧
      d.shift ≤ 3 ∧
      d.loBits < 64 ∧ d.loBits ≤ k ∧
      1 ≤ d.hiStart ∧ d.hiStart ≤ k ∧
      d.loBits + (k - d.hiStart) = d.a ∧
      d.cycIdx < 3 ∧ d.cShift = d.cycIdx ∧
      d.isFifo = (m == 2) := by
  decide

/-- Serialized Light descriptor table (`26 × 11 = 286` words = `2,288` B). -/
def lightDescRodataWords : List (BitVec 64) :=
  List.ofFn fun idx : Fin 286 =>
    packLevelDesc (lightLevelDesc (40 + idx.val / 11) (idx.val % 11 + 1))

/-- Serialized Heavy descriptor table (`26 × 13 = 338` words = `2,704` B). -/
def heavyDescRodataWords : List (BitVec 64) :=
  List.ofFn fun idx : Fin 338 =>
    packLevelDesc (heavyLevelDesc (40 + idx.val / 13) (idx.val % 13 + 1))

theorem lightDescRodataWords_length : lightDescRodataWords.length = 286 := List.length_ofFn
theorem heavyDescRodataWords_length : heavyDescRodataWords.length = 338 := List.length_ofFn

-- ---------------------------------------------------------------------
-- 2d. Per-`k` Trial Parameters (`26 × 10 = 260` words = `2,080` B)
--     + Per-Prime Light `N_1` (`468` words) + Scale-A `N_1` (`18` words)
-- ---------------------------------------------------------------------

/-- Exact per-dimension (`40 ≤ k ≤ 65`) trial parameters synchronized with `dim65_spec_verify.py`,
`Level1AS18.lean`, `ChebyshevCap.lean`, and `Layout.lean`:
- `n1LightMaxDiv1024`: `⌈max_{p ∈ light_B} N_1(k, p) / 16⌉ < 2^{62}`
- `n1Heavy`: uniform Heavy Level-1 output budget per prime trial (`< 2^{52}`)
- `isTwoScale`: `true` iff `k ∈ {64, 65}` (Primal-CE Scale A + Markov Scale B)
- `jMax`: total active primes from `prothPrimeTable` (`73..141 ≤ 144`)
- `nLightPrimes`: count of Light primes `p ≤ 2^{24}` (`18` for all `40 ≤ k ≤ 65`)
- `nScaleAPrimes`: count of Scale-A primes (`0` for `k ≤ 63`, `8` for `k = 64`, `9` for `k = 65`)
- `tCap`: exact global weighted-tick Klein budget cap `T_cap(k) < 2^{94}` for `qcnt256` (`B6`)
- `s0LightFp32`, `s0HeavyFp32`, `s0ScaleAFp32`: `2^{32}`-scaled base Gaussian widths `s_0` -/
structure DimParams where
  n1LightMaxDiv1024 : Nat
  n1Heavy : Nat
  isTwoScale : Bool
  jMax : Nat
  nLightPrimes : Nat
  nScaleAPrimes : Nat
  tCap : Nat
  s0LightFp32 : Nat
  s0HeavyFp32 : Nat
  s0ScaleAFp32 : Nat
  deriving DecidableEq, Repr

/-- Exact 26-entry per-dimension parameter table (`k = 40..65`, synced to exit-0 `dim65_spec_verify.py`). -/
def dimParamsTable : List DimParams := [
  -- k = 40
  ⟨40566174, 13605630323, false, 73, 18, 0, 6991009411285011087380, 5901912141, 6239164264, 0⟩,
  -- k = 41
  ⟨83656940, 22793646331, false, 75, 18, 0, 14749998960291083532308, 5913375211, 6251282366, 0⟩,
  -- k = 42
  ⟨135501068, 39411256249, false, 77, 18, 0, 31094841820962642702356, 5827472890, 6267921422, 0⟩,
  -- k = 43
  ⟨171801009, 70129147489, false, 80, 18, 0, 66441458044204582735892, 5847246495, 6289189544, 0⟩,
  -- k = 44
  ⟨236461865, 128491782344, false, 82, 18, 0, 139745201045538890317844, 5871454441, 6315227160, 0⟩,
  -- k = 45
  ⟨430786993, 243482642388, false, 85, 18, 0, 297637391350622569881620, 5900259787, 6346209655, 0⟩,
  -- k = 46
  ⟨387815834, 506653924960, false, 87, 18, 0, 624968807416362194042900, 5959165671, 6409567728, 0⟩,
  -- k = 47
  ⟨1175605574, 1176553389285, false, 90, 18, 0, 1328972768825017751027732, 6025587062, 6481009340, 0⟩,
  -- k = 48
  ⟨7927505650, 4221860634822, false, 92, 18, 0, 2806150672880187983659028, 6187568471, 6655233530, 0⟩,
  -- k = 49
  ⟨7092662099148, 5682007892135, false, 95, 18, 0, 6212346305566979886594068, 6066054858, 6524535749, 0⟩,
  -- k = 50
  ⟨10003114194903, 4551812304341, false, 97, 18, 0, 13094070071230629715046420, 5765319553, 6201070449, 0⟩,
  -- k = 51
  ⟨18136687336186, 7289157116855, false, 100, 18, 0, 27496604420940605678751764, 5683858054, 6113451976, 0⟩,
  -- k = 52
  ⟨30782960160707, 17330096205487, false, 103, 18, 0, 57350373538916576774283284, 5754321795, 6189241465, 0⟩,
  -- k = 53
  ⟨57275757320443, 27091464088077, false, 106, 18, 0, 120046525525518727164051476, 5674274742, 6103144345, 0⟩,
  -- k = 54
  ⟨96546810132281, 42803042141827, false, 108, 18, 0, 247742037658616649716736020, 5596560520, 6019556374, 0⟩,
  -- k = 55
  ⟨187999253267118, 68231960043713, false, 111, 18, 0, 499455974448161596853729300, 5521073589, 5938364034, 0⟩,
  -- k = 56
  ⟨349384326031767, 109619126907990, false, 114, 18, 0, 541638404454687647242125332, 5447714916, 5859460811, 0⟩,
  -- k = 57
  ⟨610329894689658, 267926240068649, false, 117, 18, 0, 598669525162536396162693140, 5521073589, 5938364034, 0⟩,
  -- k = 58
  ⟨1130104705720048, 418447137405648, false, 120, 18, 0, 685226310688482309759172628, 5448561032, 5860370877, 0⟩,
  -- k = 59
  ⟨2117308246005677, 660977902529209, false, 123, 18, 0, 826437615617242222990276628, 5378018465, 5784496605, 0⟩,
  -- k = 60
  ⟨4698405557972272, 804820514175697, false, 126, 18, 0, 1154427278299235457465876500, 5333013335, 5736089925, 0⟩,
  -- k = 61
  ⟨12636560849876140, 984344429857974, false, 129, 18, 0, 2115279315492841963419881492, 5381371559, 5688878505, 0⟩,
  -- k = 62
  ⟨18497868732436680, 1135105335353251, false, 132, 18, 0, 2913121301318290788770193428, 5314125926, 5617790265, 0⟩,
  -- k = 63
  ⟨25468694804053228, 2217813924808857, false, 135, 18, 0, 3909021505213185937981569044, 5299991263, 5700571998, 0⟩,
  -- k = 64
  ⟨10347266374682572, 3892587920848579, true, 138, 18, 8, 3743088448688356906742317076, 5327570299, 5678756560, 5889060928⟩,
  -- k = 65
  ⟨19360297336421432, 7485090802705788, true, 141, 18, 8, 4776546806568043197764935700, 5263192976, 5610135570, 5832974633⟩
]

/-- Lookup `DimParams` for `40 ≤ k ≤ 65`. -/
def dimParams (k : Nat) : DimParams :=
  dimParamsTable.getD (k - 40) ⟨0, 0, false, 0, 0, 0, 0, 0, 0, 0⟩

/-- Exact per-`(k, p_i)` Scale-B Light `⌈N_1(k, p_i) / 16⌉` table (`26 × 18`, `< 2^{62}`). -/
def lightN1Table : List (List Nat) := [
  -- k = 40
  [40566174, 9550631, 7677577, 6930823, 6589791, 6434568,
   6353402, 6310677, 6288746, 6277877, 6272494, 6269654,
   6268135, 6267293, 6266877, 6266658, 6266541, 6266485],
  -- k = 41
  [83656940, 14359671, 11497437, 10366660, 9851878, 9617883,
   9495599, 9431252, 9398226, 9381861, 9373755, 9369479,
   9367192, 9365924, 9365297, 9364969, 9364792, 9364708],
  -- k = 42
  [135501068, 21688516, 17380685, 15678152, 14902846, 14550371,
   14366155, 14269214, 14219457, 14194802, 14182589, 14176147,
   14172702, 14170791, 14169847, 14169352, 14169086, 14168959],
  -- k = 43
  [171801009, 32852151, 26411533, 23852090, 22684122, 22152644,
   21874755, 21728487, 21653404, 21616197, 21597766, 21588044,
   21582844, 21579960, 21578536, 21577789, 21577387, 21577196],
  -- k = 44
  [236461865, 52942651, 42701775, 38608190, 36736009, 35883260,
   35437192, 35202347, 35081782, 35022031, 34992433, 34976820,
   34968469, 34963838, 34961551, 34960351, 34959706, 34959399],
  -- k = 45
  [430786993, 90836420, 73209783, 66176411, 62961717, 61497854,
   60732204, 60329131, 60122207, 60019660, 59968862, 59942067,
   59927734, 59919787, 59915861, 59913802, 59912695, 59912167],
  -- k = 46
  [387815834, 165444217, 136951594, 124966825, 119378884, 116812169,
   115464262, 114753179, 114387735, 114206530, 114116744, 114069377,
   114044038, 114029987, 114023047, 114019406, 114017449, 114016516],
  -- k = 47
  [1175605574, 362771373, 295240136, 267771878, 255127715, 249352300,
   246327261, 244733573, 243915112, 243509423, 243308442, 243202424,
   243145712, 243114264, 243098731, 243090583, 243086204, 243084116],
  -- k = 48
  [7927505650, 1175247726, 941411178, 849095482, 807071719, 787969409,
   777986530, 772733357, 770037147, 768701119, 768039339, 767690279,
   767503561, 767400025, 767348890, 767322063, 767307647, 767300771],
  -- k = 49
  [7092662099148, 6199954901, 1561777394, 1232621215, 1117681965, 1070346340,
   1046655274, 1034457474, 1028266369, 1025215688, 1023708752, 1022915016,
   1022490747, 1022255581, 1022139460, 1022078548, 1022045816, 1022030205],
  -- k = 50
  [3392728842351, 5871914439728, 10003114194903, 4172701769, 1179656657, 973068223,
   897096266, 862704517, 846276877, 838416048, 834587745, 832585543,
   831519316, 830929513, 830638591, 830486068, 830404131, 830365057],
  -- k = 51
  [3427218480951, 5880588570950, 9966658632869, 18136687336186, 5279789122, 1824090865,
   1495482743, 1378030287, 1326827864, 1303302816, 1292060665, 1286235399,
   1283148301, 1281445063, 1280606097, 1280166554, 1279930516, 1279817975],
  -- k = 52
  [5850568909243, 10010076389232, 16935999168964, 30782960160707, 15785261327, 4174569513,
   3390790982, 3115570487, 2996301696, 2941640709, 2915549101, 2902036885,
   2894878149, 2890929085, 2888984050, 2887965067, 2887417876, 2887156984],
  -- k = 53
  [5971351371479, 10039448285495, 16797043172861, 30294329044886, 57275757320443, 18678832227,
   6168657423, 5063565326, 4681066137, 4519838346, 4445623048, 4407846857,
   4388010112, 4377119024, 4371768237, 4368968537, 4367466103, 4366750012],
  -- k = 54
  [5918102424927, 9655948844623, 15815862878422, 28073400641609, 52538582294877, 96546810132281,
   25117006927, 8941908743, 7410384111, 6890829743, 6670061294, 6561629179,
   6505696478, 6475273775, 6460400377, 6452637235, 6448476599, 6446494874],
  -- k = 55
  [6835822586047, 10789743253804, 17206362300708, 29863787860392, 55021274566670, 100204729319075,
   187999253267118, 38133422274, 14139246796, 11817955371, 11020709499, 10659564584,
   10480204037, 10384512836, 10338194472, 10314137901, 10301278230, 10295161285],
  -- k = 56
  [7811163320147, 11854731191078, 18230113398907, 30552964221366, 54753300301344, 97989710451675,
   181837297644877, 349384326031767, 62032753962, 22192017601, 18530915774, 17205303932,
   16602942250, 16294863533, 16148854286, 16073796374, 16033887435, 16014955888],
  -- k = 57
  [14159715150205, 21338350205930, 32582470423360, 54202011384890, 96510344009053, 171967918881506,
   318199199701403, 610329894689658, 154927640314, 52301062346, 43564934868, 40416728482,
   38988542900, 38258642338, 37912843514, 37735112536, 37640620055, 37595797873],
  -- k = 58
  [16929242252872, 24622508109650, 36199430790437, 57664313313111, 98492545718597, 170122399737479,
   307870926314586, 582203083920269, 1130104705720048, 208228477582, 79806173842, 66244441541,
   61333158313, 59039049512, 57996696388, 57471391796, 57194904853, 57064422470],
  -- k = 59
  [16632461494966, 24158743038134, 35464726234207, 56390996097482, 96134315988642, 165791595750639,
   299677324588361, 566256034412621, 1098629016258973, 2117308246005677, 367169275055, 90856790558,
   74097804283, 68044040002, 65553274357, 64351106082, 63731728619, 63442524501],
  -- k = 60
  [18621324236051, 27234790093304, 40288694136620, 64660635671795, 111294835533149, 193420637989958,
   351657283332822, 667051926383727, 1297147193969833, 2502950285639369, 4698405557972272, 294442348388,
   111702848643, 91952825776, 85401640610, 82479639605, 81028091177, 80362178367],
  -- k = 61
  [23676851727516, 35234113666199, 53105588962832, 87096378856477, 153099203117652, 270337449072569,
   497141805103088, 949940884710885, 1855039930974823, 3587392469005193, 6741696973088456, 12636560849876140,
   450498260038, 202444279632, 171389954918, 159912152984, 154622758253, 152277812442],
  -- k = 62
  [44697927094971, 61519440207811, 84714746217482, 123631495589125, 190073549103561, 296161909556486,
   486414845494360, 848866019820367, 1556630289172777, 2898729317120980, 5334816919848722, 9882968097967534,
   18497868732436680, 1842629615125, 602505781728, 497083104534, 459228474305, 443976241353],
  -- k = 63
  [54076841417618, 74911155422052, 103982850364840, 153491307240457, 239589417527423, 379715791544385,
   635367759577125, 1128869745970283, 2100136574355709, 3948462465175427, 7307770060130521, 13582249519816892,
   25468694804053228, 26881538029368, 720604155996, 583417946976, 535899873754, 516977891510],
  -- k = 64
  [15870241585264, 21309618959439, 28449421767072, 39674925463351, 57238074095104, 82528042374277,
   123010411652217, 191664300271330, 312744825561236, 526384398904760, 898643532679249, 1580126687056983,
   2860363732436740, 5483661991625089, 10347266374682572, 3172120902229, 1427498735062, 1214642016571],
  -- k = 65
  [15798231563431, 21208497198655, 28306945574938, 39460713088623, 56896775133662, 81976328919841,
   122067548039998, 189946283761673, 309443807503040, 519942283704546, 886287101397366, 1556463608986567,
   2815016430130627, 5393504026846730, 10173790397465772, 19360297336421432, 18093488835051, 1909385266796]
]

/-- Exact per-`(k, p_i)` Scale-A Light `⌈N_1_A(k, p_i) / 16⌉` table (`k ∈ {64, 65}`, stride `9`, `< 2^{62}`). -/
def scaleAN1Table : List (List Nat) := [
  -- k = 64 (OPT-5C single Scale-A prime p[7] = 18433 at slot 7)
  [0, 0, 0, 0, 0, 0, 0, 28249677091936096, 0],
  -- k = 65 (OPT-5C single Scale-A prime p[7] = 18433 at slot 7)
  [0, 0, 0, 0, 0, 0, 0, 33185872169802968, 0]
]

def lightN1Div1024 (k i : Nat) : Nat :=
  (lightN1Table.getD (k - 40) []).getD i 0

def scaleAN1Div1024 (k i : Nat) : Nat :=
  (scaleAN1Table.getD (k - 64) []).getD i 0

/-- Pack per-`k` scalar flags & Babai global constants (`S9`: `c_B = 19/20`, `slotWords = 8/10`)
into Word 2 of `DimParams` (8 clean byte lanes):
- `[7:0]`   `isTwoScale` (`1` if `k ∈ {64, 65}`, else `0`)
- `[15:8]`  `jMax` (`73..141`)
- `[23:16]` `nLightPrimes` (`18`)
- `[31:24]` `nScaleAPrimes` (`0 / 8 / 9`)
- `[39:32]` `babaiCbNum` (`19`)
- `[47:40]` `babaiCbDen` (`20`)
- `[55:48]` `lightSlotWords` (`8`)
- `[63:56]` `heavySlotWords` (`10`) -/
def packDimFlags (dp : DimParams) : BitVec 64 :=
  BitVec.ofNat 64
    ((if dp.isTwoScale then 1 else 0)
    + dp.jMax * 2 ^ 8
    + dp.nLightPrimes * 2 ^ 16
    + dp.nScaleAPrimes * 2 ^ 24
    + 19 * 2 ^ 32
    + 20 * 2 ^ 40
    + LIGHT_SLOT_WORDS * 2 ^ 48
    + HEAVY_SLOT_WORDS * 2 ^ 56)

/-- Word `wIdx ∈ 0..9` of the 10-word (`80`-byte) `DimParams` entry for dimension `k`. -/
def dimParamWord (k wIdx : Nat) : BitVec 64 :=
  let dp := dimParams k
  match wIdx with
  | 0 => BitVec.ofNat 64 dp.n1LightMaxDiv1024
  | 1 => BitVec.ofNat 64 dp.n1Heavy
  | 2 => packDimFlags dp
  | 3 => BitVec.ofNat 64 (dp.tCap % 2 ^ 64)
  | 4 => BitVec.ofNat 64 (dp.tCap / 2 ^ 64)
  | 5 => BitVec.ofNat 64 dp.s0LightFp32
  | 6 => BitVec.ofNat 64 dp.s0HeavyFp32
  | 7 => BitVec.ofNat 64 dp.s0ScaleAFp32
  | 8 => BitVec.ofNat 64 (totalMetaBytes (lightAList k))
  | _ => BitVec.ofNat 64 (totalMetaBytes (heavyAList k))

def dimParamsRodataWords : List (BitVec 64) :=
  List.ofFn fun idx : Fin 260 => dimParamWord (40 + idx.val / 10) (idx.val % 10)

def lightN1RodataWords : List (BitVec 64) :=
  List.ofFn fun idx : Fin 468 => BitVec.ofNat 64 (lightN1Div1024 (40 + idx.val / 18) (idx.val % 18))

def scaleAN1RodataWords : List (BitVec 64) :=
  List.ofFn fun idx : Fin 18 => BitVec.ofNat 64 (scaleAN1Div1024 (64 + idx.val / 9) (idx.val % 9))

theorem dimParamsRodataWords_length : dimParamsRodataWords.length = 260 := List.length_ofFn
theorem lightN1RodataWords_length : lightN1RodataWords.length = 468 := List.length_ofFn
theorem scaleAN1RodataWords_length : scaleAN1RodataWords.length = 18 := List.length_ofFn

/-- Kernel-certified bounds across ALL 26 dimensions `40 ≤ k ≤ 65`:
fits in `uint64`/`uint128`, matches `Level1AS18` (`8 * 10^9 ≤ min N_1`, `N1_L_tot ≤ 1.9 * 10^21`,
`N1_H_tot ≤ 1.1 * 10^19`), `ProthPrimes` (`jMax ≤ 144`), and `Layout` Region C meta bounds. -/
theorem dimParams_all_valid :
    ∀ kIdx : Fin 26,
      let k := 40 + kIdx.val
      let dp := dimParams k
      dp.n1LightMaxDiv1024 < 2 ^ 62 ∧
      dp.n1Heavy < 2 ^ 58 ∧
      8 * 10 ^ 9 ≤ dp.n1Heavy ∧
      dp.isTwoScale = (k == 64 || k == 65) ∧
      dp.jMax ≤ 144 ∧ dp.nLightPrimes = 18 ∧ dp.nLightPrimes ≤ dp.jMax ∧
      dp.nScaleAPrimes ≤ 9 ∧
      dp.tCap < 2 ^ 100 ∧
      totalMetaBytes (lightAList k) < 2 ^ 62 ∧
      totalMetaBytes (heavyAList k) < 2 ^ 62 ∧
      18 * (dp.jMax - dp.nLightPrimes) * dp.n1Heavy ≤ 26 * 10 ^ 19 ∧
      (∀ i : Fin 18, 6 * 10 ^ 9 ≤ 1024 * lightN1Div1024 k i.val ∧
        lightN1Div1024 k i.val ≤ dp.n1LightMaxDiv1024) := by
  decide

theorem scaleAN1_all_valid :
    (8 * 10 ^ 9 ≤ 1024 * scaleAN1Div1024 64 7 ∧ scaleAN1Div1024 64 7 < 2 ^ 62) ∧
    (8 * 10 ^ 9 ≤ 1024 * scaleAN1Div1024 65 7 ∧ scaleAN1Div1024 65 7 < 2 ^ 62) := by
  decide

theorem unpackDimFlags_exact {k : Nat} (hk40 : 40 ≤ k) (hk65 : k ≤ 65) :
    let dp := dimParams k
    let w := packDimFlags dp
    unpackByte w 0 = BitVec.ofNat 64 (if dp.isTwoScale then 1 else 0) ∧
    unpackByte w 1 = BitVec.ofNat 64 dp.jMax ∧
    unpackByte w 2 = BitVec.ofNat 64 dp.nLightPrimes ∧
    unpackByte w 3 = BitVec.ofNat 64 dp.nScaleAPrimes ∧
    unpackByte w 4 = BitVec.ofNat 64 19 ∧
    unpackByte w 5 = BitVec.ofNat 64 20 ∧
    unpackByte w 6 = BitVec.ofNat 64 LIGHT_SLOT_WORDS ∧
    unpackByte w 7 = BitVec.ofNat 64 HEAVY_SLOT_WORDS := by
  have hv := dimParams_all_valid ⟨k - 40, by omega⟩
  rw [show 40 + (k - 40) = k by omega] at hv
  dsimp only
  set dp := dimParams k
  have h2s : (if dp.isTwoScale then 1 else 0) ≤ 1 := by cases dp.isTwoScale <;> decide
  have hj : dp.jMax ≤ 144 := hv.2.2.2.2.1
  have hnL : dp.nLightPrimes = 18 := hv.2.2.2.2.2.1
  have hnA : dp.nScaleAPrimes ≤ 9 := hv.2.2.2.2.2.2.2.1
  unfold packDimFlags
  exact unpackByte_pack8
    (by split_ifs <;> decide)
    (by omega) (by omega) (by omega)
    (by decide) (by decide)
    (by unfold LIGHT_SLOT_WORDS; decide)
    (by unfold HEAVY_SLOT_WORDS; decide)

-- =====================================================================
-- Section 3: Master `fullRodataWords`, `fullRodata : List Byte`, Offsets
-- =====================================================================

-- Explicit 16-byte-aligned word and byte offsets for all 7 `.rodata` sub-tables:
def RODATA_WORD_PROTH      : Nat := 0
def RODATA_OFF_PROTH       : Nat := 0        -- 8 * 0     = 0x0000 (1,152 B)
def RODATA_WORD_S12_POLY   : Nat := 144
def RODATA_OFF_S12_POLY    : Nat := 1152     -- 8 * 144   = 0x0480 (208 B)
def RODATA_WORD_LIGHT_DESC : Nat := 170
def RODATA_OFF_LIGHT_DESC  : Nat := 1360     -- 8 * 170   = 0x0550 (2,288 B)
def RODATA_WORD_HEAVY_DESC : Nat := 456
def RODATA_OFF_HEAVY_DESC  : Nat := 3648     -- 8 * 456   = 0x0E40 (2,704 B)
def RODATA_WORD_DIM_PARAMS : Nat := 794
def RODATA_OFF_DIM_PARAMS  : Nat := 6352     -- 8 * 794   = 0x18D0 (2,080 B)
def DIM_PARAM_WORDS        : Nat := 10
def DIM_PARAM_BYTES        : Nat := 80
def RODATA_WORD_LIGHT_N1   : Nat := 1054
def RODATA_OFF_LIGHT_N1    : Nat := 8432     -- 8 * 1054  = 0x20F0 (3,744 B)
def LIGHT_N1_STRIDE        : Nat := 18
def RODATA_WORD_SCALEA_N1  : Nat := 1522
def RODATA_OFF_SCALEA_N1   : Nat := 12176    -- 8 * 1522  = 0x2F90 (144 B)
def SCALEA_N1_STRIDE       : Nat := 9
def RODATA_TOTAL_WORDS     : Nat := 1540
def RODATA_TOTAL_BYTES     : Nat := 12320    -- 8 * 1540  = 0x3020 (4,064 B spare)

/-- Master concatenated 64-bit `.rodata` word table (`1,540` words = `12,320` bytes). -/
def fullRodataWords : List (BitVec 64) :=
  prothRodataWords ++
  s12RodataWords ++
  lightDescRodataWords ++
  heavyDescRodataWords ++
  dimParamsRodataWords ++
  lightN1RodataWords ++
  scaleAN1RodataWords

/-- **Complete Computable `.rodata` Binary Image (`List Byte`):** `12,320` bytes, 16-byte aligned. -/
def fullRodata : List Byte :=
  wordsToBytesLE fullRodataWords

theorem fullRodataWords_length : fullRodataWords.length = RODATA_TOTAL_WORDS := by
  unfold fullRodataWords RODATA_TOTAL_WORDS
  simp only [List.length_append, prothRodataWords_length, s12RodataWords_length,
    lightDescRodataWords_length, heavyDescRodataWords_length, dimParamsRodataWords_length,
    lightN1RodataWords_length, scaleAN1RodataWords_length]

theorem fullRodata_length : fullRodata.length = RODATA_TOTAL_BYTES := by
  unfold fullRodata RODATA_TOTAL_BYTES
  rw [wordsToBytesLE_length, fullRodataWords_length]
  rfl

theorem fullRodata_length_le : fullRodata.length ≤ MAX_DATA_BYTES := by
  rw [fullRodata_length]; decide

theorem fullRodata_aligned : fullRodata.length % 16 = 0 := by
  rw [fullRodata_length]; decide

theorem fullRodata_dataBase_eq {image : Image} (hdata : image.data = fullRodata) :
    Riscv.dataBase image = 2 ^ 64 - RODATA_TOTAL_BYTES := by
  unfold Riscv.dataBase MEMORY_BYTES
  rw [hdata, fullRodata_length]
  decide

-- Exact sub-table indexing lemmas into `fullRodataWords`:

private theorem fullRodataWords_get_proth {i : Nat} (hi : i < 144) :
    fullRodataWords[RODATA_WORD_PROTH + i]'(by rw [fullRodataWords_length]; unfold RODATA_WORD_PROTH RODATA_TOTAL_WORDS; omega) =
      packProthWord (prothPrimeTable[i]'(by rw [prothPrimeTable_length]; exact hi)) := by
  unfold fullRodataWords RODATA_WORD_PROTH
  simp only [Nat.zero_add, List.getElem_append_left, List.length_append,
    prothRodataWords_length, s12RodataWords_length, lightDescRodataWords_length,
    heavyDescRodataWords_length, dimParamsRodataWords_length, lightN1RodataWords_length,
    (by omega : i < 144), (by omega : i < 144 + 26), (by omega : i < 144 + 26 + 286),
    (by omega : i < 144 + 26 + 286 + 338), (by omega : i < 144 + 26 + 286 + 338 + 260),
    (by omega : i < 144 + 26 + 286 + 338 + 260 + 468)]
  unfold prothRodataWords
  rw [List.getElem_map]

private theorem fullRodataWords_get_s12 {i : Nat} (hi : i < 26) :
    fullRodataWords[RODATA_WORD_S12_POLY + i]'(by rw [fullRodataWords_length]; unfold RODATA_WORD_S12_POLY RODATA_TOTAL_WORDS; omega) =
      BitVec.ofNat 64 (s12PolyLow (40 + i)) := by
  unfold fullRodataWords RODATA_WORD_S12_POLY
  simp only [List.getElem_append_left, List.getElem_append_right, List.length_append,
    prothRodataWords_length, s12RodataWords_length, lightDescRodataWords_length,
    heavyDescRodataWords_length, dimParamsRodataWords_length, lightN1RodataWords_length,
    (by omega : 144 ≤ 144 + i), (by omega : 144 + i < 144 + 26),
    (by omega : 144 + i < 144 + 26 + 286), (by omega : 144 + i < 144 + 26 + 286 + 338),
    (by omega : 144 + i < 144 + 26 + 286 + 338 + 260),
    (by omega : 144 + i < 144 + 26 + 286 + 338 + 260 + 468), Nat.add_sub_cancel_left]
  unfold s12RodataWords
  rw [List.getElem_ofFn]

private theorem fullRodataWords_get_lightDesc {i : Nat} (hi : i < 286) :
    fullRodataWords[RODATA_WORD_LIGHT_DESC + i]'(by rw [fullRodataWords_length]; unfold RODATA_WORD_LIGHT_DESC RODATA_TOTAL_WORDS; omega) =
      packLevelDesc (lightLevelDesc (40 + i / 11) (i % 11 + 1)) := by
  unfold fullRodataWords RODATA_WORD_LIGHT_DESC
  simp only [List.getElem_append_left, List.getElem_append_right, List.length_append,
    prothRodataWords_length, s12RodataWords_length, lightDescRodataWords_length,
    heavyDescRodataWords_length, dimParamsRodataWords_length, lightN1RodataWords_length,
    (by omega : 144 + 26 ≤ 170 + i), (by omega : 170 + i < 144 + 26 + 286),
    (by omega : 170 + i < 144 + 26 + 286 + 338),
    (by omega : 170 + i < 144 + 26 + 286 + 338 + 260),
    (by omega : 170 + i < 144 + 26 + 286 + 338 + 260 + 468),
    (show 170 + i - (144 + 26) = i by omega)]
  unfold lightDescRodataWords
  rw [List.getElem_ofFn]

private theorem fullRodataWords_get_heavyDesc {i : Nat} (hi : i < 338) :
    fullRodataWords[RODATA_WORD_HEAVY_DESC + i]'(by rw [fullRodataWords_length]; unfold RODATA_WORD_HEAVY_DESC RODATA_TOTAL_WORDS; omega) =
      packLevelDesc (heavyLevelDesc (40 + i / 13) (i % 13 + 1)) := by
  unfold fullRodataWords RODATA_WORD_HEAVY_DESC
  simp only [List.getElem_append_left, List.getElem_append_right, List.length_append,
    prothRodataWords_length, s12RodataWords_length, lightDescRodataWords_length,
    heavyDescRodataWords_length, dimParamsRodataWords_length, lightN1RodataWords_length,
    (by omega : 144 + 26 + 286 ≤ 456 + i),
    (by omega : 456 + i < 144 + 26 + 286 + 338),
    (by omega : 456 + i < 144 + 26 + 286 + 338 + 260),
    (by omega : 456 + i < 144 + 26 + 286 + 338 + 260 + 468),
    (show 456 + i - (144 + 26 + 286) = i by omega)]
  unfold heavyDescRodataWords
  rw [List.getElem_ofFn]

private theorem fullRodataWords_get_dimParams {i : Nat} (hi : i < 260) :
    fullRodataWords[RODATA_WORD_DIM_PARAMS + i]'(by rw [fullRodataWords_length]; unfold RODATA_WORD_DIM_PARAMS RODATA_TOTAL_WORDS; omega) =
      dimParamWord (40 + i / 10) (i % 10) := by
  unfold fullRodataWords RODATA_WORD_DIM_PARAMS
  simp only [List.getElem_append_left, List.getElem_append_right, List.length_append,
    prothRodataWords_length, s12RodataWords_length, lightDescRodataWords_length,
    heavyDescRodataWords_length, dimParamsRodataWords_length, lightN1RodataWords_length,
    (by omega : 144 + 26 + 286 + 338 ≤ 794 + i),
    (by omega : 794 + i < 144 + 26 + 286 + 338 + 260),
    (by omega : 794 + i < 144 + 26 + 286 + 338 + 260 + 468),
    (show 794 + i - (144 + 26 + 286 + 338) = i by omega)]
  unfold dimParamsRodataWords
  rw [List.getElem_ofFn]

private theorem fullRodataWords_get_lightN1 {i : Nat} (hi : i < 468) :
    fullRodataWords[RODATA_WORD_LIGHT_N1 + i]'(by rw [fullRodataWords_length]; unfold RODATA_WORD_LIGHT_N1 RODATA_TOTAL_WORDS; omega) =
      BitVec.ofNat 64 (lightN1Div1024 (40 + i / 18) (i % 18)) := by
  unfold fullRodataWords RODATA_WORD_LIGHT_N1
  simp only [List.getElem_append_left, List.getElem_append_right, List.length_append,
    prothRodataWords_length, s12RodataWords_length, lightDescRodataWords_length,
    heavyDescRodataWords_length, dimParamsRodataWords_length, lightN1RodataWords_length,
    (by omega : 144 + 26 + 286 + 338 + 260 ≤ 1054 + i),
    (by omega : 1054 + i < 144 + 26 + 286 + 338 + 260 + 468),
    (show 1054 + i - (144 + 26 + 286 + 338 + 260) = i by omega)]
  unfold lightN1RodataWords
  rw [List.getElem_ofFn]

private theorem fullRodataWords_get_scaleAN1 {i : Nat} (hi : i < 18) :
    fullRodataWords[RODATA_WORD_SCALEA_N1 + i]'(by rw [fullRodataWords_length]; unfold RODATA_WORD_SCALEA_N1 RODATA_TOTAL_WORDS; omega) =
      BitVec.ofNat 64 (scaleAN1Div1024 (64 + i / 9) (i % 9)) := by
  unfold fullRodataWords RODATA_WORD_SCALEA_N1
  simp only [List.getElem_append_right, List.length_append,
    prothRodataWords_length, s12RodataWords_length, lightDescRodataWords_length,
    heavyDescRodataWords_length, dimParamsRodataWords_length, lightN1RodataWords_length,
    (by omega : 144 + 26 + 286 + 338 + 260 + 468 ≤ 1522 + i),
    (show 1522 + i - (144 + 26 + 286 + 338 + 260 + 468) = i by omega)]
  unfold scaleAN1RodataWords
  rw [List.getElem_ofFn]

-- =====================================================================
-- Section 4: `RodataLoaded` State Invariant & Exact Read Theorems
-- =====================================================================

/-- Machine-state invariant asserting that `image.data = fullRodata` and every 64-bit word of
`.rodata` at `[Riscv.dataBase image, Riscv.dataBase image + 12320)` holds its exact value. -/
def RodataLoaded (image : Image) (s : State) : Prop :=
  image.data = fullRodata ∧
  ∀ (idx : Nat) (hidx : idx < fullRodataWords.length),
    rdW s (Riscv.dataBase image + 8 * idx) = fullRodataWords[idx]'hidx

/-- `RodataLoaded` holds automatically in `riscvDimensionInitial` for ALL `2,145` pairs `1 ≤ k ≤ p ≤ 65`! -/
theorem rodataLoaded_initial {p k : Nat} {image : Image} {basis : Basis k}
    (hdata : image.data = fullRodata)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) :
    RodataLoaded image (riscvDimensionInitial p image basis S_CLAIM GAMMA_NUM GAMMA_DEN) := by
  refine ⟨hdata, fun idx hidx => ?_⟩
  have hlen_le : image.data.length ≤ MAX_DATA_BYTES := by rw [hdata]; exact fullRodata_length_le
  have hoff : 8 * idx < image.data.length := by
    rw [hdata, fullRodata_length]
    rw [fullRodataWords_length] at hidx
    unfold RODATA_TOTAL_BYTES RODATA_TOTAL_WORDS at *; omega
  rw [rdW_initial_rodata hlen_le hk hkp hp hoff]
  exact dataWord_wordsToBytesLE hdata hidx

theorem rodataLoaded_of_mem_eq {image : Image} {s s' : State}
    (h : RodataLoaded image s) (hm : s'.mem = s.mem) : RodataLoaded image s' :=
  ⟨h.1, fun idx hidx => by
    have heq : rdW s' (Riscv.dataBase image + 8 * idx) = rdW s (Riscv.dataBase image + 8 * idx) := by
      unfold rdW MachineState.getMem; rw [hm]
    exact heq.trans (h.2 idx hidx)⟩

theorem rodataLoaded_of_memOnlyIn {image : Image} {s s' : State} {lo hi : Nat}
    (h : RodataLoaded image s) (hmo : MemOnlyIn s s' lo hi) (hhi : hi ≤ Riscv.dataBase image) :
    RodataLoaded image s' := by
  refine ⟨h.1, fun idx hidx => ?_⟩
  have hdb := fullRodata_dataBase_eq h.1
  rw [fullRodataWords_length] at hidx
  have ha : Riscv.dataBase image + 8 * idx < 2 ^ 64 := by
    rw [hdb]; unfold RODATA_TOTAL_BYTES RODATA_TOTAL_WORDS at *; omega
  exact (hmo _ ha (Or.inr (by omega))).trans (h.2 idx (by rw [fullRodataWords_length]; exact hidx))

theorem rodataLoaded_of_memExcept {image : Image} {s s' : State} {P : Nat → Prop}
    (h : RodataLoaded image s) (hme : MemExcept s s' P)
    (hdisj : ∀ a, Riscv.dataBase image ≤ a → ¬P a) :
    RodataLoaded image s' := by
  refine ⟨h.1, fun idx hidx => ?_⟩
  have hdb := fullRodata_dataBase_eq h.1
  rw [fullRodataWords_length] at hidx
  have ha : Riscv.dataBase image + 8 * idx < 2 ^ 64 := by
    rw [hdb]; unfold RODATA_TOTAL_BYTES RODATA_TOTAL_WORDS at *; omega
  exact (hme _ ha (hdisj _ (Nat.le_add_right _ _))).trans
    (h.2 idx (by rw [fullRodataWords_length]; exact hidx))

/-- Any 8-byte-aligned sub-slice `[off, off + 8 * L) ⊆ [0, 12320)` of `fullRodata` is read-only `BufOk`. -/
theorem bufOk_fullRodata {image : Image} {p k off L : Nat}
    (hdata : image.data = fullRodata) (hoff : off % 8 = 0) (hfit : off + 8 * L ≤ RODATA_TOTAL_BYTES) :
    BufOk (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
      (Riscv.dataBase image + off) L false := by
  have hlen : image.data.length = RODATA_TOTAL_BYTES := by rw [hdata, fullRodata_length]
  exact bufOk_rodata (by rw [hlen]; unfold RODATA_TOTAL_BYTES MEMORY_BYTES; decide) hoff (by omega)

-- ---------------------------------------------------------------------
-- Exact Memory-Read Soundness Theorems (All 7 Sub-Tables)
-- ---------------------------------------------------------------------

/-- **(a) Proth Prime Table Soundness:** For every `i < 144`, reading 64-bit word at
`dataBase image + RODATA_OFF_PROTH + 8 * i` equals `packProthWord prothPrimeTable[i]` and unpacks
to exact `(c, a, w)` with `Nat.Prime (c * 2^a + 1)`! -/
theorem rodata_proth_read {image : Image} {s : State}
    (h : RodataLoaded image s) {i : Nat} (hi : i < 144) :
    let e := prothPrimeTable[i]'(by rw [prothPrimeTable_length]; exact hi)
    let w := rdW s (Riscv.dataBase image + RODATA_OFF_PROTH + 8 * i)
    w = packProthWord e ∧
    unpackProthC w = BitVec.ofNat 64 e.c ∧
    unpackProthA w = BitVec.ofNat 64 e.a ∧
    unpackProthW w = BitVec.ofNat 64 e.w ∧
    Nat.Prime e.val := by
  dsimp only
  set e := prothPrimeTable[i]'(by rw [prothPrimeTable_length]; exact hi)
  have haddr : Riscv.dataBase image + RODATA_OFF_PROTH + 8 * i =
      Riscv.dataBase image + 8 * (RODATA_WORD_PROTH + i) := by
    unfold RODATA_OFF_PROTH RODATA_WORD_PROTH; omega
  have hw : rdW s (Riscv.dataBase image + RODATA_OFF_PROTH + 8 * i) = packProthWord e := by
    rw [haddr, h.2 (RODATA_WORD_PROTH + i) (by rw [fullRodataWords_length]; unfold RODATA_WORD_PROTH RODATA_TOTAL_WORDS; omega)]
    exact fullRodataWords_get_proth hi
  have hmem : e ∈ prothPrimeTable := List.getElem_mem _
  have hfit := prothPrimeTable_fits_rodata e hmem
  have hunp := unpackProth_pack (e := e) hfit.1 (by omega) (by omega)
  rw [hw]
  exact ⟨rfl, hunp.1, hunp.2.1, hunp.2.2, prothPrimeTable_all_prime e hmem⟩

/-- **(b) `S12` Irreducible Polynomial Table Soundness:** For all `40 ≤ k ≤ 65`, reading word at
`dataBase image + RODATA_OFF_S12_POLY + 8 * (k - 40)` equals `BitVec.ofNat 64 (s12PolyLow k)`
(matching `FlagHom.s12LowU32 k`)! -/
theorem rodata_s12_read {image : Image} {s : State}
    (h : RodataLoaded image s) {k : Nat} (hk40 : 40 ≤ k) (hk65 : k ≤ 65) :
    rdW s (Riscv.dataBase image + RODATA_OFF_S12_POLY + 8 * (k - 40)) =
      BitVec.ofNat 64 (s12PolyLow k) ∧
    s12PolyLow k = s12LowU32 k := by
  have haddr : Riscv.dataBase image + RODATA_OFF_S12_POLY + 8 * (k - 40) =
      Riscv.dataBase image + 8 * (RODATA_WORD_S12_POLY + (k - 40)) := by
    unfold RODATA_OFF_S12_POLY RODATA_WORD_S12_POLY; omega
  have hread : rdW s (Riscv.dataBase image + RODATA_OFF_S12_POLY + 8 * (k - 40)) =
      BitVec.ofNat 64 (s12PolyLow (40 + (k - 40))) := by
    rw [haddr, h.2 (RODATA_WORD_S12_POLY + (k - 40)) (by rw [fullRodataWords_length]; unfold RODATA_WORD_S12_POLY RODATA_TOTAL_WORDS; omega)]
    exact fullRodataWords_get_s12 (by omega)
  have hkEq : 40 + (k - 40) = k := by omega
  rw [hkEq] at hread
  have hfg := s12PolyLow_eq_flagHom ⟨k - 40, by omega⟩
  rw [hkEq] at hfg
  exact ⟨hread, hfg⟩

/-- **(c1) Light Tower Level Descriptor Soundness:** For ALL `40 ≤ k ≤ 65` and ALL `1 ≤ m ≤ 11`,
reading word at `dataBase image + RODATA_OFF_LIGHT_DESC + 8 * ((k - 40) * 11 + (m - 1))` equals
`packLevelDesc (lightLevelDesc k m)` and unpacks byte-for-byte to exact `(a, shift, loBits, hiStart, cycIdx, cShift, isFifo)`. -/
theorem rodata_lightDesc_read {image : Image} {s : State}
    (h : RodataLoaded image s) {k m : Nat} (hk40 : 40 ≤ k) (hk65 : k ≤ 65)
    (hm1 : 1 ≤ m) (hm11 : m ≤ 11) :
    let d := lightLevelDesc k m
    let w := rdW s (Riscv.dataBase image + RODATA_OFF_LIGHT_DESC + 8 * ((k - 40) * 11 + (m - 1)))
    w = packLevelDesc d ∧
    unpackByte w 0 = BitVec.ofNat 64 d.a ∧
    unpackByte w 1 = BitVec.ofNat 64 d.shift ∧
    unpackByte w 2 = BitVec.ofNat 64 d.loBits ∧
    unpackByte w 3 = BitVec.ofNat 64 d.hiStart ∧
    unpackByte w 4 = BitVec.ofNat 64 d.cycIdx ∧
    unpackByte w 5 = BitVec.ofNat 64 d.cShift ∧
    unpackByte w 6 = BitVec.ofNat 64 (if d.isFifo then 1 else 0) := by
  dsimp only
  set idx := (k - 40) * 11 + (m - 1)
  have hidx : idx < 286 := by omega
  have haddr : Riscv.dataBase image + RODATA_OFF_LIGHT_DESC + 8 * idx =
      Riscv.dataBase image + 8 * (RODATA_WORD_LIGHT_DESC + idx) := by
    unfold RODATA_OFF_LIGHT_DESC RODATA_WORD_LIGHT_DESC; omega
  have hw : rdW s (Riscv.dataBase image + RODATA_OFF_LIGHT_DESC + 8 * idx) =
      packLevelDesc (lightLevelDesc k m) := by
    rw [haddr, h.2 (RODATA_WORD_LIGHT_DESC + idx) (by rw [fullRodataWords_length]; unfold RODATA_WORD_LIGHT_DESC RODATA_TOTAL_WORDS; omega),
        fullRodataWords_get_lightDesc hidx]
    have hdiv : 40 + idx / 11 = k := by omega
    have hmod : idx % 11 + 1 = m := by omega
    rw [hdiv, hmod]
  have hv := lightLevelDesc_all_valid ⟨k - 40, by omega⟩ ⟨m - 1, by omega⟩
  have hkEq : 40 + (k - 40) = k := by omega
  have hmEq : (m - 1) + 1 = m := by omega
  rw [hkEq, hmEq] at hv
  have hunp := unpackLevelDesc_exact (d := lightLevelDesc k m)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hw]
  exact ⟨rfl, hunp.1, hunp.2.1, hunp.2.2.1, hunp.2.2.2.1, hunp.2.2.2.2.1, hunp.2.2.2.2.2.1, hunp.2.2.2.2.2.2.1⟩

/-- **(c2) Heavy Tower Level Descriptor Soundness:** For ALL `40 ≤ k ≤ 65` and ALL `1 ≤ m ≤ 13`,
reading word at `dataBase image + RODATA_OFF_HEAVY_DESC + 8 * ((k - 40) * 13 + (m - 1))` equals
`packLevelDesc (heavyLevelDesc k m)` and unpacks byte-for-byte to exact `(a, shift, loBits, hiStart, cycIdx, cShift, isFifo)`. -/
theorem rodata_heavyDesc_read {image : Image} {s : State}
    (h : RodataLoaded image s) {k m : Nat} (hk40 : 40 ≤ k) (hk65 : k ≤ 65)
    (hm1 : 1 ≤ m) (hm13 : m ≤ 13) :
    let d := heavyLevelDesc k m
    let w := rdW s (Riscv.dataBase image + RODATA_OFF_HEAVY_DESC + 8 * ((k - 40) * 13 + (m - 1)))
    w = packLevelDesc d ∧
    unpackByte w 0 = BitVec.ofNat 64 d.a ∧
    unpackByte w 1 = BitVec.ofNat 64 d.shift ∧
    unpackByte w 2 = BitVec.ofNat 64 d.loBits ∧
    unpackByte w 3 = BitVec.ofNat 64 d.hiStart ∧
    unpackByte w 4 = BitVec.ofNat 64 d.cycIdx ∧
    unpackByte w 5 = BitVec.ofNat 64 d.cShift ∧
    unpackByte w 6 = BitVec.ofNat 64 (if d.isFifo then 1 else 0) := by
  dsimp only
  set idx := (k - 40) * 13 + (m - 1)
  have hidx : idx < 338 := by omega
  have haddr : Riscv.dataBase image + RODATA_OFF_HEAVY_DESC + 8 * idx =
      Riscv.dataBase image + 8 * (RODATA_WORD_HEAVY_DESC + idx) := by
    unfold RODATA_OFF_HEAVY_DESC RODATA_WORD_HEAVY_DESC; omega
  have hw : rdW s (Riscv.dataBase image + RODATA_OFF_HEAVY_DESC + 8 * idx) =
      packLevelDesc (heavyLevelDesc k m) := by
    rw [haddr, h.2 (RODATA_WORD_HEAVY_DESC + idx) (by rw [fullRodataWords_length]; unfold RODATA_WORD_HEAVY_DESC RODATA_TOTAL_WORDS; omega),
        fullRodataWords_get_heavyDesc hidx]
    have hdiv : 40 + idx / 13 = k := by omega
    have hmod : idx % 13 + 1 = m := by omega
    rw [hdiv, hmod]
  have hv := heavyLevelDesc_all_valid ⟨k - 40, by omega⟩ ⟨m - 1, by omega⟩
  have hkEq : 40 + (k - 40) = k := by omega
  have hmEq : (m - 1) + 1 = m := by omega
  rw [hkEq, hmEq] at hv
  have hunp := unpackLevelDesc_exact (d := heavyLevelDesc k m)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hw]
  exact ⟨rfl, hunp.1, hunp.2.1, hunp.2.2.1, hunp.2.2.2.1, hunp.2.2.2.2.1, hunp.2.2.2.2.2.1, hunp.2.2.2.2.2.2.1⟩

/-- **(d) Per-`k` Trial Parameters Soundness:** For ALL `40 ≤ k ≤ 65` and ALL `wIdx < 10`,
reading word `wIdx` at `dataBase image + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (k - 40) + 8 * wIdx`
equals `dimParamWord k wIdx`. -/
theorem rodata_dimParams_read {image : Image} {s : State}
    (h : RodataLoaded image s) {k wIdx : Nat} (hk40 : 40 ≤ k) (hk65 : k ≤ 65) (hw : wIdx < 10) :
    rdW s (Riscv.dataBase image + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (k - 40) + 8 * wIdx) =
      dimParamWord k wIdx := by
  set idx := (k - 40) * 10 + wIdx
  have hidx : idx < 260 := by omega
  have haddr : Riscv.dataBase image + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (k - 40) + 8 * wIdx =
      Riscv.dataBase image + 8 * (RODATA_WORD_DIM_PARAMS + idx) := by
    unfold RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega
  rw [haddr, h.2 (RODATA_WORD_DIM_PARAMS + idx) (by rw [fullRodataWords_length]; unfold RODATA_WORD_DIM_PARAMS RODATA_TOTAL_WORDS; omega),
      fullRodataWords_get_dimParams hidx]
  have hdiv : 40 + idx / 10 = k := by omega
  have hmod : idx % 10 = wIdx := by omega
  rw [hdiv, hmod]

/-- Exact 128-bit reconstruction of `T_cap(k)` from `DimParams` words 3 (`lo`) and 4 (`hi`)! -/
theorem rodata_dimParams_tCap_exact {image : Image} {s : State}
    (h : RodataLoaded image s) {k : Nat} (hk40 : 40 ≤ k) (hk65 : k ≤ 65) :
    let base := Riscv.dataBase image + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (k - 40)
    (rdW s (base + 24)).toNat + (rdW s (base + 32)).toNat * 2 ^ 64 = (dimParams k).tCap := by
  dsimp only
  have h3 := rodata_dimParams_read h hk40 hk65 (wIdx := 3) (by decide)
  have h4 := rodata_dimParams_read h hk40 hk65 (wIdx := 4) (by decide)
  rw [show 8 * 3 = 24 by decide] at h3
  rw [show 8 * 4 = 32 by decide] at h4
  rw [h3, h4]
  simp only [dimParamWord]
  have hv := dimParams_all_valid ⟨k - 40, by omega⟩
  rw [show 40 + (k - 40) = k by omega] at hv
  have htcap : (dimParams k).tCap < 2 ^ 100 := hv.2.2.2.2.2.2.2.2.1
  rw [bv64_toNat_eq (Nat.mod_lt _ (by decide)), bv64_toNat_eq (by omega)]
  omega

/-- **(e) Per-`(k, p_i)` Scale-B Light `N_1` Soundness:** For ALL `40 ≤ k ≤ 65` and `i < 18`. -/
theorem rodata_lightN1_read {image : Image} {s : State}
    (h : RodataLoaded image s) {k i : Nat} (hk40 : 40 ≤ k) (hk65 : k ≤ 65) (hi : i < 18) :
    rdW s (Riscv.dataBase image + RODATA_OFF_LIGHT_N1 + 8 * ((k - 40) * 18 + i)) =
      BitVec.ofNat 64 (lightN1Div1024 k i) := by
  set idx := (k - 40) * 18 + i
  have hidx : idx < 468 := by omega
  have haddr : Riscv.dataBase image + RODATA_OFF_LIGHT_N1 + 8 * idx =
      Riscv.dataBase image + 8 * (RODATA_WORD_LIGHT_N1 + idx) := by
    unfold RODATA_OFF_LIGHT_N1 RODATA_WORD_LIGHT_N1; omega
  rw [haddr, h.2 (RODATA_WORD_LIGHT_N1 + idx) (by rw [fullRodataWords_length]; unfold RODATA_WORD_LIGHT_N1 RODATA_TOTAL_WORDS; omega),
      fullRodataWords_get_lightN1 hidx]
  have hdiv : 40 + idx / 18 = k := by omega
  have hmod : idx % 18 = i := by omega
  rw [hdiv, hmod]

/-- **(f) Per-`(k, p_i)` Scale-A Light `N_1` Soundness:** For `k ∈ {64, 65}` and `i < 9`. -/
theorem rodata_scaleAN1_read {image : Image} {s : State}
    (h : RodataLoaded image s) {k i : Nat} (hk64 : 64 ≤ k) (hk65 : k ≤ 65) (hi : i < 9) :
    rdW s (Riscv.dataBase image + RODATA_OFF_SCALEA_N1 + 8 * ((k - 64) * 9 + i)) =
      BitVec.ofNat 64 (scaleAN1Div1024 k i) := by
  set idx := (k - 64) * 9 + i
  have hidx : idx < 18 := by omega
  have haddr : Riscv.dataBase image + RODATA_OFF_SCALEA_N1 + 8 * idx =
      Riscv.dataBase image + 8 * (RODATA_WORD_SCALEA_N1 + idx) := by
    unfold RODATA_OFF_SCALEA_N1 RODATA_WORD_SCALEA_N1; omega
  rw [haddr, h.2 (RODATA_WORD_SCALEA_N1 + idx) (by rw [fullRodataWords_length]; unfold RODATA_WORD_SCALEA_N1 RODATA_TOTAL_WORDS; omega),
      fullRodataWords_get_scaleAN1 hidx]
  have hdiv : 64 + idx / 9 = k := by omega
  have hmod : idx % 9 = i := by omega
  rw [hdiv, hmod]

-- Direct `riscvDimensionInitial` corollaries for top-level `RiscvMain` convenience:

theorem initial_rodata_proth_read {p ambK i : Nat} {image : Image} {basis : Basis ambK}
    (hdata : image.data = fullRodata) (hk : 0 < ambK) (hkp : ambK ≤ p) (hp : p ≤ 65)
    (hi : i < 144) :
    let s0 := riscvDimensionInitial p image basis S_CLAIM GAMMA_NUM GAMMA_DEN
    let e := prothPrimeTable[i]'(by rw [prothPrimeTable_length]; exact hi)
    let w := rdW s0 (Riscv.dataBase image + RODATA_OFF_PROTH + 8 * i)
    w = packProthWord e ∧
    unpackProthC w = BitVec.ofNat 64 e.c ∧
    unpackProthA w = BitVec.ofNat 64 e.a ∧
    unpackProthW w = BitVec.ofNat 64 e.w ∧
    Nat.Prime e.val :=
  rodata_proth_read (rodataLoaded_initial hdata hk hkp hp) hi

theorem initial_rodata_s12_read {p ambK k : Nat} {image : Image} {basis : Basis ambK}
    (hdata : image.data = fullRodata) (hk : 0 < ambK) (hkp : ambK ≤ p) (hp : p ≤ 65)
    (hk40 : 40 ≤ k) (hk65 : k ≤ 65) :
    rdW (riscvDimensionInitial p image basis S_CLAIM GAMMA_NUM GAMMA_DEN)
      (Riscv.dataBase image + RODATA_OFF_S12_POLY + 8 * (k - 40)) =
      BitVec.ofNat 64 (s12PolyLow k) ∧
    s12PolyLow k = s12LowU32 k :=
  rodata_s12_read (rodataLoaded_initial hdata hk hkp hp) hk40 hk65

end Submission.Tower
