import Submission.Common.StepLib
import Submission.Step0.UVecDim65Cert

/-!
# Shared Scratch Memory Layout & Framing Helpers for Step 0 + Step 1 (`Step0Layout`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(sb : Nat)`.
All Region A (`[0x000000, 0x400000)`) and Region B (`[0x400000, 0x500000)`) byte offsets are
locked to `#117` / `#118` (`Tower/Layout.lean`) so `Step0Run`, `Step1Trial`, `KleinND`, and
`Tower/FullProgram` link with zero address friction and 1-line `BufOk.sub` / `omega` disjointness!
-/

set_option autoImplicit false

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

-- =====================================================================
-- Section 1: Locked Byte Offsets Relative to `scratchBase = sb`
-- =====================================================================

-- Region A: Step 0 + Step 1 workspace (`[0x000000, 0x400000)`, 4 MiB; peak used 832 KiB)
def OFF_FP_HDR  : Nat := 0x000000   -- 256 B (32 words)
def OFF_FP_TB   : Nat := 0x000100   -- 21 * 14 * 8 = 2,352 B (`slot idx := sb + 0x100 + 112 * idx`)
def OFF_PB0     : Nat := 0x001000   -- working `B` / `p*B_0^{LLL}` (`m × k`, row-major `j*k+i`, 4 limbs = 32 B/entry, ≤ 135,200 B)
def OFF_B_ORIG  : Nat := 0x030000   -- Step 0 reduced `B'` (`m × k`, row-major `j*k+i`, 4 limbs/entry, ≤ 135,200 B)
def OFF_BTMP    : Nat := 0x052000   -- `65 * 7 * 8 = 3,640` B
def OFF_D       : Nat := 0x053000   -- `65 * 14 * 8 = 7,280` B (`384`-bit Cholesky diagonals `D[0..m-1]`)
def OFF_R_ROW   : Nat := 0x055000   -- `65 * 14 * 8 = 7,280` B (`R_row[0..m-1]`)
def OFF_MU_ROW  : Nat := 0x057000   -- `65 * 14 * 8 = 7,280` B (`MU_row[0..m-1]`)
def OFF_MU      : Nat := 0x059000   -- `2080 * 7 * 8 = 116,480` B (`MU[i, j]`, `j < i < 65`, 7 limbs/entry)
def OFF_ENUM    : Nat := 0x080000   -- `64 KiB` Fincke-Pohst enum workspace (`q ≤ 28`)
def OFF_DUAL    : Nat := 0x090000   -- `128 KiB` Dual-SVP setup + enum workspace (`q ≤ 28`)
def OFF_DIVTMP  : Nat := 0x0B0000   -- `64 KiB` BigInt division / `log2Fp32` / `exp2Frac32` scratch
def OFF_S0_STK  : Nat := 0x0C0000   -- `64 KiB` Step 0 / Step 1 internal save frame (`ra, s0..s11`)

-- Region B: Trial Metadata (`[0x400000, 0x500000)`, 1 MiB — exact match to `#117` / `#118`)
def OFF_M_KLEIN       : Nat := 0x440000  -- `P=126` signed `int128` reverse-`j` packed (`≤ 33,280` B)
def OFF_MU_BABAI      : Nat := 0x452000  -- `P=63` `int64` row-major `MU[j*m + r]` (`≤ 33,800` B)
def OFF_D_BABAI       : Nat := 0x45B000  -- scaled `uint64` `D_BABAI[0..m-1]` (`≤ 520` B)
def OFF_KLEIN_PARAMS  : Nat := 0x45C000  -- `m × 32` B `(inv_sig2_lo, inv_sig2_hi, C_max_fp, m_j)`
def OFF_KLEIN_SAVE    : Nat := 0x45D000  -- `128` B callee-saved save frame for `KleinND`
def OFF_P_LIMBS       : Nat := 0x464000  -- `4` uint64 words (`32` B) holding prime `p < 2^144`
def OFF_PSI_ARR       : Nat := 0x464020  -- `65 × 4` uint64 words (`2,080` B, `32` B stride) holding `ψ[0..m-1]`
def OFF_T_SQ          : Nat := 0x464840  -- `2` uint64 words (`uint128`) certified `T_sq`
def OFF_QCNT256       : Nat := 0x464850  -- `4` uint64 words `qcnt256Val`
def OFF_D_BABAI_SHIFT : Nat := 0x464870  -- `1` uint64 word `d_babai_scale_shift`
def OFF_M_ACTIVE      : Nat := 0x464878  -- `1` uint64 word `m_active ∈ [40, k]`
def OFF_S_P_SHIFT     : Nat := 0x464880  -- `1` uint64 word `s_p_shift = max(0, bitlen(p) - 24)`
def OFF_S_TOP_SQ      : Nat := 0x464888  -- `2` uint64 words `s_top_sq` (`uint128` input to `Step1Trial`)

def REGION_AB_BYTES : Nat := 0x500000
def REGION_AB_WORDS : Nat := REGION_AB_BYTES / 8

-- =====================================================================
-- Section 2: Address Helpers & `Step0Mem` Layout Structure
-- =====================================================================

/-- Address of `idx`-th 14-limb (`112`-byte) scratch slot in Region A (`0 ≤ idx < 21`). -/
abbrev fpSlotAddr (sb idx : Nat) : Nat := sb + OFF_FP_TB + 112 * idx

/-- Address of row `j`, ambient coord `i` in `B` (`OFF_PB0`, `4` limbs = `32` B/entry, row stride `32 * k`). -/
abbrev bEntryAddr (sb k j i : Nat) : Nat := sb + OFF_PB0 + 32 * (j * k + i)

/-- Address of row `j`, ambient coord `i` in `B_orig` (`OFF_B_ORIG`, `4` limbs = `32` B/entry). -/
abbrev bOrigAddr (sb k j i : Nat) : Nat := sb + OFF_B_ORIG + 32 * (j * k + i)

/-- Address of `D[j]` (`14` limbs = `112` B/entry). -/
abbrev dEntryAddr (sb j : Nat) : Nat := sb + OFF_D + 112 * j

/-- Address of `R_row[j]` (`14` limbs = `112` B/entry). -/
abbrev rRowAddr (sb j : Nat) : Nat := sb + OFF_R_ROW + 112 * j

/-- Address of `MU_row[j]` (`14` limbs = `112` B/entry). -/
abbrev muRowAddr (sb j : Nat) : Nat := sb + OFF_MU_ROW + 112 * j

/-- Address of lower-triangular `MU[i, j]` (`j < i < 65`, `7` limbs = `56` B/entry). -/
abbrev muTriAddr (sb i j : Nat) : Nat := sb + OFF_MU + 56 * (i * (i - 1) / 2 + j)

/-- Address of `psi[j]` (`4` limbs = `32` B/entry) in Region B. -/
abbrev psiEntryAddr (sb j : Nat) : Nat := sb + OFF_PSI_ARR + 32 * j

/-- Reverse-`j` packed index into `M_Klein` for `0 ≤ j < i < m`:
`j = m - 1` has 0 entries, `j = m - 2` has 1 entry (`i = m - 1`), ..., `j = 0` has `m - 1` entries. -/
def revTriIdx (m j i : Nat) : Nat :=
  (m - 1 - j) * (m - 2 - j) / 2 + (i - j - 1)

/-- Address of `M_Klein[j, i]` (`2` words = `16` B, signed `int128` at `P = 126`). -/
abbrev mKleinAddr (sb m j i : Nat) : Nat := sb + OFF_M_KLEIN + 16 * revTriIdx m j i

/-- Address of `MU_BABAI[j * m + r]` (`1` word = `8` B, signed `int64` at `P = 63`). -/
abbrev muBabaiAddr (sb m j r : Nat) : Nat := sb + OFF_MU_BABAI + 8 * (j * m + r)

/-- Address of `D_BABAI[j]` (`1` word = `8` B, `uint64 < 2^42`). -/
abbrev dBabaiAddr (sb j : Nat) : Nat := sb + OFF_D_BABAI + 8 * j

/-- Address of `kleinParams[j]` (`4` words = `32` B). -/
abbrev kleinParamAddr (sb j : Nat) : Nat := sb + OFF_KLEIN_PARAMS + 32 * j

/-- Master writable Region A+B memory assumption (`5 MiB` at `sb`, `< 2^63`). -/
structure Step0Mem (regions : MemoryRegions) (image : Image) (sb : Nat) : Prop where
  hsb_ok : BufOk regions image sb REGION_AB_WORDS true
  hsb_lt : sb + REGION_AB_BYTES < 2 ^ 63

namespace Step0Mem

variable {regions : MemoryRegions} {image : Image} {sb : Nat}

/-- Any 8-byte-aligned sub-buffer `[sb + byteOff, sb + byteOff + 8 * words)` inside Region A+B is `BufOk`. -/
theorem sub_bufOk (mem : Step0Mem regions image sb) {byteOff words : Nat} (halign : byteOff % 8 = 0)
    (hbound : byteOff + 8 * words ≤ REGION_AB_BYTES) :
    BufOk regions image (sb + byteOff) words true := by
  have h := mem.hsb_ok.sub (off := byteOff / 8) (n := words) (by unfold REGION_AB_WORDS REGION_AB_BYTES at *; omega)
  have heq : sb + 8 * (byteOff / 8) = sb + byteOff := by omega
  rwa [heq] at h

theorem fpSlot_ok (mem : Step0Mem regions image sb) {idx : Nat} (hidx : idx < 21) :
    BufOk regions image (fpSlotAddr sb idx) 14 true := by
  have h := mem.sub_bufOk (byteOff := OFF_FP_TB + 112 * idx) (words := 14)
    (by unfold OFF_FP_TB; omega) (by unfold OFF_FP_TB REGION_AB_BYTES; omega)
  rwa [show sb + (OFF_FP_TB + 112 * idx) = fpSlotAddr sb idx by unfold fpSlotAddr; omega] at h

theorem bEntry_ok (mem : Step0Mem regions image sb) {k j i : Nat} (hk : k ≤ 65) (hj : j < k) (hi : i < k) :
    BufOk regions image (bEntryAddr sb k j i) 4 true := by
  have hmul : j * k + i < 65 * 65 := by nlinarith
  have h := mem.sub_bufOk (byteOff := OFF_PB0 + 32 * (j * k + i)) (words := 4)
    (by unfold OFF_PB0; omega) (by unfold OFF_PB0 REGION_AB_BYTES; omega)
  rwa [show sb + (OFF_PB0 + 32 * (j * k + i)) = bEntryAddr sb k j i by unfold bEntryAddr; omega] at h

theorem bOrig_ok (mem : Step0Mem regions image sb) {k j i : Nat} (hk : k ≤ 65) (hj : j < k) (hi : i < k) :
    BufOk regions image (bOrigAddr sb k j i) 4 true := by
  have hmul : j * k + i < 65 * 65 := by nlinarith
  have h := mem.sub_bufOk (byteOff := OFF_B_ORIG + 32 * (j * k + i)) (words := 4)
    (by unfold OFF_B_ORIG; omega) (by unfold OFF_B_ORIG REGION_AB_BYTES; omega)
  rwa [show sb + (OFF_B_ORIG + 32 * (j * k + i)) = bOrigAddr sb k j i by unfold bOrigAddr; omega] at h

theorem dEntry_ok (mem : Step0Mem regions image sb) {j : Nat} (hj : j < 65) :
    BufOk regions image (dEntryAddr sb j) 14 true := by
  have h := mem.sub_bufOk (byteOff := OFF_D + 112 * j) (words := 14)
    (by unfold OFF_D; omega) (by unfold OFF_D REGION_AB_BYTES; omega)
  rwa [show sb + (OFF_D + 112 * j) = dEntryAddr sb j by unfold dEntryAddr; omega] at h

theorem rRow_ok (mem : Step0Mem regions image sb) {j : Nat} (hj : j < 65) :
    BufOk regions image (rRowAddr sb j) 14 true := by
  have h := mem.sub_bufOk (byteOff := OFF_R_ROW + 112 * j) (words := 14)
    (by unfold OFF_R_ROW; omega) (by unfold OFF_R_ROW REGION_AB_BYTES; omega)
  rwa [show sb + (OFF_R_ROW + 112 * j) = rRowAddr sb j by unfold rRowAddr; omega] at h

theorem muRow_ok (mem : Step0Mem regions image sb) {j : Nat} (hj : j < 65) :
    BufOk regions image (muRowAddr sb j) 14 true := by
  have h := mem.sub_bufOk (byteOff := OFF_MU_ROW + 112 * j) (words := 14)
    (by unfold OFF_MU_ROW; omega) (by unfold OFF_MU_ROW REGION_AB_BYTES; omega)
  rwa [show sb + (OFF_MU_ROW + 112 * j) = muRowAddr sb j by unfold muRowAddr; omega] at h

theorem muTri_ok (mem : Step0Mem regions image sb) {i j : Nat} (hi : i < 65) (hji : j < i) :
    BufOk regions image (muTriAddr sb i j) 7 true := by
  have htri : i * (i - 1) / 2 + j < 2080 := by
    have h1 : i * (i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h := mem.sub_bufOk (byteOff := OFF_MU + 56 * (i * (i - 1) / 2 + j)) (words := 7)
    (by unfold OFF_MU; omega) (by unfold OFF_MU REGION_AB_BYTES; omega)
  rwa [show sb + (OFF_MU + 56 * (i * (i - 1) / 2 + j)) = muTriAddr sb i j by unfold muTriAddr; omega] at h

theorem psiEntry_ok (mem : Step0Mem regions image sb) {j : Nat} (hj : j < 65) :
    BufOk regions image (psiEntryAddr sb j) 4 true := by
  have h := mem.sub_bufOk (byteOff := OFF_PSI_ARR + 32 * j) (words := 4)
    (by unfold OFF_PSI_ARR; omega) (by unfold OFF_PSI_ARR REGION_AB_BYTES; omega)
  rwa [show sb + (OFF_PSI_ARR + 32 * j) = psiEntryAddr sb j by unfold psiEntryAddr; omega] at h

theorem pLimbs_ok (mem : Step0Mem regions image sb) : BufOk regions image (sb + OFF_P_LIMBS) 4 true :=
  mem.sub_bufOk (by unfold OFF_P_LIMBS; omega) (by unfold OFF_P_LIMBS REGION_AB_BYTES; omega)

theorem tSq_ok (mem : Step0Mem regions image sb) : BufOk regions image (sb + OFF_T_SQ) 2 true :=
  mem.sub_bufOk (by unfold OFF_T_SQ; omega) (by unfold OFF_T_SQ REGION_AB_BYTES; omega)

theorem divTmp_ok (mem : Step0Mem regions image sb) : BufOk regions image (sb + OFF_DIVTMP) (0x10000 / 8) true :=
  mem.sub_bufOk (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)

theorem stk_ok (mem : Step0Mem regions image sb) : BufOk regions image (sb + OFF_S0_STK) (0x10000 / 8) true :=
  mem.sub_bufOk (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK REGION_AB_BYTES; omega)

theorem mKlein_ok (mem : Step0Mem regions image sb) {m j i : Nat} (hm : m ≤ 65) (hji : j < i) (hi : i < m) :
    BufOk regions image (mKleinAddr sb m j i) 2 true := by
  have hidx : revTriIdx m j i < 2080 := by
    unfold revTriIdx
    have h1 : m - 1 - j ≤ 64 := by omega
    have h2 : m - 2 - j ≤ 63 := by omega
    have hmul : (m - 1 - j) * (m - 2 - j) ≤ 64 * 63 := Nat.mul_le_mul h1 h2
    have h3 : i - j - 1 ≤ 63 := by omega
    omega
  have h := mem.sub_bufOk (byteOff := OFF_M_KLEIN + 16 * revTriIdx m j i) (words := 2)
    (by unfold OFF_M_KLEIN; omega) (by unfold OFF_M_KLEIN REGION_AB_BYTES; omega)
  rwa [show sb + (OFF_M_KLEIN + 16 * revTriIdx m j i) = mKleinAddr sb m j i by unfold mKleinAddr; omega] at h

theorem muBabai_ok (mem : Step0Mem regions image sb) {m j r : Nat} (hm : m ≤ 65) (hj : j < m) (hr : r < m) :
    BufOk regions image (muBabaiAddr sb m j r) 1 true := by
  have hmul : j * m + r < 65 * 65 := by nlinarith
  have h := mem.sub_bufOk (byteOff := OFF_MU_BABAI + 8 * (j * m + r)) (words := 1)
    (by unfold OFF_MU_BABAI; omega) (by unfold OFF_MU_BABAI REGION_AB_BYTES; omega)
  rwa [show sb + (OFF_MU_BABAI + 8 * (j * m + r)) = muBabaiAddr sb m j r by unfold muBabaiAddr; omega] at h

theorem dBabai_ok (mem : Step0Mem regions image sb) {j : Nat} (hj : j < 65) :
    BufOk regions image (dBabaiAddr sb j) 1 true := by
  have h := mem.sub_bufOk (byteOff := OFF_D_BABAI + 8 * j) (words := 1)
    (by unfold OFF_D_BABAI; omega) (by unfold OFF_D_BABAI REGION_AB_BYTES; omega)
  rwa [show sb + (OFF_D_BABAI + 8 * j) = dBabaiAddr sb j by unfold dBabaiAddr; omega] at h

theorem kleinParam_ok (mem : Step0Mem regions image sb) {j : Nat} (hj : j < 65) :
    BufOk regions image (kleinParamAddr sb j) 4 true := by
  have h := mem.sub_bufOk (byteOff := OFF_KLEIN_PARAMS + 32 * j) (words := 4)
    (by unfold OFF_KLEIN_PARAMS; omega) (by unfold OFF_KLEIN_PARAMS REGION_AB_BYTES; omega)
  rwa [show sb + (OFF_KLEIN_PARAMS + 32 * j) = kleinParamAddr sb j by unfold kleinParamAddr; omega] at h

end Step0Mem

end Submission.Step0
