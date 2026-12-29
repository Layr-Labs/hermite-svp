import Submission.FPBkzLayout

/-!
# AS18 Exact-SVP Oracle Scratch & Streaming Coset Table Layout

Extends `BkzLayout` with `AS18Layout`, placing all AS18 oracle state and the
`T`-level `2^β`-slot streaming coset table contiguously at `as18Base := bl.bkzEnd`
(100% disjoint from `FPLLLMod` and `BkzMod`!).

Every slot `table[t][idx]` (`0 ≤ t < AS18_T`, `0 ≤ idx < 2^AS18_BETA`) consists of
`AS18_SLOT_WORDS = AS18_BETA + 1` aligned 64-bit words:
- word `0`: generation tag `gen_id` (`0` = empty; equals current `gen_id` iff occupied,
  giving `O(1)` table clearing across ladders and BKZ calls with zero clearing loops!),
- words `1..AS18_BETA`: signed 64-bit lattice coordinate vector `x ∈ ℤ^m`.
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP

def AS18_BETA : Nat := 44
def AS18_T : Nat := 28
def AS18_SLOT_WORDS : Nat := AS18_BETA + 1
def AS18_HDR_WORDS : Nat := 512
def AS18_TABLE_WORDS : Nat := AS18_T * (2 ^ AS18_BETA) * AS18_SLOT_WORDS
def AS18_EXTRA_WORDS : Nat := AS18_HDR_WORDS + AS18_TABLE_WORDS

-- Byte offsets inside the 512-word AS18 header block (`as18Base + off`)
def OFF_AS18_RA_RUN    : Nat := 0
def OFF_AS18_RA_SUB    : Nat := 8
def OFF_AS18_GEN_ID    : Nat := 16
def OFF_AS18_LADDER    : Nat := 24
def OFF_AS18_SAMPLE_LO : Nat := 32
def OFF_AS18_SAMPLE_HI : Nat := 40
def OFF_AS18_LVL       : Nat := 48
def OFF_AS18_POS       : Nat := 56
def OFF_AS18_M         : Nat := 64
def OFF_AS18_FOUND     : Nat := 72
def OFF_AS18_COSET     : Nat := 80
def OFF_AS18_TOUR      : Nat := 88
def OFF_AS18_U         : Nat := 96
def OFF_AS18_V         : Nat := 104
def OFF_AS18_SLOT_PTR  : Nat := 112
def OFF_AS18_BEST_NORM : Nat := 128   -- FP_L_W = 14 words (112 bytes)
def OFF_AS18_CUR_VEC   : Nat := 256   -- AS18_BETA = 48 words (384 bytes)
def OFF_AS18_DIFF_VEC  : Nat := 640   -- AS18_BETA = 48 words (384 bytes)
def OFF_AS18_AVG_VEC   : Nat := 1024  -- AS18_BETA = 48 words (384 bytes)
def OFF_AS18_EXP_BUF   : Nat := 1408  -- 64 words (512 bytes)
def OFF_AS18_PI_OVER_S2 : Nat := 1920 -- 4 words (32 bytes)
def OFF_AS18_NORM_ACC  : Nat := 1952  -- 14 words (112 bytes)
def OFF_AS18_CENTER    : Nat := 2064  -- 14 words (112 bytes)
def OFF_AS18_TMP1      : Nat := 2176  -- 14 words (112 bytes)
def OFF_AS18_TMP2      : Nat := 2288  -- 28 words (224 bytes)

structure AS18Layout (regions : MemoryRegions) (k inL outL : Nat) where
  bl : BkzLayout regions k inL outL
  has18_ok : BufOk regions bl.bkzEnd AS18_EXTRA_WORDS true
  has18_lt : bl.bkzEnd + 8 * AS18_EXTRA_WORDS < 2 ^ 64

namespace AS18Layout

variable {regions : MemoryRegions} {k inL outL : Nat} (al : AS18Layout regions k inL outL)

def as18Base : Nat := al.bl.bkzEnd
def as18TableBase : Nat := al.as18Base + 8 * AS18_HDR_WORDS
def as18End : Nat := al.as18Base + 8 * AS18_EXTRA_WORDS

def hdrAddr (off : Nat) : Nat := al.as18Base + off
def curVecAddr (u : Nat) : Nat := al.as18Base + OFF_AS18_CUR_VEC + 8 * u
def diffVecAddr (u : Nat) : Nat := al.as18Base + OFF_AS18_DIFF_VEC + 8 * u
def avgVecAddr (u : Nat) : Nat := al.as18Base + OFF_AS18_AVG_VEC + 8 * u
def bestNormAddr : Nat := al.as18Base + OFF_AS18_BEST_NORM
def expBufAddr (w : Nat) : Nat := al.as18Base + OFF_AS18_EXP_BUF + 8 * w
def piOverS2Addr : Nat := al.as18Base + OFF_AS18_PI_OVER_S2
def normAccAddr : Nat := al.as18Base + OFF_AS18_NORM_ACC
def centerAddr : Nat := al.as18Base + OFF_AS18_CENTER
def tmp1Addr : Nat := al.as18Base + OFF_AS18_TMP1
def tmp2Addr : Nat := al.as18Base + OFF_AS18_TMP2

theorem expBuf_ok {off n : Nat} (h : off + n ≤ 64) :
    BufOk regions (al.expBufAddr off) n true := by
  have hb := al.has18_ok.sub (off := 176 + off) (n := n) (by unfold AS18_EXTRA_WORDS AS18_HDR_WORDS; omega)
  have heq : al.bl.bkzEnd + 8 * (176 + off) = al.expBufAddr off := by
    unfold expBufAddr as18Base OFF_AS18_EXP_BUF; ring
  rwa [heq] at hb

theorem bestNorm_ok : BufOk regions al.bestNormAddr FP_L_W true := by
  have hb := al.has18_ok.sub (off := 16) (n := FP_L_W) (by unfold AS18_EXTRA_WORDS AS18_HDR_WORDS FP_L_W; omega)
  have heq : al.bl.bkzEnd + 8 * 16 = al.bestNormAddr := by unfold bestNormAddr as18Base OFF_AS18_BEST_NORM; ring
  rwa [heq] at hb

theorem piOverS2_ok : BufOk regions al.piOverS2Addr 4 true := by
  have hb := al.has18_ok.sub (off := 240) (n := 4) (by unfold AS18_EXTRA_WORDS AS18_HDR_WORDS; omega)
  have heq : al.bl.bkzEnd + 8 * 240 = al.piOverS2Addr := by unfold piOverS2Addr as18Base OFF_AS18_PI_OVER_S2; ring
  rwa [heq] at hb

theorem normAcc_ok : BufOk regions al.normAccAddr FP_L_W true := by
  have hb := al.has18_ok.sub (off := 244) (n := FP_L_W) (by unfold AS18_EXTRA_WORDS AS18_HDR_WORDS FP_L_W; omega)
  have heq : al.bl.bkzEnd + 8 * 244 = al.normAccAddr := by unfold normAccAddr as18Base OFF_AS18_NORM_ACC; ring
  rwa [heq] at hb

theorem center_ok : BufOk regions al.centerAddr FP_L_W true := by
  have hb := al.has18_ok.sub (off := 258) (n := FP_L_W) (by unfold AS18_EXTRA_WORDS AS18_HDR_WORDS FP_L_W; omega)
  have heq : al.bl.bkzEnd + 8 * 258 = al.centerAddr := by unfold centerAddr as18Base OFF_AS18_CENTER; ring
  rwa [heq] at hb

theorem tmp1_ok : BufOk regions al.tmp1Addr FP_L_W true := by
  have hb := al.has18_ok.sub (off := 272) (n := FP_L_W) (by unfold AS18_EXTRA_WORDS AS18_HDR_WORDS FP_L_W; omega)
  have heq : al.bl.bkzEnd + 8 * 272 = al.tmp1Addr := by unfold tmp1Addr as18Base OFF_AS18_TMP1; ring
  rwa [heq] at hb

theorem tmp2_ok : BufOk regions al.tmp2Addr (2 * FP_L_W) true := by
  have hb := al.has18_ok.sub (off := 286) (n := 2 * FP_L_W) (by unfold AS18_EXTRA_WORDS AS18_HDR_WORDS FP_L_W; omega)
  have heq : al.bl.bkzEnd + 8 * 286 = al.tmp2Addr := by unfold tmp2Addr as18Base OFF_AS18_TMP2; ring
  rwa [heq] at hb

def slotAddr (t idx : Nat) : Nat :=
  al.as18TableBase + 8 * ((t * 2 ^ AS18_BETA + idx) * AS18_SLOT_WORDS)

def slotGenAddr (t idx : Nat) : Nat := al.slotAddr t idx
def slotCoordAddr (t idx u : Nat) : Nat := al.slotAddr t idx + 8 * (u + 1)

theorem hdr_word_ok {w : Nat} (hw : w < AS18_HDR_WORDS) :
    WordOk regions (al.as18Base + 8 * w) true :=
  al.has18_ok.word (by unfold AS18_EXTRA_WORDS; omega)

theorem curVec_word_ok {u : Nat} (hu : u < AS18_BETA) :
    WordOk regions (al.curVecAddr u) true := by
  have h := al.hdr_word_ok (w := 32 + u) (by unfold AS18_BETA AS18_HDR_WORDS at *; omega)
  have heq : al.as18Base + 8 * (32 + u) = al.curVecAddr u := by
    unfold curVecAddr OFF_AS18_CUR_VEC; ring
  rwa [heq] at h

theorem diffVec_word_ok {u : Nat} (hu : u < AS18_BETA) :
    WordOk regions (al.diffVecAddr u) true := by
  have h := al.hdr_word_ok (w := 80 + u) (by unfold AS18_BETA AS18_HDR_WORDS at *; omega)
  have heq : al.as18Base + 8 * (80 + u) = al.diffVecAddr u := by
    unfold diffVecAddr OFF_AS18_DIFF_VEC; ring
  rwa [heq] at h

theorem avgVec_word_ok {u : Nat} (hu : u < AS18_BETA) :
    WordOk regions (al.avgVecAddr u) true := by
  have h := al.hdr_word_ok (w := 128 + u) (by unfold AS18_BETA AS18_HDR_WORDS at *; omega)
  have heq : al.as18Base + 8 * (128 + u) = al.avgVecAddr u := by
    unfold avgVecAddr OFF_AS18_AVG_VEC; ring
  rwa [heq] at h

theorem slotGen_word_ok {t idx : Nat} (ht : t < AS18_T) (hidx : idx < 2 ^ AS18_BETA) :
    WordOk regions (al.slotGenAddr t idx) true := by
  have hlin : t * 2 ^ AS18_BETA + idx < AS18_T * 2 ^ AS18_BETA := by
    have h1 : (t + 1) * 2 ^ AS18_BETA ≤ AS18_T * 2 ^ AS18_BETA :=
      Nat.mul_le_mul_right _ ht
    rw [Nat.add_mul, one_mul] at h1
    omega
  have hslot : (t * 2 ^ AS18_BETA + idx) * AS18_SLOT_WORDS < AS18_TABLE_WORDS := by
    unfold AS18_TABLE_WORDS
    exact Nat.mul_lt_mul_of_pos_right hlin (by unfold AS18_SLOT_WORDS AS18_BETA; decide)
  have h := al.has18_ok.word (i := AS18_HDR_WORDS + (t * 2 ^ AS18_BETA + idx) * AS18_SLOT_WORDS)
    (by unfold AS18_EXTRA_WORDS; omega)
  have heq : al.bl.bkzEnd + 8 * (AS18_HDR_WORDS + (t * 2 ^ AS18_BETA + idx) * AS18_SLOT_WORDS) =
      al.slotGenAddr t idx := by
    unfold slotGenAddr slotAddr as18TableBase as18Base; ring
  rwa [heq] at h

theorem slotCoord_word_ok {t idx u : Nat} (ht : t < AS18_T) (hidx : idx < 2 ^ AS18_BETA)
    (hu : u < AS18_BETA) :
    WordOk regions (al.slotCoordAddr t idx u) true := by
  have hlin : t * 2 ^ AS18_BETA + idx < AS18_T * 2 ^ AS18_BETA := by
    have h1 : (t + 1) * 2 ^ AS18_BETA ≤ AS18_T * 2 ^ AS18_BETA :=
      Nat.mul_le_mul_right _ ht
    rw [Nat.add_mul, one_mul] at h1
    omega
  have hslot : (t * 2 ^ AS18_BETA + idx) * AS18_SLOT_WORDS + (u + 1) < AS18_TABLE_WORDS := by
    unfold AS18_TABLE_WORDS
    have h1 : (t * 2 ^ AS18_BETA + idx + 1) * AS18_SLOT_WORDS ≤
        AS18_T * 2 ^ AS18_BETA * AS18_SLOT_WORDS :=
      Nat.mul_le_mul_right _ hlin
    rw [Nat.add_mul, one_mul] at h1
    unfold AS18_SLOT_WORDS at h1 ⊢
    omega
  have h := al.has18_ok.word
    (i := AS18_HDR_WORDS + ((t * 2 ^ AS18_BETA + idx) * AS18_SLOT_WORDS + (u + 1)))
    (by unfold AS18_EXTRA_WORDS; omega)
  have heq : al.bl.bkzEnd + 8 * (AS18_HDR_WORDS + ((t * 2 ^ AS18_BETA + idx) * AS18_SLOT_WORDS + (u + 1))) =
      al.slotCoordAddr t idx u := by
    unfold slotCoordAddr slotAddr as18TableBase as18Base; ring
  rwa [heq] at h

/-- Memory region modified by the AS18 oracle (its own scratch + `bestC` in `BkzLayout`). -/
def AS18Mod (a : Nat) : Prop :=
  (al.as18Base ≤ a ∧ a < al.as18End) ∨
  (al.bl.bkzBase + OFF_BEST_C ≤ a ∧ a < al.bl.bkzEnd)

end AS18Layout

end HermiteSVP.Gen
