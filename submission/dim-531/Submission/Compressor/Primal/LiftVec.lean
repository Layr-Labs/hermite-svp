import Submission.Compressor.Primal.CompRoundCore

/-!
# Relocatable RV64IM Direct Coefficient Lift (`primalLiftVecCode`, `v = B_prefix * z`)

Computes the exact signed multi-limb matrix-vector product:
`v[r] = ∑_{j < k} B_red[r, j] * z[j]` for every `r = 0 .. t - 1`
(equivalently `B_red *ᵥ padVec hkt z` where `z : Fin k → ℤ` is zero-padded to `Fin t → ℤ`).

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(base : Nat)`
via `SliceAt`. Uses ONLY verified subroutines (`biZeroCode`, `biSignExtCode`, `biMulSCode`,
`biAddCode`), preserves ALL `IsCalleeSaved`, and modifies ONLY `v_ptr` and `scratch_ptr`.
-/

namespace Compressor.Primal

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: Configuration, Memory Layout & Helper Arithmetic
-- =====================================================================

/-- Configuration for `primalLiftVecCode` (`v[r] = ∑_{j < k} B[r, j] * z[j]`). -/
structure LiftVecCfg where
  t   : Nat
  k   : Nat
  L_B : Nat
  L_z : Nat
  L_v : Nat
  deriving DecidableEq, Repr

namespace LiftVecCfg

abbrev L_m (c : LiftVecCfg) : Nat := max c.L_B c.L_z
abbrev offTmpA : Nat := 17
def offTmpB (c : LiftVecCfg) : Nat := 17 + c.L_m
def offProd (c : LiftVecCfg) : Nat := 17 + 2 * c.L_m
def offTerm (c : LiftVecCfg) : Nat := 17 + 4 * c.L_m
def scratchWords (c : LiftVecCfg) : Nat := 17 + 4 * c.L_m + c.L_v

structure Valid (c : LiftVecCfg) : Prop where
  ht_pos    : 1 ≤ c.t
  ht_bound  : c.t ≤ 2 ^ 16
  hk_pos    : 1 ≤ c.k
  hk_le_t   : c.k ≤ c.t
  hLB_pos   : 1 ≤ c.L_B
  hLz_pos   : 1 ≤ c.L_z
  hLv_ge    : 2 * c.L_m ≤ c.L_v
  hLv_bound : c.L_v < 2 ^ 20

end LiftVecCfg

/-- Memory pointers for `primalLiftVecCode`
(`desc[0..9] = t, k, L_B, L_z, L_v, L_m, b_ptr, z_ptr, v_ptr, scratch_ptr`). -/
structure LiftVecMem where
  desc_ptr    : Nat
  b_ptr       : Nat
  z_ptr       : Nat
  v_ptr       : Nat
  scratch_ptr : Nat
  deriving DecidableEq, Repr

namespace LiftVecMem

def bEntry (c : LiftVecCfg) (m : LiftVecMem) (r j : Nat) : Nat := m.b_ptr + 8 * ((r * c.t + j) * c.L_B)
def bRowPtr (c : LiftVecCfg) (m : LiftVecMem) (r : Nat) : Nat := m.b_ptr + 8 * (r * c.t * c.L_B)
def zEntry (c : LiftVecCfg) (m : LiftVecMem) (j : Nat) : Nat := m.z_ptr + 8 * (j * c.L_z)
def vEntry (c : LiftVecCfg) (m : LiftVecMem) (r : Nat) : Nat := m.v_ptr + 8 * (r * c.L_v)
def tmpAPtr (m : LiftVecMem) : Nat := m.scratch_ptr + 8 * 17
def tmpBPtr (c : LiftVecCfg) (m : LiftVecMem) : Nat := m.scratch_ptr + 8 * c.offTmpB
def prodPtr (c : LiftVecCfg) (m : LiftVecMem) : Nat := m.scratch_ptr + 8 * c.offProd
def termPtr (c : LiftVecCfg) (m : LiftVecMem) : Nat := m.scratch_ptr + 8 * c.offTerm

def ModRange (c : LiftVecCfg) (m : LiftVecMem) (a : Nat) : Prop :=
  InRange a m.v_ptr (m.v_ptr + 8 * (c.t * c.L_v)) ∨
  InRange a m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords)

def DescMatches (c : LiftVecCfg) (m : LiftVecMem) (s : State) : Prop :=
  rdW s (m.desc_ptr + 0)  = BitVec.ofNat 64 c.t ∧
  rdW s (m.desc_ptr + 8)  = BitVec.ofNat 64 c.k ∧
  rdW s (m.desc_ptr + 16) = BitVec.ofNat 64 c.L_B ∧
  rdW s (m.desc_ptr + 24) = BitVec.ofNat 64 c.L_z ∧
  rdW s (m.desc_ptr + 32) = BitVec.ofNat 64 c.L_v ∧
  rdW s (m.desc_ptr + 40) = BitVec.ofNat 64 c.L_m ∧
  rdW s (m.desc_ptr + 48) = BitVec.ofNat 64 m.b_ptr ∧
  rdW s (m.desc_ptr + 56) = BitVec.ofNat 64 m.z_ptr ∧
  rdW s (m.desc_ptr + 64) = BitVec.ofNat 64 m.v_ptr ∧
  rdW s (m.desc_ptr + 72) = BitVec.ofNat 64 m.scratch_ptr

structure Ok (regions : MemoryRegions) (image : Image) (c : LiftVecCfg) (m : LiftVecMem) : Prop where
  hdesc      : BufOk regions image m.desc_ptr 10 false
  hb         : BufOk regions image m.b_ptr (c.t * c.t * c.L_B) false
  hz         : BufOk regions image m.z_ptr (c.k * c.L_z) false
  hv         : BufOk regions image m.v_ptr (c.t * c.L_v) true
  hscr       : BufOk regions image m.scratch_ptr c.scratchWords true
  hdisj_vb   : CompRoundMem.Disj m.v_ptr (8 * (c.t * c.L_v)) m.b_ptr (8 * (c.t * c.t * c.L_B))
  hdisj_vz   : CompRoundMem.Disj m.v_ptr (8 * (c.t * c.L_v)) m.z_ptr (8 * (c.k * c.L_z))
  hdisj_vdes : CompRoundMem.Disj m.v_ptr (8 * (c.t * c.L_v)) m.desc_ptr 80
  hdisj_vscr : CompRoundMem.Disj m.v_ptr (8 * (c.t * c.L_v)) m.scratch_ptr (8 * c.scratchWords)
  hdisj_sb   : CompRoundMem.Disj m.scratch_ptr (8 * c.scratchWords) m.b_ptr (8 * (c.t * c.t * c.L_B))
  hdisj_sz   : CompRoundMem.Disj m.scratch_ptr (8 * c.scratchWords) m.z_ptr (8 * (c.k * c.L_z))
  hdisj_sdes : CompRoundMem.Disj m.scratch_ptr (8 * c.scratchWords) m.desc_ptr 80

theorem Ok.bEntry_buf {regions image c m r j} (h : Ok regions image c m) (hr : r < c.t) (hj : j < c.t) :
    BufOk regions image (m.bEntry c r j) c.L_B false := by
  have hrt : r * c.t + j + 1 ≤ c.t * c.t := by
    have : (r + 1) * c.t ≤ c.t * c.t := Nat.mul_le_mul_right c.t hr; rw [Nat.succ_mul] at this; omega
  have hle : (r * c.t + j) * c.L_B + c.L_B ≤ c.t * c.t * c.L_B := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_B hrt
  exact h.hb.sub hle

theorem Ok.zEntry_buf {regions image c m j} (h : Ok regions image c m) (hj : j < c.k) :
    BufOk regions image (m.zEntry c j) c.L_z false :=
  h.hz.sub (by have : (j + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hj; rw [Nat.succ_mul] at this; omega)

theorem Ok.vEntry_buf {regions image c m r} (h : Ok regions image c m) (hr : r < c.t) :
    BufOk regions image (m.vEntry c r) c.L_v true :=
  h.hv.sub (by have : (r + 1) * c.L_v ≤ c.t * c.L_v := Nat.mul_le_mul_right c.L_v hr; rw [Nat.succ_mul] at this; omega)

theorem Ok.tmpA_buf {regions image c m} (h : Ok regions image c m) : BufOk regions image m.tmpAPtr c.L_m true :=
  h.hscr.sub (by unfold LiftVecCfg.scratchWords; omega)

theorem Ok.tmpB_buf {regions image c m} (h : Ok regions image c m) : BufOk regions image (m.tmpBPtr c) c.L_m true :=
  h.hscr.sub (by unfold LiftVecCfg.offTmpB LiftVecCfg.scratchWords; omega)

theorem Ok.prod_buf {regions image c m} (h : Ok regions image c m) : BufOk regions image (m.prodPtr c) (2 * c.L_m) true :=
  h.hscr.sub (by unfold LiftVecCfg.offProd LiftVecCfg.scratchWords; omega)

theorem Ok.term_buf {regions image c m} (h : Ok regions image c m) : BufOk regions image (m.termPtr c) c.L_v true :=
  h.hscr.sub (by unfold LiftVecCfg.offTerm LiftVecCfg.scratchWords; omega)

end LiftVecMem

/-- Exact signed addition lemma from unsigned `biAdd_spec` carry identity. -/
theorem getS_of_biAdd_exact {s s' : State} {dst pa pb L cout : Nat}
    (hL : 0 < L)
    (hadd : getU s' dst L + cout * 2 ^ (64 * L) = getU s pa L + getU s pb L)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L + getS s pb L)
    (hhi : getS s pa L + getS s pb L < (2 ^ (64 * L - 1) : Int)) :
    getS s' dst L = getS s pa L + getS s pb L := by
  refine getS_eq_val_of_getU hL hlo hhi ?_
  have h1 : (getU s' dst L : Int) - ((getU s pa L : Int) + (getU s pb L : Int)) = -(cout : Int) * (2 ^ (64 * L) : Int) := by
    have : (getU s' dst L : Int) + (cout : Int) * (2 ^ (64 * L) : Int) = (getU s pa L : Int) + (getU s pb L : Int) := by exact_mod_cast hadd
    linarith
  have ha := getS_eq_getU_sub_sign s pa L hL
  have hb := getS_eq_getU_sub_sign s pb L hL
  set ba : Int := if (rdW s (pa + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else 1
  set bb : Int := if (rdW s (pb + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else 1
  have hdiff : (getU s' dst L : Int) - (getS s pa L + getS s pb L) = (ba + bb - (cout : Int)) * (2 ^ (64 * L) : Int) := by
    have ha' : getS s pa L = (getU s pa L : Int) - ba * (2 ^ (64 * L) : Int) := by rw [ha]; split_ifs <;> simp only [ba] <;> split_ifs <;> ring
    have hb' : getS s pb L = (getU s pb L : Int) - bb * (2 ^ (64 * L) : Int) := by rw [hb]; split_ifs <;> simp only [bb] <;> split_ifs <;> ring
    linarith
  rw [hdiff, Int.mul_emod_left]

-- =====================================================================
-- Section 2: Relocatable `primalLiftVecCode` (231 instrs)
-- =====================================================================

def lvOffZero : Nat := 96
def lvOffSext : Nat := 104
def lvOffMulS : Nat := 121
def lvOffAdd  : Nat := 212

/-- `primalLiftVecCode` prologue (33 instrs, `0..32`). -/
def lvPrologueCode : List Instruction :=
  [ .base (.LD   .x5  .x10 (72  : BitVec 12))         -- 0:  scratch_ptr
  , .base (.SD   .x5  .x1  (0   : BitVec 12))         -- 1:  save x1
  , .base (.SD   .x5  .x8  (8   : BitVec 12))         -- 2:  save x8
  , .base (.SD   .x5  .x9  (16  : BitVec 12))         -- 3:  save x9
  , .base (.SD   .x5  .x18 (24  : BitVec 12))         -- 4:  save x18
  , .base (.SD   .x5  .x19 (32  : BitVec 12))         -- 5:  save x19
  , .base (.SD   .x5  .x20 (40  : BitVec 12))         -- 6:  save x20
  , .base (.SD   .x5  .x21 (48  : BitVec 12))         -- 7:  save x21
  , .base (.SD   .x5  .x22 (56  : BitVec 12))         -- 8:  save x22
  , .base (.SD   .x5  .x23 (64  : BitVec 12))         -- 9:  save x23
  , .base (.SD   .x5  .x24 (72  : BitVec 12))         -- 10: save x24
  , .base (.SD   .x5  .x25 (80  : BitVec 12))         -- 11: save x25
  , .base (.SD   .x5  .x26 (88  : BitVec 12))         -- 12: save x26
  , .base (.SD   .x5  .x27 (96  : BitVec 12))         -- 13: save x27
  , .base (.ADDI .x8  .x10 (0   : BitVec 12))         -- 14: x8  = desc_ptr
  , .base (.ADDI .x9  .x5  (0   : BitVec 12))         -- 15: x9  = scratch_ptr
  , .base (.LD   .x18 .x8  (0   : BitVec 12))         -- 16: x18 = t
  , .base (.LD   .x19 .x8  (8   : BitVec 12))         -- 17: x19 = k
  , .base (.LD   .x20 .x8  (16  : BitVec 12))         -- 18: x20 = L_B
  , .base (.LD   .x21 .x8  (24  : BitVec 12))         -- 19: x21 = L_z
  , .base (.LD   .x22 .x8  (32  : BitVec 12))         -- 20: x22 = L_v
  , .base (.LD   .x23 .x8  (40  : BitVec 12))         -- 21: x23 = L_m
  , .base (.ADDI .x5  .x9  (136 : BitVec 12))         -- 22: tmpA
  , .base (.SD   .x9  .x5  (104 : BitVec 12))         -- 23: scratch[13] = tmpA
  , .base (.SLLI .x6  .x23 (3#6))                     -- 24: 8 * L_m
  , .base (.ADD  .x5  .x5  .x6)                       -- 25: tmpB
  , .base (.SD   .x9  .x5  (112 : BitVec 12))         -- 26: scratch[14] = tmpB
  , .base (.ADD  .x5  .x5  .x6)                       -- 27: prod
  , .base (.SD   .x9  .x5  (120 : BitVec 12))         -- 28: scratch[15] = prod
  , .base (.SLLI .x6  .x23 (4#6))                     -- 29: 16 * L_m
  , .base (.ADD  .x5  .x5  .x6)                       -- 30: term
  , .base (.SD   .x9  .x5  (128 : BitVec 12))         -- 31: scratch[16] = term
  , .base (.ADDI .x24 .x0  (0   : BitVec 12))         -- 32: r = 0
  ]

/-- `primalLiftVecCode` outer-row setup (14 instrs, `33..46`). -/
def lvOuterCode : List Instruction :=
  [ .base (.BGEU .x24 .x18 (relBranchOff 33 82))      -- 33 (0):  if r >= t goto epi (82)
  , .base (.MUL  .x5  .x24 .x22)                      -- 34 (1):  r * L_v
  , .base (.SLLI .x5  .x5  (3#6))                     -- 35 (2):  8 * r * L_v
  , .base (.LD   .x6  .x8  (64  : BitVec 12))         -- 36 (3):  v_ptr
  , .base (.ADD  .x26 .x6  .x5)                       -- 37 (4):  x26 = v[r]
  , .base (.MUL  .x5  .x24 .x18)                      -- 38 (5):  r * t
  , .base (.MUL  .x5  .x5  .x20)                      -- 39 (6):  r * t * L_B
  , .base (.SLLI .x5  .x5  (3#6))                     -- 40 (7):  8 * r * t * L_B
  , .base (.LD   .x6  .x8  (48  : BitVec 12))         -- 41 (8):  b_ptr
  , .base (.ADD  .x27 .x6  .x5)                       -- 42 (9):  x27 = B[r, 0]
  , .base (.ADDI .x10 .x26 (0   : BitVec 12))         -- 43 (10): v[r]
  , .base (.ADDI .x11 .x22 (0   : BitVec 12))         -- 44 (11): L_v
  , .base (.JAL  .x1  (relJalOff 45 lvOffZero))       -- 45 (12): biZero(v[r], L_v)
  , .base (.ADDI .x25 .x0  (0   : BitVec 12))         -- 46 (13): j = 0
  ]

/-- `primalLiftVecCode` inner MAC loop + outer increment (35 instrs, `47..81`). -/
def lvInnerCode : List Instruction :=
  [ .base (.BGEU .x25 .x19 (relBranchOff 47 80))      -- 47 (0):  if j >= k goto outer_inc (80)
  , .base (.LD   .x10 .x9  (104 : BitVec 12))         -- 48 (1):  tmpA
  , .base (.MUL  .x5  .x25 .x20)                      -- 49 (2):  j * L_B
  , .base (.SLLI .x5  .x5  (3#6))                     -- 50 (3):  8 * j * L_B
  , .base (.ADD  .x11 .x27 .x5)                       -- 51 (4):  B[r, j]
  , .base (.ADDI .x12 .x20 (0   : BitVec 12))         -- 52 (5):  L_B
  , .base (.ADDI .x13 .x23 (0   : BitVec 12))         -- 53 (6):  L_m
  , .base (.JAL  .x1  (relJalOff 54 lvOffSext))       -- 54 (7):  biSignExt(tmpA, B[r, j], L_B, L_m)
  , .base (.LD   .x10 .x9  (112 : BitVec 12))         -- 55 (8):  tmpB
  , .base (.MUL  .x5  .x25 .x21)                      -- 56 (9):  j * L_z
  , .base (.SLLI .x5  .x5  (3#6))                     -- 57 (10): 8 * j * L_z
  , .base (.LD   .x6  .x8  (56  : BitVec 12))         -- 58 (11): z_ptr
  , .base (.ADD  .x11 .x6  .x5)                       -- 59 (12): z[j]
  , .base (.ADDI .x12 .x21 (0   : BitVec 12))         -- 60 (13): L_z
  , .base (.ADDI .x13 .x23 (0   : BitVec 12))         -- 61 (14): L_m
  , .base (.JAL  .x1  (relJalOff 62 lvOffSext))       -- 62 (15): biSignExt(tmpB, z[j], L_z, L_m)
  , .base (.LD   .x10 .x9  (120 : BitVec 12))         -- 63 (16): prod
  , .base (.LD   .x11 .x9  (104 : BitVec 12))         -- 64 (17): tmpA
  , .base (.LD   .x12 .x9  (112 : BitVec 12))         -- 65 (18): tmpB
  , .base (.ADDI .x13 .x23 (0   : BitVec 12))         -- 66 (19): L_m
  , .base (.JAL  .x1  (relJalOff 67 lvOffMulS))       -- 67 (20): biMulS(prod, tmpA, tmpB, L_m)
  , .base (.LD   .x10 .x9  (128 : BitVec 12))         -- 68 (21): term
  , .base (.LD   .x11 .x9  (120 : BitVec 12))         -- 69 (22): prod
  , .base (.SLLI .x12 .x23 (1#6))                     -- 70 (23): 2 * L_m
  , .base (.ADDI .x13 .x22 (0   : BitVec 12))         -- 71 (24): L_v
  , .base (.JAL  .x1  (relJalOff 72 lvOffSext))       -- 72 (25): biSignExt(term, prod, 2*L_m, L_v)
  , .base (.ADDI .x10 .x26 (0   : BitVec 12))         -- 73 (26): v[r]
  , .base (.ADDI .x11 .x26 (0   : BitVec 12))         -- 74 (27): v[r]
  , .base (.LD   .x12 .x9  (128 : BitVec 12))         -- 75 (28): term
  , .base (.ADDI .x13 .x22 (0   : BitVec 12))         -- 76 (29): L_v
  , .base (.JAL  .x1  (relJalOff 77 lvOffAdd))        -- 77 (30): biAdd(v[r], v[r], term, L_v)
  , .base (.ADDI .x25 .x25 (1   : BitVec 12))         -- 78 (31): j++
  , .base (.JAL  .x0  (relJalOff 79 47))              -- 79 (32): goto inner (47)
  , .base (.ADDI .x24 .x24 (1   : BitVec 12))         -- 80 (33): r++
  , .base (.JAL  .x0  (relJalOff 81 33))              -- 81 (34): goto outer (33)
  ]

/-- `primalLiftVecCode` epilogue (14 instrs, `82..95`). -/
def lvEpilogueCode : List Instruction :=
  [ .base (.LD   .x1  .x9  (0   : BitVec 12))         -- 82 (0)
  , .base (.LD   .x8  .x9  (8   : BitVec 12))         -- 83 (1)
  , .base (.LD   .x18 .x9  (24  : BitVec 12))         -- 84 (2)
  , .base (.LD   .x19 .x9  (32  : BitVec 12))         -- 85 (3)
  , .base (.LD   .x20 .x9  (40  : BitVec 12))         -- 86 (4)
  , .base (.LD   .x21 .x9  (48  : BitVec 12))         -- 87 (5)
  , .base (.LD   .x22 .x9  (56  : BitVec 12))         -- 88 (6)
  , .base (.LD   .x23 .x9  (64  : BitVec 12))         -- 89 (7)
  , .base (.LD   .x24 .x9  (72  : BitVec 12))         -- 90 (8)
  , .base (.LD   .x25 .x9  (80  : BitVec 12))         -- 91 (9)
  , .base (.LD   .x26 .x9  (88  : BitVec 12))         -- 92 (10)
  , .base (.LD   .x27 .x9  (96  : BitVec 12))         -- 93 (11)
  , .base (.LD   .x9  .x9  (16  : BitVec 12))         -- 94 (12): restore x9 last
  , .base (.JALR .x0  .x1  (0   : BitVec 12))         -- 95 (13): ret
  ]

def liftVecMainCode : List Instruction := lvPrologueCode ++ lvOuterCode ++ lvInnerCode ++ lvEpilogueCode

/-- Full relocatable `primalLiftVecCode` (231 instrs): exact signed `v = B_prefix * z`. -/
def primalLiftVecCode : List Instruction :=
  liftVecMainCode ++ biZeroCode ++ biSignExtCode ++ biMulSCode ++ biAddCode

theorem lvPrologueCode_length : lvPrologueCode.length = 33 := rfl
theorem lvOuterCode_length : lvOuterCode.length = 14 := rfl
theorem lvInnerCode_length : lvInnerCode.length = 35 := rfl
theorem lvEpilogueCode_length : lvEpilogueCode.length = 14 := rfl
theorem liftVecMainCode_length : liftVecMainCode.length = 96 := rfl
private theorem lv_zero_len : biZeroCode.length = 8 := rfl
private theorem lv_sext_len : biSignExtCode.length = 17 := rfl
private theorem lv_muls_len : biMulSCode.length = 91 := rfl
private theorem lv_add_len  : biAddCode.length = 19 := rfl

theorem primalLiftVecCode_length : primalLiftVecCode.length = 231 := by
  unfold primalLiftVecCode
  simp only [List.length_append, liftVecMainCode_length, lv_zero_len, lv_sext_len, lv_muls_len, lv_add_len]

theorem primalLiftVecCode_encodable : primalLiftVecCode.all isEncodable = true := by
  unfold primalLiftVecCode liftVecMainCode
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, biZeroCode_encodable⟩,
    biSignExtCode_encodable⟩, biMulSCode_encodable⟩, biAddCode_encodable⟩

def liftVecInnerCyc (c : LiftVecCfg) : Nat :=
  90 + 2 * c.L_B + 2 * c.L_z + 62 * c.L_m + c.L_m * (13 + 21 * c.L_m) + 21 * c.L_v

def liftVecRowCyc (c : LiftVecCfg) : Nat :=
  23 + 6 * c.L_v + c.k * liftVecInnerCyc c

def liftVecTotalCyc (c : LiftVecCfg) : Nat :=
  48 + c.t * liftVecRowCyc c

-- =====================================================================
-- Section 3: Modular Proofs (`LVCtx`, `LVInv`, Prologue, Inner, Outer, Spec)
-- =====================================================================

private structure LVCtx (regions : MemoryRegions) (image : Image) (base : Nat)
    (c : LiftVecCfg) (m : LiftVecMem) (s0 : State) : Prop where
  hslice : SliceAt image base primalLiftVecCode
  hc     : c.Valid
  hm     : m.Ok regions image c
  hdesc  : m.DescMatches c s0
  hbase  : 0x1000 + 4 * (base + 231) < 2 ^ 64

private theorem LVCtx.ret_ok {regions image base c m s0} (ctx : LVCtx regions image base c m s0)
    {k : Nat} (hk : k ≤ 231) : 0x1000 + 4 * (base + k) < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hk base)) 0x1000) ctx.hbase

private theorem LVCtx.sl_pro {regions image base c m s0} (ctx : LVCtx regions image base c m s0) :
    SliceAt image (base + 0) lvPrologueCode := by
  have := ctx.hslice.left.left.left.left.left.left.left; rwa [Nat.add_zero]
private theorem LVCtx.sl_out {regions image base c m s0} (ctx : LVCtx regions image base c m s0) :
    SliceAt image (base + 33) lvOuterCode := by
  have := ctx.hslice.left.left.left.left.left.left.right; rwa [lvPrologueCode_length] at this
private theorem LVCtx.sl_inn {regions image base c m s0} (ctx : LVCtx regions image base c m s0) :
    SliceAt image (base + 47) lvInnerCode := by
  have := ctx.hslice.left.left.left.left.left.right; rwa [List.length_append, lvPrologueCode_length, lvOuterCode_length] at this
private theorem LVCtx.sl_epi {regions image base c m s0} (ctx : LVCtx regions image base c m s0) :
    SliceAt image (base + 82) lvEpilogueCode := by
  have := ctx.hslice.left.left.left.left.right; rwa [List.length_append, List.length_append, lvPrologueCode_length, lvOuterCode_length, lvInnerCode_length] at this
private theorem LVCtx.sl_zero {regions image base c m s0} (ctx : LVCtx regions image base c m s0) :
    SliceAt image (base + lvOffZero) biZeroCode := by
  have := ctx.hslice.left.left.left.right; rwa [liftVecMainCode_length] at this
private theorem LVCtx.sl_sext {regions image base c m s0} (ctx : LVCtx regions image base c m s0) :
    SliceAt image (base + lvOffSext) biSignExtCode := by
  have := ctx.hslice.left.left.right; rwa [List.length_append, liftVecMainCode_length, lv_zero_len] at this
private theorem LVCtx.sl_muls {regions image base c m s0} (ctx : LVCtx regions image base c m s0) :
    SliceAt image (base + lvOffMulS) biMulSCode := by
  have := ctx.hslice.left.right; rwa [List.length_append, List.length_append, liftVecMainCode_length, lv_zero_len, lv_sext_len] at this
private theorem LVCtx.sl_add {regions image base c m s0} (ctx : LVCtx regions image base c m s0) :
    SliceAt image (base + lvOffAdd) biAddCode := by
  have := ctx.hslice.right; rwa [List.length_append, List.length_append, List.length_append, liftVecMainCode_length, lv_zero_len, lv_sext_len, lv_muls_len] at this

private abbrev LVReg (r : Reg) : Prop :=
  r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23

private theorem LVReg.toCS {r : Reg} (h : LVReg r) : IsCalleeSaved r ∧ r ≠ .x1 ∧ r ≠ .x24 ∧ r ≠ .x25 ∧ r ≠ .x26 ∧ r ≠ .x27 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private abbrev saveReg13 : Nat → Reg
  | 0 => .x1 | 1 => .x8 | 2 => .x9 | 3 => .x18 | 4 => .x19 | 5 => .x20
  | 6 => .x21 | 7 => .x22 | 8 => .x23 | 9 => .x24 | 10 => .x25 | 11 => .x26 | _ => .x27

private structure LVInv (c : LiftVecCfg) (m : LiftVecMem) (s0 st : State) : Prop where
  hs0 : st.getReg .x8  = BitVec.ofNat 64 m.desc_ptr
  hs1 : st.getReg .x9  = BitVec.ofNat 64 m.scratch_ptr
  hs2 : st.getReg .x18 = BitVec.ofNat 64 c.t
  hs3 : st.getReg .x19 = BitVec.ofNat 64 c.k
  hs4 : st.getReg .x20 = BitVec.ofNat 64 c.L_B
  hs5 : st.getReg .x21 = BitVec.ofNat 64 c.L_z
  hs6 : st.getReg .x22 = BitVec.ofNat 64 c.L_v
  hs7 : st.getReg .x23 = BitVec.ofNat 64 c.L_m
  hsave : ∀ j < 13, rdW st (m.scratch_ptr + 8 * j) = s0.getReg (saveReg13 j)
  hptr_A : rdW st (m.scratch_ptr + 104) = BitVec.ofNat 64 m.tmpAPtr
  hptr_B : rdW st (m.scratch_ptr + 112) = BitVec.ofNat 64 (m.tmpBPtr c)
  hptr_P : rdW st (m.scratch_ptr + 120) = BitVec.ofNat 64 (m.prodPtr c)
  hptr_T : rdW st (m.scratch_ptr + 128) = BitVec.ofNat 64 (m.termPtr c)
  hmod : MemExcept s0 st (m.ModRange c)

private theorem LVInv.desc_rdW {regions image base c m s0 st} (inv : LVInv c m s0 st)
    (ctx : LVCtx regions image base c m s0) {idx : Nat} (hidx : idx < 10) :
    rdW st (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases ctx.hm.hdisj_vdes with h | h <;> omega
    · rcases ctx.hm.hdisj_sdes with h | h <;> omega)

private theorem LVInv.b_getS {regions image base c m s0 st} (inv : LVInv c m s0 st)
    (ctx : LVCtx regions image base c m s0) {r j : Nat} (hr : r < c.t) (hj : j < c.t) :
    getS st (m.bEntry c r j) c.L_B = getS s0 (m.bEntry c r j) c.L_B :=
  getS_congr_ptr fun w hw => inv.hmod.rdW_eq (by have := (ctx.hm.bEntry_buf hr hj).lt_pow64; omega) (by
    have hrt : r * c.t + j + 1 ≤ c.t * c.t := by have : (r + 1) * c.t ≤ c.t * c.t := Nat.mul_le_mul_right c.t hr; rw [Nat.succ_mul] at this; omega
    have hle : (r * c.t + j) * c.L_B + c.L_B ≤ c.t * c.t * c.L_B := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_B hrt
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases ctx.hm.hdisj_vb with h | h <;> unfold LiftVecMem.bEntry at * <;> omega
    · rcases ctx.hm.hdisj_sb with h | h <;> unfold LiftVecMem.bEntry at * <;> omega)

private theorem LVInv.z_getS {regions image base c m s0 st} (inv : LVInv c m s0 st)
    (ctx : LVCtx regions image base c m s0) {j : Nat} (hj : j < c.k) :
    getS st (m.zEntry c j) c.L_z = getS s0 (m.zEntry c j) c.L_z :=
  getS_congr_ptr fun w hw => inv.hmod.rdW_eq (by have := (ctx.hm.zEntry_buf hj).lt_pow64; omega) (by
    have hle : (j + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hj; rw [Nat.succ_mul] at hle
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases ctx.hm.hdisj_vz with h | h <;> unfold LiftVecMem.zEntry at * <;> omega
    · rcases ctx.hm.hdisj_sz with h | h <;> unfold LiftVecMem.zEntry at * <;> omega)

private theorem LVInv.preserve {regions image base c m s0 st st'} (inv : LVInv c m s0 st)
    (ctx : LVCtx regions image base c m s0)
    {P : Nat → Prop} (hmem : MemExcept st st' P) (hsub : ∀ a, P a → m.ModRange c a)
    (hnohdr : ∀ j < 17, ¬P (m.scratch_ptr + 8 * j))
    (hreg : ∀ r, LVReg r → st'.getReg r = st.getReg r) :
    LVInv c m s0 st' := by
  have hsw : 17 < c.scratchWords := by have := ctx.hc.hLB_pos; have := ctx.hc.hLv_ge; unfold LiftVecCfg.scratchWords LiftVecCfg.L_m; omega
  have hlt : ∀ j < 17, m.scratch_ptr + 8 * j < 2 ^ 64 := fun j hj => by have := ctx.hm.hscr.lt_pow64; omega
  exact ⟨(hreg .x8 (by decide)).trans inv.hs0, (hreg .x9 (by decide)).trans inv.hs1,
    (hreg .x18 (by decide)).trans inv.hs2, (hreg .x19 (by decide)).trans inv.hs3,
    (hreg .x20 (by decide)).trans inv.hs4, (hreg .x21 (by decide)).trans inv.hs5,
    (hreg .x22 (by decide)).trans inv.hs6, (hreg .x23 (by decide)).trans inv.hs7,
    fun j hj => (hmem.rdW_eq (hlt j (by omega)) (hnohdr j (by omega))).trans (inv.hsave j hj),
    (hmem.rdW_eq (hlt 13 (by decide)) (hnohdr 13 (by decide))).trans inv.hptr_A,
    (hmem.rdW_eq (hlt 14 (by decide)) (hnohdr 14 (by decide))).trans inv.hptr_B,
    (hmem.rdW_eq (hlt 15 (by decide)) (hnohdr 15 (by decide))).trans inv.hptr_P,
    (hmem.rdW_eq (hlt 16 (by decide)) (hnohdr 16 (by decide))).trans inv.hptr_T,
    inv.hmod.trans (hmem.mono hsub)⟩

private theorem liftVec_prologue {regions image base c m s0}
    (ctx : LVCtx regions image base c m s0) (hpc : s0.pc = pcAt base)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ sf : State, GuardedRuns regions image s0 sf 33 33 ∧
      sf.pc = pcAt (base + 33) ∧ LVInv c m s0 sf ∧ sf.getReg .x24 = BitVec.ofNat 64 0 := by
  have hLm_le : c.L_m < 2 ^ 20 := by have := ctx.hc.hLv_ge; have := ctx.hc.hLv_bound; omega
  have hsw : 17 < c.scratchWords := by have := ctx.hc.hLB_pos; have := ctx.hc.hLv_ge; unfold LiftVecCfg.scratchWords LiftVecCfg.L_m; omega
  have hscr64 : m.scratch_ptr + 136 < 2 ^ 64 := by have := ctx.hm.hscr.lt_pow64; omega
  have hpc0 : s0.pc = pcAt (base + 0) := hpc
  obtain ⟨a0, ra0, hpa0, hma0, hx5_0, hra0⟩ := step_ld_off (i := 9) (fetch_sub ctx.sl_pro (k := 0) (by decide) rfl (by omega) hpc0) hpc0 ctx.hm.hdesc (by decide) hx10 (by decide) (by decide)
  have hx5_s : a0.getReg .x5 = BitVec.ofNat 64 m.scratch_ptr := hx5_0.trans ctx.hdesc.2.2.2.2.2.2.2.2.2
  obtain ⟨a1, ra1, hpa1, h1e, h1n, hra1⟩ := step_sd_off (i := 0) (fetch_sub ctx.sl_pro (k := 1) (by decide) rfl (by omega) hpa0) hpa0 ctx.hm.hscr (by omega) hx5_s (by decide)
  obtain ⟨a2, ra2, hpa2, h2e, h2n, hra2⟩ := step_sd_off (i := 1) (fetch_sub ctx.sl_pro (k := 2) (by decide) rfl (by omega) hpa1) hpa1 ctx.hm.hscr (by omega) ((hra1 .x5).trans hx5_s) (by decide)
  obtain ⟨a3, ra3, hpa3, h3e, h3n, hra3⟩ := step_sd_off (i := 2) (fetch_sub ctx.sl_pro (k := 3) (by decide) rfl (by omega) hpa2) hpa2 ctx.hm.hscr (by omega) ((hra2 .x5).trans ((hra1 .x5).trans hx5_s)) (by decide)
  obtain ⟨a4, ra4, hpa4, h4e, h4n, hra4⟩ := step_sd_off (i := 3) (fetch_sub ctx.sl_pro (k := 4) (by decide) rfl (by omega) hpa3) hpa3 ctx.hm.hscr (by omega) ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s))) (by decide)
  obtain ⟨a5, ra5, hpa5, h5e, h5n, hra5⟩ := step_sd_off (i := 4) (fetch_sub ctx.sl_pro (k := 5) (by decide) rfl (by omega) hpa4) hpa4 ctx.hm.hscr (by omega) ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s)))) (by decide)
  obtain ⟨a6, ra6, hpa6, h6e, h6n, hra6⟩ := step_sd_off (i := 5) (fetch_sub ctx.sl_pro (k := 6) (by decide) rfl (by omega) hpa5) hpa5 ctx.hm.hscr (by omega) ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s))))) (by decide)
  obtain ⟨a7, ra7, hpa7, h7e, h7n, hra7⟩ := step_sd_off (i := 6) (fetch_sub ctx.sl_pro (k := 7) (by decide) rfl (by omega) hpa6) hpa6 ctx.hm.hscr (by omega) ((hra6 .x5).trans ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s)))))) (by decide)
  obtain ⟨a8, ra8, hpa8, h8e, h8n, hra8⟩ := step_sd_off (i := 7) (fetch_sub ctx.sl_pro (k := 8) (by decide) rfl (by omega) hpa7) hpa7 ctx.hm.hscr (by omega) ((hra7 .x5).trans ((hra6 .x5).trans ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s))))))) (by decide)
  obtain ⟨a9, ra9, hpa9, h9e, h9n, hra9⟩ := step_sd_off (i := 8) (fetch_sub ctx.sl_pro (k := 9) (by decide) rfl (by omega) hpa8) hpa8 ctx.hm.hscr (by omega) ((hra8 .x5).trans ((hra7 .x5).trans ((hra6 .x5).trans ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s)))))))) (by decide)
  obtain ⟨a10, ra10, hpa10, h10e, h10n, hra10⟩ := step_sd_off (i := 9) (fetch_sub ctx.sl_pro (k := 10) (by decide) rfl (by omega) hpa9) hpa9 ctx.hm.hscr (by omega) ((hra9 .x5).trans ((hra8 .x5).trans ((hra7 .x5).trans ((hra6 .x5).trans ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s))))))))) (by decide)
  obtain ⟨a11, ra11, hpa11, h11e, h11n, hra11⟩ := step_sd_off (i := 10) (fetch_sub ctx.sl_pro (k := 11) (by decide) rfl (by omega) hpa10) hpa10 ctx.hm.hscr (by omega) ((hra10 .x5).trans ((hra9 .x5).trans ((hra8 .x5).trans ((hra7 .x5).trans ((hra6 .x5).trans ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s)))))))))) (by decide)
  obtain ⟨a12, ra12, hpa12, h12e, h12n, hra12⟩ := step_sd_off (i := 11) (fetch_sub ctx.sl_pro (k := 12) (by decide) rfl (by omega) hpa11) hpa11 ctx.hm.hscr (by omega) ((hra11 .x5).trans ((hra10 .x5).trans ((hra9 .x5).trans ((hra8 .x5).trans ((hra7 .x5).trans ((hra6 .x5).trans ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s))))))))))) (by decide)
  obtain ⟨a13, ra13, hpa13, h13e, h13n, hra13⟩ := step_sd_off (i := 12) (fetch_sub ctx.sl_pro (k := 13) (by decide) rfl (by omega) hpa12) hpa12 ctx.hm.hscr (by omega) ((hra12 .x5).trans ((hra11 .x5).trans ((hra10 .x5).trans ((hra9 .x5).trans ((hra8 .x5).trans ((hra7 .x5).trans ((hra6 .x5).trans ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s)))))))))))) (by decide)
  have hm_a13 : MemOnlyIn s0 a13 m.scratch_ptr (m.scratch_ptr + 104) := fun a ha hd => by
    rw [h13n a ha (by omega), h12n a ha (by omega), h11n a ha (by omega), h10n a ha (by omega), h9n a ha (by omega),
        h8n a ha (by omega), h7n a ha (by omega), h6n a ha (by omega), h5n a ha (by omega), h4n a ha (by omega),
        h3n a ha (by omega), h2n a ha (by omega), h1n a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hma0]
  have hra13_all : ∀ r, r ≠ .x5 → a13.getReg r = s0.getReg r := fun r hr =>
    (hra13 r).trans ((hra12 r).trans ((hra11 r).trans ((hra10 r).trans ((hra9 r).trans ((hra8 r).trans ((hra7 r).trans
      ((hra6 r).trans ((hra5 r).trans ((hra4 r).trans ((hra3 r).trans ((hra2 r).trans ((hra1 r).trans (hra0 r hr)))))))))))))
  have hsave_a13 : ∀ j < 13, rdW a13 (m.scratch_ptr + 8 * j) = s0.getReg (saveReg13 j) := by
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h13n _ (by omega) (by omega), h12n _ (by omega) (by omega), h11n _ (by omega) (by omega), h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5n _ (by omega) (by omega), h4n _ (by omega) (by omega), h3n _ (by omega) (by omega), h2n _ (by omega) (by omega), h1e, hra0 .x1 (by decide)]; rfl
    · rw [h13n _ (by omega) (by omega), h12n _ (by omega) (by omega), h11n _ (by omega) (by omega), h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5n _ (by omega) (by omega), h4n _ (by omega) (by omega), h3n _ (by omega) (by omega), h2e, hra1 .x8, hra0 .x8 (by decide)]; rfl
    · rw [h13n _ (by omega) (by omega), h12n _ (by omega) (by omega), h11n _ (by omega) (by omega), h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5n _ (by omega) (by omega), h4n _ (by omega) (by omega), h3e, hra2 .x9, hra1 .x9, hra0 .x9 (by decide)]; rfl
    · rw [h13n _ (by omega) (by omega), h12n _ (by omega) (by omega), h11n _ (by omega) (by omega), h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5n _ (by omega) (by omega), h4e, hra3 .x18, hra2 .x18, hra1 .x18, hra0 .x18 (by decide)]; rfl
    · rw [h13n _ (by omega) (by omega), h12n _ (by omega) (by omega), h11n _ (by omega) (by omega), h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5e, hra4 .x19, hra3 .x19, hra2 .x19, hra1 .x19, hra0 .x19 (by decide)]; rfl
    · rw [h13n _ (by omega) (by omega), h12n _ (by omega) (by omega), h11n _ (by omega) (by omega), h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6e, hra5 .x20, hra4 .x20, hra3 .x20, hra2 .x20, hra1 .x20, hra0 .x20 (by decide)]; rfl
    · rw [h13n _ (by omega) (by omega), h12n _ (by omega) (by omega), h11n _ (by omega) (by omega), h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7e, hra6 .x21, hra5 .x21, hra4 .x21, hra3 .x21, hra2 .x21, hra1 .x21, hra0 .x21 (by decide)]; rfl
    · rw [h13n _ (by omega) (by omega), h12n _ (by omega) (by omega), h11n _ (by omega) (by omega), h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8e, hra7 .x22, hra6 .x22, hra5 .x22, hra4 .x22, hra3 .x22, hra2 .x22, hra1 .x22, hra0 .x22 (by decide)]; rfl
    · rw [h13n _ (by omega) (by omega), h12n _ (by omega) (by omega), h11n _ (by omega) (by omega), h10n _ (by omega) (by omega), h9e, hra8 .x23, hra7 .x23, hra6 .x23, hra5 .x23, hra4 .x23, hra3 .x23, hra2 .x23, hra1 .x23, hra0 .x23 (by decide)]; rfl
    · rw [h13n _ (by omega) (by omega), h12n _ (by omega) (by omega), h11n _ (by omega) (by omega), h10e, hra9 .x24, hra8 .x24, hra7 .x24, hra6 .x24, hra5 .x24, hra4 .x24, hra3 .x24, hra2 .x24, hra1 .x24, hra0 .x24 (by decide)]; rfl
    · rw [h13n _ (by omega) (by omega), h12n _ (by omega) (by omega), h11e, hra10 .x25, hra9 .x25, hra8 .x25, hra7 .x25, hra6 .x25, hra5 .x25, hra4 .x25, hra3 .x25, hra2 .x25, hra1 .x25, hra0 .x25 (by decide)]; rfl
    · rw [h13n _ (by omega) (by omega), h12e, hra11 .x26, hra10 .x26, hra9 .x26, hra8 .x26, hra7 .x26, hra6 .x26, hra5 .x26, hra4 .x26, hra3 .x26, hra2 .x26, hra1 .x26, hra0 .x26 (by decide)]; rfl
    · rw [h13e, hra12 .x27, hra11 .x27, hra10 .x27, hra9 .x27, hra8 .x27, hra7 .x27, hra6 .x27, hra5 .x27, hra4 .x27, hra3 .x27, hra2 .x27, hra1 .x27, hra0 .x27 (by decide)]; rfl
  -- 14..21: load dims
  obtain ⟨b0, rb0, hpb0, hmb0, hx8_0, hrb0⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 14) (by decide) rfl (by omega) hpa13) hpa13 (by decide)
  obtain ⟨b1, rb1, hpb1, hmb1, hx9_1, hrb1⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 15) (by decide) rfl (by omega) hpb0) hpb0 (by decide)
  have hb1_8 : b1.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hrb1 .x8 (by decide)).trans (hx8_0.trans ((hra13_all .x10 (by decide)).trans hx10))
  have hb1_9 : b1.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr := hx9_1.trans ((hrb0 .x5 (by decide)).trans ((hra13 .x5).trans ((hra12 .x5).trans ((hra11 .x5).trans ((hra10 .x5).trans ((hra9 .x5).trans ((hra8 .x5).trans ((hra7 .x5).trans ((hra6 .x5).trans ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s))))))))))))))
  obtain ⟨b2, rb2, hpb2, hmb2, hx18_2, hrb2⟩ := step_ld_off (i := 0) (fetch_sub ctx.sl_pro (k := 16) (by decide) rfl (by omega) hpb1) hpb1 ctx.hm.hdesc (by decide) hb1_8 (by decide) (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx19_3, hrb3⟩ := step_ld_off (i := 1) (fetch_sub ctx.sl_pro (k := 17) (by decide) rfl (by omega) hpb2) hpb2 ctx.hm.hdesc (by decide) ((hrb2 .x8 (by decide)).trans hb1_8) (by decide) (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx20_4, hrb4⟩ := step_ld_off (i := 2) (fetch_sub ctx.sl_pro (k := 18) (by decide) rfl (by omega) hpb3) hpb3 ctx.hm.hdesc (by decide) ((hrb3 .x8 (by decide)).trans ((hrb2 .x8 (by decide)).trans hb1_8)) (by decide) (by decide)
  obtain ⟨b5, rb5, hpb5, hmb5, hx21_5, hrb5⟩ := step_ld_off (i := 3) (fetch_sub ctx.sl_pro (k := 19) (by decide) rfl (by omega) hpb4) hpb4 ctx.hm.hdesc (by decide) ((hrb4 .x8 (by decide)).trans ((hrb3 .x8 (by decide)).trans ((hrb2 .x8 (by decide)).trans hb1_8))) (by decide) (by decide)
  obtain ⟨b6, rb6, hpb6, hmb6, hx22_6, hrb6⟩ := step_ld_off (i := 4) (fetch_sub ctx.sl_pro (k := 20) (by decide) rfl (by omega) hpb5) hpb5 ctx.hm.hdesc (by decide) ((hrb5 .x8 (by decide)).trans ((hrb4 .x8 (by decide)).trans ((hrb3 .x8 (by decide)).trans ((hrb2 .x8 (by decide)).trans hb1_8)))) (by decide) (by decide)
  obtain ⟨b7, rb7, hpb7, hmb7, hx23_7, hrb7⟩ := step_ld_off (i := 5) (fetch_sub ctx.sl_pro (k := 21) (by decide) rfl (by omega) hpb6) hpb6 ctx.hm.hdesc (by decide) ((hrb6 .x8 (by decide)).trans ((hrb5 .x8 (by decide)).trans ((hrb4 .x8 (by decide)).trans ((hrb3 .x8 (by decide)).trans ((hrb2 .x8 (by decide)).trans hb1_8))))) (by decide) (by decide)
  have hmb7 : b7.mem = a13.mem := hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hmb0))))))
  have hdesc_a13 : ∀ idx < 10, rdW a13 (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) := fun idx hidx =>
    hm_a13.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hdisj_sdes with h | h <;> omega)
  have hb7_9 : b7.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr := (hrb7 .x9 (by decide)).trans ((hrb6 .x9 (by decide)).trans ((hrb5 .x9 (by decide)).trans ((hrb4 .x9 (by decide)).trans ((hrb3 .x9 (by decide)).trans ((hrb2 .x9 (by decide)).trans hb1_9)))))
  have hb7_23 : b7.getReg .x23 = BitVec.ofNat 64 c.L_m := by rw [hx23_7]; unfold rdW MachineState.getMem; rw [hmb6, hmb5, hmb4, hmb3, hmb2, hmb1, hmb0]; exact (hdesc_a13 5 (by decide)).trans ctx.hdesc.2.2.2.2.2.1
  -- 22..32: cache tmpA, tmpB, prod, term pointers, r = 0
  obtain ⟨c0, rc0, hpc0, hmc0, hx5_c0, hrc0⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 22) (by decide) rfl (by omega) hpb7) hpb7 (by decide) hb7_9 (by decide)
  obtain ⟨c1, rc1, hpc1, h1ce, h1cn, hrc1⟩ := step_sd_off (i := 13) (fetch_sub ctx.sl_pro (k := 23) (by decide) rfl (by omega) hpc0) hpc0 ctx.hm.hscr (by omega) ((hrc0 .x9 (by decide)).trans hb7_9) (by decide)
  obtain ⟨c2, rc2, hpc2, hmc2, hx6_c2, hrc2⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 24) (by decide) rfl (by omega) hpc1) hpc1 (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx5_c3, hrc3⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 25) (by decide) rfl (by omega) hpc2) hpc2 (by decide)
  obtain ⟨c4, rc4, hpc4, h4ce, h4cn, hrc4⟩ := step_sd_off (i := 14) (fetch_sub ctx.sl_pro (k := 26) (by decide) rfl (by omega) hpc3) hpc3 ctx.hm.hscr (by omega) ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9).trans ((hrc0 .x9 (by decide)).trans hb7_9)))) (by decide)
  obtain ⟨c5, rc5, hpc5, hmc5, hx5_c5, hrc5⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 27) (by decide) rfl (by omega) hpc4) hpc4 (by decide)
  obtain ⟨c6, rc6, hpc6, h6ce, h6cn, hrc6⟩ := step_sd_off (i := 15) (fetch_sub ctx.sl_pro (k := 28) (by decide) rfl (by omega) hpc5) hpc5 ctx.hm.hscr (by omega) ((hrc5 .x9 (by decide)).trans ((hrc4 .x9).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9).trans ((hrc0 .x9 (by decide)).trans hb7_9)))))) (by decide)
  obtain ⟨c7, rc7, hpc7, hmc7, hx6_c7, hrc7⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 29) (by decide) rfl (by omega) hpc6) hpc6 (by decide)
  obtain ⟨c8, rc8, hpc8, hmc8, hx5_c8, hrc8⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 30) (by decide) rfl (by omega) hpc7) hpc7 (by decide)
  obtain ⟨c9, rc9, hpc9, h9ce, h9cn, hrc9⟩ := step_sd_off (i := 16) (fetch_sub ctx.sl_pro (k := 31) (by decide) rfl (by omega) hpc8) hpc8 ctx.hm.hscr (by omega) ((hrc8 .x9 (by decide)).trans ((hrc7 .x9 (by decide)).trans ((hrc6 .x9).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9).trans ((hrc0 .x9 (by decide)).trans hb7_9))))))))) (by decide)
  obtain ⟨sf, rsf, hpf, hmf, hx24_f, hrf⟩ := step_li12_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 32) (by decide) rfl (by omega) hpc9) hpc9 (by decide)
  rw [sext12_zero] at hx24_f
  have hc_nt : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x24 → sf.getReg r = b7.getReg r := fun r h5 h6 h24 =>
    (hrf r h24).trans ((hrc9 r).trans ((hrc8 r h5).trans ((hrc7 r h6).trans ((hrc6 r).trans ((hrc5 r h5).trans ((hrc4 r).trans ((hrc3 r h5).trans ((hrc2 r h6).trans ((hrc1 r).trans (hrc0 r h5))))))))))
  have h16Lm : BitVec.ofNat 64 c.L_m <<< (4#6).toNat = BitVec.ofNat 64 (16 * c.L_m) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, show (4#6).toNat = 4 from rfl, Nat.shiftLeft_eq, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega)]; ring
  have hp0 : c0.getReg .x5 = BitVec.ofNat 64 m.tmpAPtr := by rw [hx5_c0]; rfl
  have h8Lm : c2.getReg .x6 = BitVec.ofNat 64 (8 * c.L_m) := by rw [hx6_c2, hrc1 .x23, hrc0 .x23 (by decide), hb7_23, slli3_eq_mul8' (by omega)]
  have hp3 : c3.getReg .x5 = BitVec.ofNat 64 (m.tmpBPtr c) := by rw [hx5_c3, hrc2 .x5 (by decide), hrc1 .x5, hp0, h8Lm, bv64_add]; congr 1; unfold LiftVecMem.tmpAPtr LiftVecMem.tmpBPtr LiftVecCfg.offTmpB; omega
  have hp5 : c5.getReg .x5 = BitVec.ofNat 64 (m.prodPtr c) := by rw [hx5_c5, hrc4 .x5, hp3, hrc4 .x6, hrc3 .x6 (by decide), h8Lm, bv64_add]; congr 1; unfold LiftVecMem.tmpBPtr LiftVecMem.prodPtr LiftVecCfg.offTmpB LiftVecCfg.offProd; omega
  have hp8 : c8.getReg .x5 = BitVec.ofNat 64 (m.termPtr c) := by
    rw [hx5_c8, hrc7 .x5 (by decide), hrc6 .x5, hp5, hx6_c7, hrc6 .x23, hrc5 .x23 (by decide), hrc4 .x23, hrc3 .x23 (by decide), hrc2 .x23 (by decide), hrc1 .x23, hrc0 .x23 (by decide), hb7_23, h16Lm, bv64_add]
    congr 1; unfold LiftVecMem.prodPtr LiftVecMem.termPtr LiftVecCfg.offProd LiftVecCfg.offTerm; omega
  have hm_c9 : MemOnlyIn b7 sf (m.scratch_ptr + 104) (m.scratch_ptr + 136) := fun a ha hd => by
    rw [show rdW sf a = rdW c9 a by unfold rdW MachineState.getMem; rw [hmf], h9cn a ha (by omega),
        show rdW c8 a = rdW c6 a by unfold rdW MachineState.getMem; rw [hmc8, hmc7], h6cn a ha (by omega),
        show rdW c5 a = rdW c4 a by unfold rdW MachineState.getMem; rw [hmc5], h4cn a ha (by omega),
        show rdW c3 a = rdW c1 a by unfold rdW MachineState.getMem; rw [hmc3, hmc2], h1cn a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hmc0]
  have hm_tot : MemOnlyIn s0 sf m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords) :=
    (((hm_a13.trans (MemOnlyIn.of_mem_eq hmb7 _ _)).mono le_rfl (by omega)).trans (hm_c9.mono (by omega) le_rfl)).mono le_rfl (by omega)
  have hr_a := ((((((((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13
  have hr_b := ((((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7
  have hr_c := (((((((((rc0.thenDo rc1).thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8).thenDo rc9).thenDo rsf
  refine ⟨sf, (hr_a.thenDo hr_b).thenDo hr_c, hpf,
    ⟨(hc_nt .x8 (by decide) (by decide) (by decide)).trans ((hrb7 .x8 (by decide)).trans ((hrb6 .x8 (by decide)).trans ((hrb5 .x8 (by decide)).trans ((hrb4 .x8 (by decide)).trans ((hrb3 .x8 (by decide)).trans ((hrb2 .x8 (by decide)).trans hb1_8)))))),
     (hc_nt .x9 (by decide) (by decide) (by decide)).trans hb7_9,
     (hc_nt .x18 (by decide) (by decide) (by decide)).trans (by rw [hrb7 .x18 (by decide), hrb6 .x18 (by decide), hrb5 .x18 (by decide), hrb4 .x18 (by decide), hrb3 .x18 (by decide), hx18_2]; unfold rdW MachineState.getMem; rw [hmb1, hmb0]; exact (hdesc_a13 0 (by decide)).trans ctx.hdesc.1),
     (hc_nt .x19 (by decide) (by decide) (by decide)).trans (by rw [hrb7 .x19 (by decide), hrb6 .x19 (by decide), hrb5 .x19 (by decide), hrb4 .x19 (by decide), hx19_3]; unfold rdW MachineState.getMem; rw [hmb2, hmb1, hmb0]; exact (hdesc_a13 1 (by decide)).trans ctx.hdesc.2.1),
     (hc_nt .x20 (by decide) (by decide) (by decide)).trans (by rw [hrb7 .x20 (by decide), hrb6 .x20 (by decide), hrb5 .x20 (by decide), hx20_4]; unfold rdW MachineState.getMem; rw [hmb3, hmb2, hmb1, hmb0]; exact (hdesc_a13 2 (by decide)).trans ctx.hdesc.2.2.1),
     (hc_nt .x21 (by decide) (by decide) (by decide)).trans (by rw [hrb7 .x21 (by decide), hrb6 .x21 (by decide), hx21_5]; unfold rdW MachineState.getMem; rw [hmb4, hmb3, hmb2, hmb1, hmb0]; exact (hdesc_a13 3 (by decide)).trans ctx.hdesc.2.2.2.1),
     (hc_nt .x22 (by decide) (by decide) (by decide)).trans (by rw [hrb7 .x22 (by decide), hx22_6]; unfold rdW MachineState.getMem; rw [hmb5, hmb4, hmb3, hmb2, hmb1, hmb0]; exact (hdesc_a13 4 (by decide)).trans ctx.hdesc.2.2.2.2.1),
     (hc_nt .x23 (by decide) (by decide) (by decide)).trans hb7_23,
     fun j hj => (hm_c9.rdW_eq (by omega) (by left; omega)).trans (Eq.trans (by unfold rdW MachineState.getMem; rw [hmb7]) (hsave_a13 j hj)),
     by rw [show rdW sf _ = rdW c9 _ by unfold rdW MachineState.getMem; rw [hmf], h9cn _ (by omega) (by omega), show rdW c8 _ = rdW c6 _ by unfold rdW MachineState.getMem; rw [hmc8, hmc7], h6cn _ (by omega) (by omega), show rdW c5 _ = rdW c4 _ by unfold rdW MachineState.getMem; rw [hmc5], h4cn _ (by omega) (by omega), show rdW c3 _ = rdW c1 _ by unfold rdW MachineState.getMem; rw [hmc3, hmc2], h1ce, hp0],
     by rw [show rdW sf _ = rdW c9 _ by unfold rdW MachineState.getMem; rw [hmf], h9cn _ (by omega) (by omega), show rdW c8 _ = rdW c6 _ by unfold rdW MachineState.getMem; rw [hmc8, hmc7], h6cn _ (by omega) (by omega), show rdW c5 _ = rdW c4 _ by unfold rdW MachineState.getMem; rw [hmc5], h4ce, hp3],
     by rw [show rdW sf _ = rdW c9 _ by unfold rdW MachineState.getMem; rw [hmf], h9cn _ (by omega) (by omega), show rdW c8 _ = rdW c6 _ by unfold rdW MachineState.getMem; rw [hmc8, hmc7], h6ce, hp5],
     by rw [show rdW sf _ = rdW c9 _ by unfold rdW MachineState.getMem; rw [hmf], h9ce, hp8],
     MemExcept.of_memOnlyIn hm_tot fun _ h1 h2 => Or.inr ⟨h1, h2⟩⟩,
    hx24_f⟩

private theorem liftVec_inner_mul {regions image base c m s0 st r j}
    (ctx : LVCtx regions image base c m s0) (inv : LVInv c m s0 st)
    (hr : r < c.t) (hj : j < c.k)
    (hpc : st.pc = pcAt (base + 47))
    (hsr : st.getReg .x24 = BitVec.ofNat 64 r) (hsj : st.getReg .x25 = BitVec.ofNat 64 j)
    (hsv : st.getReg .x26 = BitVec.ofNat 64 (m.vEntry c r))
    (hsb : st.getReg .x27 = BitVec.ofNat 64 (m.bRowPtr c r)) :
    ∃ u3 : State, GuardedRunsLe regions image st u3
        (65 + 2 * c.L_B + 2 * c.L_z + 54 * c.L_m + c.L_m * (13 + 21 * c.L_m))
        (65 + 2 * c.L_B + 2 * c.L_z + 54 * c.L_m + c.L_m * (13 + 21 * c.L_m)) ∧
      u3.pc = pcAt (base + 68) ∧ LVInv c m s0 u3 ∧
      u3.getReg .x24 = BitVec.ofNat 64 r ∧ u3.getReg .x25 = BitVec.ofNat 64 j ∧
      u3.getReg .x26 = BitVec.ofNat 64 (m.vEntry c r) ∧ u3.getReg .x27 = BitVec.ofNat 64 (m.bRowPtr c r) ∧
      MemOnlyIn st u3 m.tmpAPtr (m.termPtr c) ∧
      getS u3 (m.prodPtr c) (2 * c.L_m) = getS s0 (m.bEntry c r j) c.L_B * getS s0 (m.zEntry c j) c.L_z := by
  have ht := ctx.hc.ht_bound; have hkt := ctx.hc.hk_le_t; have hLB := ctx.hc.hLB_pos; have hLz := ctx.hc.hLz_pos
  have hLv_ge := ctx.hc.hLv_ge; have hLv_b := ctx.hc.hLv_bound
  have hLB_le : c.L_B ≤ c.L_m := by unfold LiftVecCfg.L_m; omega
  have hLz_le : c.L_z ≤ c.L_m := by unfold LiftVecCfg.L_m; omega
  have hLm_pos : 0 < c.L_m := by omega
  have hLm_b : c.L_m < 2 ^ 20 := by omega
  have hsw : 17 < c.scratchWords := by unfold LiftVecCfg.scratchWords; omega
  have hlt_jk : (st.getReg .x25).toNat < (st.getReg .x19).toNat := by rw [hsj, inv.hs3, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  -- 47..54: biSignExt(tmpA, B[r, j], L_B, L_m)
  obtain ⟨a0, ra0, hpa0, hma0, hra0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 0) (by decide) rfl (by omega) hpc) hpc hlt_jk
  obtain ⟨a1, ra1, hpa1, hma1, hx10_1, hra1⟩ := step_ld_off (i := 13) (fetch_sub ctx.sl_inn (k := 1) (by decide) rfl (by omega) hpa0) hpa0 ctx.hm.hscr.toRead (by omega) ((hra0 .x9).trans inv.hs1) (by decide) (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx5_2, hra2⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 2) (by decide) rfl (by omega) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx5_3, hra3⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 3) (by decide) rfl (by omega) hpa2) hpa2 (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx11_4, hra4⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 4) (by decide) rfl (by omega) hpa3) hpa3 (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx12_5, hra5⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 5) (by decide) rfl (by omega) hpa4) hpa4 (by decide)
  obtain ⟨a6, ra6, hpa6, hma6, hx13_6, hra6⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 6) (by decide) rfl (by omega) hpa5) hpa5 (by decide)
  obtain ⟨a7, ra7, hpa7, hma7, hx1_7, hra7⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 7) (by decide) rfl (by omega) hpa6) hpa6 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hma7 : a7.mem = st.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0))))))
  have ha7_11 : a7.getReg .x11 = BitVec.ofNat 64 (m.bEntry c r j) := by
    have hjl : j * c.L_B < 2 ^ 40 := by have := Nat.mul_le_mul (show j ≤ 2 ^ 16 by omega) (show c.L_B ≤ 2 ^ 20 by omega); omega
    rw [hra7 .x11 (by decide), hra6 .x11 (by decide), hra5 .x11 (by decide), hx11_4, hra3 .x27 (by decide), hra2 .x27 (by decide), hra1 .x27 (by decide), hra0 .x27, hsb,
        hx5_3, hx5_2, hra1 .x25 (by decide), hra0 .x25, hsj, hra1 .x20 (by decide), hra0 .x20, inv.hs4, bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]
    congr 1; unfold LiftVecMem.bRowPtr LiftVecMem.bEntry; ring
  have hrt_b : (r * c.t + j) * c.L_B + c.L_B ≤ c.t * c.t * c.L_B := by
    have : (r + 1) * c.t ≤ c.t * c.t := Nat.mul_le_mul_right c.t hr; rw [Nat.succ_mul] at this
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_B (by omega)
  obtain ⟨u1, ru1, hpu1, hru1, hmu1, hsext1⟩ :=
    biSignExt_spec ctx.sl_sext ctx.hm.tmpA_buf (ctx.hm.bEntry_buf hr (by omega))
      (by right; rcases ctx.hm.hdisj_sb with h | h <;> dsimp only [LiftVecMem.tmpAPtr, LiftVecMem.bEntry, LiftVecCfg.scratchWords] at * <;> [left; right] <;> omega)
      hLB hLB_le (by omega) (ctx.ret_ok (k := 55) (by decide)) hpa7 hx1_7
      (by rw [hra7 .x10 (by decide), hra6 .x10 (by decide), hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_1]; unfold rdW MachineState.getMem; rw [hma0]; exact inv.hptr_A)
      ha7_11
      ((hra7 .x12 (by decide)).trans ((hra6 .x12 (by decide)).trans (hx12_5.trans ((hra4 .x20 (by decide)).trans ((hra3 .x20 (by decide)).trans ((hra2 .x20 (by decide)).trans ((hra1 .x20 (by decide)).trans ((hra0 .x20).trans inv.hs4))))))))
      ((hra7 .x13 (by decide)).trans (hx13_6.trans ((hra5 .x23 (by decide)).trans ((hra4 .x23 (by decide)).trans ((hra3 .x23 (by decide)).trans ((hra2 .x23 (by decide)).trans ((hra1 .x23 (by decide)).trans ((hra0 .x23).trans inv.hs7))))))))
  rw [(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hma7]).trans (inv.b_getS ctx hr (by omega))] at hsext1
  have hu1_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u1.getReg r = st.getReg r := fun r hcs h1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru1 r hnt.1).trans ((hra7 r h1).trans ((hra6 r hnt.2.2.2.2).trans ((hra5 r hnt.2.2.2.1).trans ((hra4 r hnt.2.2.1).trans ((hra3 r hnt.1.1).trans ((hra2 r hnt.1.1).trans ((hra1 r hnt.2.1).trans (hra0 r))))))))
  have hmem_u1 : MemOnlyIn st u1 m.tmpAPtr (m.tmpAPtr + 8 * c.L_m) := (MemOnlyIn.of_mem_eq hma7 _ _).trans hmu1
  have hinv_u1 : LVInv c m s0 u1 := inv.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a m.tmpAPtr (m.tmpAPtr + 8 * c.L_m)) hmem_u1 fun _ h1 h2 => ⟨h1, h2⟩)
    (fun _ ⟨h1, h2⟩ => Or.inr (by unfold LiftVecMem.tmpAPtr LiftVecCfg.scratchWords at *; exact ⟨by omega, by omega⟩))
    (fun k hk ⟨h1, _⟩ => by unfold LiftVecMem.tmpAPtr at h1; omega) (fun r hr => hu1_cs r hr.toCS.1 hr.toCS.2.1)
  -- 55..62: biSignExt(tmpB, z[j], L_z, L_m)
  obtain ⟨b0, rb0, hpb0, hmb0, hx10_b0, hrb0⟩ := step_ld_off (i := 14) (fetch_sub ctx.sl_inn (k := 8) (by decide) rfl (by omega) hpu1) hpu1 ctx.hm.hscr.toRead (by omega) hinv_u1.hs1 (by decide) (by decide)
  obtain ⟨b1, rb1, hpb1, hmb1, hx5_b1, hrb1⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 9) (by decide) rfl (by omega) hpb0) hpb0 (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, hx5_b2, hrb2⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 10) (by decide) rfl (by omega) hpb1) hpb1 (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx6_b3, hrb3⟩ := step_ld_off (i := 7) (fetch_sub ctx.sl_inn (k := 11) (by decide) rfl (by omega) hpb2) hpb2 ctx.hm.hdesc (by decide) ((hrb2 .x8 (by decide)).trans ((hrb1 .x8 (by decide)).trans ((hrb0 .x8 (by decide)).trans hinv_u1.hs0))) (by decide) (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx11_b4, hrb4⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 12) (by decide) rfl (by omega) hpb3) hpb3 (by decide)
  obtain ⟨b5, rb5, hpb5, hmb5, hx12_b5, hrb5⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 13) (by decide) rfl (by omega) hpb4) hpb4 (by decide)
  obtain ⟨b6, rb6, hpb6, hmb6, hx13_b6, hrb6⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 14) (by decide) rfl (by omega) hpb5) hpb5 (by decide)
  obtain ⟨b7, rb7, hpb7, hmb7, hx1_b7, hrb7⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 15) (by decide) rfl (by omega) hpb6) hpb6 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmb7 : b7.mem = u1.mem := hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hmb0))))))
  have hb7_11 : b7.getReg .x11 = BitVec.ofNat 64 (m.zEntry c j) := by
    have hjl : j * c.L_z < 2 ^ 40 := by have := Nat.mul_le_mul (show j ≤ 2 ^ 16 by omega) (show c.L_z ≤ 2 ^ 20 by omega); omega
    rw [hrb7 .x11 (by decide), hrb6 .x11 (by decide), hrb5 .x11 (by decide), hx11_b4, hx6_b3,
        show rdW b2 (m.desc_ptr + 8 * 7) = rdW u1 (m.desc_ptr + 8 * 7) by unfold rdW MachineState.getMem; rw [hmb2, hmb1, hmb0],
        (hinv_u1.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.1, hrb3 .x5 (by decide), hx5_b2, hx5_b1,
        hrb0 .x25 (by decide), hu1_cs .x25 (by decide) (by decide), hsj, hrb0 .x21 (by decide), hinv_u1.hs5,
        bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]; rfl
  obtain ⟨u2, ru2, hpu2, hru2, hmu2, hsext2⟩ :=
    biSignExt_spec ctx.sl_sext ctx.hm.tmpB_buf (ctx.hm.zEntry_buf hj)
      (by right; have : (j + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hj; rw [Nat.succ_mul] at this
          rcases ctx.hm.hdisj_sz with h | h <;> dsimp only [LiftVecMem.tmpBPtr, LiftVecMem.zEntry, LiftVecCfg.offTmpB, LiftVecCfg.scratchWords] at * <;> [left; right] <;> omega)
      hLz hLz_le (by omega) (ctx.ret_ok (k := 63) (by decide)) hpb7 hx1_b7
      ((hrb7 .x10 (by decide)).trans ((hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans ((hrb1 .x10 (by decide)).trans (hx10_b0.trans hinv_u1.hptr_B))))))))
      hb7_11
      ((hrb7 .x12 (by decide)).trans ((hrb6 .x12 (by decide)).trans (hx12_b5.trans ((hrb4 .x21 (by decide)).trans ((hrb3 .x21 (by decide)).trans ((hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans ((hrb0 .x21 (by decide)).trans hinv_u1.hs5))))))))
      ((hrb7 .x13 (by decide)).trans (hx13_b6.trans ((hrb5 .x23 (by decide)).trans ((hrb4 .x23 (by decide)).trans ((hrb3 .x23 (by decide)).trans ((hrb2 .x23 (by decide)).trans ((hrb1 .x23 (by decide)).trans ((hrb0 .x23 (by decide)).trans hinv_u1.hs7))))))))
  rw [(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb7]).trans (hinv_u1.z_getS ctx hj)] at hsext2
  have hu2_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hcs h1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru2 r hnt.1).trans ((hrb7 r h1).trans ((hrb6 r hnt.2.2.2.2).trans ((hrb5 r hnt.2.2.2.1).trans ((hrb4 r hnt.2.2.1).trans ((hrb3 r hnt.1.2.1).trans ((hrb2 r hnt.1.1).trans ((hrb1 r hnt.1.1).trans (hrb0 r hnt.2.1))))))))
  have hmem_u2 : MemOnlyIn u1 u2 (m.tmpBPtr c) (m.tmpBPtr c + 8 * c.L_m) := (MemOnlyIn.of_mem_eq hmb7 _ _).trans hmu2
  have hinv_u2 : LVInv c m s0 u2 := hinv_u1.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a (m.tmpBPtr c) (m.tmpBPtr c + 8 * c.L_m)) hmem_u2 fun _ h1 h2 => ⟨h1, h2⟩)
    (fun _ ⟨h1, h2⟩ => Or.inr (by unfold LiftVecMem.tmpBPtr LiftVecCfg.offTmpB LiftVecCfg.scratchWords at *; exact ⟨by omega, by omega⟩))
    (fun k hk ⟨h1, _⟩ => by unfold LiftVecMem.tmpBPtr LiftVecCfg.offTmpB at h1; omega) (fun r hr => hu2_cs r hr.toCS.1 hr.toCS.2.1)
  have htmpA_u2 : getS u2 m.tmpAPtr c.L_m = getS s0 (m.bEntry c r j) c.L_B :=
    (getS_congr_ptr fun w hw => hmem_u2.rdW_eq (by have := ctx.hm.tmpA_buf.lt_pow64; omega) (by left; unfold LiftVecMem.tmpAPtr LiftVecMem.tmpBPtr LiftVecCfg.offTmpB; omega)).trans hsext1
  -- 63..67: biMulS(prod, tmpA, tmpB, L_m)
  obtain ⟨c0, rc0, hpc0, hmc0, hx10_c0, hrc0⟩ := step_ld_off (i := 15) (fetch_sub ctx.sl_inn (k := 16) (by decide) rfl (by omega) hpu2) hpu2 ctx.hm.hscr.toRead (by omega) hinv_u2.hs1 (by decide) (by decide)
  obtain ⟨c1, rc1, hpc1, hmc1, hx11_c1, hrc1⟩ := step_ld_off (i := 13) (fetch_sub ctx.sl_inn (k := 17) (by decide) rfl (by omega) hpc0) hpc0 ctx.hm.hscr.toRead (by omega) ((hrc0 .x9 (by decide)).trans hinv_u2.hs1) (by decide) (by decide)
  obtain ⟨c2, rc2, hpc2, hmc2, hx12_c2, hrc2⟩ := step_ld_off (i := 14) (fetch_sub ctx.sl_inn (k := 18) (by decide) rfl (by omega) hpc1) hpc1 ctx.hm.hscr.toRead (by omega) ((hrc1 .x9 (by decide)).trans ((hrc0 .x9 (by decide)).trans hinv_u2.hs1)) (by decide) (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx13_c3, hrc3⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 19) (by decide) rfl (by omega) hpc2) hpc2 (by decide)
  obtain ⟨c4, rc4, hpc4, hmc4, hx1_c4, hrc4⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 20) (by decide) rfl (by omega) hpc3) hpc3 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmc4 : c4.mem = u2.mem := hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmc0)))
  obtain ⟨u3, ru3, hpu3, hru3, hmu3, hmul3⟩ :=
    biMulS_spec ctx.sl_muls ctx.hm.prod_buf ctx.hm.tmpA_buf.toRead ctx.hm.tmpB_buf.toRead
      (by right; unfold LiftVecMem.tmpAPtr LiftVecMem.prodPtr LiftVecCfg.offProd; omega)
      (by right; unfold LiftVecMem.tmpBPtr LiftVecMem.prodPtr LiftVecCfg.offTmpB LiftVecCfg.offProd; omega)
      hLm_pos (by omega) (ctx.ret_ok (k := 68) (by decide)) hpc4 hx1_c4
      ((hrc4 .x10 (by decide)).trans ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans ((hrc1 .x10 (by decide)).trans (hx10_c0.trans hinv_u2.hptr_P)))))
      (by rw [hrc4 .x11 (by decide), hrc3 .x11 (by decide), hrc2 .x11 (by decide), hx11_c1]; unfold rdW MachineState.getMem; rw [hmc0]; exact hinv_u2.hptr_A)
      (by rw [hrc4 .x12 (by decide), hrc3 .x12 (by decide), hx12_c2]; unfold rdW MachineState.getMem; rw [hmc1, hmc0]; exact hinv_u2.hptr_B)
      ((hrc4 .x13 (by decide)).trans (hx13_c3.trans ((hrc2 .x23 (by decide)).trans ((hrc1 .x23 (by decide)).trans ((hrc0 .x23 (by decide)).trans hinv_u2.hs7)))))
  rw [(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc4]).trans htmpA_u2,
      (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc4]).trans hsext2] at hmul3
  have hu3_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u3.getReg r = st.getReg r := fun r hcs h1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru3 r (Or.inl hcs)).trans ((hrc4 r h1).trans ((hrc3 r hne.2.2.2).trans ((hrc2 r hne.2.2.1).trans ((hrc1 r hne.2.1).trans ((hrc0 r hne.1).trans ((hu2_cs r hcs h1).trans (hu1_cs r hcs h1)))))))
  have hmem_u3 : MemOnlyIn u2 u3 (m.prodPtr c) (m.prodPtr c + 8 * (2 * c.L_m)) := (MemOnlyIn.of_mem_eq hmc4 _ _).trans (hmu3.mono le_rfl (by omega))
  have hinv_u3 : LVInv c m s0 u3 := hinv_u2.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a (m.prodPtr c) (m.prodPtr c + 8 * (2 * c.L_m))) hmem_u3 fun _ h1 h2 => ⟨h1, h2⟩)
    (fun _ ⟨h1, h2⟩ => Or.inr (by unfold LiftVecMem.prodPtr LiftVecCfg.offProd LiftVecCfg.scratchWords at *; exact ⟨by omega, by omega⟩))
    (fun k hk ⟨h1, _⟩ => by unfold LiftVecMem.prodPtr LiftVecCfg.offProd at h1; omega)
    (fun r hr => (hu3_cs r hr.toCS.1 hr.toCS.2.1).trans ((hu2_cs r hr.toCS.1 hr.toCS.2.1).trans (hu1_cs r hr.toCS.1 hr.toCS.2.1)).symm)
  have hmem_scr : MemOnlyIn st u3 m.tmpAPtr (m.termPtr c) :=
    ((hmem_u1.mono le_rfl (by unfold LiftVecMem.tmpAPtr LiftVecMem.termPtr LiftVecCfg.offTerm; omega)).trans
      (hmem_u2.mono (by unfold LiftVecMem.tmpAPtr LiftVecMem.tmpBPtr LiftVecCfg.offTmpB; omega) (by unfold LiftVecMem.tmpBPtr LiftVecMem.termPtr LiftVecCfg.offTmpB LiftVecCfg.offTerm; omega))).trans
      (hmem_u3.mono (by unfold LiftVecMem.tmpAPtr LiftVecMem.prodPtr LiftVecCfg.offProd; omega) (by unfold LiftVecMem.prodPtr LiftVecMem.termPtr LiftVecCfg.offProd LiftVecCfg.offTerm; omega))
  have hmul_le : c.L_m * (13 + 19 * c.L_m) ≤ c.L_m * (13 + 21 * c.L_m) := Nat.mul_le_mul_left _ (by omega)
  have hr_a := ((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7
  have hr_b := ((((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7
  have hr_c := (((rc0.thenDo rc1).thenDo rc2).thenDo rc3).thenDo rc4
  have hrun := ((((GuardedRunsLe.of_exact hr_a).thenDo ru1).thenDo (GuardedRunsLe.of_exact hr_b)).thenDo ru2).thenDo
    (GuardedRunsLe.of_exact hr_c) |>.thenDo ru3
  exact ⟨u3, hrun.mono (by omega) (by omega), hpu3, hinv_u3,
    (hu3_cs .x24 (by decide) (by decide)).trans hsr, (hu3_cs .x25 (by decide) (by decide)).trans hsj,
    (hu3_cs .x26 (by decide) (by decide)).trans hsv, (hu3_cs .x27 (by decide) (by decide)).trans hsb,
    hmem_scr, hmul3⟩

private theorem liftVec_inner_step {regions image base c m s0 st r j}
    (ctx : LVCtx regions image base c m s0) (inv : LVInv c m s0 st)
    (hr : r < c.t) (hj : j < c.k)
    (hpc : st.pc = pcAt (base + 47))
    (hsr : st.getReg .x24 = BitVec.ofNat 64 r) (hsj : st.getReg .x25 = BitVec.ofNat 64 j)
    (hsv : st.getReg .x26 = BitVec.ofNat 64 (m.vEntry c r))
    (hsb : st.getReg .x27 = BitVec.ofNat 64 (m.bRowPtr c r))
    (hfit : -(2 ^ (64 * c.L_v - 1) : Int) ≤ getS st (m.vEntry c r) c.L_v + getS s0 (m.bEntry c r j) c.L_B * getS s0 (m.zEntry c j) c.L_z ∧
      getS st (m.vEntry c r) c.L_v + getS s0 (m.bEntry c r j) c.L_B * getS s0 (m.zEntry c j) c.L_z < (2 ^ (64 * c.L_v - 1) : Int)) :
    ∃ sf : State, GuardedRunsLe regions image st sf (liftVecInnerCyc c) (liftVecInnerCyc c) ∧
      sf.pc = pcAt (base + 47) ∧ LVInv c m s0 sf ∧
      sf.getReg .x24 = BitVec.ofNat 64 r ∧ sf.getReg .x25 = BitVec.ofNat 64 (j + 1) ∧
      sf.getReg .x26 = BitVec.ofNat 64 (m.vEntry c r) ∧ sf.getReg .x27 = BitVec.ofNat 64 (m.bRowPtr c r) ∧
      MemExcept st sf (fun a => InRange a (m.vEntry c r) (m.vEntry c r + 8 * c.L_v) ∨
        InRange a m.tmpAPtr (m.scratch_ptr + 8 * c.scratchWords)) ∧
      getS sf (m.vEntry c r) c.L_v = getS st (m.vEntry c r) c.L_v + getS s0 (m.bEntry c r j) c.L_B * getS s0 (m.zEntry c j) c.L_z := by
  have hLv_ge := ctx.hc.hLv_ge; have hLv_b := ctx.hc.hLv_bound
  have hLm_pos : 0 < c.L_m := by have := ctx.hc.hLB_pos; unfold LiftVecCfg.L_m; omega
  have hLm_b : c.L_m < 2 ^ 20 := by omega
  have hsw : 17 < c.scratchWords := by unfold LiftVecCfg.scratchWords; omega
  obtain ⟨u3, ru3, hpu3, hinv_u3, hsr3, hsj3, hsv3, hsb3, hmem_u3, hmul3⟩ :=
    liftVec_inner_mul ctx inv hr hj hpc hsr hsj hsv hsb
  -- 68..72: biSignExt(term, prod, 2*L_m, L_v)
  obtain ⟨d0, rd0, hpd0, hmd0, hx10_d0, hrd0⟩ := step_ld_off (i := 16) (fetch_sub ctx.sl_inn (k := 21) (by decide) rfl (by omega) hpu3) hpu3 ctx.hm.hscr.toRead (by omega) hinv_u3.hs1 (by decide) (by decide)
  obtain ⟨d1, rd1, hpd1, hmd1, hx11_d1, hrd1⟩ := step_ld_off (i := 15) (fetch_sub ctx.sl_inn (k := 22) (by decide) rfl (by omega) hpd0) hpd0 ctx.hm.hscr.toRead (by omega) ((hrd0 .x9 (by decide)).trans hinv_u3.hs1) (by decide) (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, hx12_d2, hrd2⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 23) (by decide) rfl (by omega) hpd1) hpd1 (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, hx13_d3, hrd3⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 24) (by decide) rfl (by omega) hpd2) hpd2 (by decide)
  obtain ⟨d4, rd4, hpd4, hmd4, hx1_d4, hrd4⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 25) (by decide) rfl (by omega) hpd3) hpd3 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmd4 : d4.mem = u3.mem := hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans hmd0)))
  obtain ⟨u4, ru4, hpu4, hru4, hmu4, hsext4⟩ :=
    biSignExt_spec ctx.sl_sext ctx.hm.term_buf ctx.hm.prod_buf.toRead
      (by right; unfold LiftVecMem.prodPtr LiftVecMem.termPtr LiftVecCfg.offProd LiftVecCfg.offTerm; omega)
      (by omega) hLv_ge (by omega) (ctx.ret_ok (k := 73) (by decide)) hpd4 hx1_d4
      ((hrd4 .x10 (by decide)).trans ((hrd3 .x10 (by decide)).trans ((hrd2 .x10 (by decide)).trans ((hrd1 .x10 (by decide)).trans (hx10_d0.trans hinv_u3.hptr_T)))))
      (by rw [hrd4 .x11 (by decide), hrd3 .x11 (by decide), hrd2 .x11 (by decide), hx11_d1]; unfold rdW MachineState.getMem; rw [hmd0]; exact hinv_u3.hptr_P)
      (by rw [hrd4 .x12 (by decide), hrd3 .x12 (by decide), hx12_d2, hrd1 .x23 (by decide), hrd0 .x23 (by decide), hinv_u3.hs7, slli1_eq_mul2' (by omega)])
      ((hrd4 .x13 (by decide)).trans (hx13_d3.trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans ((hrd0 .x22 (by decide)).trans hinv_u3.hs6)))))
  rw [(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd4]).trans hmul3] at hsext4
  have hu4_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u4.getReg r = u3.getReg r := fun r hcs h1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru4 r hnt.1).trans ((hrd4 r h1).trans ((hrd3 r hnt.2.2.2.2).trans ((hrd2 r hnt.2.2.2.1).trans ((hrd1 r hnt.2.2.1).trans (hrd0 r hnt.2.1)))))
  have hmem_u4 : MemOnlyIn u3 u4 (m.termPtr c) (m.termPtr c + 8 * c.L_v) := (MemOnlyIn.of_mem_eq hmd4 _ _).trans hmu4
  have hinv_u4 : LVInv c m s0 u4 := hinv_u3.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a (m.termPtr c) (m.termPtr c + 8 * c.L_v)) hmem_u4 fun _ h1 h2 => ⟨h1, h2⟩)
    (fun _ ⟨h1, h2⟩ => Or.inr (by unfold LiftVecMem.termPtr LiftVecCfg.offTerm LiftVecCfg.scratchWords at *; exact ⟨by omega, by omega⟩))
    (fun k hk ⟨h1, _⟩ => by unfold LiftVecMem.termPtr LiftVecCfg.offTerm at h1; omega) (fun r hr => hu4_cs r hr.toCS.1 hr.toCS.2.1)
  -- 73..79: biAdd(v[r], v[r], term, L_v), j++, j 47
  obtain ⟨e0, re0, hpe0, hme0, hx10_e0, hre0⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 26) (by decide) rfl (by omega) hpu4) hpu4 (by decide)
  obtain ⟨e1, re1, hpe1, hme1, hx11_e1, hre1⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 27) (by decide) rfl (by omega) hpe0) hpe0 (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx12_e2, hre2⟩ := step_ld_off (i := 16) (fetch_sub ctx.sl_inn (k := 28) (by decide) rfl (by omega) hpe1) hpe1 ctx.hm.hscr.toRead (by omega) ((hre1 .x9 (by decide)).trans ((hre0 .x9 (by decide)).trans hinv_u4.hs1)) (by decide) (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hx13_e3, hre3⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 29) (by decide) rfl (by omega) hpe2) hpe2 (by decide)
  obtain ⟨e4, re4, hpe4, hme4, hx1_e4, hre4⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 30) (by decide) rfl (by omega) hpe3) hpe3 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hme4 : e4.mem = u4.mem := hme4.trans (hme3.trans (hme2.trans (hme1.trans hme0)))
  have hu4_26 : u4.getReg .x26 = BitVec.ofNat 64 (m.vEntry c r) := (hu4_cs .x26 (by decide) (by decide)).trans hsv3
  obtain ⟨u5, ru5, hpu5, hru5, hmu5, _, hadd5⟩ :=
    biAdd_spec ctx.sl_add (ctx.hm.vEntry_buf hr) (ctx.hm.vEntry_buf hr).toRead ctx.hm.term_buf.toRead (Or.inl rfl)
      (by right; have : (r + 1) * c.L_v ≤ c.t * c.L_v := Nat.mul_le_mul_right c.L_v hr; rw [Nat.succ_mul] at this
          rcases ctx.hm.hdisj_vscr with h | h <;> dsimp only [LiftVecMem.vEntry, LiftVecMem.termPtr, LiftVecCfg.offTerm, LiftVecCfg.scratchWords] at * <;> [left; right] <;> omega)
      (by omega) (ctx.ret_ok (k := 78) (by decide)) hpe4 hx1_e4
      ((hre4 .x10 (by decide)).trans ((hre3 .x10 (by decide)).trans ((hre2 .x10 (by decide)).trans ((hre1 .x10 (by decide)).trans (hx10_e0.trans hu4_26)))))
      ((hre4 .x11 (by decide)).trans ((hre3 .x11 (by decide)).trans ((hre2 .x11 (by decide)).trans (hx11_e1.trans ((hre0 .x26 (by decide)).trans hu4_26)))))
      (by rw [hre4 .x12 (by decide), hre3 .x12 (by decide), hx12_e2]; unfold rdW MachineState.getMem; rw [hme1, hme0]; exact hinv_u4.hptr_T)
      ((hre4 .x13 (by decide)).trans (hx13_e3.trans ((hre2 .x22 (by decide)).trans ((hre1 .x22 (by decide)).trans ((hre0 .x22 (by decide)).trans hinv_u4.hs6)))))
  have hu5_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u5.getReg r = u4.getReg r := fun r hcs h1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru5 r hcs).trans ((hre4 r h1).trans ((hre3 r hne.2.2.2).trans ((hre2 r hne.2.2.1).trans ((hre1 r hne.2.1).trans (hre0 r hne.1)))))
  have hu5_25 : u5.getReg .x25 = BitVec.ofNat 64 j := (hu5_cs .x25 (by decide) (by decide)).trans ((hu4_cs .x25 (by decide) (by decide)).trans hsj3)
  obtain ⟨f1, rf1, hpf1, hmf1, hx25_f1, hrf1⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 31) (by decide) rfl (by omega) hpu5) hpu5 (by decide) hu5_25 (by decide)
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 32) (by decide) rfl (by omega) hpf1) hpf1 (pcAt_jl base (by omega) (by decide) (by decide))
  have hmem_scr : MemOnlyIn st u4 m.tmpAPtr (m.scratch_ptr + 8 * c.scratchWords) :=
    (hmem_u3.mono le_rfl (by unfold LiftVecMem.termPtr LiftVecCfg.offTerm LiftVecCfg.scratchWords; omega)).trans
      (hmem_u4.mono (by unfold LiftVecMem.tmpAPtr LiftVecMem.termPtr LiftVecCfg.offTerm; omega) (by unfold LiftVecMem.termPtr LiftVecCfg.offTerm LiftVecCfg.scratchWords; omega))
  have hmem_u5 : MemOnlyIn u4 sf (m.vEntry c r) (m.vEntry c r + 8 * c.L_v) := ((MemOnlyIn.of_mem_eq hme4 _ _).trans hmu5).trans (MemOnlyIn.of_mem_eq (hmf.trans hmf1) _ _)
  have hv_e4 : getS e4 (m.vEntry c r) c.L_v = getS st (m.vEntry c r) c.L_v :=
    getS_congr_ptr fun w hw => Eq.trans (by unfold rdW MachineState.getMem; rw [hme4]) (hmem_scr.rdW_eq (by have := (ctx.hm.vEntry_buf hr).lt_pow64; omega) (by
      have : (r + 1) * c.L_v ≤ c.t * c.L_v := Nat.mul_le_mul_right c.L_v hr; rw [Nat.succ_mul] at this
      rcases ctx.hm.hdisj_vscr with h | h <;> dsimp only [LiftVecMem.vEntry, LiftVecMem.tmpAPtr] at * <;> [left; right] <;> omega))
  have hterm_e4 : getS e4 (m.termPtr c) c.L_v = getS s0 (m.bEntry c r j) c.L_B * getS s0 (m.zEntry c j) c.L_z :=
    (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hme4]).trans hsext4
  have hv_sf : getS sf (m.vEntry c r) c.L_v = getS st (m.vEntry c r) c.L_v + getS s0 (m.bEntry c r j) c.L_B * getS s0 (m.zEntry c j) c.L_z := by
    have h1 := getS_of_biAdd_exact (by omega) hadd5 (by rw [hv_e4, hterm_e4]; exact hfit.1) (by rw [hv_e4, hterm_e4]; exact hfit.2)
    rw [hv_e4, hterm_e4] at h1
    exact (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hmf1]).trans h1
  have hinv_sf : LVInv c m s0 sf := hinv_u4.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a (m.vEntry c r) (m.vEntry c r + 8 * c.L_v)) hmem_u5 fun _ h1 h2 => ⟨h1, h2⟩)
    (fun _ ⟨h1, h2⟩ => Or.inl (by have : (r + 1) * c.L_v ≤ c.t * c.L_v := Nat.mul_le_mul_right c.L_v hr; rw [Nat.succ_mul] at this; unfold LiftVecMem.vEntry at *; exact ⟨by omega, by omega⟩))
    (fun k hk ⟨h1, h2⟩ => by have : (r + 1) * c.L_v ≤ c.t * c.L_v := Nat.mul_le_mul_right c.L_v hr; rw [Nat.succ_mul] at this
                             rcases ctx.hm.hdisj_vscr with h | h <;> unfold LiftVecMem.vEntry at * <;> omega)
    (fun r hr => (hrf r).trans ((hrf1 r hr.toCS.2.2.2.1).trans (hu5_cs r hr.toCS.1 hr.toCS.2.1)))
  have hsf_keep : ∀ r', (r' = .x24 ∨ r' = .x26 ∨ r' = .x27) → sf.getReg r' = u3.getReg r' := fun r' hr' => by
    have hcs : IsCalleeSaved r' ∧ r' ≠ .x1 ∧ r' ≠ .x25 := by rcases hr' with rfl | rfl | rfl <;> decide
    exact (hrf r').trans ((hrf1 r' hcs.2.2).trans ((hu5_cs r' hcs.1 hcs.2.1).trans (hu4_cs r' hcs.1 hcs.2.1)))
  have hr_d := (((rd0.thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4
  have hr_e := (((re0.thenDo re1).thenDo re2).thenDo re3).thenDo re4
  have hrun := ((((ru3.thenDo (GuardedRunsLe.of_exact hr_d)).thenDo ru4).thenDo (GuardedRunsLe.of_exact hr_e)).thenDo ru5).thenDo
    (GuardedRunsLe.of_exact (rf1.thenDo rsf))
  exact ⟨sf, hrun.mono (by unfold liftVecInnerCyc; omega) (by unfold liftVecInnerCyc; omega), hpf, hinv_sf,
    (hsf_keep .x24 (Or.inl rfl)).trans hsr3, (hrf .x25).trans hx25_f1,
    (hsf_keep .x26 (Or.inr (Or.inl rfl))).trans hsv3, (hsf_keep .x27 (Or.inr (Or.inr rfl))).trans hsb3,
    (MemExcept.of_memOnlyIn hmem_scr fun _ h1 h2 => Or.inr ⟨h1, h2⟩).trans (MemExcept.of_memOnlyIn hmem_u5 fun _ h1 h2 => Or.inl ⟨h1, h2⟩),
    hv_sf⟩

private theorem liftVec_row_step {regions image base c m s0 st r}
    (ctx : LVCtx regions image base c m s0) (inv : LVInv c m s0 st)
    (hr : r < c.t) (hpc : st.pc = pcAt (base + 33)) (hsr : st.getReg .x24 = BitVec.ofNat 64 r)
    (hfit : ∀ m' ≤ c.k, -(2 ^ (64 * c.L_v - 1) : Int) ≤ (∑ j ∈ Finset.range m', getS s0 (m.bEntry c r j) c.L_B * getS s0 (m.zEntry c j) c.L_z) ∧
      (∑ j ∈ Finset.range m', getS s0 (m.bEntry c r j) c.L_B * getS s0 (m.zEntry c j) c.L_z) < (2 ^ (64 * c.L_v - 1) : Int)) :
    ∃ sf : State, GuardedRunsLe regions image st sf (liftVecRowCyc c) (liftVecRowCyc c) ∧
      sf.pc = pcAt (base + 33) ∧ LVInv c m s0 sf ∧ sf.getReg .x24 = BitVec.ofNat 64 (r + 1) ∧
      MemExcept st sf (fun a => InRange a (m.vEntry c r) (m.vEntry c r + 8 * c.L_v) ∨
        InRange a m.tmpAPtr (m.scratch_ptr + 8 * c.scratchWords)) ∧
      getS sf (m.vEntry c r) c.L_v = ∑ j ∈ Finset.range c.k, getS s0 (m.bEntry c r j) c.L_B * getS s0 (m.zEntry c j) c.L_z := by
  have ht := ctx.hc.ht_bound; have hkt := ctx.hc.hk_le_t; have hLB := ctx.hc.hLB_pos; have hLv_ge := ctx.hc.hLv_ge; have hLv_b := ctx.hc.hLv_bound
  have hlt_rt : (st.getReg .x24).toNat < (st.getReg .x18).toNat := by rw [hsr, inv.hs2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hr
  -- 33..46: compute v[r], B[r, 0], biZero(v[r], L_v), j = 0
  obtain ⟨a0, ra0, hpa0, hma0, hra0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_out (k := 0) (by decide) rfl (by omega) hpc) hpc hlt_rt
  obtain ⟨a1, ra1, hpa1, hma1, hx5_1, hra1⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_out (k := 1) (by decide) rfl (by omega) hpa0) hpa0 (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx5_2, hra2⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_out (k := 2) (by decide) rfl (by omega) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx6_3, hra3⟩ := step_ld_off (i := 8) (fetch_sub ctx.sl_out (k := 3) (by decide) rfl (by omega) hpa2) hpa2 ctx.hm.hdesc (by decide) ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans ((hra0 .x8).trans inv.hs0))) (by decide) (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx26_4, hra4⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_out (k := 4) (by decide) rfl (by omega) hpa3) hpa3 (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx5_5, hra5⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_out (k := 5) (by decide) rfl (by omega) hpa4) hpa4 (by decide)
  obtain ⟨a6, ra6, hpa6, hma6, hx5_6, hra6⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_out (k := 6) (by decide) rfl (by omega) hpa5) hpa5 (by decide)
  obtain ⟨a7, ra7, hpa7, hma7, hx5_7, hra7⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_out (k := 7) (by decide) rfl (by omega) hpa6) hpa6 (by decide)
  obtain ⟨a8, ra8, hpa8, hma8, hx6_8, hra8⟩ := step_ld_off (i := 6) (fetch_sub ctx.sl_out (k := 8) (by decide) rfl (by omega) hpa7) hpa7 ctx.hm.hdesc (by decide) ((hra7 .x8 (by decide)).trans ((hra6 .x8 (by decide)).trans ((hra5 .x8 (by decide)).trans ((hra4 .x8 (by decide)).trans ((hra3 .x8 (by decide)).trans ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans ((hra0 .x8).trans inv.hs0)))))))) (by decide) (by decide)
  obtain ⟨a9, ra9, hpa9, hma9, hx27_9, hra9⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_out (k := 9) (by decide) rfl (by omega) hpa8) hpa8 (by decide)
  obtain ⟨a10, ra10, hpa10, hma10, hx10_10, hra10⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_out (k := 10) (by decide) rfl (by omega) hpa9) hpa9 (by decide)
  obtain ⟨a11, ra11, hpa11, hma11, hx11_11, hra11⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_out (k := 11) (by decide) rfl (by omega) hpa10) hpa10 (by decide)
  obtain ⟨a12, ra12, hpa12, hma12, hx1_12, hra12⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_out (k := 12) (by decide) rfl (by omega) hpa11) hpa11 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hma12 : a12.mem = st.mem := hma12.trans (hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0)))))))))))
  have ha4_26 : a4.getReg .x26 = BitVec.ofNat 64 (m.vEntry c r) := by
    have hrl : r * c.L_v < 2 ^ 40 := by have := Nat.mul_le_mul (show r ≤ 2 ^ 16 by omega) (show c.L_v ≤ 2 ^ 20 by omega); omega
    rw [hx26_4, hx6_3, show rdW a2 (m.desc_ptr + 8 * 8) = rdW st (m.desc_ptr + 8 * 8) by unfold rdW MachineState.getMem; rw [hma2, hma1, hma0],
        (inv.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.2.1, hra3 .x5 (by decide), hx5_2, hx5_1, hra0 .x24, hsr, hra0 .x22, inv.hs6,
        bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]; rfl
  have ha9_27 : a9.getReg .x27 = BitVec.ofNat 64 (m.bRowPtr c r) := by
    have hrt : r * c.t < 2 ^ 33 := by have := Nat.mul_le_mul (show r ≤ 2 ^ 16 by omega) (show c.t ≤ 2 ^ 16 by omega); omega
    have hrtl : r * c.t * c.L_B < 2 ^ 54 := by have := Nat.mul_le_mul (show r * c.t ≤ 2 ^ 33 by omega) (show c.L_B ≤ 2 ^ 20 by unfold LiftVecCfg.L_m at hLv_ge; omega); omega
    rw [hx27_9, hx6_8, show rdW a7 (m.desc_ptr + 8 * 6) = rdW st (m.desc_ptr + 8 * 6) by unfold rdW MachineState.getMem; rw [hma7, hma6, hma5, hma4, hma3, hma2, hma1, hma0],
        (inv.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.2.2.1, hra8 .x5 (by decide), hx5_7, hx5_6, hx5_5,
        hra4 .x24 (by decide), hra3 .x24 (by decide), hra2 .x24 (by decide), hra1 .x24 (by decide), hra0 .x24, hsr,
        hra4 .x18 (by decide), hra3 .x18 (by decide), hra2 .x18 (by decide), hra1 .x18 (by decide), hra0 .x18, inv.hs2,
        hra5 .x20 (by decide), hra4 .x20 (by decide), hra3 .x20 (by decide), hra2 .x20 (by decide), hra1 .x20 (by decide), hra0 .x20, inv.hs4,
        bv64_mul_nat, bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]; rfl
  have ha12_26 : a12.getReg .x26 = BitVec.ofNat 64 (m.vEntry c r) := (hra12 .x26 (by decide)).trans ((hra11 .x26 (by decide)).trans ((hra10 .x26 (by decide)).trans ((hra9 .x26 (by decide)).trans ((hra8 .x26 (by decide)).trans ((hra7 .x26 (by decide)).trans ((hra6 .x26 (by decide)).trans ((hra5 .x26 (by decide)).trans ha4_26)))))))
  have ha12_27 : a12.getReg .x27 = BitVec.ofNat 64 (m.bRowPtr c r) := (hra12 .x27 (by decide)).trans ((hra11 .x27 (by decide)).trans ((hra10 .x27 (by decide)).trans ha9_27))
  obtain ⟨u1, ru1, hpu1, hru1, hmu1, hv0⟩ :=
    biZero_spec ctx.sl_zero (ctx.hm.vEntry_buf hr) (by omega) (ctx.ret_ok (k := 46) (by decide)) hpa12 hx1_12
      ((hra12 .x10 (by decide)).trans ((hra11 .x10 (by decide)).trans (hx10_10.trans ((hra9 .x26 (by decide)).trans ((hra8 .x26 (by decide)).trans ((hra7 .x26 (by decide)).trans ((hra6 .x26 (by decide)).trans ((hra5 .x26 (by decide)).trans ha4_26))))))))
      ((hra12 .x11 (by decide)).trans (hx11_11.trans ((hra10 .x22 (by decide)).trans ((hra9 .x22 (by decide)).trans ((hra8 .x22 (by decide)).trans ((hra7 .x22 (by decide)).trans ((hra6 .x22 (by decide)).trans ((hra5 .x22 (by decide)).trans ((hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans ((hra0 .x22).trans inv.hs6)))))))))))))
  obtain ⟨p0, rp0, hpp0, hmp0, hx25_0, hrp0⟩ := step_li12_ex (regions := regions) (fetch_sub ctx.sl_out (k := 13) (by decide) rfl (by omega) hpu1) hpu1 (by decide)
  rw [sext12_zero] at hx25_0
  have hp0_cs : ∀ r', IsCalleeSaved r' → r' ≠ .x1 → r' ≠ .x25 → r' ≠ .x26 → r' ≠ .x27 → p0.getReg r' = st.getReg r' := fun r' hcs h1 h25 h26 h27 => by
    have hnt : IsNotTemp r' ∧ r' ≠ .x10 ∧ r' ≠ .x11 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrp0 r' h25).trans ((hru1 r' hnt.1).trans ((hra12 r' h1).trans ((hra11 r' hnt.2.2).trans ((hra10 r' hnt.2.1).trans ((hra9 r' h27).trans ((hra8 r' hnt.1.2.1).trans ((hra7 r' hnt.1.1).trans ((hra6 r' hnt.1.1).trans ((hra5 r' hnt.1.1).trans ((hra4 r' h26).trans ((hra3 r' hnt.1.2.1).trans ((hra2 r' hnt.1.1).trans ((hra1 r' hnt.1.1).trans (hra0 r'))))))))))))))
  have hmem_p0 : MemOnlyIn st p0 (m.vEntry c r) (m.vEntry c r + 8 * c.L_v) := ((MemOnlyIn.of_mem_eq hma12 _ _).trans hmu1).trans (MemOnlyIn.of_mem_eq hmp0 _ _)
  have hinv_p0 : LVInv c m s0 p0 := inv.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a (m.vEntry c r) (m.vEntry c r + 8 * c.L_v)) hmem_p0 fun _ h1 h2 => ⟨h1, h2⟩)
    (fun _ ⟨h1, h2⟩ => Or.inl (by have : (r + 1) * c.L_v ≤ c.t * c.L_v := Nat.mul_le_mul_right c.L_v hr; rw [Nat.succ_mul] at this; unfold LiftVecMem.vEntry at *; exact ⟨by omega, by omega⟩))
    (fun k hk ⟨h1, h2⟩ => by have : (r + 1) * c.L_v ≤ c.t * c.L_v := Nat.mul_le_mul_right c.L_v hr; rw [Nat.succ_mul] at this
                             have : 17 ≤ c.scratchWords := by unfold LiftVecCfg.scratchWords; omega
                             rcases ctx.hm.hdisj_vscr with h | h <;> unfold LiftVecMem.vEntry at * <;> omega)
    (fun r' hr' => hp0_cs r' hr'.toCS.1 hr'.toCS.2.1 hr'.toCS.2.2.2.1 hr'.toCS.2.2.2.2.1 hr'.toCS.2.2.2.2.2)
  let ModRow : Nat → Prop := fun a => InRange a (m.vEntry c r) (m.vEntry c r + 8 * c.L_v) ∨ InRange a m.tmpAPtr (m.scratch_ptr + 8 * c.scratchWords)
  let IInv : Nat → State → Prop := fun j u =>
    u.pc = pcAt (base + 47) ∧ LVInv c m s0 u ∧ u.getReg .x24 = BitVec.ofNat 64 r ∧ u.getReg .x25 = BitVec.ofNat 64 j ∧
    u.getReg .x26 = BitVec.ofNat 64 (m.vEntry c r) ∧ u.getReg .x27 = BitVec.ofNat 64 (m.bRowPtr c r) ∧
    getS u (m.vEntry c r) c.L_v = ∑ l ∈ Finset.range j, getS s0 (m.bEntry c r l) c.L_B * getS s0 (m.zEntry c l) c.L_z
  have hinner : ∀ j u, j < c.k → IInv j u →
      ∃ u', GuardedRunsLe regions image u u' (liftVecInnerCyc c) (liftVecInnerCyc c) ∧ MemExcept u u' ModRow ∧ IInv (j + 1) u' := by
    intro j u hj ⟨hp_j, hinv_j, hr_j, hj_j, hv_j, hb_j, hsum_j⟩
    have hfit_j : -(2 ^ (64 * c.L_v - 1) : Int) ≤ getS u (m.vEntry c r) c.L_v + getS s0 (m.bEntry c r j) c.L_B * getS s0 (m.zEntry c j) c.L_z ∧
        getS u (m.vEntry c r) c.L_v + getS s0 (m.bEntry c r j) c.L_B * getS s0 (m.zEntry c j) c.L_z < (2 ^ (64 * c.L_v - 1) : Int) := by
      rw [hsum_j, ← Finset.sum_range_succ]; exact hfit (j + 1) (by omega)
    obtain ⟨u', ru', hp', hinv', hr', hj', hv', hb', hmem', hsum'⟩ := liftVec_inner_step ctx hinv_j hr hj hp_j hr_j hj_j hv_j hb_j hfit_j
    rw [hsum_j, ← Finset.sum_range_succ] at hsum'
    exact ⟨u', ru', hmem', hp', hinv', hr', hj', hv', hb', hsum'⟩
  have hv0_s : getS p0 (m.vEntry c r) c.L_v = 0 := by
    have hLv_pos : 0 < c.L_v := by unfold LiftVecCfg.L_m at hLv_ge; omega
    have hu0 : getU p0 (m.vEntry c r) c.L_v = 0 := (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmp0]).trans hv0
    refine getS_eq_val_of_getU hLv_pos (Int.neg_nonpos_of_nonneg (by positivity)) (by positivity) ?_
    rw [hu0]; rfl
  obtain ⟨p1, rloop, hmloop, hpp1, hinv1, hr1, hj1, _, _, hsum1⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemExcept a b ModRow) (fun u => MemExcept.refl u _) (fun _ _ _ => MemExcept.trans) c.k hinner
      ⟨hpp0, hinv_p0, (hp0_cs .x24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsr, hx25_0,
       (hrp0 .x26 (by decide)).trans ((hru1 .x26 (by decide)).trans ha12_26),
       (hrp0 .x27 (by decide)).trans ((hru1 .x27 (by decide)).trans ha12_27), by rw [Finset.sum_range_zero]; exact hv0_s⟩
  have hge_k : (p1.getReg .x19).toNat ≤ (p1.getReg .x25).toNat := by rw [hj1, hinv1.hs3, bv64_toNat_eq (by omega)]
  obtain ⟨e0, re0, hpe0, hme0, hre0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 0) (by decide) rfl (by omega) hpp1) hpp1 hge_k (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨e1, re1, hpe1, hme1, hx24_e1, hre1⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 33) (by decide) rfl (by omega) hpe0) hpe0 (by decide) ((hre0 .x24).trans hr1) (by decide)
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 34) (by decide) rfl (by omega) hpe1) hpe1 (pcAt_jl base (by omega) (by decide) (by decide))
  have hm_sf : sf.mem = p1.mem := hmf.trans (hme1.trans hme0)
  have hinv_sf : LVInv c m s0 sf := hinv1.preserve ctx (MemExcept.of_mem_eq hm_sf _) (fun _ h => False.elim h) (fun _ _ h => h)
    (fun r' hr' => (hrf r').trans ((hre1 r' hr'.toCS.2.2.1).trans (hre0 r')))
  have hr_a := (((((((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12
  have hrun := ((((GuardedRunsLe.of_exact hr_a).thenDo ru1).thenDo (GuardedRunsLe.of_exact rp0)).thenDo rloop).thenDo (GuardedRunsLe.of_exact ((re0.thenDo re1).thenDo rsf))
  exact ⟨sf, hrun.mono (by unfold liftVecRowCyc; omega) (by unfold liftVecRowCyc; omega), hpf, hinv_sf, (hrf .x24).trans hx24_e1,
    ((MemExcept.of_memOnlyIn hmem_p0 fun _ h1 h2 => Or.inl ⟨h1, h2⟩).trans hmloop).trans (MemExcept.of_mem_eq hm_sf _),
    (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_sf]).trans hsum1⟩

/-- **Master Relocatable Spec for `primalLiftVecCode` (231 instrs):**
Computes exact signed `v[r] = ∑_{j < k} B[r, j] * z[j]` for every `r < t`,
preserving ALL `IsCalleeSaved` and modifying ONLY `v_ptr` and `scratch_ptr`. -/
theorem primalLiftVec_spec {regions : MemoryRegions} {image : Image}
    {base ret : Nat} {c : LiftVecCfg} {m : LiftVecMem} {s0 : State}
    (hslice : SliceAt image base primalLiftVecCode) (hc : c.Valid) (hm : m.Ok regions image c)
    (hdesc : m.DescMatches c s0) (hbase : 0x1000 + 4 * (base + primalLiftVecCode.length) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hfit : ∀ r < c.t, ∀ m' ≤ c.k,
      -(2 ^ (64 * c.L_v - 1) : Int) ≤ (∑ j ∈ Finset.range m', getS s0 (m.bEntry c r j) c.L_B * getS s0 (m.zEntry c j) c.L_z) ∧
      (∑ j ∈ Finset.range m', getS s0 (m.bEntry c r j) c.L_B * getS s0 (m.zEntry c j) c.L_z) < (2 ^ (64 * c.L_v - 1) : Int)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (liftVecTotalCyc c) (liftVecTotalCyc c) ∧
      sf.pc = pcAt ret ∧ (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      (∀ r < c.t, getS sf (m.vEntry c r) c.L_v =
        ∑ j ∈ Finset.range c.k, getS s0 (m.bEntry c r j) c.L_B * getS s0 (m.zEntry c j) c.L_z) := by
  have ctx : LVCtx regions image base c m s0 := ⟨hslice, hc, hm, hdesc, by rw [primalLiftVecCode_length] at hbase; exact hbase⟩
  have ht := hc.ht_bound; have hsw : 17 ≤ c.scratchWords := by unfold LiftVecCfg.scratchWords; omega
  obtain ⟨p1, rp1, hpp1, hinv1, hsr1⟩ := liftVec_prologue ctx hpc hx10
  let Inv : Nat → State → Prop := fun r u =>
    u.pc = pcAt (base + 33) ∧ LVInv c m s0 u ∧ u.getReg .x24 = BitVec.ofNat 64 r ∧
    ∀ r' < r, getS u (m.vEntry c r') c.L_v = ∑ j ∈ Finset.range c.k, getS s0 (m.bEntry c r' j) c.L_B * getS s0 (m.zEntry c j) c.L_z
  have hstep : ∀ r u, r < c.t → Inv r u →
      ∃ u', GuardedRunsLe regions image u u' (liftVecRowCyc c) (liftVecRowCyc c) ∧ MemExcept u u' (m.ModRange c) ∧ Inv (r + 1) u' := by
    intro r u hr ⟨hp_r, hinv_r, hsr_r, hv_r⟩
    obtain ⟨u', ru', hp', hinv', hsr', hmem', hvr'⟩ := liftVec_row_step ctx hinv_r hr hp_r hsr_r (hfit r hr)
    refine ⟨u', ru', hmem'.mono fun _ h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; have : (r + 1) * c.L_v ≤ c.t * c.L_v := Nat.mul_le_mul_right c.L_v hr; rw [Nat.succ_mul] at this
        unfold LiftVecMem.vEntry at *; exact ⟨by omega, by omega⟩
      · right; unfold LiftVecMem.tmpAPtr at h1; exact ⟨by omega, h2⟩, hp', hinv', hsr', fun r' hr' => ?_⟩
    by_cases heq : r' = r
    · subst heq; exact hvr'
    · have hdisj_vv : m.vEntry c r' + 8 * c.L_v ≤ m.vEntry c r := by
        unfold LiftVecMem.vEntry; have : (r' + 1) * c.L_v ≤ r * c.L_v := Nat.mul_le_mul_right c.L_v (by omega); rw [Nat.succ_mul] at this; omega
      have hdisj_vs : m.vEntry c r' + 8 * c.L_v ≤ m.scratch_ptr ∨ m.scratch_ptr + 8 * c.scratchWords ≤ m.vEntry c r' := by
        have : (r' + 1) * c.L_v ≤ c.t * c.L_v := Nat.mul_le_mul_right c.L_v (by omega); rw [Nat.succ_mul] at this
        rcases hm.hdisj_vscr with h | h <;> [left; right] <;> unfold LiftVecMem.vEntry at * <;> omega
      exact (getS_congr_ptr fun w hw => hmem'.rdW_eq (by have := (hm.vEntry_buf (show r' < c.t by omega)).lt_pow64; omega) (by
        rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
        · omega
        · unfold LiftVecMem.tmpAPtr at h1; rcases hdisj_vs with h' | h' <;> omega)).trans (hv_r r' (by omega))
  obtain ⟨p2, rloop, _, hpp2, hinv2, hsr2, hv2⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemExcept a b (m.ModRange c)) (fun u => MemExcept.refl u _) (fun _ _ _ => MemExcept.trans) c.t hstep
      ⟨hpp1, hinv1, hsr1, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hge : (p2.getReg .x18).toNat ≤ (p2.getReg .x24).toNat := by rw [hsr2, hinv2.hs2, bv64_toNat_eq (by omega)]
  obtain ⟨e0, re0, hpe0, hme0, hre0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_out (k := 0) (by decide) rfl (by omega) hpp2) hpp2 hge (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨e1, re1, hpe1, hme1, hx1_1, hre1⟩ := step_ld_off (i := 0) (fetch_sub ctx.sl_epi (k := 0) (by decide) rfl (by omega) hpe0) hpe0 hm.hscr.toRead (by omega) ((hre0 .x9).trans hinv2.hs1) (by decide) (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx8_2, hre2⟩ := step_ld_off (i := 1) (fetch_sub ctx.sl_epi (k := 1) (by decide) rfl (by omega) hpe1) hpe1 hm.hscr.toRead (by omega) ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)) (by decide) (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hx18_3, hre3⟩ := step_ld_off (i := 3) (fetch_sub ctx.sl_epi (k := 2) (by decide) rfl (by omega) hpe2) hpe2 hm.hscr.toRead (by omega) ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1))) (by decide) (by decide)
  obtain ⟨e4, re4, hpe4, hme4, hx19_4, hre4⟩ := step_ld_off (i := 4) (fetch_sub ctx.sl_epi (k := 3) (by decide) rfl (by omega) hpe3) hpe3 hm.hscr.toRead (by omega) ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)))) (by decide) (by decide)
  obtain ⟨e5, re5, hpe5, hme5, hx20_5, hre5⟩ := step_ld_off (i := 5) (fetch_sub ctx.sl_epi (k := 4) (by decide) rfl (by omega) hpe4) hpe4 hm.hscr.toRead (by omega) ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1))))) (by decide) (by decide)
  obtain ⟨e6, re6, hpe6, hme6, hx21_6, hre6⟩ := step_ld_off (i := 6) (fetch_sub ctx.sl_epi (k := 5) (by decide) rfl (by omega) hpe5) hpe5 hm.hscr.toRead (by omega) ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)))))) (by decide) (by decide)
  obtain ⟨e7, re7, hpe7, hme7, hx22_7, hre7⟩ := step_ld_off (i := 7) (fetch_sub ctx.sl_epi (k := 6) (by decide) rfl (by omega) hpe6) hpe6 hm.hscr.toRead (by omega) ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1))))))) (by decide) (by decide)
  obtain ⟨e8, re8, hpe8, hme8, hx23_8, hre8⟩ := step_ld_off (i := 8) (fetch_sub ctx.sl_epi (k := 7) (by decide) rfl (by omega) hpe7) hpe7 hm.hscr.toRead (by omega) ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)))))))) (by decide) (by decide)
  obtain ⟨e9, re9, hpe9, hme9, hx24_9, hre9⟩ := step_ld_off (i := 9) (fetch_sub ctx.sl_epi (k := 8) (by decide) rfl (by omega) hpe8) hpe8 hm.hscr.toRead (by omega) ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1))))))))) (by decide) (by decide)
  obtain ⟨e10, re10, hpe10, hme10, hx25_10, hre10⟩ := step_ld_off (i := 10) (fetch_sub ctx.sl_epi (k := 9) (by decide) rfl (by omega) hpe9) hpe9 hm.hscr.toRead (by omega) ((hre9 .x9 (by decide)).trans ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)))))))))) (by decide) (by decide)
  obtain ⟨e11, re11, hpe11, hme11, hx26_11, hre11⟩ := step_ld_off (i := 11) (fetch_sub ctx.sl_epi (k := 10) (by decide) rfl (by omega) hpe10) hpe10 hm.hscr.toRead (by omega) ((hre10 .x9 (by decide)).trans ((hre9 .x9 (by decide)).trans ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1))))))))))) (by decide) (by decide)
  obtain ⟨e12, re12, hpe12, hme12, hx27_12, hre12⟩ := step_ld_off (i := 12) (fetch_sub ctx.sl_epi (k := 11) (by decide) rfl (by omega) hpe11) hpe11 hm.hscr.toRead (by omega) ((hre11 .x9 (by decide)).trans ((hre10 .x9 (by decide)).trans ((hre9 .x9 (by decide)).trans ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)))))))))))) (by decide) (by decide)
  obtain ⟨e13, re13, hpe13, hme13, hx9_13, hre13⟩ := step_ld_off (i := 2) (fetch_sub ctx.sl_epi (k := 12) (by decide) rfl (by omega) hpe12) hpe12 hm.hscr.toRead (by omega) ((hre12 .x9 (by decide)).trans ((hre11 .x9 (by decide)).trans ((hre10 .x9 (by decide)).trans ((hre9 .x9 (by decide)).trans ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1))))))))))))) (by decide) (by decide)
  have hm_e13 : e13.mem = p2.mem := hme13.trans (hme12.trans (hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hme0))))))))))))
  have he13_ra : e13.getReg .x1 = pcAt ret := by
    rw [hre13 .x1 (by decide), hre12 .x1 (by decide), hre11 .x1 (by decide), hre10 .x1 (by decide), hre9 .x1 (by decide),
        hre8 .x1 (by decide), hre7 .x1 (by decide), hre6 .x1 (by decide), hre5 .x1 (by decide), hre4 .x1 (by decide),
        hre3 .x1 (by decide), hre2 .x1 (by decide), hx1_1]
    unfold rdW MachineState.getMem; rw [hme0]; exact (hinv2.hsave 0 (by decide)).trans hra
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_sub ctx.sl_epi (k := 13) (by decide) rfl (by omega) hpe13) hpe13 he13_ra hret
  have hm_sf : sf.mem = p2.mem := hmf.trans hm_e13
  have hr_epi := (((((((((((((re0.thenDo re1).thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10).thenDo re11).thenDo re12).thenDo re13).thenDo rsf
  have hrun := ((GuardedRunsLe.of_exact rp1).thenDo rloop).thenDo (GuardedRunsLe.of_exact hr_epi)
  refine ⟨sf, hrun.mono (by unfold liftVecTotalCyc; omega) (by unfold liftVecTotalCyc; omega), hpf, fun r hcs => ?_,
    hinv2.hmod.trans (MemExcept.of_mem_eq hm_sf _),
    fun r hr => (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_sf]).trans (hv2 r hr)⟩
  rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hrf .x1).trans (he13_ra.trans hra.symm)
  · rw [hrf .x8, hre13 .x8 (by decide), hre12 .x8 (by decide), hre11 .x8 (by decide), hre10 .x8 (by decide), hre9 .x8 (by decide), hre8 .x8 (by decide), hre7 .x8 (by decide), hre6 .x8 (by decide), hre5 .x8 (by decide), hre4 .x8 (by decide), hre3 .x8 (by decide), hx8_2]; unfold rdW MachineState.getMem; rw [hme1, hme0]; exact hinv2.hsave 1 (by decide)
  · rw [hrf .x9, hx9_13]; unfold rdW MachineState.getMem; rw [hme12, hme11, hme10, hme9, hme8, hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 2 (by decide)
  · rw [hrf .x18, hre13 .x18 (by decide), hre12 .x18 (by decide), hre11 .x18 (by decide), hre10 .x18 (by decide), hre9 .x18 (by decide), hre8 .x18 (by decide), hre7 .x18 (by decide), hre6 .x18 (by decide), hre5 .x18 (by decide), hre4 .x18 (by decide), hx18_3]; unfold rdW MachineState.getMem; rw [hme2, hme1, hme0]; exact hinv2.hsave 3 (by decide)
  · rw [hrf .x19, hre13 .x19 (by decide), hre12 .x19 (by decide), hre11 .x19 (by decide), hre10 .x19 (by decide), hre9 .x19 (by decide), hre8 .x19 (by decide), hre7 .x19 (by decide), hre6 .x19 (by decide), hre5 .x19 (by decide), hx19_4]; unfold rdW MachineState.getMem; rw [hme3, hme2, hme1, hme0]; exact hinv2.hsave 4 (by decide)
  · rw [hrf .x20, hre13 .x20 (by decide), hre12 .x20 (by decide), hre11 .x20 (by decide), hre10 .x20 (by decide), hre9 .x20 (by decide), hre8 .x20 (by decide), hre7 .x20 (by decide), hre6 .x20 (by decide), hx20_5]; unfold rdW MachineState.getMem; rw [hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 5 (by decide)
  · rw [hrf .x21, hre13 .x21 (by decide), hre12 .x21 (by decide), hre11 .x21 (by decide), hre10 .x21 (by decide), hre9 .x21 (by decide), hre8 .x21 (by decide), hre7 .x21 (by decide), hx21_6]; unfold rdW MachineState.getMem; rw [hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 6 (by decide)
  · rw [hrf .x22, hre13 .x22 (by decide), hre12 .x22 (by decide), hre11 .x22 (by decide), hre10 .x22 (by decide), hre9 .x22 (by decide), hre8 .x22 (by decide), hx22_7]; unfold rdW MachineState.getMem; rw [hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 7 (by decide)
  · rw [hrf .x23, hre13 .x23 (by decide), hre12 .x23 (by decide), hre11 .x23 (by decide), hre10 .x23 (by decide), hre9 .x23 (by decide), hx23_8]; unfold rdW MachineState.getMem; rw [hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 8 (by decide)
  · rw [hrf .x24, hre13 .x24 (by decide), hre12 .x24 (by decide), hre11 .x24 (by decide), hre10 .x24 (by decide), hx24_9]; unfold rdW MachineState.getMem; rw [hme8, hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 9 (by decide)
  · rw [hrf .x25, hre13 .x25 (by decide), hre12 .x25 (by decide), hre11 .x25 (by decide), hx25_10]; unfold rdW MachineState.getMem; rw [hme9, hme8, hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 10 (by decide)
  · rw [hrf .x26, hre13 .x26 (by decide), hre12 .x26 (by decide), hx26_11]; unfold rdW MachineState.getMem; rw [hme10, hme9, hme8, hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 11 (by decide)
  · rw [hrf .x27, hre13 .x27 (by decide), hx27_12]; unfold rdW MachineState.getMem; rw [hme11, hme10, hme9, hme8, hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 12 (by decide)

end Compressor.Primal
