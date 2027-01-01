import Submission.Compressor.Primal.LiftVec
import Submission.Compressor.Primal.BigIntDiv

/-!
# Project 1: Relocatable RV64IM Lifting Subroutines (`primalLiftVecCode` + `triBacksubCode`)

Re-exports `LiftVec` (`primalLiftVecCode`: direct coefficient lift `v = B_prefix * z`) and adds:
- `triBacksubCode` (376 instrs): exact multi-limb signed upper-triangular back-substitution
  solving `Z *ᵥ z = v` (`i = k - 1` down to `0`) when an inner HSVP solver returns an ambient
  vector `v = Z *ᵥ z` instead of coefficients `z`.
- Handles positive, zero, AND negative `z_i` via sign-bit extraction + `biNegCode` +
  `biDivRemUCode` + `biCopyCode` truncation.

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(base : Nat)`
via `SliceAt`. Preserves ALL `IsCalleeSaved` and modifies ONLY `z_vec_ptr` and `scratch_ptr`.
-/

namespace Compressor.Primal

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: Exact Signed Arithmetic Helpers (`biSub`, `biNeg`, Truncation)
-- =====================================================================

private theorem tb_getU_split (s : State) (p a b : Nat) :
    getU s p (a + b) = getU s p a + getU s (p + 8 * a) b * 2 ^ (64 * a) := by
  induction b with
  | zero => rw [Nat.add_zero, getU_zero, Nat.zero_mul, Nat.add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, getU_succ, ih, getU_succ, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add,
        show 64 * k + 64 * a = 64 * (a + k) by ring,
        show p + 8 * a + 8 * k = p + 8 * (a + k) by omega, Nat.add_assoc]

theorem getS_of_biSub_exact {s s' : State} {dst pa pb L borrow : Nat}
    (hL : 0 < L)
    (hsub : getU s' dst L + getU s pb L = getU s pa L + borrow * 2 ^ (64 * L))
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L - getS s pb L)
    (hhi : getS s pa L - getS s pb L < (2 ^ (64 * L - 1) : Int)) :
    getS s' dst L = getS s pa L - getS s pb L := by
  refine getS_eq_val_of_getU hL hlo hhi ?_
  have h1 : (getU s' dst L : Int) + (getU s pb L : Int) = (getU s pa L : Int) + (borrow : Int) * (2 ^ (64 * L) : Int) := by
    exact_mod_cast hsub
  have ha := getS_eq_getU_sub_sign s pa L hL
  have hb := getS_eq_getU_sub_sign s pb L hL
  set ba : Int := if (rdW s (pa + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else 1
  set bb : Int := if (rdW s (pb + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else 1
  have ha' : getS s pa L = (getU s pa L : Int) - ba * (2 ^ (64 * L) : Int) := by rw [ha]; split_ifs <;> simp only [ba] <;> split_ifs <;> ring
  have hb' : getS s pb L = (getU s pb L : Int) - bb * (2 ^ (64 * L) : Int) := by rw [hb]; split_ifs <;> simp only [bb] <;> split_ifs <;> ring
  have hdiff : (getU s' dst L : Int) - (getS s pa L - getS s pb L) = ((borrow : Int) + ba - bb) * (2 ^ (64 * L) : Int) := by linarith
  rw [hdiff, Int.mul_emod_left]

theorem getS_of_biNeg_exact {s s' : State} {dst pa L : Nat}
    (hL : 0 < L)
    (hneg : ((getU s' dst L : Int) + (getU s pa L : Int)) % (2 ^ (64 * L) : Int) = 0)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ -getS s pa L)
    (hhi : -getS s pa L < (2 ^ (64 * L - 1) : Int)) :
    getS s' dst L = -getS s pa L := by
  refine getS_eq_val_of_getU hL hlo hhi ?_
  have ha := getS_eq_getU_sub_sign s pa L hL
  set ba : Int := if (rdW s (pa + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else 1
  have ha' : getS s pa L = (getU s pa L : Int) - ba * (2 ^ (64 * L) : Int) := by rw [ha]; split_ifs <;> simp only [ba] <;> split_ifs <;> ring
  rw [show (getU s' dst L : Int) - -getS s pa L = ((getU s' dst L : Int) + (getU s pa L : Int)) + (-ba) * (2 ^ (64 * L) : Int) by linarith,
      Int.add_mul_emod_self_right, hneg]

theorem getS_msb_srli63 (s : State) (p L : Nat) (hL : 0 < L) :
    rdW s (p + 8 * (L - 1)) >>> (63#6).toNat = (if getS s p L < 0 then 1#64 else 0#64) := by
  rw [bv64_srli63_msb', getS_eq_getU_sub_sign s p L hL]
  have hlt : (getU s p L : Int) < (2 ^ (64 * L) : Int) := by exact_mod_cast getU_lt s p L
  by_cases hm : (rdW s (p + 8 * (L - 1))).toNat < 2 ^ 63
  · rw [ite_eq_left hm, ite_eq_left hm, ite_eq_right (by omega)]
  · rw [ite_eq_right hm, ite_eq_right hm, ite_eq_left (by omega)]

theorem getU_eq_getS_of_nonneg (s : State) (p L : Nat) (hL : 0 < L) (hnn : 0 ≤ getS s p L) :
    (getU s p L : Int) = getS s p L := by
  rw [getS_eq_getU_sub_sign s p L hL] at hnn ⊢
  have hlt : (getU s p L : Int) < (2 ^ (64 * L) : Int) := by exact_mod_cast getU_lt s p L
  split_ifs at hnn ⊢
  · rfl
  · omega

theorem getS_trunc_exact {s s' : State} {dst src L_z L_acc : Nat}
    (hLz : 0 < L_z) (hle : L_z ≤ L_acc)
    (hcopy : ∀ w < L_z, rdW s' (dst + 8 * w) = rdW s (src + 8 * w))
    (hlo : -(2 ^ (64 * L_z - 1) : Int) ≤ getS s src L_acc)
    (hhi : getS s src L_acc < (2 ^ (64 * L_z - 1) : Int)) :
    getS s' dst L_z = getS s src L_acc := by
  refine getS_eq_val_of_getU hLz hlo hhi ?_
  have hgu : getU s' dst L_z = getU s src L_z := getU_congr_ptr hcopy
  have hsp := tb_getU_split s src L_z (L_acc - L_z)
  rw [show L_z + (L_acc - L_z) = L_acc by omega] at hsp
  have ha := getS_eq_getU_sub_sign s src L_acc (by omega)
  set ba : Int := if (rdW s (src + 8 * (L_acc - 1))).toNat < 2 ^ 63 then 0 else 1
  have ha' : getS s src L_acc = (getU s src L_acc : Int) - ba * (2 ^ (64 * L_acc) : Int) := by
    rw [ha]; split_ifs <;> simp only [ba] <;> split_ifs <;> ring
  have hpow : (2 : Int) ^ (64 * L_acc) = (2 : Int) ^ (64 * (L_acc - L_z)) * (2 : Int) ^ (64 * L_z) := by
    rw [← pow_add]; congr 1; omega
  have hsp_i : (getU s src L_acc : Int) = (getU s src L_z : Int) + (getU s (src + 8 * L_z) (L_acc - L_z) : Int) * (2 : Int) ^ (64 * L_z) := by
    exact_mod_cast hsp
  have hdiff : (getU s' dst L_z : Int) - getS s src L_acc =
      (ba * (2 : Int) ^ (64 * (L_acc - L_z)) - (getU s (src + 8 * L_z) (L_acc - L_z) : Int)) * (2 : Int) ^ (64 * L_z) := by
    rw [hgu, ha', hsp_i, hpow]; ring
  rw [hdiff, Int.mul_emod_left]

-- =====================================================================
-- Section 2: Config, Memory Layout & Relocatable `triBacksubCode` (376 instrs)
-- =====================================================================

/-- Configuration for `triBacksubCode` (solving upper-triangular `Z *ᵥ z = v`). -/
structure TriBacksubCfg where
  k     : Nat
  L_Z   : Nat
  L_v   : Nat
  L_z   : Nat
  L_acc : Nat
  deriving DecidableEq, Repr

namespace TriBacksubCfg

abbrev L_m (c : TriBacksubCfg) : Nat := max c.L_Z c.L_z
abbrev offTmpA : Nat := 20
def offTmpB (c : TriBacksubCfg) : Nat := 20 + c.L_m
def offProd (c : TriBacksubCfg) : Nat := 20 + 2 * c.L_m
def offTerm (c : TriBacksubCfg) : Nat := 20 + 4 * c.L_m
def offRhs  (c : TriBacksubCfg) : Nat := 20 + 4 * c.L_m + c.L_acc
def offQuot (c : TriBacksubCfg) : Nat := 20 + 4 * c.L_m + 2 * c.L_acc
def offRem  (c : TriBacksubCfg) : Nat := 20 + 4 * c.L_m + 3 * c.L_acc
def scratchWords (c : TriBacksubCfg) : Nat := 20 + 4 * c.L_m + 3 * c.L_acc + (c.L_Z + 1)

structure Valid (c : TriBacksubCfg) : Prop where
  hk_pos      : 1 ≤ c.k
  hk_bound    : c.k ≤ 2 ^ 16
  hLZ_pos     : 1 ≤ c.L_Z
  hLv_pos     : 1 ≤ c.L_v
  hLz_pos     : 1 ≤ c.L_z
  hLv_le_acc  : c.L_v ≤ c.L_acc
  hLm_fit     : 2 * c.L_m ≤ c.L_acc
  hLacc_bound : c.L_acc < 2 ^ 20

end TriBacksubCfg

/-- Memory pointers for `triBacksubCode`
(`desc[0..9] = k, L_Z, L_v, L_z, L_acc, L_m, z_mat, v_vec, z_vec, scratch`). -/
structure TriBacksubMem where
  desc_ptr    : Nat
  z_mat_ptr   : Nat
  v_ptr       : Nat
  z_vec_ptr   : Nat
  scratch_ptr : Nat
  deriving DecidableEq, Repr

namespace TriBacksubMem

def zMatEntry (c : TriBacksubCfg) (m : TriBacksubMem) (i j : Nat) : Nat := m.z_mat_ptr + 8 * ((i * c.k + j) * c.L_Z)
def zRowPtr (c : TriBacksubCfg) (m : TriBacksubMem) (i : Nat) : Nat := m.z_mat_ptr + 8 * (i * c.k * c.L_Z)
def vEntry (c : TriBacksubCfg) (m : TriBacksubMem) (i : Nat) : Nat := m.v_ptr + 8 * (i * c.L_v)
def zVecEntry (c : TriBacksubCfg) (m : TriBacksubMem) (i : Nat) : Nat := m.z_vec_ptr + 8 * (i * c.L_z)
def tmpAPtr (m : TriBacksubMem) : Nat := m.scratch_ptr + 8 * 20
def tmpBPtr (c : TriBacksubCfg) (m : TriBacksubMem) : Nat := m.scratch_ptr + 8 * c.offTmpB
def prodPtr (c : TriBacksubCfg) (m : TriBacksubMem) : Nat := m.scratch_ptr + 8 * c.offProd
def termPtr (c : TriBacksubCfg) (m : TriBacksubMem) : Nat := m.scratch_ptr + 8 * c.offTerm
def rhsPtr  (c : TriBacksubCfg) (m : TriBacksubMem) : Nat := m.scratch_ptr + 8 * c.offRhs
def quotPtr (c : TriBacksubCfg) (m : TriBacksubMem) : Nat := m.scratch_ptr + 8 * c.offQuot
def remPtr  (c : TriBacksubCfg) (m : TriBacksubMem) : Nat := m.scratch_ptr + 8 * c.offRem

def ModRange (c : TriBacksubCfg) (m : TriBacksubMem) (a : Nat) : Prop :=
  InRange a m.z_vec_ptr (m.z_vec_ptr + 8 * (c.k * c.L_z)) ∨
  InRange a m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords)

def DescMatches (c : TriBacksubCfg) (m : TriBacksubMem) (s : State) : Prop :=
  rdW s (m.desc_ptr + 0)  = BitVec.ofNat 64 c.k ∧
  rdW s (m.desc_ptr + 8)  = BitVec.ofNat 64 c.L_Z ∧
  rdW s (m.desc_ptr + 16) = BitVec.ofNat 64 c.L_v ∧
  rdW s (m.desc_ptr + 24) = BitVec.ofNat 64 c.L_z ∧
  rdW s (m.desc_ptr + 32) = BitVec.ofNat 64 c.L_acc ∧
  rdW s (m.desc_ptr + 40) = BitVec.ofNat 64 c.L_m ∧
  rdW s (m.desc_ptr + 48) = BitVec.ofNat 64 m.z_mat_ptr ∧
  rdW s (m.desc_ptr + 56) = BitVec.ofNat 64 m.v_ptr ∧
  rdW s (m.desc_ptr + 64) = BitVec.ofNat 64 m.z_vec_ptr ∧
  rdW s (m.desc_ptr + 72) = BitVec.ofNat 64 m.scratch_ptr

structure Ok (regions : MemoryRegions) (image : Image) (c : TriBacksubCfg) (m : TriBacksubMem) : Prop where
  hdesc      : BufOk regions image m.desc_ptr 10 false
  hzmat      : BufOk regions image m.z_mat_ptr (c.k * c.k * c.L_Z) false
  hv         : BufOk regions image m.v_ptr (c.k * c.L_v) false
  hzvec      : BufOk regions image m.z_vec_ptr (c.k * c.L_z) true
  hscr       : BufOk regions image m.scratch_ptr c.scratchWords true
  hdisj_zzm  : CompRoundMem.Disj m.z_vec_ptr (8 * (c.k * c.L_z)) m.z_mat_ptr (8 * (c.k * c.k * c.L_Z))
  hdisj_zv   : CompRoundMem.Disj m.z_vec_ptr (8 * (c.k * c.L_z)) m.v_ptr (8 * (c.k * c.L_v))
  hdisj_zdes : CompRoundMem.Disj m.z_vec_ptr (8 * (c.k * c.L_z)) m.desc_ptr 80
  hdisj_zscr : CompRoundMem.Disj m.z_vec_ptr (8 * (c.k * c.L_z)) m.scratch_ptr (8 * c.scratchWords)
  hdisj_szm  : CompRoundMem.Disj m.scratch_ptr (8 * c.scratchWords) m.z_mat_ptr (8 * (c.k * c.k * c.L_Z))
  hdisj_sv   : CompRoundMem.Disj m.scratch_ptr (8 * c.scratchWords) m.v_ptr (8 * (c.k * c.L_v))
  hdisj_sdes : CompRoundMem.Disj m.scratch_ptr (8 * c.scratchWords) m.desc_ptr 80

theorem Ok.zMatEntry_buf {regions image c m i j} (h : Ok regions image c m) (hi : i < c.k) (hj : j < c.k) :
    BufOk regions image (m.zMatEntry c i j) c.L_Z false := by
  have hik : i * c.k + j + 1 ≤ c.k * c.k := by have : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi; rw [Nat.succ_mul] at this; omega
  exact h.hzmat.sub (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_Z hik)

theorem Ok.vEntry_buf {regions image c m i} (h : Ok regions image c m) (hi : i < c.k) :
    BufOk regions image (m.vEntry c i) c.L_v false :=
  h.hv.sub (by have : (i + 1) * c.L_v ≤ c.k * c.L_v := Nat.mul_le_mul_right c.L_v hi; rw [Nat.succ_mul] at this; omega)

theorem Ok.zVecEntry_buf {regions image c m i} (h : Ok regions image c m) (hi : i < c.k) :
    BufOk regions image (m.zVecEntry c i) c.L_z true :=
  h.hzvec.sub (by have : (i + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hi; rw [Nat.succ_mul] at this; omega)

theorem Ok.tmpA_buf {regions image c m} (h : Ok regions image c m) : BufOk regions image m.tmpAPtr c.L_m true :=
  h.hscr.sub (by unfold TriBacksubCfg.scratchWords; omega)
theorem Ok.tmpB_buf {regions image c m} (h : Ok regions image c m) : BufOk regions image (m.tmpBPtr c) c.L_m true :=
  h.hscr.sub (by unfold TriBacksubCfg.offTmpB TriBacksubCfg.scratchWords; omega)
theorem Ok.prod_buf {regions image c m} (h : Ok regions image c m) : BufOk regions image (m.prodPtr c) (2 * c.L_m) true :=
  h.hscr.sub (by unfold TriBacksubCfg.offProd TriBacksubCfg.scratchWords; omega)
theorem Ok.term_buf {regions image c m} (h : Ok regions image c m) : BufOk regions image (m.termPtr c) c.L_acc true :=
  h.hscr.sub (by unfold TriBacksubCfg.offTerm TriBacksubCfg.scratchWords; omega)
theorem Ok.rhs_buf {regions image c m} (h : Ok regions image c m) : BufOk regions image (m.rhsPtr c) c.L_acc true :=
  h.hscr.sub (by unfold TriBacksubCfg.offRhs TriBacksubCfg.scratchWords; omega)
theorem Ok.quot_buf {regions image c m} (h : Ok regions image c m) : BufOk regions image (m.quotPtr c) c.L_acc true :=
  h.hscr.sub (by unfold TriBacksubCfg.offQuot TriBacksubCfg.scratchWords; omega)
theorem Ok.rem_buf {regions image c m} (h : Ok regions image c m) : BufOk regions image (m.remPtr c) (c.L_Z + 1) true :=
  h.hscr.sub (by unfold TriBacksubCfg.offRem TriBacksubCfg.scratchWords; omega)

end TriBacksubMem

def tbOffCopy : Nat := 136
def tbOffNeg  : Nat := 146
def tbOffSub  : Nat := 160
def tbOffSext : Nat := 179
def tbOffMulS : Nat := 196
def tbOffDiv  : Nat := 287

/-- `triBacksubCode` prologue (40 instrs, `0..39`). -/
def tbPrologueCode : List Instruction :=
  [ .base (.LD   .x5  .x10 (72  : BitVec 12))         -- 0:  scratch_ptr
  , .base (.SD   .x5  .x1  (0   : BitVec 12))         -- 1..13: save x1, x8, x9, x18..x27
  , .base (.SD   .x5  .x8  (8   : BitVec 12))
  , .base (.SD   .x5  .x9  (16  : BitVec 12))
  , .base (.SD   .x5  .x18 (24  : BitVec 12))
  , .base (.SD   .x5  .x19 (32  : BitVec 12))
  , .base (.SD   .x5  .x20 (40  : BitVec 12))
  , .base (.SD   .x5  .x21 (48  : BitVec 12))
  , .base (.SD   .x5  .x22 (56  : BitVec 12))
  , .base (.SD   .x5  .x23 (64  : BitVec 12))
  , .base (.SD   .x5  .x24 (72  : BitVec 12))
  , .base (.SD   .x5  .x25 (80  : BitVec 12))
  , .base (.SD   .x5  .x26 (88  : BitVec 12))
  , .base (.SD   .x5  .x27 (96  : BitVec 12))
  , .base (.ADDI .x8  .x10 (0   : BitVec 12))         -- 14: x8 = desc_ptr
  , .base (.ADDI .x9  .x5  (0   : BitVec 12))         -- 15: x9 = scratch_ptr
  , .base (.LD   .x18 .x8  (0   : BitVec 12))         -- 16: x18 = k
  , .base (.LD   .x19 .x8  (8   : BitVec 12))         -- 17: x19 = L_Z
  , .base (.LD   .x20 .x8  (16  : BitVec 12))         -- 18: x20 = L_v
  , .base (.LD   .x21 .x8  (24  : BitVec 12))         -- 19: x21 = L_z
  , .base (.LD   .x22 .x8  (32  : BitVec 12))         -- 20: x22 = L_acc
  , .base (.LD   .x23 .x8  (40  : BitVec 12))         -- 21: x23 = L_m
  , .base (.ADDI .x5  .x9  (160 : BitVec 12))         -- 22: tmpA = scratch + 8*20
  , .base (.SD   .x9  .x5  (104 : BitVec 12))         -- 23: scratch[13] = tmpA
  , .base (.SLLI .x6  .x23 (3#6))                     -- 24: 8 * L_m
  , .base (.ADD  .x5  .x5  .x6)                       -- 25: tmpB
  , .base (.SD   .x9  .x5  (112 : BitVec 12))         -- 26: scratch[14] = tmpB
  , .base (.ADD  .x5  .x5  .x6)                       -- 27: prod
  , .base (.SD   .x9  .x5  (120 : BitVec 12))         -- 28: scratch[15] = prod
  , .base (.SLLI .x6  .x23 (4#6))                     -- 29: 16 * L_m
  , .base (.ADD  .x5  .x5  .x6)                       -- 30: term
  , .base (.SD   .x9  .x5  (128 : BitVec 12))         -- 31: scratch[16] = term
  , .base (.SLLI .x6  .x22 (3#6))                     -- 32: 8 * L_acc
  , .base (.ADD  .x5  .x5  .x6)                       -- 33: rhs
  , .base (.SD   .x9  .x5  (136 : BitVec 12))         -- 34: scratch[17] = rhs
  , .base (.ADD  .x5  .x5  .x6)                       -- 35: quot
  , .base (.SD   .x9  .x5  (144 : BitVec 12))         -- 36: scratch[18] = quot
  , .base (.ADD  .x5  .x5  .x6)                       -- 37: rem
  , .base (.SD   .x9  .x5  (152 : BitVec 12))         -- 38: scratch[19] = rem
  , .base (.ADDI .x24 .x18 (0   : BitVec 12))         -- 39: i_rem = k
  ]

/-- `triBacksubCode` outer row init (16 instrs, `40..55`). -/
def tbOuterInitCode : List Instruction :=
  [ .base (.BEQ  .x24 .x0  (relBranchOff 40 122))     -- 40 (0):  if i_rem == 0 goto epi (122)
  , .base (.ADDI .x24 .x24 (BitVec.ofInt 12 (-1)))    -- 41 (1):  i = i_rem - 1
  , .base (.MUL  .x5  .x24 .x18)                      -- 42 (2):  i * k
  , .base (.MUL  .x5  .x5  .x19)                      -- 43 (3):  i * k * L_Z
  , .base (.SLLI .x5  .x5  (3#6))                     -- 44 (4):  8 * i * k * L_Z
  , .base (.LD   .x6  .x8  (48  : BitVec 12))         -- 45 (5):  z_mat_ptr
  , .base (.ADD  .x26 .x6  .x5)                       -- 46 (6):  x26 = Z[i, 0]
  , .base (.LD   .x10 .x9  (136 : BitVec 12))         -- 47 (7):  rhs
  , .base (.MUL  .x5  .x24 .x20)                      -- 48 (8):  i * L_v
  , .base (.SLLI .x5  .x5  (3#6))                     -- 49 (9):  8 * i * L_v
  , .base (.LD   .x6  .x8  (56  : BitVec 12))         -- 50 (10): v_ptr
  , .base (.ADD  .x11 .x6  .x5)                       -- 51 (11): v[i]
  , .base (.ADDI .x12 .x20 (0   : BitVec 12))         -- 52 (12): L_v
  , .base (.ADDI .x13 .x22 (0   : BitVec 12))         -- 53 (13): L_acc
  , .base (.JAL  .x1  (relJalOff 54 tbOffSext))       -- 54 (14): biSignExt(rhs, v[i], L_v, L_acc)
  , .base (.ADDI .x25 .x24 (1   : BitVec 12))         -- 55 (15): j = i + 1
  ]

/-- `triBacksubCode` inner subtraction loop (33 instrs, `56..88`). -/
def tbInnerCode : List Instruction :=
  [ .base (.BGEU .x25 .x18 (relBranchOff 56 89))      -- 56 (0):  if j >= k goto div_store (89)
  , .base (.LD   .x10 .x9  (104 : BitVec 12))         -- 57 (1):  tmpA
  , .base (.MUL  .x5  .x25 .x19)                      -- 58 (2):  j * L_Z
  , .base (.SLLI .x5  .x5  (3#6))                     -- 59 (3):  8 * j * L_Z
  , .base (.ADD  .x11 .x26 .x5)                       -- 60 (4):  Z[i, j]
  , .base (.ADDI .x12 .x19 (0   : BitVec 12))         -- 61 (5):  L_Z
  , .base (.ADDI .x13 .x23 (0   : BitVec 12))         -- 62 (6):  L_m
  , .base (.JAL  .x1  (relJalOff 63 tbOffSext))       -- 63 (7):  biSignExt(tmpA, Z[i, j], L_Z, L_m)
  , .base (.LD   .x10 .x9  (112 : BitVec 12))         -- 64 (8):  tmpB
  , .base (.MUL  .x5  .x25 .x21)                      -- 65 (9):  j * L_z
  , .base (.SLLI .x5  .x5  (3#6))                     -- 66 (10): 8 * j * L_z
  , .base (.LD   .x6  .x8  (64  : BitVec 12))         -- 67 (11): z_vec_ptr
  , .base (.ADD  .x11 .x6  .x5)                       -- 68 (12): z[j]
  , .base (.ADDI .x12 .x21 (0   : BitVec 12))         -- 69 (13): L_z
  , .base (.ADDI .x13 .x23 (0   : BitVec 12))         -- 70 (14): L_m
  , .base (.JAL  .x1  (relJalOff 71 tbOffSext))       -- 71 (15): biSignExt(tmpB, z[j], L_z, L_m)
  , .base (.LD   .x10 .x9  (120 : BitVec 12))         -- 72 (16): prod
  , .base (.LD   .x11 .x9  (104 : BitVec 12))         -- 73 (17): tmpA
  , .base (.LD   .x12 .x9  (112 : BitVec 12))         -- 74 (18): tmpB
  , .base (.ADDI .x13 .x23 (0   : BitVec 12))         -- 75 (19): L_m
  , .base (.JAL  .x1  (relJalOff 76 tbOffMulS))       -- 76 (20): biMulS(prod, tmpA, tmpB, L_m)
  , .base (.LD   .x10 .x9  (128 : BitVec 12))         -- 77 (21): term
  , .base (.LD   .x11 .x9  (120 : BitVec 12))         -- 78 (22): prod
  , .base (.SLLI .x12 .x23 (1#6))                     -- 79 (23): 2 * L_m
  , .base (.ADDI .x13 .x22 (0   : BitVec 12))         -- 80 (24): L_acc
  , .base (.JAL  .x1  (relJalOff 81 tbOffSext))       -- 81 (25): biSignExt(term, prod, 2*L_m, L_acc)
  , .base (.LD   .x10 .x9  (136 : BitVec 12))         -- 82 (26): rhs
  , .base (.ADDI .x11 .x10 (0   : BitVec 12))         -- 83 (27): rhs
  , .base (.LD   .x12 .x9  (128 : BitVec 12))         -- 84 (28): term
  , .base (.ADDI .x13 .x22 (0   : BitVec 12))         -- 85 (29): L_acc
  , .base (.JAL  .x1  (relJalOff 86 tbOffSub))        -- 86 (30): biSub(rhs, rhs, term, L_acc)
  , .base (.ADDI .x25 .x25 (1   : BitVec 12))         -- 87 (31): j++
  , .base (.JAL  .x0  (relJalOff 88 56))              -- 88 (32): goto inner (56)
  ]

/-- `triBacksubCode` exact signed division & store `z[i] = rhs / Z[i, i]` (33 instrs, `89..121`). -/
def tbDivStoreCode : List Instruction :=
  [ .base (.ADDI .x5  .x22 (BitVec.ofInt 12 (-1)))    -- 89  (0):  L_acc - 1
  , .base (.SLLI .x5  .x5  (3#6))                     -- 90  (1):  8 * (L_acc - 1)
  , .base (.LD   .x6  .x9  (136 : BitVec 12))         -- 91  (2):  rhs
  , .base (.ADD  .x5  .x6  .x5)                       -- 92  (3):  rhs + 8 * (L_acc - 1)
  , .base (.LD   .x5  .x5  (0   : BitVec 12))         -- 93  (4):  rhs_top
  , .base (.SRLI .x27 .x5  (63#6))                    -- 94  (5):  neg_flag
  , .base (.BEQ  .x27 .x0  (relBranchOff 95 100))     -- 95  (6):  if neg_flag == 0 goto 100
  , .base (.LD   .x10 .x9  (136 : BitVec 12))         -- 96  (7):  rhs
  , .base (.ADDI .x11 .x10 (0   : BitVec 12))         -- 97  (8):  rhs
  , .base (.ADDI .x12 .x22 (0   : BitVec 12))         -- 98  (9):  L_acc
  , .base (.JAL  .x1  (relJalOff 99 tbOffNeg))        -- 99  (10): biNeg(rhs, rhs, L_acc)
  , .base (.LD   .x10 .x9  (144 : BitVec 12))         -- 100 (11): quot
  , .base (.LD   .x11 .x9  (152 : BitVec 12))         -- 101 (12): rem
  , .base (.LD   .x12 .x9  (136 : BitVec 12))         -- 102 (13): rhs
  , .base (.MUL  .x5  .x24 .x19)                      -- 103 (14): i * L_Z
  , .base (.SLLI .x5  .x5  (3#6))                     -- 104 (15): 8 * i * L_Z
  , .base (.ADD  .x13 .x26 .x5)                       -- 105 (16): Z[i, i]
  , .base (.ADDI .x14 .x22 (0   : BitVec 12))         -- 106 (17): L_acc
  , .base (.ADDI .x15 .x19 (0   : BitVec 12))         -- 107 (18): L_Z
  , .base (.JAL  .x1  (relJalOff 108 tbOffDiv))       -- 108 (19): biDivRemU(quot, rem, rhs, Z[i,i], L_acc, L_Z)
  , .base (.BEQ  .x27 .x0  (relBranchOff 109 114))    -- 109 (20): if neg_flag == 0 goto 114
  , .base (.LD   .x10 .x9  (144 : BitVec 12))         -- 110 (21): quot
  , .base (.ADDI .x11 .x10 (0   : BitVec 12))         -- 111 (22): quot
  , .base (.ADDI .x12 .x22 (0   : BitVec 12))         -- 112 (23): L_acc
  , .base (.JAL  .x1  (relJalOff 113 tbOffNeg))       -- 113 (24): biNeg(quot, quot, L_acc)
  , .base (.MUL  .x5  .x24 .x21)                      -- 114 (25): i * L_z
  , .base (.SLLI .x5  .x5  (3#6))                     -- 115 (26): 8 * i * L_z
  , .base (.LD   .x6  .x8  (64  : BitVec 12))         -- 116 (27): z_vec_ptr
  , .base (.ADD  .x10 .x6  .x5)                       -- 117 (28): z[i]
  , .base (.LD   .x11 .x9  (144 : BitVec 12))         -- 118 (29): quot
  , .base (.ADDI .x12 .x21 (0   : BitVec 12))         -- 119 (30): L_z
  , .base (.JAL  .x1  (relJalOff 120 tbOffCopy))      -- 120 (31): biCopy(z[i], quot, L_z)
  , .base (.JAL  .x0  (relJalOff 121 40))             -- 121 (32): goto outer (40)
  ]

/-- `triBacksubCode` epilogue (14 instrs, `122..135`). -/
def tbEpilogueCode : List Instruction := lvEpilogueCode

def triBacksubMainCode : List Instruction :=
  tbPrologueCode ++ tbOuterInitCode ++ tbInnerCode ++ tbDivStoreCode ++ tbEpilogueCode

/-- Full relocatable `triBacksubCode` (376 instrs): exact signed upper-triangular solve `Z z = v`. -/
def triBacksubCode : List Instruction :=
  triBacksubMainCode ++ biCopyCode ++ biNegCode ++ biSubCode ++ biSignExtCode ++ biMulSCode ++ biDivRemUCode

theorem tbPrologueCode_length : tbPrologueCode.length = 40 := rfl
theorem tbOuterInitCode_length : tbOuterInitCode.length = 16 := rfl
theorem tbInnerCode_length : tbInnerCode.length = 33 := rfl
theorem tbDivStoreCode_length : tbDivStoreCode.length = 33 := rfl
theorem tbEpilogueCode_length : tbEpilogueCode.length = 14 := rfl
theorem triBacksubMainCode_length : triBacksubMainCode.length = 136 := by
  unfold triBacksubMainCode
  simp only [List.length_append, tbPrologueCode_length, tbOuterInitCode_length, tbInnerCode_length, tbDivStoreCode_length, tbEpilogueCode_length]
private theorem tb_copy_len : biCopyCode.length = 10 := rfl
private theorem tb_neg_len  : biNegCode.length = 14 := rfl
private theorem tb_sub_len  : biSubCode.length = 19 := rfl
private theorem tb_sext_len : biSignExtCode.length = 17 := rfl
private theorem tb_muls_len : biMulSCode.length = 91 := rfl
private theorem tb_div_len  : biDivRemUCode.length = 89 := rfl

theorem triBacksubCode_length : triBacksubCode.length = 376 := by
  unfold triBacksubCode
  simp only [List.length_append, triBacksubMainCode_length, tb_copy_len, tb_neg_len, tb_sub_len, tb_sext_len, tb_muls_len, tb_div_len]

theorem triBacksubCode_encodable : triBacksubCode.all isEncodable = true := by
  unfold triBacksubCode triBacksubMainCode tbEpilogueCode
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩,
    biCopyCode_encodable⟩, biNegCode_encodable⟩, biSubCode_encodable⟩,
    biSignExtCode_encodable⟩, biMulSCode_encodable⟩, biDivRemUCode_encodable⟩

def triBacksubInnerCyc (c : TriBacksubCfg) : Nat :=
  90 + 2 * c.L_Z + 2 * c.L_z + 62 * c.L_m + c.L_m * (13 + 21 * c.L_m) + 21 * c.L_acc

def triBacksubDivCyc (c : TriBacksubCfg) : Nat :=
  62 + 28 * c.L_acc + 6 * c.L_Z + 64 * c.L_acc * (51 + 36 * c.L_Z) + 8 * c.L_z

def triBacksubRowCyc (c : TriBacksubCfg) : Nat :=
  32 + 2 * c.L_v + 6 * c.L_acc + c.k * triBacksubInnerCyc c + triBacksubDivCyc c

def triBacksubTotalCyc (c : TriBacksubCfg) : Nat :=
  55 + c.k * triBacksubRowCyc c

-- =====================================================================
-- Section 3: Context, Invariant & Modular Proofs (`TBCtx`, `TBInv`)
-- =====================================================================

private structure TBCtx (regions : MemoryRegions) (image : Image) (base : Nat)
    (c : TriBacksubCfg) (m : TriBacksubMem) (s0 : State) : Prop where
  hslice : SliceAt image base triBacksubCode
  hc     : c.Valid
  hm     : m.Ok regions image c
  hdesc  : m.DescMatches c s0
  hbase  : 0x1000 + 4 * (base + 376) < 2 ^ 64

private theorem TBCtx.ret_ok {regions image base c m s0} (ctx : TBCtx regions image base c m s0)
    {k : Nat} (hk : k ≤ 376) : 0x1000 + 4 * (base + k) < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hk base)) 0x1000) ctx.hbase

private theorem TBCtx.sl_pro {regions image base c m s0} (ctx : TBCtx regions image base c m s0) :
    SliceAt image (base + 0) tbPrologueCode := by
  have := ctx.hslice.left.left.left.left.left.left.left.left.left.left; rwa [Nat.add_zero]
private theorem TBCtx.sl_out {regions image base c m s0} (ctx : TBCtx regions image base c m s0) :
    SliceAt image (base + 40) tbOuterInitCode := by
  have := ctx.hslice.left.left.left.left.left.left.left.left.left.right; rwa [tbPrologueCode_length] at this
private theorem TBCtx.sl_inn {regions image base c m s0} (ctx : TBCtx regions image base c m s0) :
    SliceAt image (base + 56) tbInnerCode := by
  have := ctx.hslice.left.left.left.left.left.left.left.left.right; rwa [List.length_append, tbPrologueCode_length, tbOuterInitCode_length] at this
private theorem TBCtx.sl_divst {regions image base c m s0} (ctx : TBCtx regions image base c m s0) :
    SliceAt image (base + 89) tbDivStoreCode := by
  have := ctx.hslice.left.left.left.left.left.left.left.right; rwa [List.length_append, List.length_append, tbPrologueCode_length, tbOuterInitCode_length, tbInnerCode_length] at this
private theorem TBCtx.sl_epi {regions image base c m s0} (ctx : TBCtx regions image base c m s0) :
    SliceAt image (base + 122) tbEpilogueCode := by
  have := ctx.hslice.left.left.left.left.left.left.right; rwa [List.length_append, List.length_append, List.length_append, tbPrologueCode_length, tbOuterInitCode_length, tbInnerCode_length, tbDivStoreCode_length] at this
private theorem TBCtx.sl_copy {regions image base c m s0} (ctx : TBCtx regions image base c m s0) :
    SliceAt image (base + tbOffCopy) biCopyCode := by
  have := ctx.hslice.left.left.left.left.left.right; rwa [triBacksubMainCode_length] at this
private theorem TBCtx.sl_neg {regions image base c m s0} (ctx : TBCtx regions image base c m s0) :
    SliceAt image (base + tbOffNeg) biNegCode := by
  have := ctx.hslice.left.left.left.left.right; rwa [List.length_append, triBacksubMainCode_length, tb_copy_len] at this
private theorem TBCtx.sl_sub {regions image base c m s0} (ctx : TBCtx regions image base c m s0) :
    SliceAt image (base + tbOffSub) biSubCode := by
  have := ctx.hslice.left.left.left.right; rwa [List.length_append, List.length_append, triBacksubMainCode_length, tb_copy_len, tb_neg_len] at this
private theorem TBCtx.sl_sext {regions image base c m s0} (ctx : TBCtx regions image base c m s0) :
    SliceAt image (base + tbOffSext) biSignExtCode := by
  have := ctx.hslice.left.left.right; rwa [List.length_append, List.length_append, List.length_append, triBacksubMainCode_length, tb_copy_len, tb_neg_len, tb_sub_len] at this
private theorem TBCtx.sl_muls {regions image base c m s0} (ctx : TBCtx regions image base c m s0) :
    SliceAt image (base + tbOffMulS) biMulSCode := by
  have := ctx.hslice.left.right; rwa [List.length_append, List.length_append, List.length_append, List.length_append, triBacksubMainCode_length, tb_copy_len, tb_neg_len, tb_sub_len, tb_sext_len] at this
private theorem TBCtx.sl_div {regions image base c m s0} (ctx : TBCtx regions image base c m s0) :
    SliceAt image (base + tbOffDiv) biDivRemUCode := by
  have := ctx.hslice.right; rwa [List.length_append, List.length_append, List.length_append, List.length_append, List.length_append, triBacksubMainCode_length, tb_copy_len, tb_neg_len, tb_sub_len, tb_sext_len, tb_muls_len] at this

private abbrev tbSaveReg13 : Nat → Reg
  | 0 => .x1 | 1 => .x8 | 2 => .x9 | 3 => .x18 | 4 => .x19 | 5 => .x20
  | 6 => .x21 | 7 => .x22 | 8 => .x23 | 9 => .x24 | 10 => .x25 | 11 => .x26 | _ => .x27

private abbrev TBReg (r : Reg) : Prop :=
  r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23

private theorem TBReg.toCS {r : Reg} (h : TBReg r) : IsCalleeSaved r ∧ r ≠ .x1 ∧ r ≠ .x24 ∧ r ≠ .x25 ∧ r ≠ .x26 ∧ r ≠ .x27 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private structure TBInv (c : TriBacksubCfg) (m : TriBacksubMem) (s0 st : State) : Prop where
  hs0 : st.getReg .x8  = BitVec.ofNat 64 m.desc_ptr
  hs1 : st.getReg .x9  = BitVec.ofNat 64 m.scratch_ptr
  hs2 : st.getReg .x18 = BitVec.ofNat 64 c.k
  hs3 : st.getReg .x19 = BitVec.ofNat 64 c.L_Z
  hs4 : st.getReg .x20 = BitVec.ofNat 64 c.L_v
  hs5 : st.getReg .x21 = BitVec.ofNat 64 c.L_z
  hs6 : st.getReg .x22 = BitVec.ofNat 64 c.L_acc
  hs7 : st.getReg .x23 = BitVec.ofNat 64 c.L_m
  hsave : ∀ j < 13, rdW st (m.scratch_ptr + 8 * j) = s0.getReg (tbSaveReg13 j)
  hptr_A : rdW st (m.scratch_ptr + 104) = BitVec.ofNat 64 m.tmpAPtr
  hptr_B : rdW st (m.scratch_ptr + 112) = BitVec.ofNat 64 (m.tmpBPtr c)
  hptr_P : rdW st (m.scratch_ptr + 120) = BitVec.ofNat 64 (m.prodPtr c)
  hptr_T : rdW st (m.scratch_ptr + 128) = BitVec.ofNat 64 (m.termPtr c)
  hptr_R : rdW st (m.scratch_ptr + 136) = BitVec.ofNat 64 (m.rhsPtr c)
  hptr_Q : rdW st (m.scratch_ptr + 144) = BitVec.ofNat 64 (m.quotPtr c)
  hptr_M : rdW st (m.scratch_ptr + 152) = BitVec.ofNat 64 (m.remPtr c)
  hmod : MemExcept s0 st (m.ModRange c)

private theorem TBInv.desc_rdW {regions image base c m s0 st} (inv : TBInv c m s0 st)
    (ctx : TBCtx regions image base c m s0) {idx : Nat} (hidx : idx < 10) :
    rdW st (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases ctx.hm.hdisj_zdes with h | h <;> omega
    · rcases ctx.hm.hdisj_sdes with h | h <;> omega)

private theorem TBInv.zmat_getS {regions image base c m s0 st} (inv : TBInv c m s0 st)
    (ctx : TBCtx regions image base c m s0) {i j : Nat} (hi : i < c.k) (hj : j < c.k) :
    getS st (m.zMatEntry c i j) c.L_Z = getS s0 (m.zMatEntry c i j) c.L_Z :=
  getS_congr_ptr fun w hw => inv.hmod.rdW_eq (by have := (ctx.hm.zMatEntry_buf hi hj).lt_pow64; omega) (by
    have hik : i * c.k + j + 1 ≤ c.k * c.k := by have : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi; rw [Nat.succ_mul] at this; omega
    have hle : (i * c.k + j) * c.L_Z + c.L_Z ≤ c.k * c.k * c.L_Z := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_Z hik
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases ctx.hm.hdisj_zzm with h | h <;> unfold TriBacksubMem.zMatEntry at * <;> omega
    · rcases ctx.hm.hdisj_szm with h | h <;> unfold TriBacksubMem.zMatEntry at * <;> omega)

private theorem TBInv.zmat_getU {regions image base c m s0 st} (inv : TBInv c m s0 st)
    (ctx : TBCtx regions image base c m s0) {i j : Nat} (hi : i < c.k) (hj : j < c.k) :
    getU st (m.zMatEntry c i j) c.L_Z = getU s0 (m.zMatEntry c i j) c.L_Z :=
  getU_congr fun w hw => inv.hmod.rdW_eq (by have := (ctx.hm.zMatEntry_buf hi hj).lt_pow64; omega) (by
    have hik : i * c.k + j + 1 ≤ c.k * c.k := by have : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi; rw [Nat.succ_mul] at this; omega
    have hle : (i * c.k + j) * c.L_Z + c.L_Z ≤ c.k * c.k * c.L_Z := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_Z hik
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases ctx.hm.hdisj_zzm with h | h <;> unfold TriBacksubMem.zMatEntry at * <;> omega
    · rcases ctx.hm.hdisj_szm with h | h <;> unfold TriBacksubMem.zMatEntry at * <;> omega)

private theorem TBInv.v_getS {regions image base c m s0 st} (inv : TBInv c m s0 st)
    (ctx : TBCtx regions image base c m s0) {i : Nat} (hi : i < c.k) :
    getS st (m.vEntry c i) c.L_v = getS s0 (m.vEntry c i) c.L_v :=
  getS_congr_ptr fun w hw => inv.hmod.rdW_eq (by have := (ctx.hm.vEntry_buf hi).lt_pow64; omega) (by
    have hle : (i + 1) * c.L_v ≤ c.k * c.L_v := Nat.mul_le_mul_right c.L_v hi; rw [Nat.succ_mul] at hle
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases ctx.hm.hdisj_zv with h | h <;> unfold TriBacksubMem.vEntry at * <;> omega
    · rcases ctx.hm.hdisj_sv with h | h <;> unfold TriBacksubMem.vEntry at * <;> omega)

private theorem TBInv.preserve {regions image base c m s0 st st'} (inv : TBInv c m s0 st)
    (ctx : TBCtx regions image base c m s0)
    {P : Nat → Prop} (hmem : MemExcept st st' P) (hsub : ∀ a, P a → m.ModRange c a)
    (hnohdr : ∀ j < 20, ¬P (m.scratch_ptr + 8 * j))
    (hreg : ∀ r, TBReg r → st'.getReg r = st.getReg r) :
    TBInv c m s0 st' := by
  have hsw : 20 < c.scratchWords := by unfold TriBacksubCfg.scratchWords; omega
  have hlt : ∀ j < 20, m.scratch_ptr + 8 * j < 2 ^ 64 := fun j hj => by have := ctx.hm.hscr.lt_pow64; omega
  exact ⟨(hreg .x8 (by decide)).trans inv.hs0, (hreg .x9 (by decide)).trans inv.hs1,
    (hreg .x18 (by decide)).trans inv.hs2, (hreg .x19 (by decide)).trans inv.hs3,
    (hreg .x20 (by decide)).trans inv.hs4, (hreg .x21 (by decide)).trans inv.hs5,
    (hreg .x22 (by decide)).trans inv.hs6, (hreg .x23 (by decide)).trans inv.hs7,
    fun j hj => (hmem.rdW_eq (hlt j (by omega)) (hnohdr j (by omega))).trans (inv.hsave j hj),
    (hmem.rdW_eq (hlt 13 (by decide)) (hnohdr 13 (by decide))).trans inv.hptr_A,
    (hmem.rdW_eq (hlt 14 (by decide)) (hnohdr 14 (by decide))).trans inv.hptr_B,
    (hmem.rdW_eq (hlt 15 (by decide)) (hnohdr 15 (by decide))).trans inv.hptr_P,
    (hmem.rdW_eq (hlt 16 (by decide)) (hnohdr 16 (by decide))).trans inv.hptr_T,
    (hmem.rdW_eq (hlt 17 (by decide)) (hnohdr 17 (by decide))).trans inv.hptr_R,
    (hmem.rdW_eq (hlt 18 (by decide)) (hnohdr 18 (by decide))).trans inv.hptr_Q,
    (hmem.rdW_eq (hlt 19 (by decide)) (hnohdr 19 (by decide))).trans inv.hptr_M,
    inv.hmod.trans (hmem.mono hsub)⟩

private theorem triBacksub_prologue {regions image base c m s0}
    (ctx : TBCtx regions image base c m s0) (hpc : s0.pc = pcAt base)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ sf : State, GuardedRuns regions image s0 sf 40 40 ∧
      sf.pc = pcAt (base + 40) ∧ TBInv c m s0 sf ∧ sf.getReg .x24 = BitVec.ofNat 64 c.k := by
  have hLacc_b := ctx.hc.hLacc_bound; have hLm_b : c.L_m < 2 ^ 20 := by have := ctx.hc.hLm_fit; omega
  have hsw : 20 < c.scratchWords := by unfold TriBacksubCfg.scratchWords; omega
  have hscr64 : m.scratch_ptr + 160 < 2 ^ 64 := by have := ctx.hm.hscr.lt_pow64; omega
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
  have hsave_a13 : ∀ j < 13, rdW a13 (m.scratch_ptr + 8 * j) = s0.getReg (tbSaveReg13 j) := by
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
  have hb7_18 : b7.getReg .x18 = BitVec.ofNat 64 c.k := by rw [hrb7 .x18 (by decide), hrb6 .x18 (by decide), hrb5 .x18 (by decide), hrb4 .x18 (by decide), hrb3 .x18 (by decide), hx18_2]; unfold rdW MachineState.getMem; rw [hmb1, hmb0]; exact (hdesc_a13 0 (by decide)).trans ctx.hdesc.1
  have hb7_22 : b7.getReg .x22 = BitVec.ofNat 64 c.L_acc := by rw [hrb7 .x22 (by decide), hx22_6]; unfold rdW MachineState.getMem; rw [hmb5, hmb4, hmb3, hmb2, hmb1, hmb0]; exact (hdesc_a13 4 (by decide)).trans ctx.hdesc.2.2.2.2.1
  have hb7_23 : b7.getReg .x23 = BitVec.ofNat 64 c.L_m := by rw [hx23_7]; unfold rdW MachineState.getMem; rw [hmb6, hmb5, hmb4, hmb3, hmb2, hmb1, hmb0]; exact (hdesc_a13 5 (by decide)).trans ctx.hdesc.2.2.2.2.2.1
  -- 22..39: cache tmpA..rem pointers & set i_rem = k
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
  have hc9_9 : c9.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr := (hrc9 .x9).trans ((hrc8 .x9 (by decide)).trans ((hrc7 .x9 (by decide)).trans ((hrc6 .x9).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9).trans ((hrc0 .x9 (by decide)).trans hb7_9)))))))))
  obtain ⟨c10, rc10, hpc10, hmc10, hx6_c10, hrc10⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 32) (by decide) rfl (by omega) hpc9) hpc9 (by decide)
  obtain ⟨c11, rc11, hpc11, hmc11, hx5_c11, hrc11⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 33) (by decide) rfl (by omega) hpc10) hpc10 (by decide)
  obtain ⟨c12, rc12, hpc12, h12ce, h12cn, hrc12⟩ := step_sd_off (i := 17) (fetch_sub ctx.sl_pro (k := 34) (by decide) rfl (by omega) hpc11) hpc11 ctx.hm.hscr (by omega) ((hrc11 .x9 (by decide)).trans ((hrc10 .x9 (by decide)).trans hc9_9)) (by decide)
  obtain ⟨c13, rc13, hpc13, hmc13, hx5_c13, hrc13⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 35) (by decide) rfl (by omega) hpc12) hpc12 (by decide)
  obtain ⟨c14, rc14, hpc14, h14ce, h14cn, hrc14⟩ := step_sd_off (i := 18) (fetch_sub ctx.sl_pro (k := 36) (by decide) rfl (by omega) hpc13) hpc13 ctx.hm.hscr (by omega) ((hrc13 .x9 (by decide)).trans ((hrc12 .x9).trans ((hrc11 .x9 (by decide)).trans ((hrc10 .x9 (by decide)).trans hc9_9)))) (by decide)
  obtain ⟨c15, rc15, hpc15, hmc15, hx5_c15, hrc15⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 37) (by decide) rfl (by omega) hpc14) hpc14 (by decide)
  obtain ⟨c16, rc16, hpc16, h16ce, h16cn, hrc16⟩ := step_sd_off (i := 19) (fetch_sub ctx.sl_pro (k := 38) (by decide) rfl (by omega) hpc15) hpc15 ctx.hm.hscr (by omega) ((hrc15 .x9 (by decide)).trans ((hrc14 .x9).trans ((hrc13 .x9 (by decide)).trans ((hrc12 .x9).trans ((hrc11 .x9 (by decide)).trans ((hrc10 .x9 (by decide)).trans hc9_9)))))) (by decide)
  obtain ⟨sf, rsf, hpf, hmf, hx24_f, hrf⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 39) (by decide) rfl (by omega) hpc16) hpc16 (by decide)
  have hc9_nt : ∀ r, r ≠ .x5 → r ≠ .x6 → c9.getReg r = b7.getReg r := fun r h5 h6 =>
    (hrc9 r).trans ((hrc8 r h5).trans ((hrc7 r h6).trans ((hrc6 r).trans ((hrc5 r h5).trans ((hrc4 r).trans ((hrc3 r h5).trans ((hrc2 r h6).trans ((hrc1 r).trans (hrc0 r h5)))))))))
  have hsf_nt : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x24 → sf.getReg r = b7.getReg r := fun r h5 h6 h24 =>
    (hrf r h24).trans ((hrc16 r).trans ((hrc15 r h5).trans ((hrc14 r).trans ((hrc13 r h5).trans ((hrc12 r).trans ((hrc11 r h5).trans ((hrc10 r h6).trans (hc9_nt r h5 h6))))))))
  have h16Lm : BitVec.ofNat 64 c.L_m <<< (4#6).toNat = BitVec.ofNat 64 (16 * c.L_m) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, show (4#6).toNat = 4 from rfl, Nat.shiftLeft_eq, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega)]; ring
  have hp0 : c0.getReg .x5 = BitVec.ofNat 64 m.tmpAPtr := by rw [hx5_c0]; rfl
  have h8Lm : c2.getReg .x6 = BitVec.ofNat 64 (8 * c.L_m) := by rw [hx6_c2, hrc1 .x23, hrc0 .x23 (by decide), hb7_23, slli3_eq_mul8' (by omega)]
  have hp3 : c3.getReg .x5 = BitVec.ofNat 64 (m.tmpBPtr c) := by rw [hx5_c3, hrc2 .x5 (by decide), hrc1 .x5, hp0, h8Lm, bv64_add]; congr 1; unfold TriBacksubMem.tmpAPtr TriBacksubMem.tmpBPtr TriBacksubCfg.offTmpB; omega
  have hp5 : c5.getReg .x5 = BitVec.ofNat 64 (m.prodPtr c) := by rw [hx5_c5, hrc4 .x5, hp3, hrc4 .x6, hrc3 .x6 (by decide), h8Lm, bv64_add]; congr 1; unfold TriBacksubMem.tmpBPtr TriBacksubMem.prodPtr TriBacksubCfg.offTmpB TriBacksubCfg.offProd; omega
  have hp8 : c8.getReg .x5 = BitVec.ofNat 64 (m.termPtr c) := by rw [hx5_c8, hrc7 .x5 (by decide), hrc6 .x5, hp5, hx6_c7, hrc6 .x23, hrc5 .x23 (by decide), hrc4 .x23, hrc3 .x23 (by decide), hrc2 .x23 (by decide), hrc1 .x23, hrc0 .x23 (by decide), hb7_23, h16Lm, bv64_add]; congr 1; unfold TriBacksubMem.prodPtr TriBacksubMem.termPtr TriBacksubCfg.offProd TriBacksubCfg.offTerm; omega
  have h8La : c10.getReg .x6 = BitVec.ofNat 64 (8 * c.L_acc) := by rw [hx6_c10, hc9_nt .x22 (by decide) (by decide), hb7_22, slli3_eq_mul8' (by omega)]
  have hp11 : c11.getReg .x5 = BitVec.ofNat 64 (m.rhsPtr c) := by rw [hx5_c11, hrc10 .x5 (by decide), hrc9 .x5, hp8, h8La, bv64_add]; congr 1; unfold TriBacksubMem.termPtr TriBacksubMem.rhsPtr TriBacksubCfg.offTerm TriBacksubCfg.offRhs; omega
  have hp13 : c13.getReg .x5 = BitVec.ofNat 64 (m.quotPtr c) := by rw [hx5_c13, hrc12 .x5, hp11, hrc12 .x6, hrc11 .x6 (by decide), h8La, bv64_add]; congr 1; unfold TriBacksubMem.rhsPtr TriBacksubMem.quotPtr TriBacksubCfg.offRhs TriBacksubCfg.offQuot; omega
  have hp15 : c15.getReg .x5 = BitVec.ofNat 64 (m.remPtr c) := by rw [hx5_c15, hrc14 .x5, hp13, hrc14 .x6, hrc13 .x6 (by decide), hrc12 .x6, hrc11 .x6 (by decide), h8La, bv64_add]; congr 1; unfold TriBacksubMem.quotPtr TriBacksubMem.remPtr TriBacksubCfg.offQuot TriBacksubCfg.offRem; omega
  have hm_c16 : MemOnlyIn b7 sf (m.scratch_ptr + 104) (m.scratch_ptr + 160) := fun a ha hd => by
    rw [show rdW sf a = rdW c16 a by unfold rdW MachineState.getMem; rw [hmf], h16cn a ha (by omega),
        show rdW c15 a = rdW c14 a by unfold rdW MachineState.getMem; rw [hmc15], h14cn a ha (by omega),
        show rdW c13 a = rdW c12 a by unfold rdW MachineState.getMem; rw [hmc13], h12cn a ha (by omega),
        show rdW c11 a = rdW c9 a by unfold rdW MachineState.getMem; rw [hmc11, hmc10], h9cn a ha (by omega),
        show rdW c8 a = rdW c6 a by unfold rdW MachineState.getMem; rw [hmc8, hmc7], h6cn a ha (by omega),
        show rdW c5 a = rdW c4 a by unfold rdW MachineState.getMem; rw [hmc5], h4cn a ha (by omega),
        show rdW c3 a = rdW c1 a by unfold rdW MachineState.getMem; rw [hmc3, hmc2], h1cn a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hmc0]
  have hptr_sf : ∀ (o : Nat), 13 ≤ o → o < 20 → rdW sf (m.scratch_ptr + 8 * o) =
      match o with
      | 13 => BitVec.ofNat 64 m.tmpAPtr | 14 => BitVec.ofNat 64 (m.tmpBPtr c) | 15 => BitVec.ofNat 64 (m.prodPtr c)
      | 16 => BitVec.ofNat 64 (m.termPtr c) | 17 => BitVec.ofNat 64 (m.rhsPtr c) | 18 => BitVec.ofNat 64 (m.quotPtr c)
      | _  => BitVec.ofNat 64 (m.remPtr c) := by
    intro o hlo hhi
    have : o = 13 ∨ o = 14 ∨ o = 15 ∨ o = 16 ∨ o = 17 ∨ o = 18 ∨ o = 19 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show rdW sf _ = rdW c16 _ by unfold rdW MachineState.getMem; rw [hmf], h16cn _ (by omega) (by omega), show rdW c15 _ = rdW c14 _ by unfold rdW MachineState.getMem; rw [hmc15], h14cn _ (by omega) (by omega), show rdW c13 _ = rdW c12 _ by unfold rdW MachineState.getMem; rw [hmc13], h12cn _ (by omega) (by omega), show rdW c11 _ = rdW c9 _ by unfold rdW MachineState.getMem; rw [hmc11, hmc10], h9cn _ (by omega) (by omega), show rdW c8 _ = rdW c6 _ by unfold rdW MachineState.getMem; rw [hmc8, hmc7], h6cn _ (by omega) (by omega), show rdW c5 _ = rdW c4 _ by unfold rdW MachineState.getMem; rw [hmc5], h4cn _ (by omega) (by omega), show rdW c3 _ = rdW c1 _ by unfold rdW MachineState.getMem; rw [hmc3, hmc2], h1ce, hp0]; rfl
    · rw [show rdW sf _ = rdW c16 _ by unfold rdW MachineState.getMem; rw [hmf], h16cn _ (by omega) (by omega), show rdW c15 _ = rdW c14 _ by unfold rdW MachineState.getMem; rw [hmc15], h14cn _ (by omega) (by omega), show rdW c13 _ = rdW c12 _ by unfold rdW MachineState.getMem; rw [hmc13], h12cn _ (by omega) (by omega), show rdW c11 _ = rdW c9 _ by unfold rdW MachineState.getMem; rw [hmc11, hmc10], h9cn _ (by omega) (by omega), show rdW c8 _ = rdW c6 _ by unfold rdW MachineState.getMem; rw [hmc8, hmc7], h6cn _ (by omega) (by omega), show rdW c5 _ = rdW c4 _ by unfold rdW MachineState.getMem; rw [hmc5], h4ce, hp3]; rfl
    · rw [show rdW sf _ = rdW c16 _ by unfold rdW MachineState.getMem; rw [hmf], h16cn _ (by omega) (by omega), show rdW c15 _ = rdW c14 _ by unfold rdW MachineState.getMem; rw [hmc15], h14cn _ (by omega) (by omega), show rdW c13 _ = rdW c12 _ by unfold rdW MachineState.getMem; rw [hmc13], h12cn _ (by omega) (by omega), show rdW c11 _ = rdW c9 _ by unfold rdW MachineState.getMem; rw [hmc11, hmc10], h9cn _ (by omega) (by omega), show rdW c8 _ = rdW c6 _ by unfold rdW MachineState.getMem; rw [hmc8, hmc7], h6ce, hp5]; rfl
    · rw [show rdW sf _ = rdW c16 _ by unfold rdW MachineState.getMem; rw [hmf], h16cn _ (by omega) (by omega), show rdW c15 _ = rdW c14 _ by unfold rdW MachineState.getMem; rw [hmc15], h14cn _ (by omega) (by omega), show rdW c13 _ = rdW c12 _ by unfold rdW MachineState.getMem; rw [hmc13], h12cn _ (by omega) (by omega), show rdW c11 _ = rdW c9 _ by unfold rdW MachineState.getMem; rw [hmc11, hmc10], h9ce, hp8]; rfl
    · rw [show rdW sf _ = rdW c16 _ by unfold rdW MachineState.getMem; rw [hmf], h16cn _ (by omega) (by omega), show rdW c15 _ = rdW c14 _ by unfold rdW MachineState.getMem; rw [hmc15], h14cn _ (by omega) (by omega), show rdW c13 _ = rdW c12 _ by unfold rdW MachineState.getMem; rw [hmc13], h12ce, hp11]; rfl
    · rw [show rdW sf _ = rdW c16 _ by unfold rdW MachineState.getMem; rw [hmf], h16cn _ (by omega) (by omega), show rdW c15 _ = rdW c14 _ by unfold rdW MachineState.getMem; rw [hmc15], h14ce, hp13]; rfl
    · rw [show rdW sf _ = rdW c16 _ by unfold rdW MachineState.getMem; rw [hmf], h16ce, hp15]; rfl
  have hm_tot : MemOnlyIn s0 sf m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords) :=
    (((hm_a13.trans (MemOnlyIn.of_mem_eq hmb7 _ _)).mono le_rfl (by omega)).trans (hm_c16.mono (by omega) le_rfl)).mono le_rfl (by omega)
  have hr_a := ((((((((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13
  have hr_b := ((((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7
  have hr_c1 := (((((((rc0.thenDo rc1).thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8 |>.thenDo rc9
  have hr_c2 := ((((((rc10.thenDo rc11).thenDo rc12).thenDo rc13).thenDo rc14).thenDo rc15).thenDo rc16).thenDo rsf
  refine ⟨sf, ((hr_a.thenDo hr_b).thenDo hr_c1).thenDo hr_c2, hpf,
    ⟨(hsf_nt .x8 (by decide) (by decide) (by decide)).trans ((hrb7 .x8 (by decide)).trans ((hrb6 .x8 (by decide)).trans ((hrb5 .x8 (by decide)).trans ((hrb4 .x8 (by decide)).trans ((hrb3 .x8 (by decide)).trans ((hrb2 .x8 (by decide)).trans hb1_8)))))),
     (hsf_nt .x9 (by decide) (by decide) (by decide)).trans hb7_9,
     (hsf_nt .x18 (by decide) (by decide) (by decide)).trans hb7_18,
     (hsf_nt .x19 (by decide) (by decide) (by decide)).trans (by rw [hrb7 .x19 (by decide), hrb6 .x19 (by decide), hrb5 .x19 (by decide), hrb4 .x19 (by decide), hx19_3]; unfold rdW MachineState.getMem; rw [hmb2, hmb1, hmb0]; exact (hdesc_a13 1 (by decide)).trans ctx.hdesc.2.1),
     (hsf_nt .x20 (by decide) (by decide) (by decide)).trans (by rw [hrb7 .x20 (by decide), hrb6 .x20 (by decide), hrb5 .x20 (by decide), hx20_4]; unfold rdW MachineState.getMem; rw [hmb3, hmb2, hmb1, hmb0]; exact (hdesc_a13 2 (by decide)).trans ctx.hdesc.2.2.1),
     (hsf_nt .x21 (by decide) (by decide) (by decide)).trans (by rw [hrb7 .x21 (by decide), hrb6 .x21 (by decide), hx21_5]; unfold rdW MachineState.getMem; rw [hmb4, hmb3, hmb2, hmb1, hmb0]; exact (hdesc_a13 3 (by decide)).trans ctx.hdesc.2.2.2.1),
     (hsf_nt .x22 (by decide) (by decide) (by decide)).trans hb7_22,
     (hsf_nt .x23 (by decide) (by decide) (by decide)).trans hb7_23,
     fun j hj => (hm_c16.rdW_eq (by omega) (by left; omega)).trans (Eq.trans (by unfold rdW MachineState.getMem; rw [hmb7]) (hsave_a13 j hj)),
     hptr_sf 13 (by decide) (by decide), hptr_sf 14 (by decide) (by decide), hptr_sf 15 (by decide) (by decide),
     hptr_sf 16 (by decide) (by decide), hptr_sf 17 (by decide) (by decide), hptr_sf 18 (by decide) (by decide),
     hptr_sf 19 (by decide) (by decide), MemExcept.of_memOnlyIn hm_tot fun _ h1 h2 => Or.inr ⟨h1, h2⟩⟩,
    hx24_f.trans ((hrc16 .x18).trans ((hrc15 .x18 (by decide)).trans ((hrc14 .x18).trans ((hrc13 .x18 (by decide)).trans ((hrc12 .x18).trans ((hrc11 .x18 (by decide)).trans ((hrc10 .x18 (by decide)).trans ((hc9_nt .x18 (by decide) (by decide)).trans hb7_18))))))))⟩

/-- Inner loop part 1 (`56..81`): computes `term = Z[i, j] * z[j]` (sign-extended to `L_acc`). -/
private theorem triBacksub_inner_mul {regions image base c m s0 st i j}
    (ctx : TBCtx regions image base c m s0) (inv : TBInv c m s0 st)
    (hi : i < c.k) (hj : j < c.k) (hpc : st.pc = pcAt (base + 56))
    (hsi : st.getReg .x24 = BitVec.ofNat 64 i) (hsj : st.getReg .x25 = BitVec.ofNat 64 j)
    (hszr : st.getReg .x26 = BitVec.ofNat 64 (m.zRowPtr c i)) :
    ∃ u4 : State, GuardedRunsLe regions image st u4
        (78 + 2 * c.L_Z + 2 * c.L_z + 62 * c.L_m + c.L_m * (13 + 21 * c.L_m) + 6 * c.L_acc)
        (78 + 2 * c.L_Z + 2 * c.L_z + 62 * c.L_m + c.L_m * (13 + 21 * c.L_m) + 6 * c.L_acc) ∧
      u4.pc = pcAt (base + 82) ∧ TBInv c m s0 u4 ∧
      u4.getReg .x24 = BitVec.ofNat 64 i ∧ u4.getReg .x25 = BitVec.ofNat 64 j ∧
      u4.getReg .x26 = BitVec.ofNat 64 (m.zRowPtr c i) ∧
      MemOnlyIn st u4 m.tmpAPtr (m.rhsPtr c) ∧
      getS u4 (m.termPtr c) c.L_acc = getS s0 (m.zMatEntry c i j) c.L_Z * getS st (m.zVecEntry c j) c.L_z := by
  have hk := ctx.hc.hk_bound; have hLZ := ctx.hc.hLZ_pos; have hLz := ctx.hc.hLz_pos
  have hLm_fit := ctx.hc.hLm_fit; have hLacc_b := ctx.hc.hLacc_bound
  have hLZ_le : c.L_Z ≤ c.L_m := by unfold TriBacksubCfg.L_m; omega
  have hLz_le : c.L_z ≤ c.L_m := by unfold TriBacksubCfg.L_m; omega
  have hLm_pos : 0 < c.L_m := by omega
  have hLm_b : c.L_m < 2 ^ 20 := by omega
  have hsw : 20 < c.scratchWords := by unfold TriBacksubCfg.scratchWords; omega
  have hlt_jk : (st.getReg .x25).toNat < (st.getReg .x18).toNat := by rw [hsj, inv.hs2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  -- 56..63: biSignExt(tmpA, Z[i, j], L_Z, L_m)
  obtain ⟨a0, ra0, hpa0, hma0, hra0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 0) (by decide) rfl (by omega) hpc) hpc hlt_jk
  obtain ⟨a1, ra1, hpa1, hma1, hx10_1, hra1⟩ := step_ld_off (i := 13) (fetch_sub ctx.sl_inn (k := 1) (by decide) rfl (by omega) hpa0) hpa0 ctx.hm.hscr.toRead (by omega) ((hra0 .x9).trans inv.hs1) (by decide) (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx5_2, hra2⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 2) (by decide) rfl (by omega) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx5_3, hra3⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 3) (by decide) rfl (by omega) hpa2) hpa2 (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx11_4, hra4⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 4) (by decide) rfl (by omega) hpa3) hpa3 (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx12_5, hra5⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 5) (by decide) rfl (by omega) hpa4) hpa4 (by decide)
  obtain ⟨a6, ra6, hpa6, hma6, hx13_6, hra6⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 6) (by decide) rfl (by omega) hpa5) hpa5 (by decide)
  obtain ⟨a7, ra7, hpa7, hma7, hx1_7, hra7⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 7) (by decide) rfl (by omega) hpa6) hpa6 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hma7 : a7.mem = st.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0))))))
  have ha7_11 : a7.getReg .x11 = BitVec.ofNat 64 (m.zMatEntry c i j) := by
    have hjl : j * c.L_Z < 2 ^ 40 := by have := Nat.mul_le_mul (show j ≤ 2 ^ 16 by omega) (show c.L_Z ≤ 2 ^ 20 by unfold TriBacksubCfg.L_m at hLm_fit; omega); omega
    rw [hra7 .x11 (by decide), hra6 .x11 (by decide), hra5 .x11 (by decide), hx11_4, hra3 .x26 (by decide), hra2 .x26 (by decide), hra1 .x26 (by decide), hra0 .x26, hszr,
        hx5_3, hx5_2, hra1 .x25 (by decide), hra0 .x25, hsj, hra1 .x19 (by decide), hra0 .x19, inv.hs3, bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]
    congr 1; unfold TriBacksubMem.zRowPtr TriBacksubMem.zMatEntry; ring
  have hik_z : (i * c.k + j) * c.L_Z + c.L_Z ≤ c.k * c.k * c.L_Z := by
    have : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi; rw [Nat.succ_mul] at this
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_Z (by omega)
  obtain ⟨u1, ru1, hpu1, hru1, hmu1, hsext1⟩ :=
    biSignExt_spec ctx.sl_sext ctx.hm.tmpA_buf (ctx.hm.zMatEntry_buf hi hj)
      (by right; rcases ctx.hm.hdisj_szm with h | h <;> dsimp only [TriBacksubMem.tmpAPtr, TriBacksubMem.zMatEntry, TriBacksubCfg.scratchWords] at * <;> [left; right] <;> omega)
      hLZ hLZ_le (by omega) (ctx.ret_ok (k := 64) (by decide)) hpa7 hx1_7
      (by rw [hra7 .x10 (by decide), hra6 .x10 (by decide), hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_1]; unfold rdW MachineState.getMem; rw [hma0]; exact inv.hptr_A)
      ha7_11
      ((hra7 .x12 (by decide)).trans ((hra6 .x12 (by decide)).trans (hx12_5.trans ((hra4 .x19 (by decide)).trans ((hra3 .x19 (by decide)).trans ((hra2 .x19 (by decide)).trans ((hra1 .x19 (by decide)).trans ((hra0 .x19).trans inv.hs3))))))))
      ((hra7 .x13 (by decide)).trans (hx13_6.trans ((hra5 .x23 (by decide)).trans ((hra4 .x23 (by decide)).trans ((hra3 .x23 (by decide)).trans ((hra2 .x23 (by decide)).trans ((hra1 .x23 (by decide)).trans ((hra0 .x23).trans inv.hs7))))))))
  rw [(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hma7]).trans (inv.zmat_getS ctx hi hj)] at hsext1
  have hu1_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u1.getReg r = st.getReg r := fun r hcs h1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru1 r hnt.1).trans ((hra7 r h1).trans ((hra6 r hnt.2.2.2.2).trans ((hra5 r hnt.2.2.2.1).trans ((hra4 r hnt.2.2.1).trans ((hra3 r hnt.1.1).trans ((hra2 r hnt.1.1).trans ((hra1 r hnt.2.1).trans (hra0 r))))))))
  have hmem_u1 : MemOnlyIn st u1 m.tmpAPtr (m.tmpAPtr + 8 * c.L_m) := (MemOnlyIn.of_mem_eq hma7 _ _).trans hmu1
  have hinv_u1 : TBInv c m s0 u1 := inv.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a m.tmpAPtr (m.tmpAPtr + 8 * c.L_m)) hmem_u1 fun _ h1 h2 => ⟨h1, h2⟩)
    (fun _ ⟨h1, h2⟩ => Or.inr (by unfold TriBacksubMem.tmpAPtr TriBacksubCfg.scratchWords at *; exact ⟨by omega, by omega⟩))
    (fun k hk ⟨h1, _⟩ => by unfold TriBacksubMem.tmpAPtr at h1; omega) (fun r hr => hu1_cs r hr.toCS.1 hr.toCS.2.1)
  -- 64..71: biSignExt(tmpB, z[j], L_z, L_m)
  obtain ⟨b0, rb0, hpb0, hmb0, hx10_b0, hrb0⟩ := step_ld_off (i := 14) (fetch_sub ctx.sl_inn (k := 8) (by decide) rfl (by omega) hpu1) hpu1 ctx.hm.hscr.toRead (by omega) hinv_u1.hs1 (by decide) (by decide)
  obtain ⟨b1, rb1, hpb1, hmb1, hx5_b1, hrb1⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 9) (by decide) rfl (by omega) hpb0) hpb0 (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, hx5_b2, hrb2⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 10) (by decide) rfl (by omega) hpb1) hpb1 (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx6_b3, hrb3⟩ := step_ld_off (i := 8) (fetch_sub ctx.sl_inn (k := 11) (by decide) rfl (by omega) hpb2) hpb2 ctx.hm.hdesc (by decide) ((hrb2 .x8 (by decide)).trans ((hrb1 .x8 (by decide)).trans ((hrb0 .x8 (by decide)).trans hinv_u1.hs0))) (by decide) (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx11_b4, hrb4⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 12) (by decide) rfl (by omega) hpb3) hpb3 (by decide)
  obtain ⟨b5, rb5, hpb5, hmb5, hx12_b5, hrb5⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 13) (by decide) rfl (by omega) hpb4) hpb4 (by decide)
  obtain ⟨b6, rb6, hpb6, hmb6, hx13_b6, hrb6⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 14) (by decide) rfl (by omega) hpb5) hpb5 (by decide)
  obtain ⟨b7, rb7, hpb7, hmb7, hx1_b7, hrb7⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 15) (by decide) rfl (by omega) hpb6) hpb6 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmb7 : b7.mem = u1.mem := hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hmb0))))))
  have hb7_11 : b7.getReg .x11 = BitVec.ofNat 64 (m.zVecEntry c j) := by
    have hjl : j * c.L_z < 2 ^ 40 := by have := Nat.mul_le_mul (show j ≤ 2 ^ 16 by omega) (show c.L_z ≤ 2 ^ 20 by unfold TriBacksubCfg.L_m at hLm_fit; omega); omega
    rw [hrb7 .x11 (by decide), hrb6 .x11 (by decide), hrb5 .x11 (by decide), hx11_b4, hx6_b3,
        show rdW b2 (m.desc_ptr + 8 * 8) = rdW u1 (m.desc_ptr + 8 * 8) by unfold rdW MachineState.getMem; rw [hmb2, hmb1, hmb0],
        (hinv_u1.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.2.1, hrb3 .x5 (by decide), hx5_b2, hx5_b1,
        hrb0 .x25 (by decide), hu1_cs .x25 (by decide) (by decide), hsj, hrb0 .x21 (by decide), hinv_u1.hs5,
        bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]; rfl
  obtain ⟨u2, ru2, hpu2, hru2, hmu2, hsext2⟩ :=
    biSignExt_spec ctx.sl_sext ctx.hm.tmpB_buf (ctx.hm.zVecEntry_buf hj).toRead
      (by right; have : (j + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hj; rw [Nat.succ_mul] at this
          rcases ctx.hm.hdisj_zscr with h | h <;> dsimp only [TriBacksubMem.tmpBPtr, TriBacksubMem.zVecEntry, TriBacksubCfg.offTmpB, TriBacksubCfg.scratchWords] at * <;> [right; left] <;> omega)
      hLz hLz_le (by omega) (ctx.ret_ok (k := 72) (by decide)) hpb7 hx1_b7
      ((hrb7 .x10 (by decide)).trans ((hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans ((hrb1 .x10 (by decide)).trans (hx10_b0.trans hinv_u1.hptr_B))))))))
      hb7_11
      ((hrb7 .x12 (by decide)).trans ((hrb6 .x12 (by decide)).trans (hx12_b5.trans ((hrb4 .x21 (by decide)).trans ((hrb3 .x21 (by decide)).trans ((hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans ((hrb0 .x21 (by decide)).trans hinv_u1.hs5))))))))
      ((hrb7 .x13 (by decide)).trans (hx13_b6.trans ((hrb5 .x23 (by decide)).trans ((hrb4 .x23 (by decide)).trans ((hrb3 .x23 (by decide)).trans ((hrb2 .x23 (by decide)).trans ((hrb1 .x23 (by decide)).trans ((hrb0 .x23 (by decide)).trans hinv_u1.hs7))))))))
  have hzj_u1 : getS b7 (m.zVecEntry c j) c.L_z = getS st (m.zVecEntry c j) c.L_z :=
    getS_congr_ptr fun w hw => by
      calc rdW b7 (m.zVecEntry c j + 8 * w) = rdW u1 (m.zVecEntry c j + 8 * w) := by unfold rdW MachineState.getMem; rw [hmb7]
        _ = rdW st (m.zVecEntry c j + 8 * w) := hmem_u1.rdW_eq (by have := (ctx.hm.zVecEntry_buf hj).lt_pow64; omega) (by
            have : (j + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hj; rw [Nat.succ_mul] at this
            rcases ctx.hm.hdisj_zscr with h | h <;> dsimp only [TriBacksubMem.zVecEntry, TriBacksubMem.tmpAPtr, TriBacksubCfg.scratchWords] at * <;> [left; right] <;> omega)
  rw [hzj_u1] at hsext2
  have hu2_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hcs h1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru2 r hnt.1).trans ((hrb7 r h1).trans ((hrb6 r hnt.2.2.2.2).trans ((hrb5 r hnt.2.2.2.1).trans ((hrb4 r hnt.2.2.1).trans ((hrb3 r hnt.1.2.1).trans ((hrb2 r hnt.1.1).trans ((hrb1 r hnt.1.1).trans (hrb0 r hnt.2.1))))))))
  have hmem_u2 : MemOnlyIn u1 u2 (m.tmpBPtr c) (m.tmpBPtr c + 8 * c.L_m) := (MemOnlyIn.of_mem_eq hmb7 _ _).trans hmu2
  have hinv_u2 : TBInv c m s0 u2 := hinv_u1.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a (m.tmpBPtr c) (m.tmpBPtr c + 8 * c.L_m)) hmem_u2 fun _ h1 h2 => ⟨h1, h2⟩)
    (fun _ ⟨h1, h2⟩ => Or.inr (by unfold TriBacksubMem.tmpBPtr TriBacksubCfg.offTmpB TriBacksubCfg.scratchWords at *; exact ⟨by omega, by omega⟩))
    (fun k hk ⟨h1, _⟩ => by unfold TriBacksubMem.tmpBPtr TriBacksubCfg.offTmpB at h1; omega) (fun r hr => hu2_cs r hr.toCS.1 hr.toCS.2.1)
  have htmpA_u2 : getS u2 m.tmpAPtr c.L_m = getS s0 (m.zMatEntry c i j) c.L_Z :=
    (getS_congr_ptr fun w hw => hmem_u2.rdW_eq (by have := ctx.hm.tmpA_buf.lt_pow64; omega) (by left; unfold TriBacksubMem.tmpAPtr TriBacksubMem.tmpBPtr TriBacksubCfg.offTmpB; omega)).trans hsext1
  -- 72..81: biMulS(prod, tmpA, tmpB, L_m) + biSignExt(term, prod, 2*L_m, L_acc)
  obtain ⟨c0, rc0, hpc0, hmc0, hx10_c0, hrc0⟩ := step_ld_off (i := 15) (fetch_sub ctx.sl_inn (k := 16) (by decide) rfl (by omega) hpu2) hpu2 ctx.hm.hscr.toRead (by omega) hinv_u2.hs1 (by decide) (by decide)
  obtain ⟨c1, rc1, hpc1, hmc1, hx11_c1, hrc1⟩ := step_ld_off (i := 13) (fetch_sub ctx.sl_inn (k := 17) (by decide) rfl (by omega) hpc0) hpc0 ctx.hm.hscr.toRead (by omega) ((hrc0 .x9 (by decide)).trans hinv_u2.hs1) (by decide) (by decide)
  obtain ⟨c2, rc2, hpc2, hmc2, hx12_c2, hrc2⟩ := step_ld_off (i := 14) (fetch_sub ctx.sl_inn (k := 18) (by decide) rfl (by omega) hpc1) hpc1 ctx.hm.hscr.toRead (by omega) ((hrc1 .x9 (by decide)).trans ((hrc0 .x9 (by decide)).trans hinv_u2.hs1)) (by decide) (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx13_c3, hrc3⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 19) (by decide) rfl (by omega) hpc2) hpc2 (by decide)
  obtain ⟨c4, rc4, hpc4, hmc4, hx1_c4, hrc4⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 20) (by decide) rfl (by omega) hpc3) hpc3 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmc4 : c4.mem = u2.mem := hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmc0)))
  obtain ⟨u3, ru3, hpu3, hru3, hmu3, hmul3⟩ :=
    biMulS_spec ctx.sl_muls ctx.hm.prod_buf ctx.hm.tmpA_buf.toRead ctx.hm.tmpB_buf.toRead
      (by right; unfold TriBacksubMem.tmpAPtr TriBacksubMem.prodPtr TriBacksubCfg.offProd; omega)
      (by right; unfold TriBacksubMem.tmpBPtr TriBacksubMem.prodPtr TriBacksubCfg.offTmpB TriBacksubCfg.offProd; omega)
      hLm_pos (by omega) (ctx.ret_ok (k := 77) (by decide)) hpc4 hx1_c4
      ((hrc4 .x10 (by decide)).trans ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans ((hrc1 .x10 (by decide)).trans (hx10_c0.trans hinv_u2.hptr_P)))))
      (by rw [hrc4 .x11 (by decide), hrc3 .x11 (by decide), hrc2 .x11 (by decide), hx11_c1]; unfold rdW MachineState.getMem; rw [hmc0]; exact hinv_u2.hptr_A)
      (by rw [hrc4 .x12 (by decide), hrc3 .x12 (by decide), hx12_c2]; unfold rdW MachineState.getMem; rw [hmc1, hmc0]; exact hinv_u2.hptr_B)
      ((hrc4 .x13 (by decide)).trans (hx13_c3.trans ((hrc2 .x23 (by decide)).trans ((hrc1 .x23 (by decide)).trans ((hrc0 .x23 (by decide)).trans hinv_u2.hs7)))))
  rw [(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc4]).trans htmpA_u2,
      (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc4]).trans hsext2] at hmul3
  have hu3_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u3.getReg r = u2.getReg r := fun r hcs h1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru3 r (Or.inl hcs)).trans ((hrc4 r h1).trans ((hrc3 r hne.2.2.2).trans ((hrc2 r hne.2.2.1).trans ((hrc1 r hne.2.1).trans (hrc0 r hne.1)))))
  have hmem_u3 : MemOnlyIn u2 u3 (m.prodPtr c) (m.prodPtr c + 8 * (2 * c.L_m)) := (MemOnlyIn.of_mem_eq hmc4 _ _).trans (hmu3.mono le_rfl (by omega))
  have hinv_u3 : TBInv c m s0 u3 := hinv_u2.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a (m.prodPtr c) (m.prodPtr c + 8 * (2 * c.L_m))) hmem_u3 fun _ h1 h2 => ⟨h1, h2⟩)
    (fun _ ⟨h1, h2⟩ => Or.inr (by unfold TriBacksubMem.prodPtr TriBacksubCfg.offProd TriBacksubCfg.scratchWords at *; exact ⟨by omega, by omega⟩))
    (fun k hk ⟨h1, _⟩ => by unfold TriBacksubMem.prodPtr TriBacksubCfg.offProd at h1; omega) (fun r hr => hu3_cs r hr.toCS.1 hr.toCS.2.1)
  obtain ⟨d0, rd0, hpd0, hmd0, hx10_d0, hrd0⟩ := step_ld_off (i := 16) (fetch_sub ctx.sl_inn (k := 21) (by decide) rfl (by omega) hpu3) hpu3 ctx.hm.hscr.toRead (by omega) hinv_u3.hs1 (by decide) (by decide)
  obtain ⟨d1, rd1, hpd1, hmd1, hx11_d1, hrd1⟩ := step_ld_off (i := 15) (fetch_sub ctx.sl_inn (k := 22) (by decide) rfl (by omega) hpd0) hpd0 ctx.hm.hscr.toRead (by omega) ((hrd0 .x9 (by decide)).trans hinv_u3.hs1) (by decide) (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, hx12_d2, hrd2⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 23) (by decide) rfl (by omega) hpd1) hpd1 (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, hx13_d3, hrd3⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 24) (by decide) rfl (by omega) hpd2) hpd2 (by decide)
  obtain ⟨d4, rd4, hpd4, hmd4, hx1_d4, hrd4⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 25) (by decide) rfl (by omega) hpd3) hpd3 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmd4 : d4.mem = u3.mem := hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans hmd0)))
  obtain ⟨u4, ru4, hpu4, hru4, hmu4, hsext4⟩ :=
    biSignExt_spec ctx.sl_sext ctx.hm.term_buf ctx.hm.prod_buf.toRead
      (by right; unfold TriBacksubMem.prodPtr TriBacksubMem.termPtr TriBacksubCfg.offProd TriBacksubCfg.offTerm; omega)
      (by omega) hLm_fit (by omega) (ctx.ret_ok (k := 82) (by decide)) hpd4 hx1_d4
      ((hrd4 .x10 (by decide)).trans ((hrd3 .x10 (by decide)).trans ((hrd2 .x10 (by decide)).trans ((hrd1 .x10 (by decide)).trans (hx10_d0.trans hinv_u3.hptr_T)))))
      (by rw [hrd4 .x11 (by decide), hrd3 .x11 (by decide), hrd2 .x11 (by decide), hx11_d1]; unfold rdW MachineState.getMem; rw [hmd0]; exact hinv_u3.hptr_P)
      (by rw [hrd4 .x12 (by decide), hrd3 .x12 (by decide), hx12_d2, hrd1 .x23 (by decide), hrd0 .x23 (by decide), hinv_u3.hs7, slli1_eq_mul2' (by omega)])
      ((hrd4 .x13 (by decide)).trans (hx13_d3.trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans ((hrd0 .x22 (by decide)).trans hinv_u3.hs6)))))
  rw [(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd4]).trans hmul3] at hsext4
  have hu4_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u4.getReg r = st.getReg r := fun r hcs h1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru4 r hnt.1).trans ((hrd4 r h1).trans ((hrd3 r hnt.2.2.2.2).trans ((hrd2 r hnt.2.2.2.1).trans ((hrd1 r hnt.2.2.1).trans ((hrd0 r hnt.2.1).trans ((hu3_cs r hcs h1).trans ((hu2_cs r hcs h1).trans (hu1_cs r hcs h1))))))))
  have hmem_u4 : MemOnlyIn u3 u4 (m.termPtr c) (m.termPtr c + 8 * c.L_acc) := (MemOnlyIn.of_mem_eq hmd4 _ _).trans hmu4
  have hinv_u4 : TBInv c m s0 u4 := hinv_u3.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a (m.termPtr c) (m.termPtr c + 8 * c.L_acc)) hmem_u4 fun _ h1 h2 => ⟨h1, h2⟩)
    (fun _ ⟨h1, h2⟩ => Or.inr (by unfold TriBacksubMem.termPtr TriBacksubCfg.offTerm TriBacksubCfg.scratchWords at *; exact ⟨by omega, by omega⟩))
    (fun k hk ⟨h1, _⟩ => by unfold TriBacksubMem.termPtr TriBacksubCfg.offTerm at h1; omega) (fun r hr => (hu4_cs r hr.toCS.1 hr.toCS.2.1).trans (by rw [hu3_cs r hr.toCS.1 hr.toCS.2.1, hu2_cs r hr.toCS.1 hr.toCS.2.1, hu1_cs r hr.toCS.1 hr.toCS.2.1]))
  have hmem_all : MemOnlyIn st u4 m.tmpAPtr (m.rhsPtr c) :=
    ((hmem_u1.mono le_rfl (by unfold TriBacksubMem.tmpAPtr TriBacksubMem.rhsPtr TriBacksubCfg.offRhs; omega)).trans
      (hmem_u2.mono (by unfold TriBacksubMem.tmpAPtr TriBacksubMem.tmpBPtr TriBacksubCfg.offTmpB; omega) (by unfold TriBacksubMem.tmpBPtr TriBacksubMem.rhsPtr TriBacksubCfg.offTmpB TriBacksubCfg.offRhs; omega))).trans
      ((hmem_u3.mono (by unfold TriBacksubMem.tmpAPtr TriBacksubMem.prodPtr TriBacksubCfg.offProd; omega) (by unfold TriBacksubMem.prodPtr TriBacksubMem.rhsPtr TriBacksubCfg.offProd TriBacksubCfg.offRhs; omega)).trans
        (hmem_u4.mono (by unfold TriBacksubMem.tmpAPtr TriBacksubMem.termPtr TriBacksubCfg.offTerm; omega) (by unfold TriBacksubMem.termPtr TriBacksubMem.rhsPtr TriBacksubCfg.offTerm TriBacksubCfg.offRhs; omega)))
  have hmul_le : c.L_m * (13 + 19 * c.L_m) ≤ c.L_m * (13 + 21 * c.L_m) := Nat.mul_le_mul_left _ (by omega)
  have hr_a := ((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7
  have hr_b := ((((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7
  have hr_c := (((rc0.thenDo rc1).thenDo rc2).thenDo rc3).thenDo rc4
  have hr_d := (((rd0.thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4
  have hrun := ((((((GuardedRunsLe.of_exact hr_a).thenDo ru1).thenDo (GuardedRunsLe.of_exact hr_b)).thenDo ru2).thenDo
    (GuardedRunsLe.of_exact hr_c)).thenDo ru3).thenDo (GuardedRunsLe.of_exact hr_d) |>.thenDo ru4
  exact ⟨u4, hrun.mono (by omega) (by omega), hpu4, hinv_u4,
    (hu4_cs .x24 (by decide) (by decide)).trans hsi, (hu4_cs .x25 (by decide) (by decide)).trans hsj,
    (hu4_cs .x26 (by decide) (by decide)).trans hszr, hmem_all, hsext4⟩

/-- Inner loop complete step (`56..88 -> 56`): `rhs -= Z[i, j] * z[j]`, `j++`. -/
private theorem triBacksub_inner_step {regions image base c m s0 st i j}
    (ctx : TBCtx regions image base c m s0) (inv : TBInv c m s0 st)
    (hi : i < c.k) (hj : j < c.k) (hpc : st.pc = pcAt (base + 56))
    (hsi : st.getReg .x24 = BitVec.ofNat 64 i) (hsj : st.getReg .x25 = BitVec.ofNat 64 j)
    (hszr : st.getReg .x26 = BitVec.ofNat 64 (m.zRowPtr c i))
    (hfit : -(2 ^ (64 * c.L_acc - 1) : Int) ≤ getS st (m.rhsPtr c) c.L_acc - getS s0 (m.zMatEntry c i j) c.L_Z * getS st (m.zVecEntry c j) c.L_z ∧
      getS st (m.rhsPtr c) c.L_acc - getS s0 (m.zMatEntry c i j) c.L_Z * getS st (m.zVecEntry c j) c.L_z < (2 ^ (64 * c.L_acc - 1) : Int)) :
    ∃ sf : State, GuardedRunsLe regions image st sf (triBacksubInnerCyc c) (triBacksubInnerCyc c) ∧
      sf.pc = pcAt (base + 56) ∧ TBInv c m s0 sf ∧
      sf.getReg .x24 = BitVec.ofNat 64 i ∧ sf.getReg .x25 = BitVec.ofNat 64 (j + 1) ∧
      sf.getReg .x26 = BitVec.ofNat 64 (m.zRowPtr c i) ∧
      MemOnlyIn st sf m.tmpAPtr (m.quotPtr c) ∧
      getS sf (m.rhsPtr c) c.L_acc = getS st (m.rhsPtr c) c.L_acc - getS s0 (m.zMatEntry c i j) c.L_Z * getS st (m.zVecEntry c j) c.L_z := by
  have hLacc_pos : 0 < c.L_acc := by have := ctx.hc.hLv_pos; have := ctx.hc.hLv_le_acc; omega
  have hLacc_b := ctx.hc.hLacc_bound; have hsw : 20 < c.scratchWords := by unfold TriBacksubCfg.scratchWords; omega
  obtain ⟨u4, ru4, hpu4, hinv_u4, hsi4, hsj4, hszr4, hmem_u4, hterm4⟩ := triBacksub_inner_mul ctx inv hi hj hpc hsi hsj hszr
  obtain ⟨e0, re0, hpe0, hme0, hx10_e0, hre0⟩ := step_ld_off (i := 17) (fetch_sub ctx.sl_inn (k := 26) (by decide) rfl (by omega) hpu4) hpu4 ctx.hm.hscr.toRead (by omega) hinv_u4.hs1 (by decide) (by decide)
  obtain ⟨e1, re1, hpe1, hme1, hx11_e1, hre1⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 27) (by decide) rfl (by omega) hpe0) hpe0 (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx12_e2, hre2⟩ := step_ld_off (i := 16) (fetch_sub ctx.sl_inn (k := 28) (by decide) rfl (by omega) hpe1) hpe1 ctx.hm.hscr.toRead (by omega) ((hre1 .x9 (by decide)).trans ((hre0 .x9 (by decide)).trans hinv_u4.hs1)) (by decide) (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hx13_e3, hre3⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 29) (by decide) rfl (by omega) hpe2) hpe2 (by decide)
  obtain ⟨e4, re4, hpe4, hme4, hx1_e4, hre4⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 30) (by decide) rfl (by omega) hpe3) hpe3 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hme4 : e4.mem = u4.mem := hme4.trans (hme3.trans (hme2.trans (hme1.trans hme0)))
  obtain ⟨u5, ru5, hpu5, hru5, hmu5, _, hsub5⟩ :=
    biSub_spec ctx.sl_sub ctx.hm.rhs_buf ctx.hm.rhs_buf.toRead ctx.hm.term_buf.toRead (Or.inl rfl)
      (by right; right; unfold TriBacksubMem.termPtr TriBacksubMem.rhsPtr TriBacksubCfg.offTerm TriBacksubCfg.offRhs; omega)
      (by omega) (ctx.ret_ok (k := 87) (by decide)) hpe4 hx1_e4
      ((hre4 .x10 (by decide)).trans ((hre3 .x10 (by decide)).trans ((hre2 .x10 (by decide)).trans ((hre1 .x10 (by decide)).trans (hx10_e0.trans hinv_u4.hptr_R)))))
      ((hre4 .x11 (by decide)).trans ((hre3 .x11 (by decide)).trans ((hre2 .x11 (by decide)).trans (hx11_e1.trans (hx10_e0.trans hinv_u4.hptr_R)))))
      (by rw [hre4 .x12 (by decide), hre3 .x12 (by decide), hx12_e2]; unfold rdW MachineState.getMem; rw [hme1, hme0]; exact hinv_u4.hptr_T)
      ((hre4 .x13 (by decide)).trans (hx13_e3.trans ((hre2 .x22 (by decide)).trans ((hre1 .x22 (by decide)).trans ((hre0 .x22 (by decide)).trans hinv_u4.hs6)))))
  have hu5_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u5.getReg r = u4.getReg r := fun r hcs h1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru5 r hcs).trans ((hre4 r h1).trans ((hre3 r hne.2.2.2).trans ((hre2 r hne.2.2.1).trans ((hre1 r hne.2.1).trans (hre0 r hne.1)))))
  obtain ⟨f1, rf1, hpf1, hmf1, hx25_f1, hrf1⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 31) (by decide) rfl (by omega) hpu5) hpu5 (by decide) ((hu5_cs .x25 (by decide) (by decide)).trans hsj4) (by decide)
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 32) (by decide) rfl (by omega) hpf1) hpf1 (pcAt_jl base (by omega) (by decide) (by decide))
  have hmem_u5 : MemOnlyIn u4 sf (m.rhsPtr c) (m.rhsPtr c + 8 * c.L_acc) := ((MemOnlyIn.of_mem_eq hme4 _ _).trans hmu5).trans (MemOnlyIn.of_mem_eq (hmf.trans hmf1) _ _)
  have hmem_tot : MemOnlyIn st sf m.tmpAPtr (m.quotPtr c) :=
    (hmem_u4.mono le_rfl (by unfold TriBacksubMem.rhsPtr TriBacksubMem.quotPtr TriBacksubCfg.offRhs TriBacksubCfg.offQuot; omega)).trans
      (hmem_u5.mono (by unfold TriBacksubMem.tmpAPtr TriBacksubMem.rhsPtr TriBacksubCfg.offRhs; omega) (by unfold TriBacksubMem.rhsPtr TriBacksubMem.quotPtr TriBacksubCfg.offRhs TriBacksubCfg.offQuot; omega))
  have hrhs_e4 : getS e4 (m.rhsPtr c) c.L_acc = getS st (m.rhsPtr c) c.L_acc :=
    getS_congr_ptr fun w hw => Eq.trans (by unfold rdW MachineState.getMem; rw [hme4]) (hmem_u4.rdW_eq (by have := ctx.hm.rhs_buf.lt_pow64; omega) (by right; omega))
  have hterm_e4 : getS e4 (m.termPtr c) c.L_acc = getS s0 (m.zMatEntry c i j) c.L_Z * getS st (m.zVecEntry c j) c.L_z :=
    (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hme4]).trans hterm4
  have hrhs_sf : getS sf (m.rhsPtr c) c.L_acc = getS st (m.rhsPtr c) c.L_acc - getS s0 (m.zMatEntry c i j) c.L_Z * getS st (m.zVecEntry c j) c.L_z := by
    have h1 := getS_of_biSub_exact hLacc_pos hsub5 (by rw [hrhs_e4, hterm_e4]; exact hfit.1) (by rw [hrhs_e4, hterm_e4]; exact hfit.2)
    rw [hrhs_e4, hterm_e4] at h1
    exact (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hmf1]).trans h1
  have hinv_sf : TBInv c m s0 sf := hinv_u4.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a (m.rhsPtr c) (m.rhsPtr c + 8 * c.L_acc)) hmem_u5 fun _ h1 h2 => ⟨h1, h2⟩)
    (fun _ ⟨h1, h2⟩ => Or.inr (by unfold TriBacksubMem.rhsPtr TriBacksubCfg.offRhs TriBacksubCfg.scratchWords at *; exact ⟨by omega, by omega⟩))
    (fun k hk ⟨h1, _⟩ => by unfold TriBacksubMem.rhsPtr TriBacksubCfg.offRhs at h1; omega)
    (fun r hr => (hrf r).trans ((hrf1 r hr.toCS.2.2.2.1).trans (hu5_cs r hr.toCS.1 hr.toCS.2.1)))
  have hrun := ((ru4.thenDo (GuardedRunsLe.of_exact ((((re0.thenDo re1).thenDo re2).thenDo re3).thenDo re4))).thenDo ru5).thenDo (GuardedRunsLe.of_exact (rf1.thenDo rsf))
  exact ⟨sf, hrun.mono (by unfold triBacksubInnerCyc; omega) (by unfold triBacksubInnerCyc; omega), hpf, hinv_sf,
    (hrf .x24).trans ((hrf1 .x24 (by decide)).trans ((hu5_cs .x24 (by decide) (by decide)).trans hsi4)),
    (hrf .x25).trans hx25_f1,
    (hrf .x26).trans ((hrf1 .x26 (by decide)).trans ((hu5_cs .x26 (by decide) (by decide)).trans hszr4)),
    hmem_tot, hrhs_sf⟩

private theorem bv64_add_neg1 {n : Nat} (hn0 : 0 < n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n + BitVec.ofInt 64 (-1) = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq hn, show (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 from rfl, bv64_toNat_eq (by omega)]
  have : n + (2 ^ 64 - 1) = (n - 1) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Exact signed division part 1 (`89..108`): extracts sign bit into `x27`, takes `|rhs|`,
and computes unsigned quotient `quot = |rhs| / Z[i, i] = |z_i|`. -/
private theorem triBacksub_abs_div {regions image base c m s0 st i} {z_i : Int}
    (ctx : TBCtx regions image base c m s0) (inv : TBInv c m s0 st)
    (hi : i < c.k) (hpc : st.pc = pcAt (base + 89))
    (hsi : st.getReg .x24 = BitVec.ofNat 64 i) (hszr : st.getReg .x26 = BitVec.ofNat 64 (m.zRowPtr c i))
    (hZii_pos : 0 < getS s0 (m.zMatEntry c i i) c.L_Z)
    (hrhs_eq : getS st (m.rhsPtr c) c.L_acc = getS s0 (m.zMatEntry c i i) c.L_Z * z_i)
    (hrhs_fit : -(2 ^ (64 * c.L_acc - 1) : Int) < getS st (m.rhsPtr c) c.L_acc) :
    ∃ u2 : State, GuardedRunsLe regions image st u2
        (41 + 17 * c.L_acc + 6 * c.L_Z + 64 * c.L_acc * (51 + 36 * c.L_Z))
        (41 + 17 * c.L_acc + 6 * c.L_Z + 64 * c.L_acc * (51 + 36 * c.L_Z)) ∧
      u2.pc = pcAt (base + 109) ∧ TBInv c m s0 u2 ∧ u2.getReg .x24 = BitVec.ofNat 64 i ∧
      u2.getReg .x27 = (if getS st (m.rhsPtr c) c.L_acc < 0 then 1#64 else 0#64) ∧
      MemOnlyIn st u2 (m.rhsPtr c) (m.remPtr c + 8 * (c.L_Z + 1)) ∧
      (getU u2 (m.quotPtr c) c.L_acc : Int) = |z_i| := by
  have hk := ctx.hc.hk_bound; have hLZ := ctx.hc.hLZ_pos; have hLz := ctx.hc.hLz_pos
  have hLm_fit := ctx.hc.hLm_fit; have hLacc_b := ctx.hc.hLacc_bound
  have hLacc_pos : 0 < c.L_acc := by have := ctx.hc.hLv_pos; have := ctx.hc.hLv_le_acc; omega
  have hLZ_le_acc : c.L_Z ≤ c.L_acc := by unfold TriBacksubCfg.L_m at hLm_fit; omega
  have hsw : 20 < c.scratchWords := by unfold TriBacksubCfg.scratchWords; omega
  -- 89..94: extract sign bit neg_flag = (rhs < 0 ? 1 : 0) into x27
  obtain ⟨a0, ra0, hpa0, hma0, hx5_0, hra0⟩ := step_addi_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 0) (by decide) rfl (by omega) hpc) hpc (by decide)
  obtain ⟨a1, ra1, hpa1, hma1, hx5_1, hra1⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 1) (by decide) rfl (by omega) hpa0) hpa0 (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx6_2, hra2⟩ := step_ld_off (i := 17) (fetch_sub ctx.sl_divst (k := 2) (by decide) rfl (by omega) hpa1) hpa1 ctx.hm.hscr.toRead (by omega) ((hra1 .x9 (by decide)).trans ((hra0 .x9 (by decide)).trans inv.hs1)) (by decide) (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx5_3, hra3⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 3) (by decide) rfl (by omega) hpa2) hpa2 (by decide)
  have ha3_addr : a3.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (m.rhsPtr c + 8 * (c.L_acc - 1)) := by
    rw [sext12_zero, BitVec.add_zero, hx5_3, hx6_2, show rdW a1 (m.scratch_ptr + 8 * 17) = rdW st (m.scratch_ptr + 8 * 17) by unfold rdW MachineState.getMem; rw [hma1, hma0],
        inv.hptr_R, hra2 .x5 (by decide), hx5_1, hx5_0, inv.hs6, sext12_neg1, bv64_add_neg1 (by omega) (by omega), slli3_eq_mul8' (by omega), bv64_add]
  obtain ⟨a4, ra4, hpa4, hma4, hx5_4, hra4⟩ := step_ld_buf_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 4) (by decide) rfl (by omega) hpa3) hpa3 ctx.hm.rhs_buf.toRead (by omega) ha3_addr (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx27_5, hra5⟩ := step_srli_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 5) (by decide) rfl (by omega) hpa4) hpa4 (by decide)
  have hma5 : a5.mem = st.mem := hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0))))
  have ha5_27 : a5.getReg .x27 = (if getS st (m.rhsPtr c) c.L_acc < 0 then 1#64 else 0#64) := by
    rw [hx27_5, hx5_4, show rdW a3 (m.rhsPtr c + 8 * (c.L_acc - 1)) = rdW st (m.rhsPtr c + 8 * (c.L_acc - 1)) by unfold rdW MachineState.getMem; rw [hma3, hma2, hma1, hma0]]
    exact getS_msb_srli63 st (m.rhsPtr c) c.L_acc hLacc_pos
  have ha5_cs : ∀ r, IsCalleeSaved r → r ≠ .x27 → a5.getReg r = st.getReg r := fun r hcs h27 => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hra5 r h27).trans ((hra4 r hne.1).trans ((hra3 r hne.1).trans ((hra2 r hne.2).trans ((hra1 r hne.1).trans (hra0 r hne.1)))))
  have hinv_a5 : TBInv c m s0 a5 := inv.preserve ctx (MemExcept.of_mem_eq hma5 _) (fun _ h => False.elim h) (fun _ _ h => h) (fun r hr => ha5_cs r hr.toCS.1 hr.toCS.2.2.2.2.2)
  -- 95..99: if rhs < 0 then biNeg(rhs, rhs, L_acc) so getU u1 rhs L_acc = |rhs|
  have hneg1 : ∃ u1 : State, GuardedRunsLe regions image a5 u1 (9 + 11 * c.L_acc) (9 + 11 * c.L_acc) ∧
      u1.pc = pcAt (base + 100) ∧ TBInv c m s0 u1 ∧ u1.getReg .x24 = BitVec.ofNat 64 i ∧
      u1.getReg .x26 = BitVec.ofNat 64 (m.zRowPtr c i) ∧ u1.getReg .x27 = a5.getReg .x27 ∧
      MemOnlyIn st u1 (m.rhsPtr c) (m.rhsPtr c + 8 * c.L_acc) ∧
      (getU u1 (m.rhsPtr c) c.L_acc : Int) = |getS st (m.rhsPtr c) c.L_acc| := by
    by_cases hlt0 : getS st (m.rhsPtr c) c.L_acc < 0
    · have hne0 : a5.getReg .x27 ≠ a5.getReg .x0 := by rw [ha5_27, ite_eq_left hlt0, getReg_x0]; decide
      obtain ⟨n0, rn0, hpn0, hmn0, hrn0⟩ := step_beq_nt_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 6) (by decide) rfl (by omega) hpa5) hpa5 hne0
      obtain ⟨n1, rn1, hpn1, hmn1, hx10_n1, hrn1⟩ := step_ld_off (i := 17) (fetch_sub ctx.sl_divst (k := 7) (by decide) rfl (by omega) hpn0) hpn0 ctx.hm.hscr.toRead (by omega) ((hrn0 .x9).trans hinv_a5.hs1) (by decide) (by decide)
      obtain ⟨n2, rn2, hpn2, hmn2, hx11_n2, hrn2⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 8) (by decide) rfl (by omega) hpn1) hpn1 (by decide)
      obtain ⟨n3, rn3, hpn3, hmn3, hx12_n3, hrn3⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 9) (by decide) rfl (by omega) hpn2) hpn2 (by decide)
      obtain ⟨n4, rn4, hpn4, hmn4, hx1_n4, hrn4⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 10) (by decide) rfl (by omega) hpn3) hpn3 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
      have hmn4 : n4.mem = st.mem := hmn4.trans (hmn3.trans (hmn2.trans (hmn1.trans (hmn0.trans hma5))))
      obtain ⟨u1, ru1, hpu1, hru1, hmu1, hneg_u1⟩ :=
        biNeg_spec ctx.sl_neg ctx.hm.rhs_buf ctx.hm.rhs_buf.toRead (Or.inl rfl) (by omega) (ctx.ret_ok (k := 100) (by decide)) hpn4 hx1_n4
          ((hrn4 .x10 (by decide)).trans ((hrn3 .x10 (by decide)).trans ((hrn2 .x10 (by decide)).trans (hx10_n1.trans (Eq.trans (by unfold rdW MachineState.getMem; rw [hmn0]) hinv_a5.hptr_R)))))
          ((hrn4 .x11 (by decide)).trans ((hrn3 .x11 (by decide)).trans (hx11_n2.trans (hx10_n1.trans (Eq.trans (by unfold rdW MachineState.getMem; rw [hmn0]) hinv_a5.hptr_R)))))
          ((hrn4 .x12 (by decide)).trans (hx12_n3.trans ((hrn2 .x22 (by decide)).trans ((hrn1 .x22 (by decide)).trans ((hrn0 .x22).trans hinv_a5.hs6)))))
      have hu1_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u1.getReg r = a5.getReg r := fun r hcs h1 => by
        have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hru1 r hnt.1).trans ((hrn4 r h1).trans ((hrn3 r hnt.2.2.2).trans ((hrn2 r hnt.2.2.1).trans ((hrn1 r hnt.2.1).trans (hrn0 r)))))
      have hmem_u1 : MemOnlyIn st u1 (m.rhsPtr c) (m.rhsPtr c + 8 * c.L_acc) := (MemOnlyIn.of_mem_eq hmn4 _ _).trans hmu1
      have hs_u1 : getS u1 (m.rhsPtr c) c.L_acc = -getS st (m.rhsPtr c) c.L_acc := by
        have hgs_n4 : getS n4 (m.rhsPtr c) c.L_acc = getS st (m.rhsPtr c) c.L_acc := getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmn4]
        have h1 := getS_of_biNeg_exact hLacc_pos hneg_u1 (by rw [hgs_n4]; omega) (by rw [hgs_n4]; omega)
        rwa [hgs_n4] at h1
      refine ⟨u1, ((GuardedRunsLe.of_exact ((((rn0.thenDo rn1).thenDo rn2).thenDo rn3).thenDo rn4)).thenDo ru1).mono (by omega) (by omega),
        hpu1, hinv_a5.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a (m.rhsPtr c) (m.rhsPtr c + 8 * c.L_acc)) ((MemOnlyIn.of_mem_eq (hmn4.trans hma5.symm) _ _).trans hmu1) fun _ h1 h2 => ⟨h1, h2⟩)
          (fun _ ⟨h1, h2⟩ => Or.inr (by unfold TriBacksubMem.rhsPtr TriBacksubCfg.offRhs TriBacksubCfg.scratchWords at *; exact ⟨by omega, by omega⟩))
          (fun k hk ⟨h1, _⟩ => by unfold TriBacksubMem.rhsPtr TriBacksubCfg.offRhs at h1; omega) (fun r hr => hu1_cs r hr.toCS.1 hr.toCS.2.1),
        (hu1_cs .x24 (by decide) (by decide)).trans ((ha5_cs .x24 (by decide) (by decide)).trans hsi),
        (hu1_cs .x26 (by decide) (by decide)).trans ((ha5_cs .x26 (by decide) (by decide)).trans hszr),
        hu1_cs .x27 (by decide) (by decide), hmem_u1, ?_⟩
      rw [getU_eq_getS_of_nonneg u1 (m.rhsPtr c) c.L_acc hLacc_pos (by omega), hs_u1, abs_of_neg hlt0]
    · have heq0 : a5.getReg .x27 = a5.getReg .x0 := by rw [ha5_27, ite_eq_right hlt0, getReg_x0]
      obtain ⟨n0, rn0, hpn0, hmn0, hrn0⟩ := step_beq_taken_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 6) (by decide) rfl (by omega) hpa5) hpa5 heq0 (pcAt_br base (by omega) (by decide) (by decide))
      refine ⟨n0, (GuardedRunsLe.of_exact rn0).mono (by omega) (by omega), hpn0,
        hinv_a5.preserve ctx (MemExcept.of_mem_eq hmn0 _) (fun _ h => False.elim h) (fun _ _ h => h) (fun r _ => hrn0 r),
        (hrn0 .x24).trans ((ha5_cs .x24 (by decide) (by decide)).trans hsi),
        (hrn0 .x26).trans ((ha5_cs .x26 (by decide) (by decide)).trans hszr),
        hrn0 .x27, MemOnlyIn.of_mem_eq (hmn0.trans hma5) _ _, ?_⟩
      have hgu_eq : getU n0 (m.rhsPtr c) c.L_acc = getU st (m.rhsPtr c) c.L_acc :=
        getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmn0, hma5]
      rw [hgu_eq, getU_eq_getS_of_nonneg st (m.rhsPtr c) c.L_acc hLacc_pos (by omega), abs_of_nonneg (by omega)]
  obtain ⟨u1, ru1, hpu1, hinv_u1, hsi1, hszr1, hnegf1, hmem_u1, hrhs_abs⟩ := hneg1
  -- 100..108: biDivRemU(quot, rem, rhs, Z[i, i], L_acc, L_Z)
  obtain ⟨b0, rb0, hpb0, hmb0, hx10_b0, hrb0⟩ := step_ld_off (i := 18) (fetch_sub ctx.sl_divst (k := 11) (by decide) rfl (by omega) hpu1) hpu1 ctx.hm.hscr.toRead (by omega) hinv_u1.hs1 (by decide) (by decide)
  obtain ⟨b1, rb1, hpb1, hmb1, hx11_b1, hrb1⟩ := step_ld_off (i := 19) (fetch_sub ctx.sl_divst (k := 12) (by decide) rfl (by omega) hpb0) hpb0 ctx.hm.hscr.toRead (by omega) ((hrb0 .x9 (by decide)).trans hinv_u1.hs1) (by decide) (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, hx12_b2, hrb2⟩ := step_ld_off (i := 17) (fetch_sub ctx.sl_divst (k := 13) (by decide) rfl (by omega) hpb1) hpb1 ctx.hm.hscr.toRead (by omega) ((hrb1 .x9 (by decide)).trans ((hrb0 .x9 (by decide)).trans hinv_u1.hs1)) (by decide) (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx5_b3, hrb3⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 14) (by decide) rfl (by omega) hpb2) hpb2 (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx5_b4, hrb4⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 15) (by decide) rfl (by omega) hpb3) hpb3 (by decide)
  obtain ⟨b5, rb5, hpb5, hmb5, hx13_b5, hrb5⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 16) (by decide) rfl (by omega) hpb4) hpb4 (by decide)
  obtain ⟨b6, rb6, hpb6, hmb6, hx14_b6, hrb6⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 17) (by decide) rfl (by omega) hpb5) hpb5 (by decide)
  obtain ⟨b7, rb7, hpb7, hmb7, hx15_b7, hrb7⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 18) (by decide) rfl (by omega) hpb6) hpb6 (by decide)
  obtain ⟨b8, rb8, hpb8, hmb8, hx1_b8, hrb8⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 19) (by decide) rfl (by omega) hpb7) hpb7 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmb8 : b8.mem = u1.mem := hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hmb0)))))))
  have hb8_13 : b8.getReg .x13 = BitVec.ofNat 64 (m.zMatEntry c i i) := by
    have hil : i * c.L_Z < 2 ^ 40 := by have := Nat.mul_le_mul (show i ≤ 2 ^ 16 by omega) (show c.L_Z ≤ 2 ^ 20 by omega); omega
    rw [hrb8 .x13 (by decide), hrb7 .x13 (by decide), hrb6 .x13 (by decide), hx13_b5, hrb4 .x26 (by decide), hrb3 .x26 (by decide), hrb2 .x26 (by decide), hrb1 .x26 (by decide), hrb0 .x26 (by decide), hszr1,
        hx5_b4, hx5_b3, hrb2 .x24 (by decide), hrb1 .x24 (by decide), hrb0 .x24 (by decide), hsi1, hrb2 .x19 (by decide), hrb1 .x19 (by decide), hrb0 .x19 (by decide), hinv_u1.hs3,
        bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]
    congr 1; unfold TriBacksubMem.zRowPtr TriBacksubMem.zMatEntry; ring
  have hZii_u : (getU s0 (m.zMatEntry c i i) c.L_Z : Int) = getS s0 (m.zMatEntry c i i) c.L_Z :=
    getU_eq_getS_of_nonneg s0 (m.zMatEntry c i i) c.L_Z hLZ (by omega)
  have hZii_b8 : getU b8 (m.zMatEntry c i i) c.L_Z = getU s0 (m.zMatEntry c i i) c.L_Z :=
    (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb8]).trans (hinv_u1.zmat_getU ctx hi hi)
  have hZii_pos_u : 0 < getU b8 (m.zMatEntry c i i) c.L_Z := by rw [hZii_b8]; omega
  have hik_ii : (i * c.k + i) * c.L_Z + c.L_Z ≤ c.k * c.k * c.L_Z := by
    have : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi; rw [Nat.succ_mul] at this
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_Z (by omega)
  obtain ⟨u2, ru2, hpu2, hru2, hmu2, hquot2, _⟩ :=
    biDivRemU_spec ctx.sl_div ctx.hm.quot_buf ctx.hm.rem_buf ctx.hm.rhs_buf.toRead (ctx.hm.zMatEntry_buf hi hi)
      (by left; unfold TriBacksubMem.quotPtr TriBacksubMem.remPtr TriBacksubCfg.offQuot TriBacksubCfg.offRem; omega)
      (by right; unfold TriBacksubMem.quotPtr TriBacksubMem.rhsPtr TriBacksubCfg.offQuot TriBacksubCfg.offRhs; omega)
      (by rcases ctx.hm.hdisj_szm with h | h <;> dsimp only [TriBacksubMem.quotPtr, TriBacksubMem.zMatEntry, TriBacksubCfg.offQuot, TriBacksubCfg.scratchWords] at * <;> [left; right] <;> omega)
      (by right; unfold TriBacksubMem.remPtr TriBacksubMem.rhsPtr TriBacksubCfg.offRem TriBacksubCfg.offRhs; omega)
      (by rcases ctx.hm.hdisj_szm with h | h <;> dsimp only [TriBacksubMem.remPtr, TriBacksubMem.zMatEntry, TriBacksubCfg.offRem, TriBacksubCfg.scratchWords] at * <;> [left; right] <;> omega)
      hLacc_pos (by omega) hLZ (by omega) hZii_pos_u (ctx.ret_ok (k := 109) (by decide)) hpb8 hx1_b8
      ((hrb8 .x10 (by decide)).trans ((hrb7 .x10 (by decide)).trans ((hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans ((hrb1 .x10 (by decide)).trans (hx10_b0.trans hinv_u1.hptr_Q)))))))))
      (by rw [hrb8 .x11 (by decide), hrb7 .x11 (by decide), hrb6 .x11 (by decide), hrb5 .x11 (by decide), hrb4 .x11 (by decide), hrb3 .x11 (by decide), hrb2 .x11 (by decide), hx11_b1]; unfold rdW MachineState.getMem; rw [hmb0]; exact hinv_u1.hptr_M)
      (by rw [hrb8 .x12 (by decide), hrb7 .x12 (by decide), hrb6 .x12 (by decide), hrb5 .x12 (by decide), hrb4 .x12 (by decide), hrb3 .x12 (by decide), hx12_b2]; unfold rdW MachineState.getMem; rw [hmb1, hmb0]; exact hinv_u1.hptr_R)
      hb8_13
      ((hrb8 .x14 (by decide)).trans ((hrb7 .x14 (by decide)).trans (hx14_b6.trans ((hrb5 .x22 (by decide)).trans ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans ((hrb0 .x22 (by decide)).trans hinv_u1.hs6)))))))))
      ((hrb8 .x15 (by decide)).trans (hx15_b7.trans ((hrb6 .x19 (by decide)).trans ((hrb5 .x19 (by decide)).trans ((hrb4 .x19 (by decide)).trans ((hrb3 .x19 (by decide)).trans ((hrb2 .x19 (by decide)).trans ((hrb1 .x19 (by decide)).trans ((hrb0 .x19 (by decide)).trans hinv_u1.hs3)))))))))
  have hquot_abs : (getU u2 (m.quotPtr c) c.L_acc : Int) = |z_i| := by
    have hrhs_b8 : getU b8 (m.rhsPtr c) c.L_acc = getU u1 (m.rhsPtr c) c.L_acc := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb8]
    rw [hrhs_b8, hZii_b8] at hquot2
    have hmul_nat : getU u1 (m.rhsPtr c) c.L_acc = z_i.natAbs * getU s0 (m.zMatEntry c i i) c.L_Z := by
      have : (getU u1 (m.rhsPtr c) c.L_acc : Int) = (z_i.natAbs : Int) * (getU s0 (m.zMatEntry c i i) c.L_Z : Int) := by
        rw [hrhs_abs, hrhs_eq, abs_mul, abs_of_pos hZii_pos, hZii_u, Int.natCast_natAbs]; ring
      exact_mod_cast this
    rw [hquot2, hmul_nat, Nat.mul_div_cancel _ (by omega : 0 < getU s0 (m.zMatEntry c i i) c.L_Z), Int.natCast_natAbs]
  have hu2_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hcs h1 => by
    have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru2 r hcs).trans ((hrb8 r h1).trans ((hrb7 r hne.2.2.2.2.2.2).trans ((hrb6 r hne.2.2.2.2.2.1).trans ((hrb5 r hne.2.2.2.2.1).trans ((hrb4 r hne.1).trans ((hrb3 r hne.1).trans ((hrb2 r hne.2.2.2.1).trans ((hrb1 r hne.2.2.1).trans (hrb0 r hne.2.1)))))))))
  have hmem_u2 : MemOnlyIn u1 u2 (m.quotPtr c) (m.remPtr c + 8 * (c.L_Z + 1)) :=
    (MemOnlyIn.of_mem_eq hmb8 _ _).trans (fun a ha hd => hmu2.rdW_eq ha (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp only [TriBacksubMem.quotPtr, TriBacksubMem.remPtr, TriBacksubCfg.offQuot, TriBacksubCfg.offRem] at * <;> omega))
  have hinv_u2 : TBInv c m s0 u2 := hinv_u1.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a (m.quotPtr c) (m.remPtr c + 8 * (c.L_Z + 1))) hmem_u2 fun _ h1 h2 => ⟨h1, h2⟩)
    (fun _ ⟨h1, h2⟩ => Or.inr (by unfold TriBacksubMem.quotPtr TriBacksubMem.remPtr TriBacksubCfg.offQuot TriBacksubCfg.offRem TriBacksubCfg.scratchWords at *; exact ⟨by omega, by omega⟩))
    (fun k hk ⟨h1, _⟩ => by unfold TriBacksubMem.quotPtr TriBacksubCfg.offQuot at h1; omega) (fun r hr => hu2_cs r hr.toCS.1 hr.toCS.2.1)
  have hmem_tot : MemOnlyIn st u2 (m.rhsPtr c) (m.remPtr c + 8 * (c.L_Z + 1)) :=
    (hmem_u1.mono le_rfl (by unfold TriBacksubMem.rhsPtr TriBacksubMem.remPtr TriBacksubCfg.offRhs TriBacksubCfg.offRem; omega)).trans
      (hmem_u2.mono (by unfold TriBacksubMem.rhsPtr TriBacksubMem.quotPtr TriBacksubCfg.offRhs TriBacksubCfg.offQuot; omega) le_rfl)
  have hr_a := ((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5
  have hr_b := (((((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8
  have hrun := (((GuardedRunsLe.of_exact hr_a).thenDo ru1).thenDo (GuardedRunsLe.of_exact hr_b)).thenDo ru2
  exact ⟨u2, hrun.mono (by omega) (by omega), hpu2, hinv_u2,
    (hu2_cs .x24 (by decide) (by decide)).trans hsi1,
    (hu2_cs .x27 (by decide) (by decide)).trans (hnegf1.trans ha5_27),
    hmem_tot, hquot_abs⟩

/-- Exact signed division + store (`89..121 -> 40`): computes `z[i] = rhs / Z[i, i]` for exact quotient `z_i`. -/
private theorem triBacksub_div_store {regions image base c m s0 st i} {z_i : Int}
    (ctx : TBCtx regions image base c m s0) (inv : TBInv c m s0 st)
    (hi : i < c.k) (hpc : st.pc = pcAt (base + 89))
    (hsi : st.getReg .x24 = BitVec.ofNat 64 i) (hszr : st.getReg .x26 = BitVec.ofNat 64 (m.zRowPtr c i))
    (hZii_pos : 0 < getS s0 (m.zMatEntry c i i) c.L_Z)
    (hrhs_eq : getS st (m.rhsPtr c) c.L_acc = getS s0 (m.zMatEntry c i i) c.L_Z * z_i)
    (hrhs_fit : -(2 ^ (64 * c.L_acc - 1) : Int) < getS st (m.rhsPtr c) c.L_acc)
    (hz_fit : -(2 ^ (64 * c.L_z - 1) : Int) ≤ z_i ∧ z_i < (2 ^ (64 * c.L_z - 1) : Int)) :
    ∃ sf : State, GuardedRunsLe regions image st sf (triBacksubDivCyc c) (triBacksubDivCyc c) ∧
      sf.pc = pcAt (base + 40) ∧ TBInv c m s0 sf ∧ sf.getReg .x24 = BitVec.ofNat 64 i ∧
      MemExcept st sf (fun a => InRange a (m.zVecEntry c i) (m.zVecEntry c i + 8 * c.L_z) ∨
        InRange a (m.rhsPtr c) (m.scratch_ptr + 8 * c.scratchWords)) ∧
      getS sf (m.zVecEntry c i) c.L_z = z_i := by
  have hk := ctx.hc.hk_bound; have hLz := ctx.hc.hLz_pos
  have hLm_fit := ctx.hc.hLm_fit; have hLacc_b := ctx.hc.hLacc_bound
  have hLacc_pos : 0 < c.L_acc := by have := ctx.hc.hLv_pos; have := ctx.hc.hLv_le_acc; omega
  have hLz_le_acc : c.L_z ≤ c.L_acc := by unfold TriBacksubCfg.L_m at hLm_fit; omega
  have hsw : 20 < c.scratchWords := by unfold TriBacksubCfg.scratchWords; omega
  obtain ⟨u2, ru2, hpu2, hinv_u2, hsi2, hu2_27, hmem_u2, hquot_abs⟩ :=
    triBacksub_abs_div ctx inv hi hpc hsi hszr hZii_pos hrhs_eq hrhs_fit
  -- 109..113: if neg_flag != 0 then biNeg(quot, quot, L_acc) so getS u3 quot L_acc = z_i
  have hz_acc_fit : -(2 ^ (64 * c.L_acc - 1) : Int) ≤ z_i ∧ z_i < (2 ^ (64 * c.L_acc - 1) : Int) ∧ |z_i| < (2 ^ (64 * c.L_acc - 1) : Int) := by
    have hlt_pow : (2 : Int) ^ (64 * c.L_z - 1) < (2 : Int) ^ (64 * c.L_acc - 1) := by
      have : 64 * c.L_z - 1 < 64 * c.L_acc - 1 := by unfold TriBacksubCfg.L_m at hLm_fit; omega
      exact_mod_cast Nat.pow_lt_pow_right (by decide) this
    exact ⟨by omega, by omega, by rw [abs_lt]; constructor <;> omega⟩
  have hq_signed_u2 : getS u2 (m.quotPtr c) c.L_acc = |z_i| := by
    refine getS_eq_val_of_getU hLacc_pos ((Int.neg_nonpos_of_nonneg (by positivity)).trans (abs_nonneg z_i)) hz_acc_fit.2.2 ?_
    rw [hquot_abs, sub_self, Int.zero_emod]
  have hneg2 : ∃ u3 : State, GuardedRunsLe regions image u2 u3 (9 + 11 * c.L_acc) (9 + 11 * c.L_acc) ∧
      u3.pc = pcAt (base + 114) ∧ TBInv c m s0 u3 ∧ u3.getReg .x24 = BitVec.ofNat 64 i ∧
      MemOnlyIn u2 u3 (m.quotPtr c) (m.quotPtr c + 8 * c.L_acc) ∧ getS u3 (m.quotPtr c) c.L_acc = z_i := by
    by_cases hlt0 : getS st (m.rhsPtr c) c.L_acc < 0
    · have hz_neg : z_i < 0 := by rw [hrhs_eq] at hlt0; nlinarith
      have hne0 : u2.getReg .x27 ≠ u2.getReg .x0 := by rw [hu2_27, ite_eq_left hlt0, getReg_x0]; decide
      obtain ⟨m0, rm0, hpm0, hmm0, hrm0⟩ := step_beq_nt_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 20) (by decide) rfl (by omega) hpu2) hpu2 hne0
      obtain ⟨m1, rm1, hpm1, hmm1, hx10_m1, hrm1⟩ := step_ld_off (i := 18) (fetch_sub ctx.sl_divst (k := 21) (by decide) rfl (by omega) hpm0) hpm0 ctx.hm.hscr.toRead (by omega) ((hrm0 .x9).trans hinv_u2.hs1) (by decide) (by decide)
      obtain ⟨m2, rm2, hpm2, hmm2, hx11_m2, hrm2⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 22) (by decide) rfl (by omega) hpm1) hpm1 (by decide)
      obtain ⟨m3, rm3, hpm3, hmm3, hx12_m3, hrm3⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 23) (by decide) rfl (by omega) hpm2) hpm2 (by decide)
      obtain ⟨m4, rm4, hpm4, hmm4, hx1_m4, hrm4⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 24) (by decide) rfl (by omega) hpm3) hpm3 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
      have hmm4 : m4.mem = u2.mem := hmm4.trans (hmm3.trans (hmm2.trans (hmm1.trans hmm0)))
      obtain ⟨u3, ru3, hpu3, hru3, hmu3, hneg_u3⟩ :=
        biNeg_spec ctx.sl_neg ctx.hm.quot_buf ctx.hm.quot_buf.toRead (Or.inl rfl) (by omega) (ctx.ret_ok (k := 114) (by decide)) hpm4 hx1_m4
          ((hrm4 .x10 (by decide)).trans ((hrm3 .x10 (by decide)).trans ((hrm2 .x10 (by decide)).trans (hx10_m1.trans (Eq.trans (by unfold rdW MachineState.getMem; rw [hmm0]) hinv_u2.hptr_Q)))))
          ((hrm4 .x11 (by decide)).trans ((hrm3 .x11 (by decide)).trans (hx11_m2.trans (hx10_m1.trans (Eq.trans (by unfold rdW MachineState.getMem; rw [hmm0]) hinv_u2.hptr_Q)))))
          ((hrm4 .x12 (by decide)).trans (hx12_m3.trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans ((hrm0 .x22).trans hinv_u2.hs6)))))
      have hu3_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u3.getReg r = u2.getReg r := fun r hcs h1 => by
        have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hru3 r hnt.1).trans ((hrm4 r h1).trans ((hrm3 r hnt.2.2.2).trans ((hrm2 r hnt.2.2.1).trans ((hrm1 r hnt.2.1).trans (hrm0 r)))))
      have hmem_u3 : MemOnlyIn u2 u3 (m.quotPtr c) (m.quotPtr c + 8 * c.L_acc) := (MemOnlyIn.of_mem_eq hmm4 _ _).trans hmu3
      have hgs_m4 : getS m4 (m.quotPtr c) c.L_acc = |z_i| := (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmm4]).trans hq_signed_u2
      have hgs_u3 : getS u3 (m.quotPtr c) c.L_acc = z_i := by
        have h1 := getS_of_biNeg_exact hLacc_pos hneg_u3 (by rw [hgs_m4, abs_of_neg hz_neg, neg_neg]; exact hz_acc_fit.1) (by rw [hgs_m4, abs_of_neg hz_neg, neg_neg]; exact hz_acc_fit.2.1)
        rwa [hgs_m4, abs_of_neg hz_neg, neg_neg] at h1
      refine ⟨u3, ((GuardedRunsLe.of_exact ((((rm0.thenDo rm1).thenDo rm2).thenDo rm3).thenDo rm4)).thenDo ru3).mono (by omega) (by omega),
        hpu3, hinv_u2.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a (m.quotPtr c) (m.quotPtr c + 8 * c.L_acc)) hmem_u3 fun _ h1 h2 => ⟨h1, h2⟩)
          (fun _ ⟨h1, h2⟩ => Or.inr (by unfold TriBacksubMem.quotPtr TriBacksubCfg.offQuot TriBacksubCfg.scratchWords at *; exact ⟨by omega, by omega⟩))
          (fun k hk ⟨h1, _⟩ => by unfold TriBacksubMem.quotPtr TriBacksubCfg.offQuot at h1; omega) (fun r hr => hu3_cs r hr.toCS.1 hr.toCS.2.1),
        (hu3_cs .x24 (by decide) (by decide)).trans hsi2, hmem_u3, hgs_u3⟩
    · have hz_nn : 0 ≤ z_i := by rw [hrhs_eq] at hlt0; nlinarith
      have heq0 : u2.getReg .x27 = u2.getReg .x0 := by rw [hu2_27, ite_eq_right hlt0, getReg_x0]
      obtain ⟨m0, rm0, hpm0, hmm0, hrm0⟩ := step_beq_taken_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 20) (by decide) rfl (by omega) hpu2) hpu2 heq0 (pcAt_br base (by omega) (by decide) (by decide))
      refine ⟨m0, (GuardedRunsLe.of_exact rm0).mono (by omega) (by omega), hpm0,
        hinv_u2.preserve ctx (MemExcept.of_mem_eq hmm0 _) (fun _ h => False.elim h) (fun _ _ h => h) (fun r _ => hrm0 r),
        (hrm0 .x24).trans hsi2, MemOnlyIn.of_mem_eq hmm0 _ _, ?_⟩
      rw [(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmm0]).trans hq_signed_u2, abs_of_nonneg hz_nn]
  obtain ⟨u3, ru3, hpu3, hinv_u3, hsi3, hmem_u3, hq_u3⟩ := hneg2
  -- 114..121: biCopy(z[i], quot, L_z), j 40
  obtain ⟨d0, rd0, hpd0, hmd0, hx5_d0, hrd0⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 25) (by decide) rfl (by omega) hpu3) hpu3 (by decide)
  obtain ⟨d1, rd1, hpd1, hmd1, hx5_d1, hrd1⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 26) (by decide) rfl (by omega) hpd0) hpd0 (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, hx6_d2, hrd2⟩ := step_ld_off (i := 8) (fetch_sub ctx.sl_divst (k := 27) (by decide) rfl (by omega) hpd1) hpd1 ctx.hm.hdesc (by decide) ((hrd1 .x8 (by decide)).trans ((hrd0 .x8 (by decide)).trans hinv_u3.hs0)) (by decide) (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, hx10_d3, hrd3⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 28) (by decide) rfl (by omega) hpd2) hpd2 (by decide)
  obtain ⟨d4, rd4, hpd4, hmd4, hx11_d4, hrd4⟩ := step_ld_off (i := 18) (fetch_sub ctx.sl_divst (k := 29) (by decide) rfl (by omega) hpd3) hpd3 ctx.hm.hscr.toRead (by omega) ((hrd3 .x9 (by decide)).trans ((hrd2 .x9 (by decide)).trans ((hrd1 .x9 (by decide)).trans ((hrd0 .x9 (by decide)).trans hinv_u3.hs1)))) (by decide) (by decide)
  obtain ⟨d5, rd5, hpd5, hmd5, hx12_d5, hrd5⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 30) (by decide) rfl (by omega) hpd4) hpd4 (by decide)
  obtain ⟨d6, rd6, hpd6, hmd6, hx1_d6, hrd6⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 31) (by decide) rfl (by omega) hpd5) hpd5 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmd6 : d6.mem = u3.mem := hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans hmd0)))))
  have hd6_10 : d6.getReg .x10 = BitVec.ofNat 64 (m.zVecEntry c i) := by
    have hil : i * c.L_z < 2 ^ 40 := by have := Nat.mul_le_mul (show i ≤ 2 ^ 16 by omega) (show c.L_z ≤ 2 ^ 20 by omega); omega
    rw [hrd6 .x10 (by decide), hrd5 .x10 (by decide), hrd4 .x10 (by decide), hx10_d3, hx6_d2,
        show rdW d1 (m.desc_ptr + 8 * 8) = rdW u3 (m.desc_ptr + 8 * 8) by unfold rdW MachineState.getMem; rw [hmd1, hmd0],
        (hinv_u3.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.2.1, hrd2 .x5 (by decide), hx5_d1, hx5_d0, hsi3, hinv_u3.hs5,
        bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]; rfl
  obtain ⟨u4, ru4, hpu4, hru4, hmu4, hcopy4⟩ :=
    biCopy_spec ctx.sl_copy (ctx.hm.zVecEntry_buf hi) (BufOk.prefix ctx.hm.quot_buf.toRead hLz_le_acc)
      (by right; have : (i + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hi; rw [Nat.succ_mul] at this
          rcases ctx.hm.hdisj_zscr with h | h <;> dsimp only [TriBacksubMem.zVecEntry, TriBacksubMem.quotPtr, TriBacksubCfg.offQuot, TriBacksubCfg.scratchWords] at * <;> [left; right] <;> omega)
      (by omega) (ctx.ret_ok (k := 121) (by decide)) hpd6 hx1_d6 hd6_10
      (by rw [hrd6 .x11 (by decide), hrd5 .x11 (by decide), hx11_d4]; unfold rdW MachineState.getMem; rw [hmd3, hmd2, hmd1, hmd0]; exact hinv_u3.hptr_Q)
      ((hrd6 .x12 (by decide)).trans (hx12_d5.trans ((hrd4 .x21 (by decide)).trans ((hrd3 .x21 (by decide)).trans ((hrd2 .x21 (by decide)).trans ((hrd1 .x21 (by decide)).trans ((hrd0 .x21 (by decide)).trans hinv_u3.hs5)))))))
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_divst (k := 32) (by decide) rfl (by omega) hpu4) hpu4 (pcAt_jl base (by omega) (by decide) (by decide))
  have hmem_u4 : MemOnlyIn u3 sf (m.zVecEntry c i) (m.zVecEntry c i + 8 * c.L_z) := ((MemOnlyIn.of_mem_eq hmd6 _ _).trans hmu4).trans (MemOnlyIn.of_mem_eq hmf _ _)
  have hu4_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = u3.getReg r := fun r hcs h1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrf r).trans ((hru4 r hnt.1).trans ((hrd6 r h1).trans ((hrd5 r hnt.2.2.2).trans ((hrd4 r hnt.2.2.1).trans ((hrd3 r hnt.2.1).trans ((hrd2 r hnt.1.2.1).trans ((hrd1 r hnt.1.1).trans (hrd0 r hnt.1.1))))))))
  have hinv_sf : TBInv c m s0 sf := hinv_u3.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a (m.zVecEntry c i) (m.zVecEntry c i + 8 * c.L_z)) hmem_u4 fun _ h1 h2 => ⟨h1, h2⟩)
    (fun _ ⟨h1, h2⟩ => Or.inl (by have : (i + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hi; rw [Nat.succ_mul] at this; unfold TriBacksubMem.zVecEntry at *; exact ⟨by omega, by omega⟩))
    (fun k hk ⟨h1, h2⟩ => by have : (i + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hi; rw [Nat.succ_mul] at this
                             rcases ctx.hm.hdisj_zscr with h | h <;> unfold TriBacksubMem.zVecEntry at * <;> omega)
    (fun r hr => hu4_cs r hr.toCS.1 hr.toCS.2.1)
  have hzi_sf : getS sf (m.zVecEntry c i) c.L_z = z_i := by
    have hcopy_sf : ∀ w < c.L_z, rdW sf (m.zVecEntry c i + 8 * w) = rdW u3 (m.quotPtr c + 8 * w) := fun w hw => by
      calc rdW sf (m.zVecEntry c i + 8 * w) = rdW u4 (m.zVecEntry c i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmf]
        _ = rdW d6 (m.quotPtr c + 8 * w) := hcopy4 w hw
        _ = rdW u3 (m.quotPtr c + 8 * w) := by unfold rdW MachineState.getMem; rw [hmd6]
    rw [getS_trunc_exact hLz hLz_le_acc hcopy_sf (by rw [hq_u3]; exact hz_fit.1) (by rw [hq_u3]; exact hz_fit.2), hq_u3]
  have hmem_scr : MemOnlyIn st u3 (m.rhsPtr c) (m.scratch_ptr + 8 * c.scratchWords) :=
    (hmem_u2.mono le_rfl (by unfold TriBacksubMem.remPtr TriBacksubCfg.offRem TriBacksubCfg.scratchWords; omega)).trans
      (hmem_u3.mono (by unfold TriBacksubMem.rhsPtr TriBacksubMem.quotPtr TriBacksubCfg.offRhs TriBacksubCfg.offQuot; omega) (by unfold TriBacksubMem.quotPtr TriBacksubCfg.offQuot TriBacksubCfg.scratchWords; omega))
  have hr_d := (((((rd0.thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6
  have hrun := (((ru2.thenDo ru3).thenDo (GuardedRunsLe.of_exact hr_d)).thenDo ru4).thenDo (GuardedRunsLe.of_exact rsf)
  exact ⟨sf, hrun.mono (by unfold triBacksubDivCyc; omega) (by unfold triBacksubDivCyc; omega), hpf, hinv_sf,
    (hu4_cs .x24 (by decide) (by decide)).trans hsi3,
    (MemExcept.of_memOnlyIn hmem_scr fun _ h1 h2 => Or.inr ⟨h1, h2⟩).trans (MemExcept.of_memOnlyIn hmem_u4 fun _ h1 h2 => Or.inl ⟨h1, h2⟩),
    hzi_sf⟩

/-- Complete countdown row step (`40..121 -> 40`): solves `z[i]` given `z[i+1..k-1]`. -/
private theorem triBacksub_row_step {regions image base c m s0 st i} {z_ex : Nat → Int}
    (ctx : TBCtx regions image base c m s0) (inv : TBInv c m s0 st)
    (hi : i < c.k) (hpc : st.pc = pcAt (base + 40)) (hsi : st.getReg .x24 = BitVec.ofNat 64 (i + 1))
    (hknown : ∀ j, i + 1 ≤ j → j < c.k → getS st (m.zVecEntry c j) c.L_z = z_ex j)
    (hZii_pos : 0 < getS s0 (m.zMatEntry c i i) c.L_Z)
    (hsol : getS s0 (m.vEntry c i) c.L_v = ∑ j ∈ Finset.Ico i c.k, getS s0 (m.zMatEntry c i j) c.L_Z * z_ex j)
    (hfit_rhs : ∀ m' ≤ c.k - (i + 1),
      let rem := getS s0 (m.vEntry c i) c.L_v - ∑ t ∈ Finset.range m', getS s0 (m.zMatEntry c i (i + 1 + t)) c.L_Z * z_ex (i + 1 + t);
      -(2 ^ (64 * c.L_acc - 1) : Int) < rem ∧ rem < (2 ^ (64 * c.L_acc - 1) : Int))
    (hz_fit : -(2 ^ (64 * c.L_z - 1) : Int) ≤ z_ex i ∧ z_ex i < (2 ^ (64 * c.L_z - 1) : Int)) :
    ∃ sf : State, GuardedRunsLe regions image st sf (triBacksubRowCyc c) (triBacksubRowCyc c) ∧
      sf.pc = pcAt (base + 40) ∧ TBInv c m s0 sf ∧ sf.getReg .x24 = BitVec.ofNat 64 i ∧
      MemExcept st sf (fun a => InRange a (m.zVecEntry c i) (m.zVecEntry c i + 8 * c.L_z) ∨
        InRange a m.tmpAPtr (m.scratch_ptr + 8 * c.scratchWords)) ∧
      getS sf (m.zVecEntry c i) c.L_z = z_ex i := by
  have hk := ctx.hc.hk_bound; have hLv := ctx.hc.hLv_pos; have hLv_acc := ctx.hc.hLv_le_acc
  have hLacc_b := ctx.hc.hLacc_bound; have hsw : 20 < c.scratchWords := by unfold TriBacksubCfg.scratchWords; omega
  have hne0 : st.getReg .x24 ≠ st.getReg .x0 := by
    rw [hsi, getReg_x0]; intro h; have := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega), BitVec.toNat_zero] at this; omega
  -- 40..55: i--, Z[i, 0], biSignExt(rhs, v[i], L_v, L_acc), j = i + 1
  obtain ⟨a0, ra0, hpa0, hma0, hra0⟩ := step_beq_nt_ex (regions := regions) (fetch_sub ctx.sl_out (k := 0) (by decide) rfl (by omega) hpc) hpc hne0
  obtain ⟨a1, ra1, hpa1, hma1, hx24_1, hra1⟩ := step_addi_ex (regions := regions) (fetch_sub ctx.sl_out (k := 1) (by decide) rfl (by omega) hpa0) hpa0 (by decide)
  have ha1_24 : a1.getReg .x24 = BitVec.ofNat 64 i := by rw [hx24_1, hra0 .x24, hsi, sext12_neg1, bv64_add_neg1 (by omega) (by omega)]; simp only [Nat.add_sub_cancel]
  obtain ⟨a2, ra2, hpa2, hma2, hx5_2, hra2⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_out (k := 2) (by decide) rfl (by omega) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx5_3, hra3⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_out (k := 3) (by decide) rfl (by omega) hpa2) hpa2 (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx5_4, hra4⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_out (k := 4) (by decide) rfl (by omega) hpa3) hpa3 (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx6_5, hra5⟩ := step_ld_off (i := 6) (fetch_sub ctx.sl_out (k := 5) (by decide) rfl (by omega) hpa4) hpa4 ctx.hm.hdesc (by decide) ((hra4 .x8 (by decide)).trans ((hra3 .x8 (by decide)).trans ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans ((hra0 .x8).trans inv.hs0))))) (by decide) (by decide)
  obtain ⟨a6, ra6, hpa6, hma6, hx26_6, hra6⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_out (k := 6) (by decide) rfl (by omega) hpa5) hpa5 (by decide)
  obtain ⟨a7, ra7, hpa7, hma7, hx10_7, hra7⟩ := step_ld_off (i := 17) (fetch_sub ctx.sl_out (k := 7) (by decide) rfl (by omega) hpa6) hpa6 ctx.hm.hscr.toRead (by omega) ((hra6 .x9 (by decide)).trans ((hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans ((hra0 .x9).trans inv.hs1))))))) (by decide) (by decide)
  obtain ⟨a8, ra8, hpa8, hma8, hx5_8, hra8⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_out (k := 8) (by decide) rfl (by omega) hpa7) hpa7 (by decide)
  obtain ⟨a9, ra9, hpa9, hma9, hx5_9, hra9⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_out (k := 9) (by decide) rfl (by omega) hpa8) hpa8 (by decide)
  obtain ⟨a10, ra10, hpa10, hma10, hx6_10, hra10⟩ := step_ld_off (i := 7) (fetch_sub ctx.sl_out (k := 10) (by decide) rfl (by omega) hpa9) hpa9 ctx.hm.hdesc (by decide) ((hra9 .x8 (by decide)).trans ((hra8 .x8 (by decide)).trans ((hra7 .x8 (by decide)).trans ((hra6 .x8 (by decide)).trans ((hra5 .x8 (by decide)).trans ((hra4 .x8 (by decide)).trans ((hra3 .x8 (by decide)).trans ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans ((hra0 .x8).trans inv.hs0)))))))))) (by decide) (by decide)
  obtain ⟨a11, ra11, hpa11, hma11, hx11_11, hra11⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_out (k := 11) (by decide) rfl (by omega) hpa10) hpa10 (by decide)
  obtain ⟨a12, ra12, hpa12, hma12, hx12_12, hra12⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_out (k := 12) (by decide) rfl (by omega) hpa11) hpa11 (by decide)
  obtain ⟨a13, ra13, hpa13, hma13, hx13_13, hra13⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_out (k := 13) (by decide) rfl (by omega) hpa12) hpa12 (by decide)
  obtain ⟨a14, ra14, hpa14, hma14, hx1_14, hra14⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_out (k := 14) (by decide) rfl (by omega) hpa13) hpa13 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hma14 : a14.mem = st.mem := hma14.trans (hma13.trans (hma12.trans (hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0)))))))))))))
  have ha6_26 : a6.getReg .x26 = BitVec.ofNat 64 (m.zRowPtr c i) := by
    have hik : i * c.k < 2 ^ 33 := by have := Nat.mul_le_mul (show i ≤ 2 ^ 16 by omega) (show c.k ≤ 2 ^ 16 by omega); omega
    have hikl : i * c.k * c.L_Z < 2 ^ 54 := by have := Nat.mul_le_mul (show i * c.k ≤ 2 ^ 33 by omega) (show c.L_Z ≤ 2 ^ 20 by have := ctx.hc.hLm_fit; unfold TriBacksubCfg.L_m at this; omega); omega
    rw [hx26_6, hx6_5, show rdW a4 (m.desc_ptr + 8 * 6) = rdW st (m.desc_ptr + 8 * 6) by unfold rdW MachineState.getMem; rw [hma4, hma3, hma2, hma1, hma0],
        (inv.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.2.2.1, hra5 .x5 (by decide), hx5_4, hx5_3, hx5_2, ha1_24,
        hra1 .x18 (by decide), hra0 .x18, inv.hs2, hra2 .x19 (by decide), hra1 .x19 (by decide), hra0 .x19, inv.hs3,
        bv64_mul_nat, bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]; rfl
  have ha14_11 : a14.getReg .x11 = BitVec.ofNat 64 (m.vEntry c i) := by
    have hil : i * c.L_v < 2 ^ 40 := by have := Nat.mul_le_mul (show i ≤ 2 ^ 16 by omega) (show c.L_v ≤ 2 ^ 20 by omega); omega
    rw [hra14 .x11 (by decide), hra13 .x11 (by decide), hra12 .x11 (by decide), hx11_11, hx6_10,
        show rdW a9 (m.desc_ptr + 8 * 7) = rdW st (m.desc_ptr + 8 * 7) by unfold rdW MachineState.getMem; rw [hma9, hma8, hma7, hma6, hma5, hma4, hma3, hma2, hma1, hma0],
        (inv.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.1, hra10 .x5 (by decide), hx5_9, hx5_8,
        hra7 .x24 (by decide), hra6 .x24 (by decide), hra5 .x24 (by decide), hra4 .x24 (by decide), hra3 .x24 (by decide), hra2 .x24 (by decide), ha1_24,
        hra7 .x20 (by decide), hra6 .x20 (by decide), hra5 .x20 (by decide), hra4 .x20 (by decide), hra3 .x20 (by decide), hra2 .x20 (by decide), hra1 .x20 (by decide), hra0 .x20, inv.hs4,
        bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]; rfl
  obtain ⟨u0, ru0, hpu0, hru0, hmu0, hsext0⟩ :=
    biSignExt_spec ctx.sl_sext ctx.hm.rhs_buf (ctx.hm.vEntry_buf hi)
      (by right; have : (i + 1) * c.L_v ≤ c.k * c.L_v := Nat.mul_le_mul_right c.L_v hi; rw [Nat.succ_mul] at this
          rcases ctx.hm.hdisj_sv with h | h <;> dsimp only [TriBacksubMem.rhsPtr, TriBacksubMem.vEntry, TriBacksubCfg.offRhs, TriBacksubCfg.scratchWords] at * <;> [left; right] <;> omega)
      hLv hLv_acc (by omega) (ctx.ret_ok (k := 55) (by decide)) hpa14 hx1_14
      (by rw [hra14 .x10 (by decide), hra13 .x10 (by decide), hra12 .x10 (by decide), hra11 .x10 (by decide), hra10 .x10 (by decide), hra9 .x10 (by decide), hra8 .x10 (by decide), hx10_7]; unfold rdW MachineState.getMem; rw [hma6, hma5, hma4, hma3, hma2, hma1, hma0]; exact inv.hptr_R)
      ha14_11
      ((hra14 .x12 (by decide)).trans ((hra13 .x12 (by decide)).trans (hx12_12.trans ((hra11 .x20 (by decide)).trans ((hra10 .x20 (by decide)).trans ((hra9 .x20 (by decide)).trans ((hra8 .x20 (by decide)).trans ((hra7 .x20 (by decide)).trans ((hra6 .x20 (by decide)).trans ((hra5 .x20 (by decide)).trans ((hra4 .x20 (by decide)).trans ((hra3 .x20 (by decide)).trans ((hra2 .x20 (by decide)).trans ((hra1 .x20 (by decide)).trans ((hra0 .x20).trans inv.hs4)))))))))))))))
      ((hra14 .x13 (by decide)).trans (hx13_13.trans ((hra12 .x22 (by decide)).trans ((hra11 .x22 (by decide)).trans ((hra10 .x22 (by decide)).trans ((hra9 .x22 (by decide)).trans ((hra8 .x22 (by decide)).trans ((hra7 .x22 (by decide)).trans ((hra6 .x22 (by decide)).trans ((hra5 .x22 (by decide)).trans ((hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans ((hra0 .x22).trans inv.hs6)))))))))))))))
  rw [(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hma14]).trans (inv.v_getS ctx hi)] at hsext0
  have ha14_24 : a14.getReg .x24 = BitVec.ofNat 64 i := (hra14 .x24 (by decide)).trans ((hra13 .x24 (by decide)).trans ((hra12 .x24 (by decide)).trans ((hra11 .x24 (by decide)).trans ((hra10 .x24 (by decide)).trans ((hra9 .x24 (by decide)).trans ((hra8 .x24 (by decide)).trans ((hra7 .x24 (by decide)).trans ((hra6 .x24 (by decide)).trans ((hra5 .x24 (by decide)).trans ((hra4 .x24 (by decide)).trans ((hra3 .x24 (by decide)).trans ((hra2 .x24 (by decide)).trans ha1_24))))))))))))
  have ha14_26 : a14.getReg .x26 = BitVec.ofNat 64 (m.zRowPtr c i) := (hra14 .x26 (by decide)).trans ((hra13 .x26 (by decide)).trans ((hra12 .x26 (by decide)).trans ((hra11 .x26 (by decide)).trans ((hra10 .x26 (by decide)).trans ((hra9 .x26 (by decide)).trans ((hra8 .x26 (by decide)).trans ((hra7 .x26 (by decide)).trans ha6_26)))))))
  obtain ⟨p0, rp0, hpp0, hmp0, hx25_0, hrp0⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_out (k := 15) (by decide) rfl (by omega) hpu0) hpu0 (by decide) ((hru0 .x24 (by decide)).trans ha14_24) (by decide)
  have hmem_p0 : MemOnlyIn st p0 (m.rhsPtr c) (m.rhsPtr c + 8 * c.L_acc) := ((MemOnlyIn.of_mem_eq hma14 _ _).trans hmu0).trans (MemOnlyIn.of_mem_eq hmp0 _ _)
  have hinv_p0 : TBInv c m s0 p0 := inv.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a (m.rhsPtr c) (m.rhsPtr c + 8 * c.L_acc)) hmem_p0 fun _ h1 h2 => ⟨h1, h2⟩)
    (fun _ ⟨h1, h2⟩ => Or.inr (by unfold TriBacksubMem.rhsPtr TriBacksubCfg.offRhs TriBacksubCfg.scratchWords at *; exact ⟨by omega, by omega⟩))
    (fun k hk ⟨h1, _⟩ => by unfold TriBacksubMem.rhsPtr TriBacksubCfg.offRhs at h1; omega)
    (fun r hr => (hrp0 r hr.toCS.2.2.2.1).trans ((hru0 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
      ((hra14 r hr.toCS.2.1).trans ((hra13 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        ((hra12 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans ((hra11 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          ((hra10 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans ((hra9 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
            ((hra8 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans ((hra7 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
              ((hra6 r hr.toCS.2.2.2.2.1).trans ((hra5 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
                ((hra4 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans ((hra3 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
                  ((hra2 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans ((hra1 r hr.toCS.2.2.1).trans (hra0 r)))))))))))))))))
  -- Inner loop over t = 0 .. k - (i + 1)
  let IInv : Nat → State → Prop := fun t u =>
    u.pc = pcAt (base + 56) ∧ TBInv c m s0 u ∧ u.getReg .x24 = BitVec.ofNat 64 i ∧
    u.getReg .x25 = BitVec.ofNat 64 (i + 1 + t) ∧ u.getReg .x26 = BitVec.ofNat 64 (m.zRowPtr c i) ∧
    (∀ j, i + 1 ≤ j → j < c.k → getS u (m.zVecEntry c j) c.L_z = z_ex j) ∧
    getS u (m.rhsPtr c) c.L_acc = getS s0 (m.vEntry c i) c.L_v - ∑ l ∈ Finset.range t, getS s0 (m.zMatEntry c i (i + 1 + l)) c.L_Z * z_ex (i + 1 + l)
  have hinner : ∀ t u, t < c.k - (i + 1) → IInv t u →
      ∃ u', GuardedRunsLe regions image u u' (triBacksubInnerCyc c) (triBacksubInnerCyc c) ∧
        MemOnlyIn u u' m.tmpAPtr (m.quotPtr c) ∧ IInv (t + 1) u' := by
    intro t u ht ⟨hp_t, hinv_t, hi_t, hj_t, hzr_t, hkn_t, hrhs_t⟩
    have hj_lt : i + 1 + t < c.k := by omega
    have hkn_cur : getS u (m.zVecEntry c (i + 1 + t)) c.L_z = z_ex (i + 1 + t) := hkn_t _ (by omega) hj_lt
    have hfit_t : -(2 ^ (64 * c.L_acc - 1) : Int) ≤ getS u (m.rhsPtr c) c.L_acc - getS s0 (m.zMatEntry c i (i + 1 + t)) c.L_Z * getS u (m.zVecEntry c (i + 1 + t)) c.L_z ∧
        getS u (m.rhsPtr c) c.L_acc - getS s0 (m.zMatEntry c i (i + 1 + t)) c.L_Z * getS u (m.zVecEntry c (i + 1 + t)) c.L_z < (2 ^ (64 * c.L_acc - 1) : Int) := by
      have hf := hfit_rhs (t + 1) (by omega); dsimp only at hf
      rw [Finset.sum_range_succ] at hf; rw [hrhs_t, hkn_cur]; exact ⟨by omega, by omega⟩
    obtain ⟨u', ru', hp', hinv', hi', hj', hzr', hmem', hrhs'⟩ := triBacksub_inner_step ctx hinv_t hi hj_lt hp_t hi_t hj_t hzr_t hfit_t
    refine ⟨u', ru', hmem', hp', hinv', hi', hj', hzr', fun j hj1 hj2 => ?_, ?_⟩
    · exact (getS_congr_ptr fun w hw => hmem'.rdW_eq (by have := (ctx.hm.zVecEntry_buf hj2).lt_pow64; omega) (by
        have : (j + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hj2; rw [Nat.succ_mul] at this
        rcases ctx.hm.hdisj_zscr with h | h <;> dsimp only [TriBacksubMem.zVecEntry, TriBacksubMem.tmpAPtr, TriBacksubMem.quotPtr, TriBacksubCfg.offQuot, TriBacksubCfg.scratchWords] at * <;> [left; right] <;> omega)).trans (hkn_t j hj1 hj2)
    · rw [hrhs', hrhs_t, hkn_cur, Finset.sum_range_succ]; ring
  have hkn_p0 : ∀ j, i + 1 ≤ j → j < c.k → getS p0 (m.zVecEntry c j) c.L_z = z_ex j := fun j hj1 hj2 =>
    (getS_congr_ptr fun w hw => hmem_p0.rdW_eq (by have := (ctx.hm.zVecEntry_buf hj2).lt_pow64; omega) (by
      have : (j + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hj2; rw [Nat.succ_mul] at this
      rcases ctx.hm.hdisj_zscr with h | h <;> dsimp only [TriBacksubMem.zVecEntry, TriBacksubMem.rhsPtr, TriBacksubCfg.offRhs, TriBacksubCfg.scratchWords] at * <;> [left; right] <;> omega)).trans (hknown j hj1 hj2)
  obtain ⟨p1, rloop, hmloop, hpp1, hinv1, hi1, hj1, hzr1, _, hrhs1⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b m.tmpAPtr (m.quotPtr c))
      (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) (c.k - (i + 1)) hinner
      ⟨hpp0, hinv_p0, (hrp0 .x24 (by decide)).trans ((hru0 .x24 (by decide)).trans ha14_24),
       by rw [hx25_0, Nat.add_zero], (hrp0 .x26 (by decide)).trans ((hru0 .x26 (by decide)).trans ha14_26),
       hkn_p0, by rw [Finset.sum_range_zero, sub_zero]; exact (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmp0]).trans hsext0⟩
  have hge_k : (p1.getReg .x18).toNat ≤ (p1.getReg .x25).toNat := by rw [hj1, hinv1.hs2, show i + 1 + (c.k - (i + 1)) = c.k by omega, bv64_toNat_eq (by omega)]
  obtain ⟨e0, re0, hpe0, hme0, hre0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_inn (k := 0) (by decide) rfl (by omega) hpp1) hpp1 hge_k (pcAt_br base (by omega) (by decide) (by decide))
  have hinv_e0 : TBInv c m s0 e0 := hinv1.preserve ctx (MemExcept.of_mem_eq hme0 _) (fun _ h => False.elim h) (fun _ _ h => h) (fun r _ => hre0 r)
  have hsum_ico : ∑ j ∈ Finset.Ico i c.k, getS s0 (m.zMatEntry c i j) c.L_Z * z_ex j =
      getS s0 (m.zMatEntry c i i) c.L_Z * z_ex i + ∑ l ∈ Finset.range (c.k - (i + 1)), getS s0 (m.zMatEntry c i (i + 1 + l)) c.L_Z * z_ex (i + 1 + l) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hi]
    congr 1; rw [Finset.sum_Ico_eq_sum_range]
  have hrhs_e0 : getS e0 (m.rhsPtr c) c.L_acc = getS s0 (m.zMatEntry c i i) c.L_Z * z_ex i := by
    rw [(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hme0]).trans hrhs1, hsol, hsum_ico]; ring
  have hrhs_e0_fit : -(2 ^ (64 * c.L_acc - 1) : Int) < getS e0 (m.rhsPtr c) c.L_acc := by
    rw [(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hme0]).trans hrhs1]; exact (hfit_rhs (c.k - (i + 1)) le_rfl).1
  obtain ⟨sf, rdiv, hpf, hinv_sf, hsi_f, hmem_div, hzi_f⟩ :=
    triBacksub_div_store ctx hinv_e0 hi hpe0 ((hre0 .x24).trans hi1) ((hre0 .x26).trans hzr1) hZii_pos hrhs_e0 hrhs_e0_fit hz_fit
  have hmem_pre : MemOnlyIn st e0 m.tmpAPtr (m.scratch_ptr + 8 * c.scratchWords) :=
    ((hmem_p0.mono (by unfold TriBacksubMem.tmpAPtr TriBacksubMem.rhsPtr TriBacksubCfg.offRhs; omega) (by unfold TriBacksubMem.rhsPtr TriBacksubCfg.offRhs TriBacksubCfg.scratchWords; omega)).trans
      (hmloop.mono le_rfl (by unfold TriBacksubMem.quotPtr TriBacksubCfg.offQuot TriBacksubCfg.scratchWords; omega))).trans (MemOnlyIn.of_mem_eq hme0 _ _)
  have hloop_le : (c.k - (i + 1)) * triBacksubInnerCyc c ≤ c.k * triBacksubInnerCyc c := Nat.mul_le_mul_right _ (by omega)
  have hr_a := (((((((((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13).thenDo ra14
  have hrun := (((((GuardedRunsLe.of_exact hr_a).thenDo ru0).thenDo (GuardedRunsLe.of_exact rp0)).thenDo rloop).thenDo (GuardedRunsLe.of_exact re0)).thenDo rdiv
  exact ⟨sf, hrun.mono (by unfold triBacksubRowCyc; omega) (by unfold triBacksubRowCyc; omega), hpf, hinv_sf, hsi_f,
    (MemExcept.of_memOnlyIn hmem_pre fun _ h1 h2 => Or.inr ⟨h1, h2⟩).trans
      (hmem_div.mono fun _ h => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · right; unfold TriBacksubMem.tmpAPtr TriBacksubMem.rhsPtr TriBacksubCfg.offRhs at *; exact ⟨by omega, h2⟩),
    hzi_f⟩

/-- **Master Relocatable Spec for `triBacksubCode` (376 instrs):**
Solves `Z *ᵥ z_ex = v` exactly by upper-triangular signed integer back-substitution (`i = k-1 .. 0`),
recovering `∀ i < k, getS sf (m.zVecEntry c i) c.L_z = z_ex i`, preserving ALL `IsCalleeSaved`
and modifying ONLY `z_vec_ptr` and `scratch_ptr`! -/
theorem triBacksub_spec {regions : MemoryRegions} {image : Image}
    {base ret : Nat} {c : TriBacksubCfg} {m : TriBacksubMem} {s0 : State} {z_ex : Nat → Int}
    (hslice : SliceAt image base triBacksubCode) (hc : c.Valid) (hm : m.Ok regions image c)
    (hdesc : m.DescMatches c s0) (hbase : 0x1000 + 4 * (base + triBacksubCode.length) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hZii_pos : ∀ i < c.k, 0 < getS s0 (m.zMatEntry c i i) c.L_Z)
    (hsol : ∀ i < c.k, getS s0 (m.vEntry c i) c.L_v = ∑ j ∈ Finset.Ico i c.k, getS s0 (m.zMatEntry c i j) c.L_Z * z_ex j)
    (hfit_rhs : ∀ i < c.k, ∀ m' ≤ c.k - (i + 1),
      let rem := getS s0 (m.vEntry c i) c.L_v - ∑ t ∈ Finset.range m', getS s0 (m.zMatEntry c i (i + 1 + t)) c.L_Z * z_ex (i + 1 + t);
      -(2 ^ (64 * c.L_acc - 1) : Int) < rem ∧ rem < (2 ^ (64 * c.L_acc - 1) : Int))
    (hz_fit : ∀ i < c.k, -(2 ^ (64 * c.L_z - 1) : Int) ≤ z_ex i ∧ z_ex i < (2 ^ (64 * c.L_z - 1) : Int)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (triBacksubTotalCyc c) (triBacksubTotalCyc c) ∧
      sf.pc = pcAt ret ∧ (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      (∀ i < c.k, getS sf (m.zVecEntry c i) c.L_z = z_ex i) := by
  have ctx : TBCtx regions image base c m s0 := ⟨hslice, hc, hm, hdesc, by rw [triBacksubCode_length] at hbase; exact hbase⟩
  have hsw : 20 ≤ c.scratchWords := by unfold TriBacksubCfg.scratchWords; omega
  obtain ⟨p1, rp1, hpp1, hinv1, hsi1⟩ := triBacksub_prologue ctx hpc hx10
  let Inv : Nat → State → Prop := fun rem u =>
    rem ≤ c.k ∧ u.pc = pcAt (base + 40) ∧ TBInv c m s0 u ∧ u.getReg .x24 = BitVec.ofNat 64 rem ∧
    ∀ j, rem ≤ j → j < c.k → getS u (m.zVecEntry c j) c.L_z = z_ex j
  have hstep : ∀ rem u, Inv (rem + 1) u →
      ∃ u', GuardedRunsLe regions image u u' (triBacksubRowCyc c) (triBacksubRowCyc c) ∧ MemExcept u u' (m.ModRange c) ∧ Inv rem u' := by
    intro rem u ⟨hrem_le, hp_r, hinv_r, hsi_r, hkn_r⟩
    have hrem_lt : rem < c.k := by omega
    obtain ⟨u', ru', hp', hinv', hsi', hmem', hz'⟩ :=
      triBacksub_row_step ctx hinv_r hrem_lt hp_r hsi_r hkn_r (hZii_pos rem hrem_lt) (hsol rem hrem_lt) (hfit_rhs rem hrem_lt) (hz_fit rem hrem_lt)
    refine ⟨u', ru', hmem'.mono fun _ h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; have : (rem + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hrem_lt; rw [Nat.succ_mul] at this
        unfold TriBacksubMem.zVecEntry at *; exact ⟨by omega, by omega⟩
      · right; unfold TriBacksubMem.tmpAPtr at h1; exact ⟨by omega, h2⟩,
      by omega, hp', hinv', hsi', fun j hj1 hj2 => ?_⟩
    by_cases heq : j = rem
    · subst heq; exact hz'
    · have hdisj_zz : m.zVecEntry c rem + 8 * c.L_z ≤ m.zVecEntry c j := by
        unfold TriBacksubMem.zVecEntry; have : (rem + 1) * c.L_z ≤ j * c.L_z := Nat.mul_le_mul_right c.L_z (by omega); rw [Nat.succ_mul] at this; omega
      have hdisj_zs : m.zVecEntry c j + 8 * c.L_z ≤ m.scratch_ptr ∨ m.scratch_ptr + 8 * c.scratchWords ≤ m.zVecEntry c j := by
        have : (j + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hj2; rw [Nat.succ_mul] at this
        rcases hm.hdisj_zscr with h | h <;> [left; right] <;> unfold TriBacksubMem.zVecEntry at * <;> omega
      exact (getS_congr_ptr fun w hw => hmem'.rdW_eq (by have := (hm.zVecEntry_buf hj2).lt_pow64; omega) (by
        rintro (⟨_, h2⟩ | ⟨h1, h2⟩)
        · omega
        · unfold TriBacksubMem.tmpAPtr at h1; rcases hdisj_zs with h' | h' <;> omega)).trans (hkn_r j (by omega) hj2)
  obtain ⟨p2, rloop, _, _, hpp2, hinv2, hsi2, hkn2⟩ :=
    GuardedRunsLe.loop_down (R := fun a b => MemExcept a b (m.ModRange c)) (fun u => MemExcept.refl u _) (fun _ _ _ => MemExcept.trans) hstep c.k p1
      ⟨le_rfl, hpp1, hinv1, hsi1, fun j hj1 hj2 => absurd (lt_of_le_of_lt hj1 hj2) (Nat.lt_irrefl _)⟩
  have heq0 : p2.getReg .x24 = p2.getReg .x0 := by rw [hsi2, getReg_x0]
  obtain ⟨e0, re0, hpe0, hme0, hre0⟩ := step_beq_taken_ex (regions := regions) (fetch_sub ctx.sl_out (k := 0) (by decide) rfl (by omega) hpp2) hpp2 heq0 (pcAt_br base (by omega) (by decide) (by decide))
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
  refine ⟨sf, hrun.mono (by unfold triBacksubTotalCyc; omega) (by unfold triBacksubTotalCyc; omega), hpf, fun r hcs => ?_,
    hinv2.hmod.trans (MemExcept.of_mem_eq hm_sf _),
    fun i hi => (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_sf]).trans (hkn2 i (Nat.zero_le _) hi)⟩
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
