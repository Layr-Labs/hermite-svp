import Submission.Compressor.Primal.PrefixSelect
import Submission.Compressor.Primal.DiagScale
import Submission.Compressor.Common.BigIntIsqrt
import Submission.Compressor.Common.BigIntCmp
import Submission.Compressor.Primal.Math

/-!
# Project 1: Relocatable RV64IM Prefix Selection, Diagonal `isqrt`, Flooring & Scaling

Re-exports `PrefixSelect` (`intLog2BinSqCode`, `prefixSelectCode`), `DiagScale`
(`biShr1Code`, `diagScaleCode`), and `BigIntDiv` (`biDivRemUCode`), and adds:
1. `diagIsqrtCode` (148 instrs): loops `i = 0..k-1`, computing exact multi-limb
   `R_int[i] = Nat.sqrt (D[i] * 2^(64 * shiftQ))` via `biZero`, `biCopy`, `biIsqrt`.
2. `diagFloorMaxCode` (96 instrs): loops `i = 0..k-1`, clamping
   `R_fl[i] = max (R_int[i]) T_floor` and computing `M_int = max_{i < k} R_fl[i]`
   via `biZero`, `biCopy`, `biCmpU`.
3. `diagFloorMax_eq_diagonalFloor` & `diagFloorScale_correspondence`: exact mathematical
   correspondence with `Compressor.Primal.diagonalFloor` (`MathCore.lean`) and the
   half-ULP scaled diagonal bound (`DiagScale.lean`).

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(base : Nat)`
via `SliceAt`. Zero hardcoded addresses or PCs.
-/

namespace Compressor.Primal

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

private theorem getU_split' (s : State) (p a b : Nat) :
    getU s p (a + b) = getU s p a + getU s (p + 8 * a) b * 2 ^ (64 * a) := by
  induction b with
  | zero => rw [Nat.add_zero, getU_zero, Nat.zero_mul, Nat.add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, getU_succ, ih, getU_succ, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add,
        show 64 * k + 64 * a = 64 * (a + k) by ring,
        show p + 8 * a + 8 * k = p + 8 * (a + k) by omega, Nat.add_assoc]

private theorem biIsqrtCode_len' : biIsqrtCode.length = 73 := rfl
private theorem biCmpUCode_len' : biCmpUCode.length = 17 := rfl

-- =====================================================================
-- Section 1: Relocatable `diagIsqrtCode` (148 instrs)
-- =====================================================================

/-- Configuration for `diagIsqrtCode`: computes `R[i] = Nat.sqrt (D[i] * 2^(64 * shiftQ))`. -/
structure DiagIsqrtCfg where
  k      : Nat
  L_D    : Nat
  shiftQ : Nat
  L_r    : Nat
  deriving DecidableEq, Repr

namespace DiagIsqrtCfg

def scratchWords (c : DiagIsqrtCfg) : Nat := 10 + 4 * c.L_r

structure Valid (c : DiagIsqrtCfg) : Prop where
  hk_pos    : 1 ≤ c.k
  hk_bound  : c.k ≤ 2 ^ 16
  hLD_pos   : 1 ≤ c.L_D
  hLr_pos   : 1 ≤ c.L_r
  hrad_fit  : c.shiftQ + c.L_D ≤ 2 * c.L_r
  hLr_bound : c.L_r < 2 ^ 20

end DiagIsqrtCfg

/-- Memory pointers for `diagIsqrtCode` (`desc[0..6] = k, L_D, shiftQ, L_r, d_in, r_out, scratch`). -/
structure DiagIsqrtMem where
  desc_ptr    : Nat
  d_in_ptr    : Nat
  r_out_ptr   : Nat
  scratch_ptr : Nat
  deriving DecidableEq, Repr

namespace DiagIsqrtMem

def dEntry (c : DiagIsqrtCfg) (m : DiagIsqrtMem) (i : Nat) : Nat := m.d_in_ptr + 8 * (i * c.L_D)
def rEntry (c : DiagIsqrtCfg) (m : DiagIsqrtMem) (i : Nat) : Nat := m.r_out_ptr + 8 * (i * c.L_r)
def resPtr (m : DiagIsqrtMem) : Nat := m.scratch_ptr + 8 * 10
def radPtr (c : DiagIsqrtCfg) (m : DiagIsqrtMem) : Nat := m.scratch_ptr + 8 * 10 + 16 * c.L_r

def ModRange (c : DiagIsqrtCfg) (m : DiagIsqrtMem) (a : Nat) : Prop :=
  InRange a m.r_out_ptr (m.r_out_ptr + 8 * (c.k * c.L_r)) ∨
  InRange a m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords)

def DescMatches (c : DiagIsqrtCfg) (m : DiagIsqrtMem) (s : State) : Prop :=
  rdW s (m.desc_ptr + 0)  = BitVec.ofNat 64 c.k ∧
  rdW s (m.desc_ptr + 8)  = BitVec.ofNat 64 c.L_D ∧
  rdW s (m.desc_ptr + 16) = BitVec.ofNat 64 c.shiftQ ∧
  rdW s (m.desc_ptr + 24) = BitVec.ofNat 64 c.L_r ∧
  rdW s (m.desc_ptr + 32) = BitVec.ofNat 64 m.d_in_ptr ∧
  rdW s (m.desc_ptr + 40) = BitVec.ofNat 64 m.r_out_ptr ∧
  rdW s (m.desc_ptr + 48) = BitVec.ofNat 64 m.scratch_ptr

structure Ok (regions : MemoryRegions) (image : Image) (c : DiagIsqrtCfg) (m : DiagIsqrtMem) : Prop where
  hdesc      : BufOk regions image m.desc_ptr 7 false
  hd         : BufOk regions image m.d_in_ptr (c.k * c.L_D) false
  hr         : BufOk regions image m.r_out_ptr (c.k * c.L_r) true
  hscr       : BufOk regions image m.scratch_ptr c.scratchWords true
  hdisj_rd   : CompRoundMem.Disj m.r_out_ptr (8 * (c.k * c.L_r)) m.d_in_ptr (8 * (c.k * c.L_D))
  hdisj_rdes : CompRoundMem.Disj m.r_out_ptr (8 * (c.k * c.L_r)) m.desc_ptr 56
  hdisj_rscr : CompRoundMem.Disj m.r_out_ptr (8 * (c.k * c.L_r)) m.scratch_ptr (8 * c.scratchWords)
  hdisj_sd   : CompRoundMem.Disj m.scratch_ptr (8 * c.scratchWords) m.d_in_ptr (8 * (c.k * c.L_D))
  hdisj_sdes : CompRoundMem.Disj m.scratch_ptr (8 * c.scratchWords) m.desc_ptr 56

theorem Ok.dEntry_buf {regions image c m i} (h : Ok regions image c m) (hi : i < c.k) :
    BufOk regions image (m.dEntry c i) c.L_D false :=
  h.hd.sub (by have : (i + 1) * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right c.L_D hi; rw [Nat.succ_mul] at this; omega)

theorem Ok.rEntry_buf {regions image c m i} (h : Ok regions image c m) (hi : i < c.k) :
    BufOk regions image (m.rEntry c i) c.L_r true :=
  h.hr.sub (by have : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hi; rw [Nat.succ_mul] at this; omega)

theorem Ok.res_buf {regions image c m} (h : Ok regions image c m) :
    BufOk regions image m.resPtr (2 * c.L_r) true :=
  h.hscr.sub (by unfold DiagIsqrtCfg.scratchWords; omega)

theorem Ok.rad_buf {regions image c m} (h : Ok regions image c m) :
    BufOk regions image (m.radPtr c) (2 * c.L_r) true := by
  have h1 : BufOk regions image (m.scratch_ptr + 8 * (10 + 2 * c.L_r)) (2 * c.L_r) true :=
    h.hscr.sub (by unfold DiagIsqrtCfg.scratchWords; omega)
  rwa [show m.scratch_ptr + 8 * (10 + 2 * c.L_r) = m.radPtr c by unfold radPtr; omega] at h1

end DiagIsqrtMem

def diOffZero  : Nat := 57
def diOffCopy  : Nat := 65
def diOffIsqrt : Nat := 75

/-- `diagIsqrtCode` prologue (21 instrs, `0..20`). -/
def diPrologueCode : List Instruction :=
  [ .base (.LD   .x5  .x10 (48 : BitVec 12))          -- 0:  scratch_ptr
  , .base (.SD   .x5  .x1  (0  : BitVec 12))          -- 1:  save x1
  , .base (.SD   .x5  .x8  (8  : BitVec 12))          -- 2:  save x8
  , .base (.SD   .x5  .x9  (16 : BitVec 12))          -- 3:  save x9
  , .base (.SD   .x5  .x18 (24 : BitVec 12))          -- 4:  save x18
  , .base (.SD   .x5  .x19 (32 : BitVec 12))          -- 5:  save x19
  , .base (.SD   .x5  .x20 (40 : BitVec 12))          -- 6:  save x20
  , .base (.SD   .x5  .x21 (48 : BitVec 12))          -- 7:  save x21
  , .base (.SD   .x5  .x22 (56 : BitVec 12))          -- 8:  save x22
  , .base (.SD   .x5  .x23 (64 : BitVec 12))          -- 9:  save x23
  , .base (.SD   .x5  .x24 (72 : BitVec 12))          -- 10: save x24
  , .base (.ADDI .x8  .x10 (0  : BitVec 12))          -- 11: x8  = desc_ptr
  , .base (.ADDI .x9  .x5  (0  : BitVec 12))          -- 12: x9  = scratch_ptr
  , .base (.LD   .x18 .x8  (0  : BitVec 12))          -- 13: x18 = k
  , .base (.LD   .x19 .x8  (8  : BitVec 12))          -- 14: x19 = L_D
  , .base (.LD   .x20 .x8  (16 : BitVec 12))          -- 15: x20 = shiftQ
  , .base (.LD   .x21 .x8  (24 : BitVec 12))          -- 16: x21 = L_r
  , .base (.ADDI .x22 .x9  (80 : BitVec 12))          -- 17: x22 = res_ptr
  , .base (.SLLI .x5  .x21 (4#6))                     -- 18: 16 * L_r
  , .base (.ADD  .x23 .x22 .x5)                       -- 19: x23 = rad_ptr
  , .base (.ADDI .x24 .x0  (0  : BitVec 12))          -- 20: x24 = i = 0
  ]

/-- `diagIsqrtCode` loop body (25 instrs, `21..45`). -/
def diBodyCode : List Instruction :=
  [ .base (.BGEU .x24 .x18 (relBranchOff 21 46))      -- 21 (0):  if i >= k goto epi (46)
  , .base (.ADDI .x10 .x23 (0  : BitVec 12))          -- 22 (1):  rad_ptr
  , .base (.SLLI .x11 .x21 (1#6))                     -- 23 (2):  2 * L_r
  , .base (.JAL  .x1  (relJalOff 24 diOffZero))       -- 24 (3):  biZero(rad_ptr, 2*L_r)
  , .base (.SLLI .x5  .x20 (3#6))                     -- 25 (4):  8 * shiftQ
  , .base (.ADD  .x10 .x23 .x5)                       -- 26 (5):  rad_ptr + 8 * shiftQ
  , .base (.MUL  .x5  .x24 .x19)                      -- 27 (6):  i * L_D
  , .base (.SLLI .x5  .x5  (3#6))                     -- 28 (7):  8 * i * L_D
  , .base (.LD   .x6  .x8  (32 : BitVec 12))          -- 29 (8):  d_in_ptr
  , .base (.ADD  .x11 .x6  .x5)                       -- 30 (9):  d_in[i]
  , .base (.ADDI .x12 .x19 (0  : BitVec 12))          -- 31 (10): L_D
  , .base (.JAL  .x1  (relJalOff 32 diOffCopy))       -- 32 (11): biCopy(rad + 8*shiftQ, d_in[i], L_D)
  , .base (.ADDI .x10 .x22 (0  : BitVec 12))          -- 33 (12): res_ptr
  , .base (.ADDI .x11 .x23 (0  : BitVec 12))          -- 34 (13): rad_ptr
  , .base (.ADDI .x12 .x21 (0  : BitVec 12))          -- 35 (14): L_r
  , .base (.JAL  .x1  (relJalOff 36 diOffIsqrt))      -- 36 (15): biIsqrt(res_ptr, rad_ptr, L_r)
  , .base (.MUL  .x5  .x24 .x21)                      -- 37 (16): i * L_r
  , .base (.SLLI .x5  .x5  (3#6))                     -- 38 (17): 8 * i * L_r
  , .base (.LD   .x6  .x8  (40 : BitVec 12))          -- 39 (18): r_out_ptr
  , .base (.ADD  .x10 .x6  .x5)                       -- 40 (19): r_out[i]
  , .base (.ADDI .x11 .x22 (0  : BitVec 12))          -- 41 (20): res_ptr
  , .base (.ADDI .x12 .x21 (0  : BitVec 12))          -- 42 (21): L_r
  , .base (.JAL  .x1  (relJalOff 43 diOffCopy))       -- 43 (22): biCopy(r_out[i], res_ptr, L_r)
  , .base (.ADDI .x24 .x24 (1  : BitVec 12))          -- 44 (23): i++
  , .base (.JAL  .x0  (relJalOff 45 21))              -- 45 (24): goto 21
  ]

/-- `diagIsqrtCode` epilogue (11 instrs, `46..56`). -/
def diEpilogueCode : List Instruction :=
  [ .base (.LD   .x1  .x9  (0  : BitVec 12))          -- 46 (0)
  , .base (.LD   .x8  .x9  (8  : BitVec 12))          -- 47 (1)
  , .base (.LD   .x18 .x9  (24 : BitVec 12))          -- 48 (2)
  , .base (.LD   .x19 .x9  (32 : BitVec 12))          -- 49 (3)
  , .base (.LD   .x20 .x9  (40 : BitVec 12))          -- 50 (4)
  , .base (.LD   .x21 .x9  (48 : BitVec 12))          -- 51 (5)
  , .base (.LD   .x22 .x9  (56 : BitVec 12))          -- 52 (6)
  , .base (.LD   .x23 .x9  (64 : BitVec 12))          -- 53 (7)
  , .base (.LD   .x24 .x9  (72 : BitVec 12))          -- 54 (8)
  , .base (.LD   .x9  .x9  (16 : BitVec 12))          -- 55 (9): restore x9 last
  , .base (.JALR .x0  .x1  (0  : BitVec 12))          -- 56 (10): ret
  ]

def diagIsqrtMainCode : List Instruction := diPrologueCode ++ diBodyCode ++ diEpilogueCode

/-- Full relocatable `diagIsqrtCode` (148 instrs): exact shifted multi-limb diagonal `isqrt`. -/
def diagIsqrtCode : List Instruction :=
  diagIsqrtMainCode ++ biZeroCode ++ biCopyCode ++ biIsqrtCode

theorem diPrologueCode_length : diPrologueCode.length = 21 := rfl
theorem diBodyCode_length : diBodyCode.length = 25 := rfl
theorem diEpilogueCode_length : diEpilogueCode.length = 11 := rfl
theorem diagIsqrtMainCode_length : diagIsqrtMainCode.length = 57 := rfl

theorem diagIsqrtCode_length : diagIsqrtCode.length = 148 := by
  unfold diagIsqrtCode
  simp only [List.length_append, diagIsqrtMainCode_length, biZeroCode_len', biCopyCode_len', biIsqrtCode_len']

theorem diagIsqrtCode_encodable : diagIsqrtCode.all isEncodable = true := by
  unfold diagIsqrtCode diagIsqrtMainCode
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, biZeroCode_encodable⟩, biCopyCode_encodable⟩, biIsqrtCode_encodable⟩

def diagIsqrtStepCyc (c : DiagIsqrtCfg) : Nat :=
  42 + 8 * c.L_D + 32 * c.L_r + 64 * c.L_r * (31 + 70 * c.L_r)

def diagIsqrtTotalCyc (c : DiagIsqrtCfg) : Nat :=
  33 + c.k * diagIsqrtStepCyc c

private structure DICtx (regions : MemoryRegions) (image : Image) (base : Nat)
    (c : DiagIsqrtCfg) (m : DiagIsqrtMem) (s0 : State) : Prop where
  hslice : SliceAt image base diagIsqrtCode
  hc     : c.Valid
  hm     : m.Ok regions image c
  hdesc  : m.DescMatches c s0
  hbase  : 0x1000 + 4 * (base + 148) < 2 ^ 64

private theorem DICtx.ret_ok {regions image base c m s0} (ctx : DICtx regions image base c m s0)
    {k : Nat} (hk : k ≤ 148) : 0x1000 + 4 * (base + k) < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hk base)) 0x1000) ctx.hbase

private theorem DICtx.sl_pro {regions image base c m s0} (ctx : DICtx regions image base c m s0) :
    SliceAt image (base + 0) diPrologueCode := by
  have := ctx.hslice.left.left.left.left.left; rwa [Nat.add_zero]
private theorem DICtx.sl_body {regions image base c m s0} (ctx : DICtx regions image base c m s0) :
    SliceAt image (base + 21) diBodyCode := by
  have := ctx.hslice.left.left.left.left.right; rwa [diPrologueCode_length] at this
private theorem DICtx.sl_epi {regions image base c m s0} (ctx : DICtx regions image base c m s0) :
    SliceAt image (base + 46) diEpilogueCode := by
  have := ctx.hslice.left.left.left.right; rwa [List.length_append, diPrologueCode_length, diBodyCode_length] at this
private theorem DICtx.sl_zero {regions image base c m s0} (ctx : DICtx regions image base c m s0) :
    SliceAt image (base + diOffZero) biZeroCode := by
  have := ctx.hslice.left.left.right; rwa [diagIsqrtMainCode_length] at this
private theorem DICtx.sl_copy {regions image base c m s0} (ctx : DICtx regions image base c m s0) :
    SliceAt image (base + diOffCopy) biCopyCode := by
  have := ctx.hslice.left.right; rwa [List.length_append, diagIsqrtMainCode_length, biZeroCode_len'] at this
private theorem DICtx.sl_isqrt {regions image base c m s0} (ctx : DICtx regions image base c m s0) :
    SliceAt image (base + diOffIsqrt) biIsqrtCode := by
  have := ctx.hslice.right; rwa [List.length_append, List.length_append, diagIsqrtMainCode_length, biZeroCode_len', biCopyCode_len'] at this

private abbrev DIReg (r : Reg) : Prop :=
  r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23

private theorem DIReg.toCS {r : Reg} (h : DIReg r) : IsCalleeSaved r ∧ r ≠ .x1 ∧ r ≠ .x24 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private abbrev saveReg10 : Nat → Reg
  | 0 => .x1 | 1 => .x8 | 2 => .x9 | 3 => .x18 | 4 => .x19
  | 5 => .x20 | 6 => .x21 | 7 => .x22 | 8 => .x23 | _ => .x24

private structure DIInv (c : DiagIsqrtCfg) (m : DiagIsqrtMem) (s0 st : State) : Prop where
  hs0 : st.getReg .x8  = BitVec.ofNat 64 m.desc_ptr
  hs1 : st.getReg .x9  = BitVec.ofNat 64 m.scratch_ptr
  hs2 : st.getReg .x18 = BitVec.ofNat 64 c.k
  hs3 : st.getReg .x19 = BitVec.ofNat 64 c.L_D
  hs4 : st.getReg .x20 = BitVec.ofNat 64 c.shiftQ
  hs5 : st.getReg .x21 = BitVec.ofNat 64 c.L_r
  hs6 : st.getReg .x22 = BitVec.ofNat 64 m.resPtr
  hs7 : st.getReg .x23 = BitVec.ofNat 64 (m.radPtr c)
  hsave : ∀ j < 10, rdW st (m.scratch_ptr + 8 * j) = s0.getReg (saveReg10 j)
  hmod : MemExcept s0 st (m.ModRange c)
  hcs_hi : ∀ r, (r = .x25 ∨ r = .x26 ∨ r = .x27) → st.getReg r = s0.getReg r

private theorem DIInv.desc_rdW {regions image base c m s0 st} (inv : DIInv c m s0 st)
    (ctx : DICtx regions image base c m s0) {idx : Nat} (hidx : idx < 7) :
    rdW st (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases ctx.hm.hdisj_rdes with h | h <;> omega
    · rcases ctx.hm.hdisj_sdes with h | h <;> omega)

private theorem DIInv.d_getU {regions image base c m s0 st} (inv : DIInv c m s0 st)
    (ctx : DICtx regions image base c m s0) {i : Nat} (hi : i < c.k) :
    getU st (m.dEntry c i) c.L_D = getU s0 (m.dEntry c i) c.L_D :=
  getU_congr fun w hw => inv.hmod.rdW_eq (by have := (ctx.hm.dEntry_buf hi).lt_pow64; omega) (by
    have h1 : (i + 1) * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right c.L_D hi
    rw [Nat.succ_mul] at h1
    rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
    · rcases ctx.hm.hdisj_rd with h | h <;> unfold DiagIsqrtMem.dEntry at * <;> omega
    · rcases ctx.hm.hdisj_sd with h | h <;> unfold DiagIsqrtMem.dEntry at * <;> omega)

private theorem DIInv.preserve {regions image base c m s0 st st'} (inv : DIInv c m s0 st)
    (ctx : DICtx regions image base c m s0)
    {P : Nat → Prop} (hmem : MemExcept st st' P) (hsub : ∀ a, P a → m.ModRange c a)
    (hnohdr : ∀ j < 10, ¬P (m.scratch_ptr + 8 * j))
    (hreg : ∀ r, DIReg r → st'.getReg r = st.getReg r)
    (hhi : ∀ r, (r = .x25 ∨ r = .x26 ∨ r = .x27) → st'.getReg r = st.getReg r) :
    DIInv c m s0 st' := by
  have hsw : 10 < c.scratchWords := by have := ctx.hc.hLr_pos; unfold DiagIsqrtCfg.scratchWords; omega
  have hlt : ∀ j < 10, m.scratch_ptr + 8 * j < 2 ^ 64 := fun j hj => by have := ctx.hm.hscr.lt_pow64; omega
  exact ⟨(hreg .x8 (by decide)).trans inv.hs0, (hreg .x9 (by decide)).trans inv.hs1,
    (hreg .x18 (by decide)).trans inv.hs2, (hreg .x19 (by decide)).trans inv.hs3,
    (hreg .x20 (by decide)).trans inv.hs4, (hreg .x21 (by decide)).trans inv.hs5,
    (hreg .x22 (by decide)).trans inv.hs6, (hreg .x23 (by decide)).trans inv.hs7,
    fun j hj => (hmem.rdW_eq (hlt j hj) (hnohdr j hj)).trans (inv.hsave j hj),
    inv.hmod.trans (hmem.mono hsub), fun r hr => (hhi r hr).trans (inv.hcs_hi r hr)⟩

private theorem diagIsqrt_prologue {regions image base c m s0}
    (ctx : DICtx regions image base c m s0) (hpc : s0.pc = pcAt base)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ sf : State, GuardedRuns regions image s0 sf 21 21 ∧
      sf.pc = pcAt (base + 21) ∧ DIInv c m s0 sf ∧ sf.getReg .x24 = BitVec.ofNat 64 0 := by
  have hLr := ctx.hc.hLr_pos; have hLb := ctx.hc.hLr_bound
  have hsw : 10 < c.scratchWords := by unfold DiagIsqrtCfg.scratchWords; omega
  have hscr64 : m.scratch_ptr + 80 < 2 ^ 64 := by have := ctx.hm.hscr.lt_pow64; omega
  have hpc0 : s0.pc = pcAt (base + 0) := hpc
  obtain ⟨a0, ra0, hpa0, hma0, hx5_0, hra0⟩ := step_ld_off (i := 6) (fetch_sub ctx.sl_pro (k := 0) (by decide) rfl (by omega) hpc0) hpc0 ctx.hm.hdesc (by decide) hx10 (by decide) (by decide)
  have hx5_s : a0.getReg .x5 = BitVec.ofNat 64 m.scratch_ptr := hx5_0.trans ctx.hdesc.2.2.2.2.2.2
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
  have hm_a10 : MemOnlyIn s0 a10 m.scratch_ptr (m.scratch_ptr + 80) := fun a ha hd => by
    rw [h10n a ha (by omega), h9n a ha (by omega), h8n a ha (by omega), h7n a ha (by omega), h6n a ha (by omega),
        h5n a ha (by omega), h4n a ha (by omega), h3n a ha (by omega), h2n a ha (by omega), h1n a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hma0]
  have hra10_all : ∀ r, r ≠ .x5 → a10.getReg r = s0.getReg r := fun r hr =>
    (hra10 r).trans ((hra9 r).trans ((hra8 r).trans ((hra7 r).trans ((hra6 r).trans ((hra5 r).trans ((hra4 r).trans ((hra3 r).trans ((hra2 r).trans ((hra1 r).trans (hra0 r hr))))))))))
  have hsave_a10 : ∀ j < 10, rdW a10 (m.scratch_ptr + 8 * j) = s0.getReg (saveReg10 j) := by
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5n _ (by omega) (by omega), h4n _ (by omega) (by omega), h3n _ (by omega) (by omega), h2n _ (by omega) (by omega), h1e, hra0 .x1 (by decide)]; rfl
    · rw [h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5n _ (by omega) (by omega), h4n _ (by omega) (by omega), h3n _ (by omega) (by omega), h2e, hra1 .x8, hra0 .x8 (by decide)]; rfl
    · rw [h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5n _ (by omega) (by omega), h4n _ (by omega) (by omega), h3e, hra2 .x9, hra1 .x9, hra0 .x9 (by decide)]; rfl
    · rw [h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5n _ (by omega) (by omega), h4e, hra3 .x18, hra2 .x18, hra1 .x18, hra0 .x18 (by decide)]; rfl
    · rw [h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5e, hra4 .x19, hra3 .x19, hra2 .x19, hra1 .x19, hra0 .x19 (by decide)]; rfl
    · rw [h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6e, hra5 .x20, hra4 .x20, hra3 .x20, hra2 .x20, hra1 .x20, hra0 .x20 (by decide)]; rfl
    · rw [h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7e, hra6 .x21, hra5 .x21, hra4 .x21, hra3 .x21, hra2 .x21, hra1 .x21, hra0 .x21 (by decide)]; rfl
    · rw [h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8e, hra7 .x22, hra6 .x22, hra5 .x22, hra4 .x22, hra3 .x22, hra2 .x22, hra1 .x22, hra0 .x22 (by decide)]; rfl
    · rw [h10n _ (by omega) (by omega), h9e, hra8 .x23, hra7 .x23, hra6 .x23, hra5 .x23, hra4 .x23, hra3 .x23, hra2 .x23, hra1 .x23, hra0 .x23 (by decide)]; rfl
    · rw [h10e, hra9 .x24, hra8 .x24, hra7 .x24, hra6 .x24, hra5 .x24, hra4 .x24, hra3 .x24, hra2 .x24, hra1 .x24, hra0 .x24 (by decide)]; rfl
  obtain ⟨b0, rb0, hpb0, hmb0, hx8_0, hrb0⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 11) (by decide) rfl (by omega) hpa10) hpa10 (by decide)
  obtain ⟨b1, rb1, hpb1, hmb1, hx9_1, hrb1⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 12) (by decide) rfl (by omega) hpb0) hpb0 (by decide)
  have hb1_8 : b1.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hrb1 .x8 (by decide)).trans (hx8_0.trans ((hra10_all .x10 (by decide)).trans hx10))
  have hb1_9 : b1.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr := hx9_1.trans ((hrb0 .x5 (by decide)).trans ((hra10 .x5).trans ((hra9 .x5).trans ((hra8 .x5).trans ((hra7 .x5).trans ((hra6 .x5).trans ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s)))))))))))
  obtain ⟨b2, rb2, hpb2, hmb2, hx18_2, hrb2⟩ := step_ld_off (i := 0) (fetch_sub ctx.sl_pro (k := 13) (by decide) rfl (by omega) hpb1) hpb1 ctx.hm.hdesc (by decide) hb1_8 (by decide) (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx19_3, hrb3⟩ := step_ld_off (i := 1) (fetch_sub ctx.sl_pro (k := 14) (by decide) rfl (by omega) hpb2) hpb2 ctx.hm.hdesc (by decide) ((hrb2 .x8 (by decide)).trans hb1_8) (by decide) (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx20_4, hrb4⟩ := step_ld_off (i := 2) (fetch_sub ctx.sl_pro (k := 15) (by decide) rfl (by omega) hpb3) hpb3 ctx.hm.hdesc (by decide) ((hrb3 .x8 (by decide)).trans ((hrb2 .x8 (by decide)).trans hb1_8)) (by decide) (by decide)
  obtain ⟨b5, rb5, hpb5, hmb5, hx21_5, hrb5⟩ := step_ld_off (i := 3) (fetch_sub ctx.sl_pro (k := 16) (by decide) rfl (by omega) hpb4) hpb4 ctx.hm.hdesc (by decide) ((hrb4 .x8 (by decide)).trans ((hrb3 .x8 (by decide)).trans ((hrb2 .x8 (by decide)).trans hb1_8))) (by decide) (by decide)
  have hb5_9 : b5.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr := (hrb5 .x9 (by decide)).trans ((hrb4 .x9 (by decide)).trans ((hrb3 .x9 (by decide)).trans ((hrb2 .x9 (by decide)).trans hb1_9)))
  obtain ⟨b6, rb6, hpb6, hmb6, hx22_6, hrb6⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 17) (by decide) rfl (by omega) hpb5) hpb5 (by decide) hb5_9 (by decide)
  obtain ⟨b7, rb7, hpb7, hmb7, hx5_7, hrb7⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 18) (by decide) rfl (by omega) hpb6) hpb6 (by decide)
  obtain ⟨b8, rb8, hpb8, hmb8, hx23_8, hrb8⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 19) (by decide) rfl (by omega) hpb7) hpb7 (by decide)
  obtain ⟨sf, rsf, hpf, hmf, hx24_f, hrf⟩ := step_li12_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 20) (by decide) rfl (by omega) hpb8) hpb8 (by decide)
  rw [sext12_zero] at hx24_f
  have hmf_a10 : sf.mem = a10.mem := hmf.trans (hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hmb0))))))))
  have hdesc_a10 : ∀ idx < 7, rdW a10 (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) := fun idx hidx =>
    hm_a10.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hdisj_sdes with h | h <;> omega)
  have h16Lr : BitVec.ofNat 64 c.L_r <<< (4#6).toNat = BitVec.ofNat 64 (16 * c.L_r) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, show (4#6).toNat = 4 from rfl, Nat.shiftLeft_eq, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega)]; ring
  have hb5_21 : b5.getReg .x21 = BitVec.ofNat 64 c.L_r := by
    rw [hx21_5]; unfold rdW MachineState.getMem; rw [hmb4, hmb3, hmb2, hmb1, hmb0]; exact (hdesc_a10 3 (by decide)).trans ctx.hdesc.2.2.2.1
  have hr_a := (((((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10
  have hr_b := ((((((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rsf
  refine ⟨sf, hr_a.thenDo hr_b, hpf,
    ⟨(hrf .x8 (by decide)).trans ((hrb8 .x8 (by decide)).trans ((hrb7 .x8 (by decide)).trans ((hrb6 .x8 (by decide)).trans ((hrb5 .x8 (by decide)).trans ((hrb4 .x8 (by decide)).trans ((hrb3 .x8 (by decide)).trans ((hrb2 .x8 (by decide)).trans hb1_8))))))),
     (hrf .x9 (by decide)).trans ((hrb8 .x9 (by decide)).trans ((hrb7 .x9 (by decide)).trans ((hrb6 .x9 (by decide)).trans hb5_9))),
     by rw [hrf .x18 (by decide), hrb8 .x18 (by decide), hrb7 .x18 (by decide), hrb6 .x18 (by decide), hrb5 .x18 (by decide), hrb4 .x18 (by decide), hrb3 .x18 (by decide), hx18_2]; unfold rdW MachineState.getMem; rw [hmb1, hmb0]; exact (hdesc_a10 0 (by decide)).trans ctx.hdesc.1,
     by rw [hrf .x19 (by decide), hrb8 .x19 (by decide), hrb7 .x19 (by decide), hrb6 .x19 (by decide), hrb5 .x19 (by decide), hrb4 .x19 (by decide), hx19_3]; unfold rdW MachineState.getMem; rw [hmb2, hmb1, hmb0]; exact (hdesc_a10 1 (by decide)).trans ctx.hdesc.2.1,
     by rw [hrf .x20 (by decide), hrb8 .x20 (by decide), hrb7 .x20 (by decide), hrb6 .x20 (by decide), hrb5 .x20 (by decide), hx20_4]; unfold rdW MachineState.getMem; rw [hmb3, hmb2, hmb1, hmb0]; exact (hdesc_a10 2 (by decide)).trans ctx.hdesc.2.2.1,
     (hrf .x21 (by decide)).trans ((hrb8 .x21 (by decide)).trans ((hrb7 .x21 (by decide)).trans ((hrb6 .x21 (by decide)).trans hb5_21))),
     (hrf .x22 (by decide)).trans ((hrb8 .x22 (by decide)).trans ((hrb7 .x22 (by decide)).trans hx22_6)),
     by rw [hrf .x23 (by decide), hx23_8, hrb7 .x22 (by decide), hx22_6, hx5_7, hrb6 .x21 (by decide), hb5_21, h16Lr, bv64_add]; rfl,
     fun j hj => Eq.trans (by unfold rdW MachineState.getMem; rw [hmf_a10]) (hsave_a10 j hj),
     MemExcept.of_memOnlyIn ((hm_a10.trans (MemOnlyIn.of_mem_eq hmf_a10 _ _)).mono le_rfl (by omega)) (fun _ h1 h2 => Or.inr ⟨h1, h2⟩),
     fun r hr => by
       have hne : r ≠ .x5 ∧ r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x24 := by rcases hr with rfl | rfl | rfl <;> decide
       exact (hrf r hne.2.2.2.2.2.2.2.2.2).trans ((hrb8 r hne.2.2.2.2.2.2.2.2.1).trans ((hrb7 r hne.1).trans ((hrb6 r hne.2.2.2.2.2.2.2.1).trans
         ((hrb5 r hne.2.2.2.2.2.2.1).trans ((hrb4 r hne.2.2.2.2.2.1).trans ((hrb3 r hne.2.2.2.2.1).trans ((hrb2 r hne.2.2.2.1).trans
           ((hrb1 r hne.2.2.1).trans ((hrb0 r hne.2.1).trans (hra10_all r hne.1))))))))))⟩,
    hx24_f⟩

private theorem diagIsqrt_iter_step {regions image base c m s0 st i}
    (ctx : DICtx regions image base c m s0) (inv : DIInv c m s0 st)
    (hi : i < c.k) (hpc : st.pc = pcAt (base + 21)) (hsi : st.getReg .x24 = BitVec.ofNat 64 i) :
    ∃ sf : State, GuardedRunsLe regions image st sf (diagIsqrtStepCyc c) (diagIsqrtStepCyc c) ∧
      sf.pc = pcAt (base + 21) ∧ DIInv c m s0 sf ∧ sf.getReg .x24 = BitVec.ofNat 64 (i + 1) ∧
      MemExcept st sf (fun a => InRange a (m.rEntry c i) (m.rEntry c i + 8 * c.L_r) ∨
        InRange a m.resPtr (m.scratch_ptr + 8 * c.scratchWords)) ∧
      getU sf (m.rEntry c i) c.L_r = Nat.sqrt (getU s0 (m.dEntry c i) c.L_D * 2 ^ (64 * c.shiftQ)) := by
  have hk := ctx.hc.hk_bound; have hLb := ctx.hc.hLr_bound; have hLr := ctx.hc.hLr_pos; have hrad := ctx.hc.hrad_fit
  have hlt_ik : (st.getReg .x24).toNat < (st.getReg .x18).toNat := by rw [hsi, inv.hs2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
  -- 21..24: biZero(radPtr, 2*L_r)
  obtain ⟨a0, ra0, hpa0, hma0, hra0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_body (k := 0) (by decide) rfl (by omega) hpc) hpc hlt_ik
  obtain ⟨a1, ra1, hpa1, hma1, hx10_1, hra1⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 1) (by decide) rfl (by omega) hpa0) hpa0 (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx11_2, hra2⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_body (k := 2) (by decide) rfl (by omega) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx1_3, hra3⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_body (k := 3) (by decide) rfl (by omega) hpa2) hpa2 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  obtain ⟨u1, ru1, hpu1, hru1, hmu1, hrad0⟩ :=
    biZero_spec ctx.sl_zero ctx.hm.rad_buf (by omega) (ctx.ret_ok (k := 25) (by decide)) hpa3 hx1_3
      ((hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans (hx10_1.trans ((hra0 .x23).trans inv.hs7))))
      (by rw [hra3 .x11 (by decide), hx11_2, hra1 .x21 (by decide), hra0 .x21, inv.hs5, slli1_eq_mul2' (by omega)])
  have hu1_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u1.getReg r = st.getReg r := fun r hcs h1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru1 r hnt.1).trans ((hra3 r h1).trans ((hra2 r hnt.2.2).trans ((hra1 r hnt.2.1).trans (hra0 r))))
  have hmem_u1 : MemOnlyIn st u1 (m.radPtr c) (m.radPtr c + 8 * (2 * c.L_r)) := (MemOnlyIn.of_mem_eq (hma3.trans (hma2.trans (hma1.trans hma0))) _ _).trans hmu1
  have hinv_u1 : DIInv c m s0 u1 := inv.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a (m.radPtr c) (m.radPtr c + 8 * (2 * c.L_r))) hmem_u1 fun _ h1 h2 => ⟨h1, h2⟩)
    (fun _ ⟨h1, h2⟩ => Or.inr (by unfold DiagIsqrtMem.radPtr DiagIsqrtCfg.scratchWords at *; exact ⟨by omega, by omega⟩))
    (fun j hj ⟨h1, _⟩ => by unfold DiagIsqrtMem.radPtr at h1; omega)
    (fun r hr => hu1_cs r hr.toCS.1 hr.toCS.2.1) (fun r hr => hu1_cs r (by rcases hr with rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl <;> decide))
  -- 25..32: biCopy(radPtr + 8*shiftQ, dEntry i, L_D)
  obtain ⟨b0, rb0, hpb0, hmb0, hx5_b0, hrb0⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_body (k := 4) (by decide) rfl (by omega) hpu1) hpu1 (by decide)
  obtain ⟨b1, rb1, hpb1, hmb1, hx10_b1, hrb1⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_body (k := 5) (by decide) rfl (by omega) hpb0) hpb0 (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, hx5_b2, hrb2⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_body (k := 6) (by decide) rfl (by omega) hpb1) hpb1 (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx5_b3, hrb3⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_body (k := 7) (by decide) rfl (by omega) hpb2) hpb2 (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx6_b4, hrb4⟩ := step_ld_off (i := 4) (fetch_sub ctx.sl_body (k := 8) (by decide) rfl (by omega) hpb3) hpb3 ctx.hm.hdesc (by decide) ((hrb3 .x8 (by decide)).trans ((hrb2 .x8 (by decide)).trans ((hrb1 .x8 (by decide)).trans ((hrb0 .x8 (by decide)).trans hinv_u1.hs0)))) (by decide) (by decide)
  obtain ⟨b5, rb5, hpb5, hmb5, hx11_b5, hrb5⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_body (k := 9) (by decide) rfl (by omega) hpb4) hpb4 (by decide)
  obtain ⟨b6, rb6, hpb6, hmb6, hx12_b6, hrb6⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 10) (by decide) rfl (by omega) hpb5) hpb5 (by decide)
  obtain ⟨b7, rb7, hpb7, hmb7, hx1_b7, hrb7⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_body (k := 11) (by decide) rfl (by omega) hpb6) hpb6 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmb7 : b7.mem = u1.mem := hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hmb0))))))
  have hsi_u1 : u1.getReg .x24 = BitVec.ofNat 64 i := (hu1_cs .x24 (by decide) (by decide)).trans hsi
  have hb7_10 : b7.getReg .x10 = BitVec.ofNat 64 (m.radPtr c + 8 * c.shiftQ) := by
    rw [hrb7 .x10 (by decide), hrb6 .x10 (by decide), hrb5 .x10 (by decide), hrb4 .x10 (by decide), hrb3 .x10 (by decide), hrb2 .x10 (by decide),
        hx10_b1, hrb0 .x23 (by decide), hinv_u1.hs7, hx5_b0, hinv_u1.hs4, slli3_eq_mul8' (by omega), bv64_add]
  have hb7_11 : b7.getReg .x11 = BitVec.ofNat 64 (m.dEntry c i) := by
    have hil : i * c.L_D < 2 ^ 40 := by have := Nat.mul_le_mul (show i ≤ 2 ^ 16 by omega) (show c.L_D ≤ 2 ^ 21 by omega); omega
    rw [hrb7 .x11 (by decide), hrb6 .x11 (by decide), hx11_b5, hx6_b4,
        show rdW b3 (m.desc_ptr + 8 * 4) = rdW u1 (m.desc_ptr + 8 * 4) by unfold rdW MachineState.getMem; rw [hmb3, hmb2, hmb1, hmb0],
        (hinv_u1.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.1, hrb4 .x5 (by decide), hx5_b3, hx5_b2,
        hrb1 .x24 (by decide), hrb0 .x24 (by decide), hsi_u1, hrb1 .x19 (by decide), hrb0 .x19 (by decide), hinv_u1.hs3,
        bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]; rfl
  have hb7_12 : b7.getReg .x12 = BitVec.ofNat 64 c.L_D :=
    (hrb7 .x12 (by decide)).trans (hx12_b6.trans ((hrb5 .x19 (by decide)).trans ((hrb4 .x19 (by decide)).trans ((hrb3 .x19 (by decide)).trans ((hrb2 .x19 (by decide)).trans ((hrb1 .x19 (by decide)).trans ((hrb0 .x19 (by decide)).trans hinv_u1.hs3)))))))
  obtain ⟨u2, ru2, hpu2, hru2, hmu2, hcopy2⟩ :=
    biCopy_spec ctx.sl_copy (ctx.hm.rad_buf.sub (by omega)) (ctx.hm.dEntry_buf hi)
      (by right; have h1 : (i + 1) * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right c.L_D hi; rw [Nat.succ_mul] at h1
          rcases ctx.hm.hdisj_sd with h | h <;> dsimp only [DiagIsqrtMem.radPtr, DiagIsqrtMem.dEntry, DiagIsqrtCfg.scratchWords] at * <;> [left; right] <;> omega)
      (by omega) (ctx.ret_ok (k := 33) (by decide)) hpb7 hx1_b7 hb7_10 hb7_11 hb7_12
  have hu2_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hcs h1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru2 r hnt.1).trans ((hrb7 r h1).trans ((hrb6 r hnt.2.2.2).trans ((hrb5 r hnt.2.2.1).trans ((hrb4 r hnt.1.2.1).trans ((hrb3 r hnt.1.1).trans ((hrb2 r hnt.1.1).trans ((hrb1 r hnt.2.1).trans (hrb0 r hnt.1.1))))))))
  have hmem_u2 : MemOnlyIn u1 u2 (m.radPtr c) (m.radPtr c + 8 * (2 * c.L_r)) :=
    ((MemOnlyIn.of_mem_eq hmb7 _ _).trans hmu2).mono (by omega) (by omega)
  have hinv_u2 : DIInv c m s0 u2 := hinv_u1.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a (m.radPtr c) (m.radPtr c + 8 * (2 * c.L_r))) hmem_u2 fun _ h1 h2 => ⟨h1, h2⟩)
    (fun _ ⟨h1, h2⟩ => Or.inr (by unfold DiagIsqrtMem.radPtr DiagIsqrtCfg.scratchWords at *; exact ⟨by omega, by omega⟩))
    (fun j hj ⟨h1, _⟩ => by unfold DiagIsqrtMem.radPtr at h1; omega)
    (fun r hr => hu2_cs r hr.toCS.1 hr.toCS.2.1) (fun r hr => hu2_cs r (by rcases hr with rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl <;> decide))
  have hrad_val : getU u2 (m.radPtr c) (2 * c.L_r) = getU s0 (m.dEntry c i) c.L_D * 2 ^ (64 * c.shiftQ) := by
    have hmem_sub : MemOnlyIn u1 u2 (m.radPtr c + 8 * c.shiftQ) (m.radPtr c + 8 * c.shiftQ + 8 * c.L_D) :=
      (MemOnlyIn.of_mem_eq hmb7 _ _).trans hmu2
    have hsp1 := getU_split' u2 (m.radPtr c) c.shiftQ (c.L_D + (2 * c.L_r - c.shiftQ - c.L_D))
    rw [show c.shiftQ + (c.L_D + (2 * c.L_r - c.shiftQ - c.L_D)) = 2 * c.L_r by omega] at hsp1
    have hsp2 := getU_split' u2 (m.radPtr c + 8 * c.shiftQ) c.L_D (2 * c.L_r - c.shiftQ - c.L_D)
    have hlo0 : getU u2 (m.radPtr c) c.shiftQ = 0 := by
      have heq : getU u2 (m.radPtr c) c.shiftQ = getU u1 (m.radPtr c) c.shiftQ :=
        getU_congr fun w hw => hmem_sub.rdW_eq (by have := ctx.hm.rad_buf.lt_pow64; omega) (by left; omega)
      rw [heq]; have hsp := getU_split' u1 (m.radPtr c) c.shiftQ (2 * c.L_r - c.shiftQ)
      rw [show c.shiftQ + (2 * c.L_r - c.shiftQ) = 2 * c.L_r by omega, hrad0] at hsp; omega
    have hhi0 : getU u2 (m.radPtr c + 8 * c.shiftQ + 8 * c.L_D) (2 * c.L_r - c.shiftQ - c.L_D) = 0 := by
      have heq : getU u2 (m.radPtr c + 8 * c.shiftQ + 8 * c.L_D) (2 * c.L_r - c.shiftQ - c.L_D) =
          getU u1 (m.radPtr c + 8 * c.shiftQ + 8 * c.L_D) (2 * c.L_r - c.shiftQ - c.L_D) :=
        getU_congr fun w hw => hmem_sub.rdW_eq (by have := ctx.hm.rad_buf.lt_pow64; omega) (by right; omega)
      rw [heq]; have hsp := getU_split' u1 (m.radPtr c) (c.shiftQ + c.L_D) (2 * c.L_r - c.shiftQ - c.L_D)
      rw [show c.shiftQ + c.L_D + (2 * c.L_r - c.shiftQ - c.L_D) = 2 * c.L_r by omega, hrad0,
          show m.radPtr c + 8 * (c.shiftQ + c.L_D) = m.radPtr c + 8 * c.shiftQ + 8 * c.L_D by omega] at hsp
      have hpos : 0 < 2 ^ (64 * (c.shiftQ + c.L_D)) := by positivity
      nlinarith
    have hmid : getU u2 (m.radPtr c + 8 * c.shiftQ) c.L_D = getU s0 (m.dEntry c i) c.L_D := by
      have heq : getU u2 (m.radPtr c + 8 * c.shiftQ) c.L_D = getU u1 (m.dEntry c i) c.L_D :=
        getU_congr_ptr fun w hw => by
          calc rdW u2 (m.radPtr c + 8 * c.shiftQ + 8 * w) = rdW b7 (m.dEntry c i + 8 * w) := hcopy2 w hw
            _ = rdW u1 (m.dEntry c i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmb7]
      exact heq.trans (hinv_u1.d_getU ctx hi)
    rw [hsp1, hsp2, hlo0, hhi0, hmid, Nat.zero_add, Nat.zero_mul, Nat.add_zero]
  -- 33..36: biIsqrt(resPtr, radPtr, L_r)
  obtain ⟨c0, rc0, hpc0, hmc0, hx10_c0, hrc0⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 12) (by decide) rfl (by omega) hpu2) hpu2 (by decide)
  obtain ⟨c1, rc1, hpc1, hmc1, hx11_c1, hrc1⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 13) (by decide) rfl (by omega) hpc0) hpc0 (by decide)
  obtain ⟨c2, rc2, hpc2, hmc2, hx12_c2, hrc2⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 14) (by decide) rfl (by omega) hpc1) hpc1 (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx1_c3, hrc3⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_body (k := 15) (by decide) rfl (by omega) hpc2) hpc2 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmc3 : c3.mem = u2.mem := hmc3.trans (hmc2.trans (hmc1.trans hmc0))
  obtain ⟨u3, ru3, hpu3, hru3, hmu3, _, hsqrt3, _⟩ :=
    biIsqrt_spec ctx.sl_isqrt ctx.hm.res_buf ctx.hm.rad_buf (by left; unfold DiagIsqrtMem.resPtr DiagIsqrtMem.radPtr; omega)
      hLr (by omega) (ctx.ret_ok (k := 37) (by decide)) hpc3 hx1_c3
      ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans ((hrc1 .x10 (by decide)).trans (hx10_c0.trans hinv_u2.hs6))))
      ((hrc3 .x11 (by decide)).trans ((hrc2 .x11 (by decide)).trans (hx11_c1.trans ((hrc0 .x23 (by decide)).trans hinv_u2.hs7))))
      ((hrc3 .x12 (by decide)).trans (hx12_c2.trans ((hrc1 .x21 (by decide)).trans ((hrc0 .x21 (by decide)).trans hinv_u2.hs5))))
  rw [(getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc3]).trans hrad_val] at hsqrt3
  have hu3_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u3.getReg r = u2.getReg r := fun r hcs h1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru3 r hcs).trans ((hrc3 r h1).trans ((hrc2 r hne.2.2).trans ((hrc1 r hne.2.1).trans (hrc0 r hne.1))))
  have hmem_u3 : MemExcept u2 u3 (fun a => InRange a m.resPtr (m.scratch_ptr + 8 * c.scratchWords)) :=
    (MemExcept.of_mem_eq hmc3 _).trans (hmu3.mono fun _ h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> unfold DiagIsqrtMem.resPtr DiagIsqrtMem.radPtr DiagIsqrtCfg.scratchWords at * <;> exact ⟨by omega, by omega⟩)
  have hinv_u3 : DIInv c m s0 u3 := hinv_u2.preserve ctx hmem_u3
    (fun _ ⟨h1, h2⟩ => Or.inr (by unfold DiagIsqrtMem.resPtr at h1; exact ⟨by omega, h2⟩))
    (fun j hj ⟨h1, _⟩ => by unfold DiagIsqrtMem.resPtr at h1; omega)
    (fun r hr => hu3_cs r hr.toCS.1 hr.toCS.2.1) (fun r hr => hu3_cs r (by rcases hr with rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl <;> decide))
  -- 37..45: biCopy(rEntry i, resPtr, L_r), i++, j 21
  obtain ⟨d0, rd0, hpd0, hmd0, hx5_d0, hrd0⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_body (k := 16) (by decide) rfl (by omega) hpu3) hpu3 (by decide)
  obtain ⟨d1, rd1, hpd1, hmd1, hx5_d1, hrd1⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_body (k := 17) (by decide) rfl (by omega) hpd0) hpd0 (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, hx6_d2, hrd2⟩ := step_ld_off (i := 5) (fetch_sub ctx.sl_body (k := 18) (by decide) rfl (by omega) hpd1) hpd1 ctx.hm.hdesc (by decide) ((hrd1 .x8 (by decide)).trans ((hrd0 .x8 (by decide)).trans hinv_u3.hs0)) (by decide) (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, hx10_d3, hrd3⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_body (k := 19) (by decide) rfl (by omega) hpd2) hpd2 (by decide)
  obtain ⟨d4, rd4, hpd4, hmd4, hx11_d4, hrd4⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 20) (by decide) rfl (by omega) hpd3) hpd3 (by decide)
  obtain ⟨d5, rd5, hpd5, hmd5, hx12_d5, hrd5⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 21) (by decide) rfl (by omega) hpd4) hpd4 (by decide)
  obtain ⟨d6, rd6, hpd6, hmd6, hx1_d6, hrd6⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_body (k := 22) (by decide) rfl (by omega) hpd5) hpd5 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmd6 : d6.mem = u3.mem := hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans hmd0)))))
  have hsi_u3 : u3.getReg .x24 = BitVec.ofNat 64 i := (hu3_cs .x24 (by decide) (by decide)).trans ((hu2_cs .x24 (by decide) (by decide)).trans hsi_u1)
  have hd6_10 : d6.getReg .x10 = BitVec.ofNat 64 (m.rEntry c i) := by
    have hil : i * c.L_r < 2 ^ 40 := by have := Nat.mul_le_mul (show i ≤ 2 ^ 16 by omega) (show c.L_r ≤ 2 ^ 20 by omega); omega
    rw [hrd6 .x10 (by decide), hrd5 .x10 (by decide), hrd4 .x10 (by decide), hx10_d3, hx6_d2,
        show rdW d1 (m.desc_ptr + 8 * 5) = rdW u3 (m.desc_ptr + 8 * 5) by unfold rdW MachineState.getMem; rw [hmd1, hmd0],
        (hinv_u3.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.2.1, hrd2 .x5 (by decide), hx5_d1, hx5_d0, hsi_u3, hinv_u3.hs5,
        bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]; rfl
  obtain ⟨u4, ru4, hpu4, hru4, hmu4, hcopy4⟩ :=
    biCopy_spec ctx.sl_copy (ctx.hm.rEntry_buf hi) (BufOk.prefix ctx.hm.res_buf.toRead (by omega))
      (by right; have h1 : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hi; rw [Nat.succ_mul] at h1
          rcases ctx.hm.hdisj_rscr with h | h <;> [left; right] <;> unfold DiagIsqrtMem.rEntry DiagIsqrtMem.resPtr DiagIsqrtCfg.scratchWords at * <;> omega)
      (by omega) (ctx.ret_ok (k := 44) (by decide)) hpd6 hx1_d6 hd6_10
      ((hrd6 .x11 (by decide)).trans ((hrd5 .x11 (by decide)).trans (hx11_d4.trans ((hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans ((hrd0 .x22 (by decide)).trans hinv_u3.hs6)))))))
      ((hrd6 .x12 (by decide)).trans (hx12_d5.trans ((hrd4 .x21 (by decide)).trans ((hrd3 .x21 (by decide)).trans ((hrd2 .x21 (by decide)).trans ((hrd1 .x21 (by decide)).trans ((hrd0 .x21 (by decide)).trans hinv_u3.hs5)))))))
  have hu4_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u4.getReg r = u3.getReg r := fun r hcs h1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru4 r hnt.1).trans ((hrd6 r h1).trans ((hrd5 r hnt.2.2.2).trans ((hrd4 r hnt.2.2.1).trans ((hrd3 r hnt.2.1).trans ((hrd2 r hnt.1.2.1).trans ((hrd1 r hnt.1.1).trans (hrd0 r hnt.1.1)))))))
  obtain ⟨e1, re1, hpe1, hme1, hx24_e1, hre1⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_body (k := 23) (by decide) rfl (by omega) hpu4) hpu4 (by decide) ((hu4_cs .x24 (by decide) (by decide)).trans hsi_u3) (by decide)
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_body (k := 24) (by decide) rfl (by omega) hpe1) hpe1 (pcAt_jl base (by omega) (by decide) (by decide))
  have hmem_u4 : MemOnlyIn u3 sf (m.rEntry c i) (m.rEntry c i + 8 * c.L_r) :=
    ((MemOnlyIn.of_mem_eq hmd6 _ _).trans hmu4).trans (MemOnlyIn.of_mem_eq (hmf.trans hme1) _ _)
  have hinv_sf : DIInv c m s0 sf := hinv_u3.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a (m.rEntry c i) (m.rEntry c i + 8 * c.L_r)) hmem_u4 fun _ h1 h2 => ⟨h1, h2⟩)
    (fun _ ⟨h1, h2⟩ => Or.inl (by have : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hi; rw [Nat.succ_mul] at this; unfold DiagIsqrtMem.rEntry at *; exact ⟨by omega, by omega⟩))
    (fun j hj ⟨h1, h2⟩ => by have : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hi; rw [Nat.succ_mul] at this
                             have : 10 ≤ c.scratchWords := by unfold DiagIsqrtCfg.scratchWords; omega
                             rcases ctx.hm.hdisj_rscr with h | h <;> unfold DiagIsqrtMem.rEntry at * <;> omega)
    (fun r hr => (hrf r).trans ((hre1 r hr.toCS.2.2).trans (hu4_cs r hr.toCS.1 hr.toCS.2.1)))
    (fun r hr => (hrf r).trans ((hre1 r (by rcases hr with rfl | rfl | rfl <;> decide)).trans (hu4_cs r (by rcases hr with rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl <;> decide))))
  have hres_sf : getU sf (m.rEntry c i) c.L_r = Nat.sqrt (getU s0 (m.dEntry c i) c.L_D * 2 ^ (64 * c.shiftQ)) := by
    have heq : getU sf (m.rEntry c i) c.L_r = getU u3 m.resPtr c.L_r :=
      getU_congr_ptr fun w hw => by
        calc rdW sf (m.rEntry c i + 8 * w) = rdW u4 (m.rEntry c i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmf, hme1]
          _ = rdW d6 (m.resPtr + 8 * w) := hcopy4 w hw
          _ = rdW u3 (m.resPtr + 8 * w) := by unfold rdW MachineState.getMem; rw [hmd6]
    exact heq.trans hsqrt3
  have hr_b := ((((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7
  have hr_d := (((((rd0.thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6
  have hrun := ((((((GuardedRunsLe.of_exact (((ra0.thenDo ra1).thenDo ra2).thenDo ra3)).thenDo ru1).thenDo
    (GuardedRunsLe.of_exact hr_b)).thenDo ru2).thenDo
    (GuardedRunsLe.of_exact (((rc0.thenDo rc1).thenDo rc2).thenDo rc3))).thenDo ru3).thenDo
    (GuardedRunsLe.of_exact hr_d) |>.thenDo ru4 |>.thenDo (GuardedRunsLe.of_exact (re1.thenDo rsf))
  exact ⟨sf, hrun.mono (by unfold diagIsqrtStepCyc; omega) (by unfold diagIsqrtStepCyc; omega), hpf, hinv_sf,
    (hrf .x24).trans hx24_e1,
    ((MemExcept.of_memOnlyIn hmem_u1 fun _ h1 h2 => Or.inr (by unfold DiagIsqrtMem.resPtr DiagIsqrtMem.radPtr DiagIsqrtCfg.scratchWords at *; exact ⟨by omega, by omega⟩)).trans
      (MemExcept.of_memOnlyIn hmem_u2 fun _ h1 h2 => Or.inr (by unfold DiagIsqrtMem.resPtr DiagIsqrtMem.radPtr DiagIsqrtCfg.scratchWords at *; exact ⟨by omega, by omega⟩))).trans
      ((hmem_u3.mono fun _ h => Or.inr h).trans (MemExcept.of_memOnlyIn hmem_u4 fun _ h1 h2 => Or.inl ⟨h1, h2⟩)),
    hres_sf⟩

/-- **Master Relocatable Spec for `diagIsqrtCode` (148 instrs):**
Computes `R_int[i] = Nat.sqrt (D[i] * 2^(64 * shiftQ))` for every `i < k`. -/
theorem diagIsqrt_spec {regions : MemoryRegions} {image : Image}
    {base ret : Nat} {c : DiagIsqrtCfg} {m : DiagIsqrtMem} {s0 : State}
    (hslice : SliceAt image base diagIsqrtCode) (hc : c.Valid) (hm : m.Ok regions image c)
    (hdesc : m.DescMatches c s0) (hbase : 0x1000 + 4 * (base + diagIsqrtCode.length) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (diagIsqrtTotalCyc c) (diagIsqrtTotalCyc c) ∧
      sf.pc = pcAt ret ∧ (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      (∀ i < c.k, getU sf (m.rEntry c i) c.L_r = Nat.sqrt (getU s0 (m.dEntry c i) c.L_D * 2 ^ (64 * c.shiftQ))) := by
  have ctx : DICtx regions image base c m s0 := ⟨hslice, hc, hm, hdesc, by rw [diagIsqrtCode_length] at hbase; exact hbase⟩
  have hk := hc.hk_bound; have hsw : 10 ≤ c.scratchWords := by unfold DiagIsqrtCfg.scratchWords; omega
  obtain ⟨p1, rp1, hpp1, hinv1, hsi1⟩ := diagIsqrt_prologue ctx hpc hx10
  let Inv : Nat → State → Prop := fun i u =>
    u.pc = pcAt (base + 21) ∧ DIInv c m s0 u ∧ u.getReg .x24 = BitVec.ofNat 64 i ∧
    ∀ j < i, getU u (m.rEntry c j) c.L_r = Nat.sqrt (getU s0 (m.dEntry c j) c.L_D * 2 ^ (64 * c.shiftQ))
  have hstep : ∀ i u, i < c.k → Inv i u →
      ∃ u', GuardedRunsLe regions image u u' (diagIsqrtStepCyc c) (diagIsqrtStepCyc c) ∧ MemExcept u u' (m.ModRange c) ∧ Inv (i + 1) u' := by
    intro i u hi ⟨hp_i, hinv_i, hsi_i, hr_i⟩
    obtain ⟨u', ru', hp', hinv', hsi', hmem', hri'⟩ := diagIsqrt_iter_step ctx hinv_i hi hp_i hsi_i
    refine ⟨u', ru', hmem'.mono fun _ h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; have : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hi; rw [Nat.succ_mul] at this
        unfold DiagIsqrtMem.rEntry at *; exact ⟨by omega, by omega⟩
      · right; unfold DiagIsqrtMem.resPtr at h1; exact ⟨by omega, h2⟩, hp', hinv', hsi', fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji; exact hri'
    · have hdisj_jr : m.rEntry c j + 8 * c.L_r ≤ m.rEntry c i := by
        unfold DiagIsqrtMem.rEntry; have : (j + 1) * c.L_r ≤ i * c.L_r := Nat.mul_le_mul_right c.L_r (by omega); rw [Nat.succ_mul] at this; omega
      have hdisj_js : m.rEntry c j + 8 * c.L_r ≤ m.scratch_ptr ∨ m.scratch_ptr + 8 * c.scratchWords ≤ m.rEntry c j := by
        have : (j + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r (by omega); rw [Nat.succ_mul] at this
        rcases hm.hdisj_rscr with h | h <;> [left; right] <;> unfold DiagIsqrtMem.rEntry at * <;> omega
      exact (getU_congr fun w hw => hmem'.rdW_eq (by have := (hm.rEntry_buf (show j < c.k by omega)).lt_pow64; omega) (by
        rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
        · omega
        · unfold DiagIsqrtMem.resPtr at h1; rcases hdisj_js with h' | h' <;> omega)).trans (hr_i j (by omega))
  obtain ⟨p2, rloop, _, hpp2, hinv2, hsi2, hr2⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemExcept a b (m.ModRange c)) (fun u => MemExcept.refl u _) (fun _ _ _ => MemExcept.trans) c.k hstep
      ⟨hpp1, hinv1, hsi1, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hge : (p2.getReg .x18).toNat ≤ (p2.getReg .x24).toNat := by rw [hsi2, hinv2.hs2, bv64_toNat_eq (by omega)]
  obtain ⟨e0, re0, hpe0, hme0, hre0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_body (k := 0) (by decide) rfl (by omega) hpp2) hpp2 hge (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨e1, re1, hpe1, hme1, hx1_1, hre1⟩ := step_ld_off (i := 0) (fetch_sub ctx.sl_epi (k := 0) (by decide) rfl (by omega) hpe0) hpe0 hm.hscr.toRead (by omega) ((hre0 .x9).trans hinv2.hs1) (by decide) (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx8_2, hre2⟩ := step_ld_off (i := 1) (fetch_sub ctx.sl_epi (k := 1) (by decide) rfl (by omega) hpe1) hpe1 hm.hscr.toRead (by omega) ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)) (by decide) (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hx18_3, hre3⟩ := step_ld_off (i := 3) (fetch_sub ctx.sl_epi (k := 2) (by decide) rfl (by omega) hpe2) hpe2 hm.hscr.toRead (by omega) ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1))) (by decide) (by decide)
  obtain ⟨e4, re4, hpe4, hme4, hx19_4, hre4⟩ := step_ld_off (i := 4) (fetch_sub ctx.sl_epi (k := 3) (by decide) rfl (by omega) hpe3) hpe3 hm.hscr.toRead (by omega) ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)))) (by decide) (by decide)
  obtain ⟨e5, re5, hpe5, hme5, hx20_5, hre5⟩ := step_ld_off (i := 5) (fetch_sub ctx.sl_epi (k := 4) (by decide) rfl (by omega) hpe4) hpe4 hm.hscr.toRead (by omega) ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1))))) (by decide) (by decide)
  obtain ⟨e6, re6, hpe6, hme6, hx21_6, hre6⟩ := step_ld_off (i := 6) (fetch_sub ctx.sl_epi (k := 5) (by decide) rfl (by omega) hpe5) hpe5 hm.hscr.toRead (by omega) ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)))))) (by decide) (by decide)
  obtain ⟨e7, re7, hpe7, hme7, hx22_7, hre7⟩ := step_ld_off (i := 7) (fetch_sub ctx.sl_epi (k := 6) (by decide) rfl (by omega) hpe6) hpe6 hm.hscr.toRead (by omega) ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1))))))) (by decide) (by decide)
  obtain ⟨e8, re8, hpe8, hme8, hx23_8, hre8⟩ := step_ld_off (i := 8) (fetch_sub ctx.sl_epi (k := 7) (by decide) rfl (by omega) hpe7) hpe7 hm.hscr.toRead (by omega) ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)))))))) (by decide) (by decide)
  obtain ⟨e9, re9, hpe9, hme9, hx24_9, hre9⟩ := step_ld_off (i := 9) (fetch_sub ctx.sl_epi (k := 8) (by decide) rfl (by omega) hpe8) hpe8 hm.hscr.toRead (by omega) ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1))))))))) (by decide) (by decide)
  obtain ⟨e10, re10, hpe10, hme10, hx9_10, hre10⟩ := step_ld_off (i := 2) (fetch_sub ctx.sl_epi (k := 9) (by decide) rfl (by omega) hpe9) hpe9 hm.hscr.toRead (by omega) ((hre9 .x9 (by decide)).trans ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)))))))))) (by decide) (by decide)
  have hm_e10 : e10.mem = p2.mem := hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hme0)))))))))
  have he10_ra : e10.getReg .x1 = pcAt ret := by
    rw [hre10 .x1 (by decide), hre9 .x1 (by decide), hre8 .x1 (by decide), hre7 .x1 (by decide), hre6 .x1 (by decide),
        hre5 .x1 (by decide), hre4 .x1 (by decide), hre3 .x1 (by decide), hre2 .x1 (by decide), hx1_1]
    unfold rdW MachineState.getMem; rw [hme0]; exact (hinv2.hsave 0 (by decide)).trans hra
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_sub ctx.sl_epi (k := 10) (by decide) rfl (by omega) hpe10) hpe10 he10_ra hret
  have hm_sf : sf.mem = p2.mem := hmf.trans hm_e10
  have hr_epi := ((((((((((re0.thenDo re1).thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10).thenDo rsf
  have hrun := ((GuardedRunsLe.of_exact rp1).thenDo rloop).thenDo (GuardedRunsLe.of_exact hr_epi)
  refine ⟨sf, hrun.mono (by unfold diagIsqrtTotalCyc; omega) (by unfold diagIsqrtTotalCyc; omega), hpf, fun r hcs => ?_,
    hinv2.hmod.trans (MemExcept.of_mem_eq hm_sf _),
    fun i hi => (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_sf]).trans (hr2 i hi)⟩
  rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hrf .x1).trans (he10_ra.trans hra.symm)
  · rw [hrf .x8, hre10 .x8 (by decide), hre9 .x8 (by decide), hre8 .x8 (by decide), hre7 .x8 (by decide), hre6 .x8 (by decide), hre5 .x8 (by decide), hre4 .x8 (by decide), hre3 .x8 (by decide), hx8_2]; unfold rdW MachineState.getMem; rw [hme1, hme0]; exact hinv2.hsave 1 (by decide)
  · rw [hrf .x9, hx9_10]; unfold rdW MachineState.getMem; rw [hme9, hme8, hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 2 (by decide)
  · rw [hrf .x18, hre10 .x18 (by decide), hre9 .x18 (by decide), hre8 .x18 (by decide), hre7 .x18 (by decide), hre6 .x18 (by decide), hre5 .x18 (by decide), hre4 .x18 (by decide), hx18_3]; unfold rdW MachineState.getMem; rw [hme2, hme1, hme0]; exact hinv2.hsave 3 (by decide)
  · rw [hrf .x19, hre10 .x19 (by decide), hre9 .x19 (by decide), hre8 .x19 (by decide), hre7 .x19 (by decide), hre6 .x19 (by decide), hre5 .x19 (by decide), hx19_4]; unfold rdW MachineState.getMem; rw [hme3, hme2, hme1, hme0]; exact hinv2.hsave 4 (by decide)
  · rw [hrf .x20, hre10 .x20 (by decide), hre9 .x20 (by decide), hre8 .x20 (by decide), hre7 .x20 (by decide), hre6 .x20 (by decide), hx20_5]; unfold rdW MachineState.getMem; rw [hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 5 (by decide)
  · rw [hrf .x21, hre10 .x21 (by decide), hre9 .x21 (by decide), hre8 .x21 (by decide), hre7 .x21 (by decide), hx21_6]; unfold rdW MachineState.getMem; rw [hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 6 (by decide)
  · rw [hrf .x22, hre10 .x22 (by decide), hre9 .x22 (by decide), hre8 .x22 (by decide), hx22_7]; unfold rdW MachineState.getMem; rw [hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 7 (by decide)
  · rw [hrf .x23, hre10 .x23 (by decide), hre9 .x23 (by decide), hx23_8]; unfold rdW MachineState.getMem; rw [hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 8 (by decide)
  · rw [hrf .x24, hre10 .x24 (by decide), hx24_9]; unfold rdW MachineState.getMem; rw [hme8, hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 9 (by decide)
  · exact (hrf .x25).trans ((hre10 .x25 (by decide)).trans ((hre9 .x25 (by decide)).trans ((hre8 .x25 (by decide)).trans ((hre7 .x25 (by decide)).trans ((hre6 .x25 (by decide)).trans ((hre5 .x25 (by decide)).trans ((hre4 .x25 (by decide)).trans ((hre3 .x25 (by decide)).trans ((hre2 .x25 (by decide)).trans ((hre1 .x25 (by decide)).trans ((hre0 .x25).trans (hinv2.hcs_hi .x25 (Or.inl rfl)))))))))))))
  · exact (hrf .x26).trans ((hre10 .x26 (by decide)).trans ((hre9 .x26 (by decide)).trans ((hre8 .x26 (by decide)).trans ((hre7 .x26 (by decide)).trans ((hre6 .x26 (by decide)).trans ((hre5 .x26 (by decide)).trans ((hre4 .x26 (by decide)).trans ((hre3 .x26 (by decide)).trans ((hre2 .x26 (by decide)).trans ((hre1 .x26 (by decide)).trans ((hre0 .x26).trans (hinv2.hcs_hi .x26 (Or.inr (Or.inl rfl))))))))))))))
  · exact (hrf .x27).trans ((hre10 .x27 (by decide)).trans ((hre9 .x27 (by decide)).trans ((hre8 .x27 (by decide)).trans ((hre7 .x27 (by decide)).trans ((hre6 .x27 (by decide)).trans ((hre5 .x27 (by decide)).trans ((hre4 .x27 (by decide)).trans ((hre3 .x27 (by decide)).trans ((hre2 .x27 (by decide)).trans ((hre1 .x27 (by decide)).trans ((hre0 .x27).trans (hinv2.hcs_hi .x27 (Or.inr (Or.inr rfl))))))))))))))

-- =====================================================================
-- Section 2: Relocatable `diagFloorMaxCode` (96 instrs)
-- =====================================================================

/-- Configuration for `diagFloorMaxCode`: clamps `R_fl[i] = max (R[i]) tau` and computes `M = max_i R_fl[i]`. -/
structure DiagFloorCfg where
  k   : Nat
  L_r : Nat
  deriving DecidableEq, Repr

namespace DiagFloorCfg

def scratchWords : Nat := 10

structure Valid (c : DiagFloorCfg) : Prop where
  hk_pos    : 1 ≤ c.k
  hk_bound  : c.k ≤ 2 ^ 16
  hLr_pos   : 1 ≤ c.L_r
  hLr_bound : c.L_r < 2 ^ 20

end DiagFloorCfg

/-- Memory pointers for `diagFloorMaxCode` (`desc[0..6] = k, L_r, r_in, tau, r_fl, m_out, scratch`). -/
structure DiagFloorMem where
  desc_ptr    : Nat
  r_in_ptr    : Nat
  tau_ptr     : Nat
  r_fl_ptr    : Nat
  m_out_ptr   : Nat
  scratch_ptr : Nat
  deriving DecidableEq, Repr

namespace DiagFloorMem

def rInEntry (c : DiagFloorCfg) (m : DiagFloorMem) (i : Nat) : Nat := m.r_in_ptr + 8 * (i * c.L_r)
def rFlEntry (c : DiagFloorCfg) (m : DiagFloorMem) (i : Nat) : Nat := m.r_fl_ptr + 8 * (i * c.L_r)

def ModRange (c : DiagFloorCfg) (m : DiagFloorMem) (a : Nat) : Prop :=
  InRange a m.r_fl_ptr (m.r_fl_ptr + 8 * (c.k * c.L_r)) ∨
  InRange a m.m_out_ptr (m.m_out_ptr + 8 * c.L_r) ∨
  InRange a m.scratch_ptr (m.scratch_ptr + 80)

def DescMatches (c : DiagFloorCfg) (m : DiagFloorMem) (s : State) : Prop :=
  rdW s (m.desc_ptr + 0)  = BitVec.ofNat 64 c.k ∧
  rdW s (m.desc_ptr + 8)  = BitVec.ofNat 64 c.L_r ∧
  rdW s (m.desc_ptr + 16) = BitVec.ofNat 64 m.r_in_ptr ∧
  rdW s (m.desc_ptr + 24) = BitVec.ofNat 64 m.tau_ptr ∧
  rdW s (m.desc_ptr + 32) = BitVec.ofNat 64 m.r_fl_ptr ∧
  rdW s (m.desc_ptr + 40) = BitVec.ofNat 64 m.m_out_ptr ∧
  rdW s (m.desc_ptr + 48) = BitVec.ofNat 64 m.scratch_ptr

structure Ok (regions : MemoryRegions) (image : Image) (c : DiagFloorCfg) (m : DiagFloorMem) : Prop where
  hdesc       : BufOk regions image m.desc_ptr 7 false
  hrin        : BufOk regions image m.r_in_ptr (c.k * c.L_r) false
  htau        : BufOk regions image m.tau_ptr c.L_r false
  hrfl        : BufOk regions image m.r_fl_ptr (c.k * c.L_r) true
  hmout       : BufOk regions image m.m_out_ptr c.L_r true
  hscr        : BufOk regions image m.scratch_ptr 10 true
  hdisj_fr    : CompRoundMem.Disj m.r_fl_ptr (8 * (c.k * c.L_r)) m.r_in_ptr (8 * (c.k * c.L_r))
  hdisj_ft    : CompRoundMem.Disj m.r_fl_ptr (8 * (c.k * c.L_r)) m.tau_ptr (8 * c.L_r)
  hdisj_fm    : CompRoundMem.Disj m.r_fl_ptr (8 * (c.k * c.L_r)) m.m_out_ptr (8 * c.L_r)
  hdisj_fs    : CompRoundMem.Disj m.r_fl_ptr (8 * (c.k * c.L_r)) m.scratch_ptr 80
  hdisj_mr    : CompRoundMem.Disj m.m_out_ptr (8 * c.L_r) m.r_in_ptr (8 * (c.k * c.L_r))
  hdisj_mt    : CompRoundMem.Disj m.m_out_ptr (8 * c.L_r) m.tau_ptr (8 * c.L_r)
  hdisj_ms    : CompRoundMem.Disj m.m_out_ptr (8 * c.L_r) m.scratch_ptr 80
  hdisj_sr    : CompRoundMem.Disj m.scratch_ptr 80 m.r_in_ptr (8 * (c.k * c.L_r))
  hdisj_st    : CompRoundMem.Disj m.scratch_ptr 80 m.tau_ptr (8 * c.L_r)
  hdisj_sdes  : CompRoundMem.Disj m.scratch_ptr 80 m.desc_ptr 56

theorem Ok.rInEntry_buf {regions image c m i} (h : Ok regions image c m) (hi : i < c.k) :
    BufOk regions image (m.rInEntry c i) c.L_r false :=
  h.hrin.sub (by have : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hi; rw [Nat.succ_mul] at this; omega)

theorem Ok.rFlEntry_buf {regions image c m i} (h : Ok regions image c m) (hi : i < c.k) :
    BufOk regions image (m.rFlEntry c i) c.L_r true :=
  h.hrfl.sub (by have : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hi; rw [Nat.succ_mul] at this; omega)

end DiagFloorMem

def dfOffZero : Nat := 61
def dfOffCopy : Nat := 69
def dfOffCmpU : Nat := 79

/-- `diagFloorMaxCode` prologue (22 instrs, `0..21`). -/
def dfPrologueCode : List Instruction :=
  [ .base (.LD   .x5  .x10 (48 : BitVec 12))          -- 0:  scratch_ptr
  , .base (.SD   .x5  .x1  (0  : BitVec 12))          -- 1:  save x1
  , .base (.SD   .x5  .x8  (8  : BitVec 12))          -- 2:  save x8
  , .base (.SD   .x5  .x9  (16 : BitVec 12))          -- 3:  save x9
  , .base (.SD   .x5  .x18 (24 : BitVec 12))          -- 4:  save x18
  , .base (.SD   .x5  .x19 (32 : BitVec 12))          -- 5:  save x19
  , .base (.SD   .x5  .x20 (40 : BitVec 12))          -- 6:  save x20
  , .base (.SD   .x5  .x21 (48 : BitVec 12))          -- 7:  save x21
  , .base (.SD   .x5  .x22 (56 : BitVec 12))          -- 8:  save x22
  , .base (.SD   .x5  .x23 (64 : BitVec 12))          -- 9:  save x23
  , .base (.SD   .x5  .x24 (72 : BitVec 12))          -- 10: save x24
  , .base (.ADDI .x9  .x5  (0  : BitVec 12))          -- 11: x9  = scratch_ptr
  , .base (.LD   .x18 .x10 (0  : BitVec 12))          -- 12: x18 = k
  , .base (.LD   .x19 .x10 (8  : BitVec 12))          -- 13: x19 = L_r
  , .base (.LD   .x8  .x10 (16 : BitVec 12))          -- 14: x8  = r_in_ptr
  , .base (.LD   .x20 .x10 (24 : BitVec 12))          -- 15: x20 = tau_ptr
  , .base (.LD   .x21 .x10 (32 : BitVec 12))          -- 16: x21 = r_fl_ptr
  , .base (.LD   .x22 .x10 (40 : BitVec 12))          -- 17: x22 = m_out_ptr
  , .base (.ADDI .x10 .x22 (0  : BitVec 12))          -- 18: m_out_ptr
  , .base (.ADDI .x11 .x19 (0  : BitVec 12))          -- 19: L_r
  , .base (.JAL  .x1  (relJalOff 20 dfOffZero))       -- 20: biZero(m_out_ptr, L_r)
  , .base (.ADDI .x23 .x0  (0  : BitVec 12))          -- 21: i = 0
  ]

/-- `diagFloorMaxCode` loop body (28 instrs, `22..49`). -/
def dfBodyCode : List Instruction :=
  [ .base (.BGEU .x23 .x18 (relBranchOff 22 50))      -- 22 (0):  if i >= k goto epi (50)
  , .base (.MUL  .x5  .x23 .x19)                      -- 23 (1):  i * L_r
  , .base (.SLLI .x5  .x5  (3#6))                     -- 24 (2):  8 * i * L_r
  , .base (.ADD  .x24 .x8  .x5)                       -- 25 (3):  x24 = r_in[i]
  , .base (.ADDI .x10 .x24 (0  : BitVec 12))          -- 26 (4):  r_in[i]
  , .base (.ADDI .x11 .x20 (0  : BitVec 12))          -- 27 (5):  tau_ptr
  , .base (.ADDI .x12 .x19 (0  : BitVec 12))          -- 28 (6):  L_r
  , .base (.JAL  .x1  (relJalOff 29 dfOffCmpU))       -- 29 (7):  biCmpU(r_in[i], tau, L_r)
  , .base (.ADDI .x11 .x24 (0  : BitVec 12))          -- 30 (8):  src = r_in[i]
  , .base (.BGE  .x10 .x0  (relBranchOff 31 33))      -- 31 (9):  if R[i] >= tau keep r_in[i]
  , .base (.ADDI .x11 .x20 (0  : BitVec 12))          -- 32 (10): else src = tau_ptr
  , .base (.MUL  .x5  .x23 .x19)                      -- 33 (11): i * L_r
  , .base (.SLLI .x5  .x5  (3#6))                     -- 34 (12): 8 * i * L_r
  , .base (.ADD  .x24 .x21 .x5)                       -- 35 (13): x24 = r_fl[i]
  , .base (.ADDI .x10 .x24 (0  : BitVec 12))          -- 36 (14): dst = r_fl[i]
  , .base (.ADDI .x12 .x19 (0  : BitVec 12))          -- 37 (15): L_r
  , .base (.JAL  .x1  (relJalOff 38 dfOffCopy))       -- 38 (16): biCopy(r_fl[i], src, L_r)
  , .base (.ADDI .x10 .x22 (0  : BitVec 12))          -- 39 (17): m_out_ptr
  , .base (.ADDI .x11 .x24 (0  : BitVec 12))          -- 40 (18): r_fl[i]
  , .base (.ADDI .x12 .x19 (0  : BitVec 12))          -- 41 (19): L_r
  , .base (.JAL  .x1  (relJalOff 42 dfOffCmpU))       -- 42 (20): biCmpU(m_out, r_fl[i], L_r)
  , .base (.BGE  .x10 .x0  (relBranchOff 43 48))      -- 43 (21): if M >= R_fl[i] skip update
  , .base (.ADDI .x10 .x22 (0  : BitVec 12))          -- 44 (22): m_out_ptr
  , .base (.ADDI .x11 .x24 (0  : BitVec 12))          -- 45 (23): r_fl[i]
  , .base (.ADDI .x12 .x19 (0  : BitVec 12))          -- 46 (24): L_r
  , .base (.JAL  .x1  (relJalOff 47 dfOffCopy))       -- 47 (25): biCopy(m_out, r_fl[i], L_r)
  , .base (.ADDI .x23 .x23 (1  : BitVec 12))          -- 48 (26): i++
  , .base (.JAL  .x0  (relJalOff 49 22))              -- 49 (27): goto 22
  ]

/-- `diagFloorMaxCode` epilogue (11 instrs, `50..60`, identical to `diEpilogueCode`). -/
def dfEpilogueCode : List Instruction := diEpilogueCode

def diagFloorMainCode : List Instruction := dfPrologueCode ++ dfBodyCode ++ dfEpilogueCode

/-- Full relocatable `diagFloorMaxCode` (96 instrs): clamps `R_fl[i] = max(R[i], tau)` & `M = max_i R_fl[i]`. -/
def diagFloorMaxCode : List Instruction :=
  diagFloorMainCode ++ biZeroCode ++ biCopyCode ++ biCmpUCode

theorem dfPrologueCode_length : dfPrologueCode.length = 22 := rfl
theorem dfBodyCode_length : dfBodyCode.length = 28 := rfl
theorem dfEpilogueCode_length : dfEpilogueCode.length = 11 := rfl
theorem diagFloorMainCode_length : diagFloorMainCode.length = 61 := rfl

theorem diagFloorMaxCode_length : diagFloorMaxCode.length = 96 := by
  unfold diagFloorMaxCode
  simp only [List.length_append, diagFloorMainCode_length, biZeroCode_len', biCopyCode_len', biCmpUCode_len']

theorem diagFloorMaxCode_encodable : diagFloorMaxCode.all isEncodable = true := by
  unfold diagFloorMaxCode diagFloorMainCode dfEpilogueCode
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, biZeroCode_encodable⟩, biCopyCode_encodable⟩, biCmpUCode_encodable⟩

def diagFloorStepCyc (c : DiagFloorCfg) : Nat := 44 + 38 * c.L_r
def diagFloorTotalCyc (c : DiagFloorCfg) : Nat := 37 + 6 * c.L_r + c.k * diagFloorStepCyc c

private structure DFCtx (regions : MemoryRegions) (image : Image) (base : Nat)
    (c : DiagFloorCfg) (m : DiagFloorMem) (s0 : State) : Prop where
  hslice : SliceAt image base diagFloorMaxCode
  hc     : c.Valid
  hm     : m.Ok regions image c
  hdesc  : m.DescMatches c s0
  hbase  : 0x1000 + 4 * (base + 96) < 2 ^ 64

private theorem DFCtx.ret_ok {regions image base c m s0} (ctx : DFCtx regions image base c m s0)
    {k : Nat} (hk : k ≤ 96) : 0x1000 + 4 * (base + k) < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hk base)) 0x1000) ctx.hbase

private theorem DFCtx.sl_pro {regions image base c m s0} (ctx : DFCtx regions image base c m s0) :
    SliceAt image (base + 0) dfPrologueCode := by
  have := ctx.hslice.left.left.left.left.left; rwa [Nat.add_zero]
private theorem DFCtx.sl_body {regions image base c m s0} (ctx : DFCtx regions image base c m s0) :
    SliceAt image (base + 22) dfBodyCode := by
  have := ctx.hslice.left.left.left.left.right; rwa [dfPrologueCode_length] at this
private theorem DFCtx.sl_epi {regions image base c m s0} (ctx : DFCtx regions image base c m s0) :
    SliceAt image (base + 50) dfEpilogueCode := by
  have := ctx.hslice.left.left.left.right; rwa [List.length_append, dfPrologueCode_length, dfBodyCode_length] at this
private theorem DFCtx.sl_zero {regions image base c m s0} (ctx : DFCtx regions image base c m s0) :
    SliceAt image (base + dfOffZero) biZeroCode := by
  have := ctx.hslice.left.left.right; rwa [diagFloorMainCode_length] at this
private theorem DFCtx.sl_copy {regions image base c m s0} (ctx : DFCtx regions image base c m s0) :
    SliceAt image (base + dfOffCopy) biCopyCode := by
  have := ctx.hslice.left.right; rwa [List.length_append, diagFloorMainCode_length, biZeroCode_len'] at this
private theorem DFCtx.sl_cmpu {regions image base c m s0} (ctx : DFCtx regions image base c m s0) :
    SliceAt image (base + dfOffCmpU) biCmpUCode := by
  have := ctx.hslice.right; rwa [List.length_append, List.length_append, diagFloorMainCode_length, biZeroCode_len', biCopyCode_len'] at this

private abbrev DFReg (r : Reg) : Prop :=
  r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22

private theorem DFReg.toCS {r : Reg} (h : DFReg r) : IsCalleeSaved r ∧ r ≠ .x1 ∧ r ≠ .x23 ∧ r ≠ .x24 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private structure DFInv (c : DiagFloorCfg) (m : DiagFloorMem) (s0 st : State) : Prop where
  hs0 : st.getReg .x8  = BitVec.ofNat 64 m.r_in_ptr
  hs1 : st.getReg .x9  = BitVec.ofNat 64 m.scratch_ptr
  hs2 : st.getReg .x18 = BitVec.ofNat 64 c.k
  hs3 : st.getReg .x19 = BitVec.ofNat 64 c.L_r
  hs4 : st.getReg .x20 = BitVec.ofNat 64 m.tau_ptr
  hs5 : st.getReg .x21 = BitVec.ofNat 64 m.r_fl_ptr
  hs6 : st.getReg .x22 = BitVec.ofNat 64 m.m_out_ptr
  hsave : ∀ j < 10, rdW st (m.scratch_ptr + 8 * j) = s0.getReg (saveReg10 j)
  hmod : MemExcept s0 st (m.ModRange c)
  hcs_hi : ∀ r, (r = .x25 ∨ r = .x26 ∨ r = .x27) → st.getReg r = s0.getReg r

private theorem DFInv.rin_getU {regions image base c m s0 st} (inv : DFInv c m s0 st)
    (ctx : DFCtx regions image base c m s0) {i : Nat} (hi : i < c.k) :
    getU st (m.rInEntry c i) c.L_r = getU s0 (m.rInEntry c i) c.L_r :=
  getU_congr fun w hw => inv.hmod.rdW_eq (by have := (ctx.hm.rInEntry_buf hi).lt_pow64; omega) (by
    have h1 : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hi; rw [Nat.succ_mul] at h1
    rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩)
    · rcases ctx.hm.hdisj_fr with h | h <;> unfold DiagFloorMem.rInEntry at * <;> omega
    · rcases ctx.hm.hdisj_mr with h | h <;> unfold DiagFloorMem.rInEntry at * <;> omega
    · rcases ctx.hm.hdisj_sr with h | h <;> unfold DiagFloorMem.rInEntry at * <;> omega)

private theorem DFInv.tau_getU {regions image base c m s0 st} (inv : DFInv c m s0 st)
    (ctx : DFCtx regions image base c m s0) : getU st m.tau_ptr c.L_r = getU s0 m.tau_ptr c.L_r :=
  getU_congr fun w hw => inv.hmod.rdW_eq (by have := ctx.hm.htau.lt_pow64; omega) (by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases ctx.hm.hdisj_ft with h | h <;> omega
    · rcases ctx.hm.hdisj_mt with h | h <;> omega
    · rcases ctx.hm.hdisj_st with h | h <;> omega)

private theorem DFInv.preserve {regions image base c m s0 st st'} (inv : DFInv c m s0 st)
    (ctx : DFCtx regions image base c m s0)
    {P : Nat → Prop} (hmem : MemExcept st st' P) (hsub : ∀ a, P a → m.ModRange c a)
    (hnohdr : ∀ j < 10, ¬P (m.scratch_ptr + 8 * j))
    (hreg : ∀ r, DFReg r → st'.getReg r = st.getReg r)
    (hhi : ∀ r, (r = .x25 ∨ r = .x26 ∨ r = .x27) → st'.getReg r = st.getReg r) :
    DFInv c m s0 st' := by
  have hlt : ∀ j < 10, m.scratch_ptr + 8 * j < 2 ^ 64 := fun j hj => by have := ctx.hm.hscr.lt_pow64; omega
  exact ⟨(hreg .x8 (by decide)).trans inv.hs0, (hreg .x9 (by decide)).trans inv.hs1,
    (hreg .x18 (by decide)).trans inv.hs2, (hreg .x19 (by decide)).trans inv.hs3,
    (hreg .x20 (by decide)).trans inv.hs4, (hreg .x21 (by decide)).trans inv.hs5,
    (hreg .x22 (by decide)).trans inv.hs6,
    fun j hj => (hmem.rdW_eq (hlt j hj) (hnohdr j hj)).trans (inv.hsave j hj),
    inv.hmod.trans (hmem.mono hsub), fun r hr => (hhi r hr).trans (inv.hcs_hi r hr)⟩

private theorem cmpValU_lt_iff (a b : Nat) :
    (cmpValU a b).toInt < (0#64 : BitVec 64).toInt ↔ a < b := by
  unfold cmpValU
  by_cases h1 : a < b
  · rw [ite_eq_left h1]; exact ⟨fun _ => h1, fun _ => by decide⟩
  · rw [ite_eq_right h1]
    by_cases h2 : a = b
    · rw [ite_eq_left h2]; exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
    · rw [ite_eq_right h2]; exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩

private theorem diagFloor_prologue {regions image base c m s0}
    (ctx : DFCtx regions image base c m s0) (hpc : s0.pc = pcAt base)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (25 + 6 * c.L_r) (25 + 6 * c.L_r) ∧
      sf.pc = pcAt (base + 22) ∧ DFInv c m s0 sf ∧ sf.getReg .x23 = BitVec.ofNat 64 0 ∧
      getU sf m.m_out_ptr c.L_r = 0 := by
  have hLr := ctx.hc.hLr_pos; have hLb := ctx.hc.hLr_bound
  have hscr64 : m.scratch_ptr + 80 ≤ 2 ^ 64 := by have := ctx.hm.hscr.lt_pow64; omega
  have hpc0 : s0.pc = pcAt (base + 0) := hpc
  obtain ⟨a0, ra0, hpa0, hma0, hx5_0, hra0⟩ := step_ld_off (i := 6) (fetch_sub ctx.sl_pro (k := 0) (by decide) rfl (by omega) hpc0) hpc0 ctx.hm.hdesc (by decide) hx10 (by decide) (by decide)
  have hx5_s : a0.getReg .x5 = BitVec.ofNat 64 m.scratch_ptr := hx5_0.trans ctx.hdesc.2.2.2.2.2.2
  obtain ⟨a1, ra1, hpa1, h1e, h1n, hra1⟩ := step_sd_off (i := 0) (fetch_sub ctx.sl_pro (k := 1) (by decide) rfl (by omega) hpa0) hpa0 ctx.hm.hscr (by decide) hx5_s (by decide)
  obtain ⟨a2, ra2, hpa2, h2e, h2n, hra2⟩ := step_sd_off (i := 1) (fetch_sub ctx.sl_pro (k := 2) (by decide) rfl (by omega) hpa1) hpa1 ctx.hm.hscr (by decide) ((hra1 .x5).trans hx5_s) (by decide)
  obtain ⟨a3, ra3, hpa3, h3e, h3n, hra3⟩ := step_sd_off (i := 2) (fetch_sub ctx.sl_pro (k := 3) (by decide) rfl (by omega) hpa2) hpa2 ctx.hm.hscr (by decide) ((hra2 .x5).trans ((hra1 .x5).trans hx5_s)) (by decide)
  obtain ⟨a4, ra4, hpa4, h4e, h4n, hra4⟩ := step_sd_off (i := 3) (fetch_sub ctx.sl_pro (k := 4) (by decide) rfl (by omega) hpa3) hpa3 ctx.hm.hscr (by decide) ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s))) (by decide)
  obtain ⟨a5, ra5, hpa5, h5e, h5n, hra5⟩ := step_sd_off (i := 4) (fetch_sub ctx.sl_pro (k := 5) (by decide) rfl (by omega) hpa4) hpa4 ctx.hm.hscr (by decide) ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s)))) (by decide)
  obtain ⟨a6, ra6, hpa6, h6e, h6n, hra6⟩ := step_sd_off (i := 5) (fetch_sub ctx.sl_pro (k := 6) (by decide) rfl (by omega) hpa5) hpa5 ctx.hm.hscr (by decide) ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s))))) (by decide)
  obtain ⟨a7, ra7, hpa7, h7e, h7n, hra7⟩ := step_sd_off (i := 6) (fetch_sub ctx.sl_pro (k := 7) (by decide) rfl (by omega) hpa6) hpa6 ctx.hm.hscr (by decide) ((hra6 .x5).trans ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s)))))) (by decide)
  obtain ⟨a8, ra8, hpa8, h8e, h8n, hra8⟩ := step_sd_off (i := 7) (fetch_sub ctx.sl_pro (k := 8) (by decide) rfl (by omega) hpa7) hpa7 ctx.hm.hscr (by decide) ((hra7 .x5).trans ((hra6 .x5).trans ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s))))))) (by decide)
  obtain ⟨a9, ra9, hpa9, h9e, h9n, hra9⟩ := step_sd_off (i := 8) (fetch_sub ctx.sl_pro (k := 9) (by decide) rfl (by omega) hpa8) hpa8 ctx.hm.hscr (by decide) ((hra8 .x5).trans ((hra7 .x5).trans ((hra6 .x5).trans ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s)))))))) (by decide)
  obtain ⟨a10, ra10, hpa10, h10e, h10n, hra10⟩ := step_sd_off (i := 9) (fetch_sub ctx.sl_pro (k := 10) (by decide) rfl (by omega) hpa9) hpa9 ctx.hm.hscr (by decide) ((hra9 .x5).trans ((hra8 .x5).trans ((hra7 .x5).trans ((hra6 .x5).trans ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s))))))))) (by decide)
  have hm_a10 : MemOnlyIn s0 a10 m.scratch_ptr (m.scratch_ptr + 80) := fun a ha hd => by
    rw [h10n a ha (by omega), h9n a ha (by omega), h8n a ha (by omega), h7n a ha (by omega), h6n a ha (by omega),
        h5n a ha (by omega), h4n a ha (by omega), h3n a ha (by omega), h2n a ha (by omega), h1n a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hma0]
  have hra10_all : ∀ r, r ≠ .x5 → a10.getReg r = s0.getReg r := fun r hr =>
    (hra10 r).trans ((hra9 r).trans ((hra8 r).trans ((hra7 r).trans ((hra6 r).trans ((hra5 r).trans ((hra4 r).trans ((hra3 r).trans ((hra2 r).trans ((hra1 r).trans (hra0 r hr))))))))))
  have hsave_a10 : ∀ j < 10, rdW a10 (m.scratch_ptr + 8 * j) = s0.getReg (saveReg10 j) := by
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5n _ (by omega) (by omega), h4n _ (by omega) (by omega), h3n _ (by omega) (by omega), h2n _ (by omega) (by omega), h1e, hra0 .x1 (by decide)]; rfl
    · rw [h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5n _ (by omega) (by omega), h4n _ (by omega) (by omega), h3n _ (by omega) (by omega), h2e, hra1 .x8, hra0 .x8 (by decide)]; rfl
    · rw [h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5n _ (by omega) (by omega), h4n _ (by omega) (by omega), h3e, hra2 .x9, hra1 .x9, hra0 .x9 (by decide)]; rfl
    · rw [h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5n _ (by omega) (by omega), h4e, hra3 .x18, hra2 .x18, hra1 .x18, hra0 .x18 (by decide)]; rfl
    · rw [h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5e, hra4 .x19, hra3 .x19, hra2 .x19, hra1 .x19, hra0 .x19 (by decide)]; rfl
    · rw [h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6e, hra5 .x20, hra4 .x20, hra3 .x20, hra2 .x20, hra1 .x20, hra0 .x20 (by decide)]; rfl
    · rw [h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7e, hra6 .x21, hra5 .x21, hra4 .x21, hra3 .x21, hra2 .x21, hra1 .x21, hra0 .x21 (by decide)]; rfl
    · rw [h10n _ (by omega) (by omega), h9n _ (by omega) (by omega), h8e, hra7 .x22, hra6 .x22, hra5 .x22, hra4 .x22, hra3 .x22, hra2 .x22, hra1 .x22, hra0 .x22 (by decide)]; rfl
    · rw [h10n _ (by omega) (by omega), h9e, hra8 .x23, hra7 .x23, hra6 .x23, hra5 .x23, hra4 .x23, hra3 .x23, hra2 .x23, hra1 .x23, hra0 .x23 (by decide)]; rfl
    · rw [h10e, hra9 .x24, hra8 .x24, hra7 .x24, hra6 .x24, hra5 .x24, hra4 .x24, hra3 .x24, hra2 .x24, hra1 .x24, hra0 .x24 (by decide)]; rfl
  obtain ⟨b0, rb0, hpb0, hmb0, hx9_0, hrb0⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 11) (by decide) rfl (by omega) hpa10) hpa10 (by decide)
  have hb0_10 : b0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr := (hrb0 .x10 (by decide)).trans ((hra10_all .x10 (by decide)).trans hx10)
  obtain ⟨b1, rb1, hpb1, hmb1, hx18_1, hrb1⟩ := step_ld_off (i := 0) (fetch_sub ctx.sl_pro (k := 12) (by decide) rfl (by omega) hpb0) hpb0 ctx.hm.hdesc (by decide) hb0_10 (by decide) (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, hx19_2, hrb2⟩ := step_ld_off (i := 1) (fetch_sub ctx.sl_pro (k := 13) (by decide) rfl (by omega) hpb1) hpb1 ctx.hm.hdesc (by decide) ((hrb1 .x10 (by decide)).trans hb0_10) (by decide) (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx8_3, hrb3⟩ := step_ld_off (i := 2) (fetch_sub ctx.sl_pro (k := 14) (by decide) rfl (by omega) hpb2) hpb2 ctx.hm.hdesc (by decide) ((hrb2 .x10 (by decide)).trans ((hrb1 .x10 (by decide)).trans hb0_10)) (by decide) (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx20_4, hrb4⟩ := step_ld_off (i := 3) (fetch_sub ctx.sl_pro (k := 15) (by decide) rfl (by omega) hpb3) hpb3 ctx.hm.hdesc (by decide) ((hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans ((hrb1 .x10 (by decide)).trans hb0_10))) (by decide) (by decide)
  obtain ⟨b5, rb5, hpb5, hmb5, hx21_5, hrb5⟩ := step_ld_off (i := 4) (fetch_sub ctx.sl_pro (k := 16) (by decide) rfl (by omega) hpb4) hpb4 ctx.hm.hdesc (by decide) ((hrb4 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans ((hrb1 .x10 (by decide)).trans hb0_10)))) (by decide) (by decide)
  obtain ⟨b6, rb6, hpb6, hmb6, hx22_6, hrb6⟩ := step_ld_off (i := 5) (fetch_sub ctx.sl_pro (k := 17) (by decide) rfl (by omega) hpb5) hpb5 ctx.hm.hdesc (by decide) ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans ((hrb1 .x10 (by decide)).trans hb0_10))))) (by decide) (by decide)
  obtain ⟨b7, rb7, hpb7, hmb7, hx10_7, hrb7⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 18) (by decide) rfl (by omega) hpb6) hpb6 (by decide)
  obtain ⟨b8, rb8, hpb8, hmb8, hx11_8, hrb8⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 19) (by decide) rfl (by omega) hpb7) hpb7 (by decide)
  obtain ⟨b9, rb9, hpb9, hmb9, hx1_9, hrb9⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 20) (by decide) rfl (by omega) hpb8) hpb8 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmb9 : b9.mem = a10.mem := hmb9.trans (hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hmb0))))))))
  have hdesc_a10 : ∀ idx < 7, rdW a10 (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) := fun idx hidx =>
    hm_a10.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hdisj_sdes with h | h <;> omega)
  have hb6_19 : b6.getReg .x19 = BitVec.ofNat 64 c.L_r := by
    rw [hrb6 .x19 (by decide), hrb5 .x19 (by decide), hrb4 .x19 (by decide), hrb3 .x19 (by decide), hx19_2]
    unfold rdW MachineState.getMem; rw [hmb1, hmb0]; exact (hdesc_a10 1 (by decide)).trans ctx.hdesc.2.1
  have hb6_22 : b6.getReg .x22 = BitVec.ofNat 64 m.m_out_ptr := by
    rw [hx22_6]; unfold rdW MachineState.getMem; rw [hmb5, hmb4, hmb3, hmb2, hmb1, hmb0]; exact (hdesc_a10 5 (by decide)).trans ctx.hdesc.2.2.2.2.2.1
  obtain ⟨u1, ru1, hpu1, hru1, hmu1, hm0⟩ :=
    biZero_spec ctx.sl_zero ctx.hm.hmout (by omega) (ctx.ret_ok (k := 21) (by decide)) hpb9 hx1_9
      ((hrb9 .x10 (by decide)).trans ((hrb8 .x10 (by decide)).trans (hx10_7.trans hb6_22)))
      ((hrb9 .x11 (by decide)).trans (hx11_8.trans ((hrb7 .x19 (by decide)).trans hb6_19)))
  obtain ⟨sf, rsf, hpf, hmf, hx23_f, hrf⟩ := step_li12_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 21) (by decide) rfl (by omega) hpu1) hpu1 (by decide)
  rw [sext12_zero] at hx23_f
  have hsf_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → sf.getReg r = b6.getReg r := fun r hcs h1 h23 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrf r h23).trans ((hru1 r hnt.1).trans ((hrb9 r h1).trans ((hrb8 r hnt.2.2).trans (hrb7 r hnt.2.1))))
  have hmem_a10_sf : MemOnlyIn a10 sf m.m_out_ptr (m.m_out_ptr + 8 * c.L_r) :=
    ((MemOnlyIn.of_mem_eq hmb9 _ _).trans hmu1).trans (MemOnlyIn.of_mem_eq hmf _ _)
  have hr_a := (((((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10
  have hr_b := ((((((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rb9
  have hrun := ((GuardedRunsLe.of_exact (hr_a.thenDo hr_b)).thenDo ru1).thenDo (GuardedRunsLe.of_exact rsf)
  refine ⟨sf, hrun.mono (by omega) (by omega), hpf,
    ⟨(hsf_cs .x8 (by decide) (by decide) (by decide)).trans (by rw [hrb6 .x8 (by decide), hrb5 .x8 (by decide), hrb4 .x8 (by decide), hx8_3]; unfold rdW MachineState.getMem; rw [hmb2, hmb1, hmb0]; exact (hdesc_a10 2 (by decide)).trans ctx.hdesc.2.2.1),
     (hsf_cs .x9 (by decide) (by decide) (by decide)).trans ((hrb6 .x9 (by decide)).trans ((hrb5 .x9 (by decide)).trans ((hrb4 .x9 (by decide)).trans ((hrb3 .x9 (by decide)).trans ((hrb2 .x9 (by decide)).trans ((hrb1 .x9 (by decide)).trans (hx9_0.trans ((hra10 .x5).trans ((hra9 .x5).trans ((hra8 .x5).trans ((hra7 .x5).trans ((hra6 .x5).trans ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_s))))))))))))))))),
     (hsf_cs .x18 (by decide) (by decide) (by decide)).trans (by rw [hrb6 .x18 (by decide), hrb5 .x18 (by decide), hrb4 .x18 (by decide), hrb3 .x18 (by decide), hrb2 .x18 (by decide), hx18_1]; unfold rdW MachineState.getMem; rw [hmb0]; exact (hdesc_a10 0 (by decide)).trans ctx.hdesc.1),
     (hsf_cs .x19 (by decide) (by decide) (by decide)).trans hb6_19,
     (hsf_cs .x20 (by decide) (by decide) (by decide)).trans (by rw [hrb6 .x20 (by decide), hrb5 .x20 (by decide), hx20_4]; unfold rdW MachineState.getMem; rw [hmb3, hmb2, hmb1, hmb0]; exact (hdesc_a10 3 (by decide)).trans ctx.hdesc.2.2.2.1),
     (hsf_cs .x21 (by decide) (by decide) (by decide)).trans (by rw [hrb6 .x21 (by decide), hx21_5]; unfold rdW MachineState.getMem; rw [hmb4, hmb3, hmb2, hmb1, hmb0]; exact (hdesc_a10 4 (by decide)).trans ctx.hdesc.2.2.2.2.1),
     (hsf_cs .x22 (by decide) (by decide) (by decide)).trans hb6_22,
     fun j hj => (hmem_a10_sf.rdW_eq (by omega) (by rcases ctx.hm.hdisj_ms with h | h <;> omega)).trans (hsave_a10 j hj),
     (MemExcept.of_memOnlyIn hm_a10 fun _ h1 h2 => Or.inr (Or.inr ⟨h1, h2⟩)).trans
       (MemExcept.of_memOnlyIn hmem_a10_sf fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩)),
     fun r hr => by
       have hne : r ≠ .x5 ∧ r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 ∧ r ≠ .x22 := by rcases hr with rfl | rfl | rfl <;> decide
       exact (hsf_cs r (by rcases hr with rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl <;> decide)).trans
         ((hrb6 r hne.2.2.2.2.2.2.2).trans ((hrb5 r hne.2.2.2.2.2.2.1).trans ((hrb4 r hne.2.2.2.2.2.1).trans
           ((hrb3 r hne.2.1).trans ((hrb2 r hne.2.2.2.2.1).trans ((hrb1 r hne.2.2.2.1).trans ((hrb0 r hne.2.2.1).trans (hra10_all r hne.1))))))))⟩,
    hx23_f, (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]).trans hm0⟩

private theorem diagFloor_iter_step {regions image base c m s0 st i}
    (ctx : DFCtx regions image base c m s0) (inv : DFInv c m s0 st)
    (hi : i < c.k) (hpc : st.pc = pcAt (base + 22)) (hsi : st.getReg .x23 = BitVec.ofNat 64 i) :
    ∃ sf : State, GuardedRunsLe regions image st sf (diagFloorStepCyc c) (diagFloorStepCyc c) ∧
      sf.pc = pcAt (base + 22) ∧ DFInv c m s0 sf ∧ sf.getReg .x23 = BitVec.ofNat 64 (i + 1) ∧
      MemExcept st sf (fun a => InRange a (m.rFlEntry c i) (m.rFlEntry c i + 8 * c.L_r) ∨
        InRange a m.m_out_ptr (m.m_out_ptr + 8 * c.L_r)) ∧
      getU sf (m.rFlEntry c i) c.L_r = max (getU s0 (m.rInEntry c i) c.L_r) (getU s0 m.tau_ptr c.L_r) ∧
      getU sf m.m_out_ptr c.L_r = max (getU st m.m_out_ptr c.L_r) (max (getU s0 (m.rInEntry c i) c.L_r) (getU s0 m.tau_ptr c.L_r)) := by
  have hk := ctx.hc.hk_bound; have hLb := ctx.hc.hLr_bound; have hLr := ctx.hc.hLr_pos
  have hil : i * c.L_r < 2 ^ 40 := by have := Nat.mul_le_mul (show i ≤ 2 ^ 16 by omega) (show c.L_r ≤ 2 ^ 20 by omega); omega
  have hlt_ik : (st.getReg .x23).toNat < (st.getReg .x18).toNat := by rw [hsi, inv.hs2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
  -- 22..29: biCmpU(rInEntry i, tau_ptr, L_r)
  obtain ⟨a0, ra0, hpa0, hma0, hra0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_body (k := 0) (by decide) rfl (by omega) hpc) hpc hlt_ik
  obtain ⟨a1, ra1, hpa1, hma1, hx5_1, hra1⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_body (k := 1) (by decide) rfl (by omega) hpa0) hpa0 (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx5_2, hra2⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_body (k := 2) (by decide) rfl (by omega) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx24_3, hra3⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_body (k := 3) (by decide) rfl (by omega) hpa2) hpa2 (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx10_4, hra4⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 4) (by decide) rfl (by omega) hpa3) hpa3 (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx11_5, hra5⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 5) (by decide) rfl (by omega) hpa4) hpa4 (by decide)
  obtain ⟨a6, ra6, hpa6, hma6, hx12_6, hra6⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 6) (by decide) rfl (by omega) hpa5) hpa5 (by decide)
  obtain ⟨a7, ra7, hpa7, hma7, hx1_7, hra7⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_body (k := 7) (by decide) rfl (by omega) hpa6) hpa6 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hma7 : a7.mem = st.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0))))))
  have ha3_24 : a3.getReg .x24 = BitVec.ofNat 64 (m.rInEntry c i) := by
    rw [hx24_3, hra2 .x8 (by decide), hra1 .x8 (by decide), hra0 .x8, inv.hs0, hx5_2, hx5_1, hra0 .x23, hsi, hra0 .x19, inv.hs3, bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]; rfl
  obtain ⟨u1, ru1, hpu1, hmu1, hru1, hcmp1⟩ :=
    biCmpU_spec ctx.sl_cmpu (ctx.hm.rInEntry_buf hi) ctx.hm.htau (by omega) (ctx.ret_ok (k := 30) (by decide)) hpa7 hx1_7
      ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans (hx10_4.trans ha3_24))))
      ((hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans (hx11_5.trans ((hra4 .x20 (by decide)).trans ((hra3 .x20 (by decide)).trans ((hra2 .x20 (by decide)).trans ((hra1 .x20 (by decide)).trans ((hra0 .x20).trans inv.hs4))))))))
      ((hra7 .x12 (by decide)).trans (hx12_6.trans ((hra5 .x19 (by decide)).trans ((hra4 .x19 (by decide)).trans ((hra3 .x19 (by decide)).trans ((hra2 .x19 (by decide)).trans ((hra1 .x19 (by decide)).trans ((hra0 .x19).trans inv.hs3))))))))
  have hmu1_st : u1.mem = st.mem := hmu1.trans hma7
  have hu1_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → u1.getReg r = st.getReg r := fun r hcs h1 h24 => by
    have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru1 r hcs).trans ((hra7 r h1).trans ((hra6 r hne.2.2.2).trans ((hra5 r hne.2.2.1).trans ((hra4 r hne.2.1).trans ((hra3 r h24).trans ((hra2 r hne.1).trans ((hra1 r hne.1).trans (hra0 r))))))))
  have hu1_24 : u1.getReg .x24 = BitVec.ofNat 64 (m.rInEntry c i) :=
    (hru1 .x24 (by decide)).trans ((hra7 .x24 (by decide)).trans ((hra6 .x24 (by decide)).trans ((hra5 .x24 (by decide)).trans ((hra4 .x24 (by decide)).trans ha3_24))))
  rw [(getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma7]).trans (inv.rin_getU ctx hi),
      (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma7]).trans (inv.tau_getU ctx)] at hcmp1
  -- 30..32: select src pointer in x11 = if R[i] < tau then tau_ptr else rInEntry i
  set srcPtr : Nat := if getU s0 (m.rInEntry c i) c.L_r < getU s0 m.tau_ptr c.L_r then m.tau_ptr else m.rInEntry c i
  obtain ⟨b0, rb0, hpb0, hmb0, hx11_b0, hrb0⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 8) (by decide) rfl (by omega) hpu1) hpu1 (by decide)
  have hsel : ∃ b2 : State, GuardedRunsLe regions image b0 b2 2 2 ∧ b2.pc = pcAt (base + 33) ∧ b2.mem = u1.mem ∧
      b2.getReg .x11 = BitVec.ofNat 64 srcPtr ∧ (∀ r, IsCalleeSaved r → b2.getReg r = u1.getReg r) := by
    by_cases hlt_rt : getU s0 (m.rInEntry c i) c.L_r < getU s0 m.tau_ptr c.L_r
    · have hlt_i : (b0.getReg .x10).toInt < (b0.getReg .x0).toInt := by rw [hrb0 .x10 (by decide), hcmp1, getReg_x0]; exact (cmpValU_lt_iff _ _).mpr hlt_rt
      obtain ⟨b1, rb1, hpb1, hmb1, hrb1⟩ := step_bge_nt_ex (regions := regions) (fetch_sub ctx.sl_body (k := 9) (by decide) rfl (by omega) hpb0) hpb0 hlt_i
      obtain ⟨b2, rb2, hpb2, hmb2, hx11_2, hrb2⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 10) (by decide) rfl (by omega) hpb1) hpb1 (by decide)
      refine ⟨b2, GuardedRunsLe.of_exact (rb1.thenDo rb2), hpb2, hmb2.trans (hmb1.trans hmb0), ?_,
        fun r hcs => (hrb2 r (by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans ((hrb1 r).trans (hrb0 r (by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)))⟩
      rw [hx11_2, hrb1 .x20, hrb0 .x20 (by decide), hu1_cs .x20 (by decide) (by decide) (by decide), inv.hs4]; simp only [srcPtr, hlt_rt, ↓reduceIte]
    · have hge_i : (b0.getReg .x0).toInt ≤ (b0.getReg .x10).toInt := by
        rw [hrb0 .x10 (by decide), hcmp1, getReg_x0]; have := (cmpValU_lt_iff (getU s0 (m.rInEntry c i) c.L_r) (getU s0 m.tau_ptr c.L_r)).not.mpr hlt_rt; omega
      obtain ⟨b1, rb1, hpb1, hmb1, hrb1⟩ := step_bge_taken_ex (regions := regions) (fetch_sub ctx.sl_body (k := 9) (by decide) rfl (by omega) hpb0) hpb0 hge_i (pcAt_br base (by omega) (by decide) (by decide))
      refine ⟨b1, (GuardedRunsLe.of_exact rb1).mono (by omega) (by omega), hpb1, hmb1.trans hmb0, ?_,
        fun r hcs => (hrb1 r).trans (hrb0 r (by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))⟩
      rw [hrb1 .x11, hx11_b0, hu1_24]; simp only [srcPtr, hlt_rt, ↓reduceIte]
  obtain ⟨b2, rb2, hpb2, hmb2, hb2_11, hrb2_cs⟩ := hsel
  -- 33..38: biCopy(rFlEntry i, srcPtr, L_r)
  obtain ⟨c0, rc0, hpc0, hmc0, hx5_c0, hrc0⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_body (k := 11) (by decide) rfl (by omega) hpb2) hpb2 (by decide)
  obtain ⟨c1, rc1, hpc1, hmc1, hx5_c1, hrc1⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_body (k := 12) (by decide) rfl (by omega) hpc0) hpc0 (by decide)
  obtain ⟨c2, rc2, hpc2, hmc2, hx24_c2, hrc2⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_body (k := 13) (by decide) rfl (by omega) hpc1) hpc1 (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx10_c3, hrc3⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 14) (by decide) rfl (by omega) hpc2) hpc2 (by decide)
  obtain ⟨c4, rc4, hpc4, hmc4, hx12_c4, hrc4⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 15) (by decide) rfl (by omega) hpc3) hpc3 (by decide)
  obtain ⟨c5, rc5, hpc5, hmc5, hx1_c5, hrc5⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_body (k := 16) (by decide) rfl (by omega) hpc4) hpc4 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmc5 : c5.mem = st.mem := hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans (hmc0.trans (hmb2.trans hmu1_st))))))
  have hc2_24 : c2.getReg .x24 = BitVec.ofNat 64 (m.rFlEntry c i) := by
    rw [hx24_c2, hrc1 .x21 (by decide), hrc0 .x21 (by decide), hrb2_cs .x21 (by decide), hu1_cs .x21 (by decide) (by decide) (by decide), inv.hs5,
        hx5_c1, hx5_c0, hrb2_cs .x23 (by decide), hu1_cs .x23 (by decide) (by decide) (by decide), hsi,
        hrb2_cs .x19 (by decide), hu1_cs .x19 (by decide) (by decide) (by decide), inv.hs3, bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]; rfl
  have hsrc_buf : BufOk regions image srcPtr c.L_r false := by
    unfold srcPtr; split_ifs
    · exact ctx.hm.htau
    · exact ctx.hm.rInEntry_buf hi
  have hsrc_disj : m.rFlEntry c i + 8 * c.L_r ≤ srcPtr ∨ srcPtr + 8 * c.L_r ≤ m.rFlEntry c i := by
    have h1 : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hi; rw [Nat.succ_mul] at h1
    unfold srcPtr; split_ifs
    · rcases ctx.hm.hdisj_ft with h | h <;> [left; right] <;> unfold DiagFloorMem.rFlEntry at * <;> omega
    · rcases ctx.hm.hdisj_fr with h | h <;> [left; right] <;> unfold DiagFloorMem.rFlEntry DiagFloorMem.rInEntry at * <;> omega
  obtain ⟨u2, ru2, hpu2, hru2, hmu2, hcopy2⟩ :=
    biCopy_spec ctx.sl_copy (ctx.hm.rFlEntry_buf hi) hsrc_buf (Or.inr hsrc_disj) (by omega) (ctx.ret_ok (k := 39) (by decide)) hpc5 hx1_c5
      ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans (hx10_c3.trans hc2_24)))
      ((hrc5 .x11 (by decide)).trans ((hrc4 .x11 (by decide)).trans ((hrc3 .x11 (by decide)).trans ((hrc2 .x11 (by decide)).trans ((hrc1 .x11 (by decide)).trans ((hrc0 .x11 (by decide)).trans hb2_11))))))
      ((hrc5 .x12 (by decide)).trans (hx12_c4.trans ((hrc3 .x19 (by decide)).trans ((hrc2 .x19 (by decide)).trans ((hrc1 .x19 (by decide)).trans ((hrc0 .x19 (by decide)).trans ((hrb2_cs .x19 (by decide)).trans ((hu1_cs .x19 (by decide) (by decide) (by decide)).trans inv.hs3))))))))
  have hu2_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → u2.getReg r = st.getReg r := fun r hcs h1 h24 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru2 r hnt.1).trans ((hrc5 r h1).trans ((hrc4 r hnt.2.2).trans ((hrc3 r hnt.2.1).trans ((hrc2 r h24).trans ((hrc1 r hnt.1.1).trans ((hrc0 r hnt.1.1).trans ((hrb2_cs r hcs).trans (hu1_cs r hcs h1 h24))))))))
  have hu2_24 : u2.getReg .x24 = BitVec.ofNat 64 (m.rFlEntry c i) :=
    (hru2 .x24 (by decide)).trans ((hrc5 .x24 (by decide)).trans ((hrc4 .x24 (by decide)).trans ((hrc3 .x24 (by decide)).trans hc2_24)))
  have hmem_u2 : MemOnlyIn st u2 (m.rFlEntry c i) (m.rFlEntry c i + 8 * c.L_r) := (MemOnlyIn.of_mem_eq hmc5 _ _).trans hmu2
  have hrfl_u2 : getU u2 (m.rFlEntry c i) c.L_r = max (getU s0 (m.rInEntry c i) c.L_r) (getU s0 m.tau_ptr c.L_r) := by
    have heq : getU u2 (m.rFlEntry c i) c.L_r = getU st srcPtr c.L_r :=
      getU_congr_ptr fun w hw => (hcopy2 w hw).trans (by unfold rdW MachineState.getMem; rw [hmc5])
    rw [heq]; unfold srcPtr; split_ifs with hlt
    · rw [inv.tau_getU ctx]; omega
    · rw [inv.rin_getU ctx hi]; omega
  have hm_u2 : getU u2 m.m_out_ptr c.L_r = getU st m.m_out_ptr c.L_r :=
    getU_congr fun w hw => hmem_u2.rdW_eq (by have := ctx.hm.hmout.lt_pow64; omega) (by
      have h1 : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hi; rw [Nat.succ_mul] at h1
      rcases ctx.hm.hdisj_fm with h | h <;> [right; left] <;> unfold DiagFloorMem.rFlEntry at * <;> omega)
  -- 39..47: biCmpU(m_out_ptr, rFlEntry i, L_r) + conditional biCopy(m_out_ptr, rFlEntry i, L_r)
  obtain ⟨d0, rd0, hpd0, hmd0, hx10_d0, hrd0⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 17) (by decide) rfl (by omega) hpu2) hpu2 (by decide)
  obtain ⟨d1, rd1, hpd1, hmd1, hx11_d1, hrd1⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 18) (by decide) rfl (by omega) hpd0) hpd0 (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, hx12_d2, hrd2⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 19) (by decide) rfl (by omega) hpd1) hpd1 (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, hx1_d3, hrd3⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_body (k := 20) (by decide) rfl (by omega) hpd2) hpd2 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmd3 : d3.mem = u2.mem := hmd3.trans (hmd2.trans (hmd1.trans hmd0))
  obtain ⟨u3, ru3, hpu3, hmu3, hru3, hcmp3⟩ :=
    biCmpU_spec ctx.sl_cmpu ctx.hm.hmout.toRead (ctx.hm.rFlEntry_buf hi).toRead (by omega) (ctx.ret_ok (k := 43) (by decide)) hpd3 hx1_d3
      ((hrd3 .x10 (by decide)).trans ((hrd2 .x10 (by decide)).trans ((hrd1 .x10 (by decide)).trans (hx10_d0.trans ((hu2_cs .x22 (by decide) (by decide) (by decide)).trans inv.hs6)))))
      ((hrd3 .x11 (by decide)).trans ((hrd2 .x11 (by decide)).trans (hx11_d1.trans ((hrd0 .x24 (by decide)).trans hu2_24))))
      ((hrd3 .x12 (by decide)).trans (hx12_d2.trans ((hrd1 .x19 (by decide)).trans ((hrd0 .x19 (by decide)).trans ((hu2_cs .x19 (by decide) (by decide) (by decide)).trans inv.hs3)))))
  have hmu3_u2 : u3.mem = u2.mem := hmu3.trans hmd3
  have hu3_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u3.getReg r = u2.getReg r := fun r hcs h1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru3 r hcs).trans ((hrd3 r h1).trans ((hrd2 r hne.2.2).trans ((hrd1 r hne.2.1).trans (hrd0 r hne.1))))
  rw [(getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd3]).trans hm_u2,
      (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd3]).trans hrfl_u2] at hcmp3
  have hupd : ∃ u4 : State, GuardedRunsLe regions image u3 u4 (8 + 8 * c.L_r) (8 + 8 * c.L_r) ∧
      u4.pc = pcAt (base + 48) ∧ MemOnlyIn u2 u4 m.m_out_ptr (m.m_out_ptr + 8 * c.L_r) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → u4.getReg r = u2.getReg r) ∧
      getU u4 m.m_out_ptr c.L_r = max (getU st m.m_out_ptr c.L_r) (max (getU s0 (m.rInEntry c i) c.L_r) (getU s0 m.tau_ptr c.L_r)) := by
    by_cases hlt_m : getU st m.m_out_ptr c.L_r < max (getU s0 (m.rInEntry c i) c.L_r) (getU s0 m.tau_ptr c.L_r)
    · have hlt_i : (u3.getReg .x10).toInt < (u3.getReg .x0).toInt := by rw [hcmp3, getReg_x0]; exact (cmpValU_lt_iff _ _).mpr hlt_m
      obtain ⟨f0, rf0, hpf0, hmf0, hrf0⟩ := step_bge_nt_ex (regions := regions) (fetch_sub ctx.sl_body (k := 21) (by decide) rfl (by omega) hpu3) hpu3 hlt_i
      obtain ⟨f1, rf1, hpf1, hmf1, hx10_f1, hrf1⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 22) (by decide) rfl (by omega) hpf0) hpf0 (by decide)
      obtain ⟨f2, rf2, hpf2, hmf2, hx11_f2, hrf2⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 23) (by decide) rfl (by omega) hpf1) hpf1 (by decide)
      obtain ⟨f3, rf3, hpf3, hmf3, hx12_f3, hrf3⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 24) (by decide) rfl (by omega) hpf2) hpf2 (by decide)
      obtain ⟨f4, rf4, hpf4, hmf4, hx1_f4, hrf4⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_body (k := 25) (by decide) rfl (by omega) hpf3) hpf3 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
      have hmf4 : f4.mem = u2.mem := hmf4.trans (hmf3.trans (hmf2.trans (hmf1.trans (hmf0.trans hmu3_u2))))
      obtain ⟨u4, ru4, hpu4, hru4, hmu4, hcopy4⟩ :=
        biCopy_spec ctx.sl_copy ctx.hm.hmout (ctx.hm.rFlEntry_buf hi).toRead
          (by right; have h1 : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hi; rw [Nat.succ_mul] at h1
              rcases ctx.hm.hdisj_fm with h | h <;> [right; left] <;> unfold DiagFloorMem.rFlEntry at * <;> omega)
          (by omega) (ctx.ret_ok (k := 48) (by decide)) hpf4 hx1_f4
          ((hrf4 .x10 (by decide)).trans ((hrf3 .x10 (by decide)).trans ((hrf2 .x10 (by decide)).trans (hx10_f1.trans ((hrf0 .x22).trans ((hu3_cs .x22 (by decide) (by decide)).trans ((hu2_cs .x22 (by decide) (by decide) (by decide)).trans inv.hs6)))))))
          ((hrf4 .x11 (by decide)).trans ((hrf3 .x11 (by decide)).trans (hx11_f2.trans ((hrf1 .x24 (by decide)).trans ((hrf0 .x24).trans ((hu3_cs .x24 (by decide) (by decide)).trans hu2_24))))))
          ((hrf4 .x12 (by decide)).trans (hx12_f3.trans ((hrf2 .x19 (by decide)).trans ((hrf1 .x19 (by decide)).trans ((hrf0 .x19).trans ((hu3_cs .x19 (by decide) (by decide)).trans ((hu2_cs .x19 (by decide) (by decide) (by decide)).trans inv.hs3)))))))
      refine ⟨u4, ((GuardedRunsLe.of_exact ((((rf0.thenDo rf1).thenDo rf2).thenDo rf3).thenDo rf4)).thenDo ru4).mono (by omega) (by omega),
        hpu4, (MemOnlyIn.of_mem_eq hmf4 _ _).trans hmu4,
        fun r hcs h1 => by
          have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact (hru4 r hnt.1).trans ((hrf4 r h1).trans ((hrf3 r hnt.2.2.2).trans ((hrf2 r hnt.2.2.1).trans ((hrf1 r hnt.2.1).trans ((hrf0 r).trans (hu3_cs r hcs h1)))))),
        ?_⟩
      have heq : getU u4 m.m_out_ptr c.L_r = getU u2 (m.rFlEntry c i) c.L_r :=
        getU_congr_ptr fun w hw => (hcopy4 w hw).trans (by unfold rdW MachineState.getMem; rw [hmf4])
      rw [heq, hrfl_u2]; omega
    · have hge_i : (u3.getReg .x0).toInt ≤ (u3.getReg .x10).toInt := by
        rw [hcmp3, getReg_x0]; have := (cmpValU_lt_iff (getU st m.m_out_ptr c.L_r) (max (getU s0 (m.rInEntry c i) c.L_r) (getU s0 m.tau_ptr c.L_r))).not.mpr hlt_m; omega
      obtain ⟨f0, rf0, hpf0, hmf0, hrf0⟩ := step_bge_taken_ex (regions := regions) (fetch_sub ctx.sl_body (k := 21) (by decide) rfl (by omega) hpu3) hpu3 hge_i (pcAt_br base (by omega) (by decide) (by decide))
      refine ⟨f0, (GuardedRunsLe.of_exact rf0).mono (by omega) (by omega), hpf0, MemOnlyIn.of_mem_eq (hmf0.trans hmu3_u2) _ _,
        fun r hcs h1 => (hrf0 r).trans (hu3_cs r hcs h1), ?_⟩
      rw [(getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf0, hmu3_u2]).trans hm_u2]; omega
  obtain ⟨u4, ru4, hpu4, hmem_u4, hu4_cs, hm_u4⟩ := hupd
  -- 48..49: i++, j 22
  obtain ⟨e1, re1, hpe1, hme1, hx23_e1, hre1⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_body (k := 26) (by decide) rfl (by omega) hpu4) hpu4 (by decide) ((hu4_cs .x23 (by decide) (by decide)).trans ((hu2_cs .x23 (by decide) (by decide) (by decide)).trans hsi)) (by decide)
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_body (k := 27) (by decide) rfl (by omega) hpe1) hpe1 (pcAt_jl base (by omega) (by decide) (by decide))
  have hmem_sf_u2 : MemOnlyIn u2 sf m.m_out_ptr (m.m_out_ptr + 8 * c.L_r) := hmem_u4.trans (MemOnlyIn.of_mem_eq (hmf.trans hme1) _ _)
  have hmem_tot : MemExcept st sf (fun a => InRange a (m.rFlEntry c i) (m.rFlEntry c i + 8 * c.L_r) ∨ InRange a m.m_out_ptr (m.m_out_ptr + 8 * c.L_r)) :=
    (MemExcept.of_memOnlyIn hmem_u2 fun _ h1 h2 => Or.inl ⟨h1, h2⟩).trans (MemExcept.of_memOnlyIn hmem_sf_u2 fun _ h1 h2 => Or.inr ⟨h1, h2⟩)
  have hinv_sf : DFInv c m s0 sf := inv.preserve ctx hmem_tot
    (fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                   · left; have : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hi; rw [Nat.succ_mul] at this
                     unfold DiagFloorMem.rFlEntry at *; exact ⟨by omega, by omega⟩
                   · exact Or.inr (Or.inl ⟨h1, h2⟩))
    (fun j hj h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · have : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hi; rw [Nat.succ_mul] at this
                        rcases ctx.hm.hdisj_fs with h' | h' <;> unfold DiagFloorMem.rFlEntry at * <;> omega
                      · rcases ctx.hm.hdisj_ms with h' | h' <;> omega)
    (fun r hr => (hrf r).trans ((hre1 r hr.toCS.2.2.1).trans ((hu4_cs r hr.toCS.1 hr.toCS.2.1).trans (hu2_cs r hr.toCS.1 hr.toCS.2.1 hr.toCS.2.2.2))))
    (fun r hr => (hrf r).trans ((hre1 r (by rcases hr with rfl | rfl | rfl <;> decide)).trans ((hu4_cs r (by rcases hr with rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl <;> decide)).trans (hu2_cs r (by rcases hr with rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl <;> decide)))))
  have hr_a := ((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7
  have hr_c := ((((rc0.thenDo rc1).thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5
  have hrun := (((((((GuardedRunsLe.of_exact hr_a).thenDo ru1).thenDo (GuardedRunsLe.of_exact rb0)).thenDo rb2).thenDo
    (GuardedRunsLe.of_exact hr_c)).thenDo ru2).thenDo (GuardedRunsLe.of_exact (((rd0.thenDo rd1).thenDo rd2).thenDo rd3))).thenDo
    ru3 |>.thenDo ru4 |>.thenDo (GuardedRunsLe.of_exact (re1.thenDo rsf))
  refine ⟨sf, hrun.mono (by unfold diagFloorStepCyc; omega) (by unfold diagFloorStepCyc; omega), hpf, hinv_sf,
    (hrf .x23).trans hx23_e1, hmem_tot, ?_, (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hme1]).trans hm_u4⟩
  exact (getU_congr fun w hw => hmem_sf_u2.rdW_eq (by have := (ctx.hm.rFlEntry_buf hi).lt_pow64; omega) (by
    have h1 : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hi; rw [Nat.succ_mul] at h1
    rcases ctx.hm.hdisj_fm with h | h <;> [left; right] <;> unfold DiagFloorMem.rFlEntry at * <;> omega)).trans hrfl_u2

/-- **Master Relocatable Spec for `diagFloorMaxCode` (96 instrs):**
Computes `R_fl[i] = max (R_in[i]) T_floor` for all `i < k`, and `M = max_{i < k} R_fl[i]`. -/
theorem diagFloorMax_spec {regions : MemoryRegions} {image : Image}
    {base ret : Nat} {c : DiagFloorCfg} {m : DiagFloorMem} {s0 : State}
    (hslice : SliceAt image base diagFloorMaxCode) (hc : c.Valid) (hm : m.Ok regions image c)
    (hdesc : m.DescMatches c s0) (hbase : 0x1000 + 4 * (base + diagFloorMaxCode.length) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (diagFloorTotalCyc c) (diagFloorTotalCyc c) ∧
      sf.pc = pcAt ret ∧ (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      (∀ i < c.k, getU sf (m.rFlEntry c i) c.L_r = max (getU s0 (m.rInEntry c i) c.L_r) (getU s0 m.tau_ptr c.L_r)) ∧
      (∀ i < c.k, max (getU s0 (m.rInEntry c i) c.L_r) (getU s0 m.tau_ptr c.L_r) ≤ getU sf m.m_out_ptr c.L_r) ∧
      (∃ i₀ < c.k, getU sf m.m_out_ptr c.L_r = max (getU s0 (m.rInEntry c i₀) c.L_r) (getU s0 m.tau_ptr c.L_r)) := by
  have ctx : DFCtx regions image base c m s0 := ⟨hslice, hc, hm, hdesc, by rw [diagFloorMaxCode_length] at hbase; exact hbase⟩
  have hk := hc.hk_bound; have hk0 := hc.hk_pos
  obtain ⟨p1, rp1, hpp1, hinv1, hsi1, hm1⟩ := diagFloor_prologue ctx hpc hx10
  let f : Nat → Nat := fun j => max (getU s0 (m.rInEntry c j) c.L_r) (getU s0 m.tau_ptr c.L_r)
  let Inv : Nat → State → Prop := fun i u =>
    u.pc = pcAt (base + 22) ∧ DFInv c m s0 u ∧ u.getReg .x23 = BitVec.ofNat 64 i ∧
    (∀ j < i, getU u (m.rFlEntry c j) c.L_r = f j) ∧
    (∀ j < i, f j ≤ getU u m.m_out_ptr c.L_r) ∧
    (i = 0 → getU u m.m_out_ptr c.L_r = 0) ∧
    (0 < i → ∃ i₀ < i, getU u m.m_out_ptr c.L_r = f i₀)
  have hstep : ∀ i u, i < c.k → Inv i u →
      ∃ u', GuardedRunsLe regions image u u' (diagFloorStepCyc c) (diagFloorStepCyc c) ∧ MemExcept u u' (m.ModRange c) ∧ Inv (i + 1) u' := by
    intro i u hi ⟨hp_i, hinv_i, hsi_i, hr_i, hle_i, h0_i, hex_i⟩
    obtain ⟨u', ru', hp', hinv', hsi', hmem', hri', hm'⟩ := diagFloor_iter_step ctx hinv_i hi hp_i hsi_i
    refine ⟨u', ru', hmem'.mono fun _ h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; have : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hi; rw [Nat.succ_mul] at this
        unfold DiagFloorMem.rFlEntry at *; exact ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩), hp', hinv', hsi', ?_, ?_, fun h => absurd h (Nat.succ_ne_zero _), ?_⟩
    · intro j hj
      by_cases hji : j = i
      · subst hji; exact hri'
      · have hdisj_jf : m.rFlEntry c j + 8 * c.L_r ≤ m.rFlEntry c i := by
          unfold DiagFloorMem.rFlEntry; have : (j + 1) * c.L_r ≤ i * c.L_r := Nat.mul_le_mul_right c.L_r (by omega); rw [Nat.succ_mul] at this; omega
        have hdisj_jm : m.rFlEntry c j + 8 * c.L_r ≤ m.m_out_ptr ∨ m.m_out_ptr + 8 * c.L_r ≤ m.rFlEntry c j := by
          have : (j + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r (by omega); rw [Nat.succ_mul] at this
          rcases hm.hdisj_fm with h | h <;> [left; right] <;> unfold DiagFloorMem.rFlEntry at * <;> omega
        exact (getU_congr fun w hw => hmem'.rdW_eq (by have := (hm.rFlEntry_buf (show j < c.k by omega)).lt_pow64; omega) (by
          rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
          · omega
          · rcases hdisj_jm with h' | h' <;> omega)).trans (hr_i j (by omega))
    · intro j hj
      by_cases hji : j = i
      · subst hji; rw [hm']; exact le_max_right _ _
      · rw [hm']; exact le_trans (hle_i j (by omega)) (le_max_left _ _)
    · intro _
      by_cases hi0 : i = 0
      · subst hi0; refine ⟨0, Nat.zero_lt_one, ?_⟩; rw [hm', h0_i rfl]; exact Nat.zero_max _
      · obtain ⟨i₀, hi₀, hm_eq⟩ := hex_i (by omega)
        by_cases hcmp : getU u m.m_out_ptr c.L_r ≤ f i
        · refine ⟨i, Nat.lt_succ_self i, ?_⟩; rw [hm']; exact max_eq_right hcmp
        · refine ⟨i₀, by omega, ?_⟩; rw [hm', max_eq_left (Nat.le_of_not_ge hcmp), hm_eq]
  obtain ⟨p2, rloop, _, hpp2, hinv2, hsi2, hr2, hle2, _, hex2⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemExcept a b (m.ModRange c)) (fun u => MemExcept.refl u _) (fun _ _ _ => MemExcept.trans) c.k hstep
      ⟨hpp1, hinv1, hsi1, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), fun _ => hm1, fun h => absurd h (Nat.lt_irrefl _)⟩
  have hge : (p2.getReg .x18).toNat ≤ (p2.getReg .x23).toNat := by rw [hsi2, hinv2.hs2, bv64_toNat_eq (by omega)]
  obtain ⟨e0, re0, hpe0, hme0, hre0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_body (k := 0) (by decide) rfl (by omega) hpp2) hpp2 hge (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨e1, re1, hpe1, hme1, hx1_1, hre1⟩ := step_ld_off (i := 0) (fetch_sub ctx.sl_epi (k := 0) (by decide) rfl (by omega) hpe0) hpe0 hm.hscr.toRead (by decide) ((hre0 .x9).trans hinv2.hs1) (by decide) (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx8_2, hre2⟩ := step_ld_off (i := 1) (fetch_sub ctx.sl_epi (k := 1) (by decide) rfl (by omega) hpe1) hpe1 hm.hscr.toRead (by decide) ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)) (by decide) (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hx18_3, hre3⟩ := step_ld_off (i := 3) (fetch_sub ctx.sl_epi (k := 2) (by decide) rfl (by omega) hpe2) hpe2 hm.hscr.toRead (by decide) ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1))) (by decide) (by decide)
  obtain ⟨e4, re4, hpe4, hme4, hx19_4, hre4⟩ := step_ld_off (i := 4) (fetch_sub ctx.sl_epi (k := 3) (by decide) rfl (by omega) hpe3) hpe3 hm.hscr.toRead (by decide) ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)))) (by decide) (by decide)
  obtain ⟨e5, re5, hpe5, hme5, hx20_5, hre5⟩ := step_ld_off (i := 5) (fetch_sub ctx.sl_epi (k := 4) (by decide) rfl (by omega) hpe4) hpe4 hm.hscr.toRead (by decide) ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1))))) (by decide) (by decide)
  obtain ⟨e6, re6, hpe6, hme6, hx21_6, hre6⟩ := step_ld_off (i := 6) (fetch_sub ctx.sl_epi (k := 5) (by decide) rfl (by omega) hpe5) hpe5 hm.hscr.toRead (by decide) ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)))))) (by decide) (by decide)
  obtain ⟨e7, re7, hpe7, hme7, hx22_7, hre7⟩ := step_ld_off (i := 7) (fetch_sub ctx.sl_epi (k := 6) (by decide) rfl (by omega) hpe6) hpe6 hm.hscr.toRead (by decide) ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1))))))) (by decide) (by decide)
  obtain ⟨e8, re8, hpe8, hme8, hx23_8, hre8⟩ := step_ld_off (i := 8) (fetch_sub ctx.sl_epi (k := 7) (by decide) rfl (by omega) hpe7) hpe7 hm.hscr.toRead (by decide) ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)))))))) (by decide) (by decide)
  obtain ⟨e9, re9, hpe9, hme9, hx24_9, hre9⟩ := step_ld_off (i := 9) (fetch_sub ctx.sl_epi (k := 8) (by decide) rfl (by omega) hpe8) hpe8 hm.hscr.toRead (by decide) ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1))))))))) (by decide) (by decide)
  obtain ⟨e10, re10, hpe10, hme10, hx9_10, hre10⟩ := step_ld_off (i := 2) (fetch_sub ctx.sl_epi (k := 9) (by decide) rfl (by omega) hpe9) hpe9 hm.hscr.toRead (by decide) ((hre9 .x9 (by decide)).trans ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)))))))))) (by decide) (by decide)
  have hm_e10 : e10.mem = p2.mem := hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hme0)))))))))
  have he10_ra : e10.getReg .x1 = pcAt ret := by
    rw [hre10 .x1 (by decide), hre9 .x1 (by decide), hre8 .x1 (by decide), hre7 .x1 (by decide), hre6 .x1 (by decide),
        hre5 .x1 (by decide), hre4 .x1 (by decide), hre3 .x1 (by decide), hre2 .x1 (by decide), hx1_1]
    unfold rdW MachineState.getMem; rw [hme0]; exact (hinv2.hsave 0 (by decide)).trans hra
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_sub ctx.sl_epi (k := 10) (by decide) rfl (by omega) hpe10) hpe10 he10_ra hret
  have hm_sf : sf.mem = p2.mem := hmf.trans hm_e10
  have hr_epi := ((((((((((re0.thenDo re1).thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10).thenDo rsf
  have hrun := (rp1.thenDo rloop).thenDo (GuardedRunsLe.of_exact hr_epi)
  refine ⟨sf, hrun.mono (by unfold diagFloorTotalCyc; omega) (by unfold diagFloorTotalCyc; omega), hpf, fun r hcs => ?_,
    hinv2.hmod.trans (MemExcept.of_mem_eq hm_sf _),
    fun i hi => (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_sf]).trans (hr2 i hi),
    fun i hi => by
      have hm_eq : getU sf m.m_out_ptr c.L_r = getU p2 m.m_out_ptr c.L_r :=
        getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_sf]
      rw [hm_eq]; exact hle2 i hi,
    by obtain ⟨i₀, hi₀, hm_eq⟩ := hex2 hk0; exact ⟨i₀, hi₀, (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_sf]).trans hm_eq⟩⟩
  rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hrf .x1).trans (he10_ra.trans hra.symm)
  · rw [hrf .x8, hre10 .x8 (by decide), hre9 .x8 (by decide), hre8 .x8 (by decide), hre7 .x8 (by decide), hre6 .x8 (by decide), hre5 .x8 (by decide), hre4 .x8 (by decide), hre3 .x8 (by decide), hx8_2]; unfold rdW MachineState.getMem; rw [hme1, hme0]; exact hinv2.hsave 1 (by decide)
  · rw [hrf .x9, hx9_10]; unfold rdW MachineState.getMem; rw [hme9, hme8, hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 2 (by decide)
  · rw [hrf .x18, hre10 .x18 (by decide), hre9 .x18 (by decide), hre8 .x18 (by decide), hre7 .x18 (by decide), hre6 .x18 (by decide), hre5 .x18 (by decide), hre4 .x18 (by decide), hx18_3]; unfold rdW MachineState.getMem; rw [hme2, hme1, hme0]; exact hinv2.hsave 3 (by decide)
  · rw [hrf .x19, hre10 .x19 (by decide), hre9 .x19 (by decide), hre8 .x19 (by decide), hre7 .x19 (by decide), hre6 .x19 (by decide), hre5 .x19 (by decide), hx19_4]; unfold rdW MachineState.getMem; rw [hme3, hme2, hme1, hme0]; exact hinv2.hsave 4 (by decide)
  · rw [hrf .x20, hre10 .x20 (by decide), hre9 .x20 (by decide), hre8 .x20 (by decide), hre7 .x20 (by decide), hre6 .x20 (by decide), hx20_5]; unfold rdW MachineState.getMem; rw [hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 5 (by decide)
  · rw [hrf .x21, hre10 .x21 (by decide), hre9 .x21 (by decide), hre8 .x21 (by decide), hre7 .x21 (by decide), hx21_6]; unfold rdW MachineState.getMem; rw [hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 6 (by decide)
  · rw [hrf .x22, hre10 .x22 (by decide), hre9 .x22 (by decide), hre8 .x22 (by decide), hx22_7]; unfold rdW MachineState.getMem; rw [hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 7 (by decide)
  · rw [hrf .x23, hre10 .x23 (by decide), hre9 .x23 (by decide), hx23_8]; unfold rdW MachineState.getMem; rw [hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 8 (by decide)
  · rw [hrf .x24, hre10 .x24 (by decide), hx24_9]; unfold rdW MachineState.getMem; rw [hme8, hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave 9 (by decide)
  · exact (hrf .x25).trans ((hre10 .x25 (by decide)).trans ((hre9 .x25 (by decide)).trans ((hre8 .x25 (by decide)).trans ((hre7 .x25 (by decide)).trans ((hre6 .x25 (by decide)).trans ((hre5 .x25 (by decide)).trans ((hre4 .x25 (by decide)).trans ((hre3 .x25 (by decide)).trans ((hre2 .x25 (by decide)).trans ((hre1 .x25 (by decide)).trans ((hre0 .x25).trans (hinv2.hcs_hi .x25 (Or.inl rfl)))))))))))))
  · exact (hrf .x26).trans ((hre10 .x26 (by decide)).trans ((hre9 .x26 (by decide)).trans ((hre8 .x26 (by decide)).trans ((hre7 .x26 (by decide)).trans ((hre6 .x26 (by decide)).trans ((hre5 .x26 (by decide)).trans ((hre4 .x26 (by decide)).trans ((hre3 .x26 (by decide)).trans ((hre2 .x26 (by decide)).trans ((hre1 .x26 (by decide)).trans ((hre0 .x26).trans (hinv2.hcs_hi .x26 (Or.inr (Or.inl rfl))))))))))))))
  · exact (hrf .x27).trans ((hre10 .x27 (by decide)).trans ((hre9 .x27 (by decide)).trans ((hre8 .x27 (by decide)).trans ((hre7 .x27 (by decide)).trans ((hre6 .x27 (by decide)).trans ((hre5 .x27 (by decide)).trans ((hre4 .x27 (by decide)).trans ((hre3 .x27 (by decide)).trans ((hre2 .x27 (by decide)).trans ((hre1 .x27 (by decide)).trans ((hre0 .x27).trans (hinv2.hcs_hi .x27 (Or.inr (Or.inr rfl))))))))))))))

-- =====================================================================
-- Section 3: Exact Correspondence with `Compressor.Primal.diagonalFloor`
-- =====================================================================

/-- **Exact Correspondence with `Compressor.Primal.diagonalFloor` (`MathCore.lean`):**
The fixed-point clamped diagonals `R_fl[i] = max (R_in[i]) T_floor` and maximum
`M_int = max_{i < k} R_fl[i]` produced by `diagFloorMaxCode` satisfy exact real-valued
equality with `(diagonalFloor A τ) i i` and `sup'_i (diagonalFloor A τ i i)`! -/
theorem diagFloorMax_eq_diagonalFloor {k Q : Nat} (hk0 : 0 < k)
    (R_in R_fl : Fin k → Nat) (T_floor M_int : Nat)
    (hfl : ∀ i : Fin k, R_fl i = max (R_in i) T_floor)
    (hM_ge : ∀ i : Fin k, R_fl i ≤ M_int)
    (hM_ex : ∃ i₀ : Fin k, M_int = R_fl i₀)
    (A : Square k) (hA_diag : ∀ i : Fin k, A i i = (R_in i : ℝ) / (2 : ℝ) ^ Q)
    (hA_pos : ∀ i : Fin k, 0 < A i i) :
    let τ : ℝ := (T_floor : ℝ) / (2 : ℝ) ^ Q
    let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
    (∀ i : Fin k, (R_fl i : ℝ) / (2 : ℝ) ^ Q = diagonalFloor A τ i i) ∧
    (M_int : ℝ) / (2 : ℝ) ^ Q = Finset.univ.sup' hne (fun i : Fin k => diagonalFloor A τ i i) := by
  intro τ hne
  have hQ : (0 : ℝ) < (2 : ℝ) ^ Q := pow_pos two_pos Q
  have hdiag : ∀ i : Fin k, (R_fl i : ℝ) / (2 : ℝ) ^ Q = diagonalFloor A τ i i := fun i => by
    rw [diagonalFloor_diag A hA_pos τ i, hA_diag i, hfl i]
    by_cases hle : R_in i ≤ T_floor
    · have hle_r : (R_in i : ℝ) / (2 : ℝ) ^ Q ≤ τ := div_le_div_of_nonneg_right (by exact_mod_cast hle) hQ.le
      rw [max_eq_right hle, max_eq_right hle_r]
    · have hge : T_floor ≤ R_in i := by omega
      have hge_r : τ ≤ (R_in i : ℝ) / (2 : ℝ) ^ Q := div_le_div_of_nonneg_right (by exact_mod_cast hge) hQ.le
      rw [max_eq_left hge, max_eq_left hge_r]
  refine ⟨hdiag, ?_⟩
  apply le_antisymm
  · obtain ⟨i₀, hi₀⟩ := hM_ex
    rw [hi₀, hdiag i₀]
    exact Finset.le_sup' (fun i : Fin k => diagonalFloor A τ i i) (Finset.mem_univ i₀)
  · exact Finset.sup'_le hne _ fun i _ => by
      rw [← hdiag i]; exact div_le_div_of_nonneg_right (by exact_mod_cast hM_ge i) hQ.le

/-- **Combined Flooring + Scaling Accuracy Theorem:**
Combining `diagFloorMaxCode` and `diagScaleCode` yields integer fixed-point diagonals
`d_tilde[i]` satisfying
`|(d_tilde[i] : ℝ) / 2^(64 * L_res) - (H / M) * diagonalFloor A τ i i| ≤ 1 / (2 * 2^(64 * L_res))`
for every `i : Fin k`! -/
theorem diagFloorScale_err_bound {k Q H L_res : Nat} (hk0 : 0 < k)
    (R_in R_fl : Fin k → Nat) (T_floor M_int : Nat) (hM_pos : 0 < M_int)
    (hfl : ∀ i : Fin k, R_fl i = max (R_in i) T_floor)
    (hM_ge : ∀ i : Fin k, R_fl i ≤ M_int)
    (hM_ex : ∃ i₀ : Fin k, M_int = R_fl i₀)
    (A : Square k) (hA_diag : ∀ i : Fin k, A i i = (R_in i : ℝ) / (2 : ℝ) ^ Q)
    (hA_pos : ∀ i : Fin k, 0 < A i i) (i : Fin k) :
    let τ : ℝ := (T_floor : ℝ) / (2 : ℝ) ^ Q
    let M : ℝ := (M_int : ℝ) / (2 : ℝ) ^ Q
    let scale : ℝ := (2 : ℝ) ^ (64 * L_res)
    |((diagScaleRef H M_int L_res (R_fl i) : Nat) : ℝ) / scale -
        ((H : ℝ) / M) * diagonalFloor A τ i i| ≤ 1 / (2 * scale) := by
  intro τ M scale
  have hQ : (0 : ℝ) < (2 : ℝ) ^ Q := pow_pos two_pos Q
  have hMr : (0 : ℝ) < (M_int : ℝ) := by exact_mod_cast hM_pos
  have hcorr := (diagFloorMax_eq_diagonalFloor hk0 R_in R_fl T_floor M_int hfl hM_ge hM_ex A hA_diag hA_pos).1 i
  have hrat : ((H : ℝ) / M) * diagonalFloor A τ i i = (H : ℝ) * (R_fl i : ℝ) / (M_int : ℝ) := by
    rw [← hcorr]; dsimp only [M]; field_simp [hQ.ne', hMr.ne']
  rw [hrat]
  exact diagScale_err_bound hM_pos

end Compressor.Primal
