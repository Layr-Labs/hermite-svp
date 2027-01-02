import Submission.Compressor.Adapters.BlockLiftFromZred

/-!
# Relocatable RV64IM Dual-HKZ Block Lift — Phase 2 (`Compressor.Adapters.BlockLiftWrow`)

Provides **`dualBlockWrowFromVinvCode` (138 instrs, 0 hardware `DIV`/`REM`, ONLY 112 B scratch):**
Given `V_inv = V⁻¹` and compact `int16_t` `U ∈ SL_k(ℤ)`, computes the exact Dual-HKZ row-basis
unimodular transform `W_row = P * V_inv * U⁻¹ * P` via division-free forward substitution
(`X * U = V_inv`, sequential 1-cycle `LH` reads, modular arithmetic with zero intermediate
overflow assumptions), preserving **`IsFullCalleeSaved`** (`sp` + all 13 `IsCalleeSaved`) with
`JALR x0, ra, 0` return and strict `MemExcept` framing.
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal Compressor.Dual
open Matrix

-- =====================================================================
-- Section 1: Forward-Substitution Reference `X = V_inv * U⁻¹`
-- =====================================================================

/-- Exact recursive forward-substitution reference `X = V_inv * U⁻¹`:
`X[r, j] = V_inv[r, j] - ∑_{i < j} X[r, i] * U[i, j]`. -/
def wvXRef {k : Nat} (U V_inv : IntMat k) (r : Fin k) (j : Nat) : Int :=
  if hj : j < k then
    V_inv r ⟨j, hj⟩ - ∑ i ∈ (Finset.range j).attach,
      wvXRef U V_inv r i.1 * U ⟨i.1, lt_trans (Finset.mem_range.mp i.2) hj⟩ ⟨j, hj⟩
  else 0
termination_by j
decreasing_by exact Finset.mem_range.mp i.2

/-- Partial inner-loop value for `wvXRef` using terms `i < i_lim`. -/
def wvPartial {k : Nat} (U V_inv : IntMat k) (r j : Fin k) (i_lim : Nat) : Int :=
  V_inv r j - ∑ i ∈ Finset.range i_lim,
    if hi : i < k then wvXRef U V_inv r i * U ⟨i, hi⟩ j else 0

private theorem wvPartial_zero {k : Nat} (U V_inv : IntMat k) (r j : Fin k) :
    wvPartial U V_inv r j 0 = V_inv r j := by
  unfold wvPartial; rw [Finset.range_zero, Finset.sum_empty, sub_zero]

private theorem wvPartial_succ {k : Nat} (U V_inv : IntMat k) (r j : Fin k) {i : Nat} (hi : i < k) :
    wvPartial U V_inv r j (i + 1) = wvPartial U V_inv r j i - wvXRef U V_inv r i * U ⟨i, hi⟩ j := by
  unfold wvPartial; rw [Finset.sum_range_succ, dite_eq_left hi]; ring

private theorem wvPartial_full {k : Nat} (U V_inv : IntMat k) (r j : Fin k) :
    wvPartial U V_inv r j j.val = wvXRef U V_inv r j.val := by
  unfold wvPartial
  conv_rhs => rw [wvXRef, dite_eq_left j.isLt]
  congr 1
  rw [← Finset.sum_attach (Finset.range j.val)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dite_eq_left (lt_trans (Finset.mem_range.mp i.2) j.isLt)]

theorem wvXRef_eq_dualBlockWrow {k : Nat} (U V_inv : IntMat k)
    (hUtri : U.IsUpperTriangular) (hUdiag : ∀ i : Fin k, U i i = 1) (r c : Fin k) :
    wvXRef U V_inv (Fin.rev r) (Fin.rev c).val = dualBlockWrowOfVinv U V_inv r c := by
  let X : IntMat k := Matrix.of fun i j => wvXRef U V_inv i j.val
  have hrec : ∀ i j : Fin k, X i j = V_inv i j - ∑ l ∈ Finset.univ.filter (fun l : Fin k => l < j), X i l * U l j := fun i j => by
    change wvXRef U V_inv i j.val = _
    rw [← wvPartial_full U V_inv i j]; unfold wvPartial; congr 1
    refine Finset.sum_bij (fun l hl => ⟨l, lt_trans (Finset.mem_range.mp hl) j.isLt⟩)
      (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hl⟩)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun l hl => ⟨l.val, Finset.mem_range.mpr (Finset.mem_filter.mp hl).2, rfl⟩)
      (fun l hl => by rw [dite_eq_left (lt_trans (Finset.mem_range.mp hl) j.isLt)]; rfl)
  have heq := (unitUpper_right_inv_recurrence U V_inv X hUtri hUdiag hrec).2.2
  have hrc := congrArg (fun M : IntMat k => M r c) heq
  rw [revMatInt_conj_apply] at hrc
  exact hrc

-- =====================================================================
-- Section 2: Config, Memory Layout & RV64IM Code (138 instrs)
-- =====================================================================

/-- Configuration for `dualBlockWrowFromVinvCode` (`W_row = P * V_inv * U⁻¹ * P`). -/
structure BlockWrowCfg where
  k   : Nat
  L_W : Nat
  deriving DecidableEq, Repr

def BlockWrowCfg.Valid (c : BlockWrowCfg) : Prop :=
  1 ≤ c.k ∧ c.k ≤ 2 ^ 16 ∧ 1 ≤ c.L_W ∧ c.L_W < 2 ^ 20

/-- Memory pointers for `dualBlockWrowFromVinvCode` (`desc[0..5]`; scratch is ONLY 14 dwords!). -/
structure BlockWrowMem where
  desc_ptr    : Nat
  vinv_ptr    : Nat
  u_ptr       : Nat
  wrow_ptr    : Nat
  scratch_ptr : Nat
  deriving DecidableEq, Repr

namespace BlockWrowMem

def vinvEntry (c : BlockWrowCfg) (m : BlockWrowMem) (r j : Nat) : Nat := m.vinv_ptr + 8 * ((r * c.k + j) * c.L_W)
def wrowEntry (c : BlockWrowCfg) (m : BlockWrowMem) (r j : Nat) : Nat := m.wrow_ptr + 8 * ((r * c.k + j) * c.L_W)

def ModRange (c : BlockWrowCfg) (m : BlockWrowMem) (a : Nat) : Prop :=
  InRange a m.wrow_ptr (m.wrow_ptr + 8 * (c.k * c.k * c.L_W)) ∨
  InRange a m.scratch_ptr (m.scratch_ptr + 112)

def DescMatches (c : BlockWrowCfg) (m : BlockWrowMem) (s : State) : Prop :=
  rdW s (m.desc_ptr + 0)  = BitVec.ofNat 64 c.k ∧
  rdW s (m.desc_ptr + 8)  = BitVec.ofNat 64 c.L_W ∧
  rdW s (m.desc_ptr + 16) = BitVec.ofNat 64 m.vinv_ptr ∧
  rdW s (m.desc_ptr + 24) = BitVec.ofNat 64 m.u_ptr ∧
  rdW s (m.desc_ptr + 32) = BitVec.ofNat 64 m.wrow_ptr ∧
  rdW s (m.desc_ptr + 40) = BitVec.ofNat 64 m.scratch_ptr

structure Ok (regions : MemoryRegions) (image : Image) (c : BlockWrowCfg) (m : BlockWrowMem) : Prop where
  hdesc    : BufOk regions image m.desc_ptr 6 false
  hvinv    : BufOk regions image m.vinv_ptr (c.k * c.k * c.L_W) false
  hu       : HalfBufOk regions image m.u_ptr (colUpperCount c.k) false
  hwrow    : BufOk regions image m.wrow_ptr (c.k * c.k * c.L_W) true
  hscr     : BufOk regions image m.scratch_ptr 14 true
  hd_wv    : CompRoundMem.Disj m.wrow_ptr (8 * (c.k * c.k * c.L_W)) m.vinv_ptr (8 * (c.k * c.k * c.L_W))
  hd_wu    : CompRoundMem.Disj m.wrow_ptr (8 * (c.k * c.k * c.L_W)) m.u_ptr (8 * halfWordsFor (colUpperCount c.k))
  hd_wdes  : CompRoundMem.Disj m.wrow_ptr (8 * (c.k * c.k * c.L_W)) m.desc_ptr 48
  hd_ws    : CompRoundMem.Disj m.wrow_ptr (8 * (c.k * c.k * c.L_W)) m.scratch_ptr 112
  hd_sv    : CompRoundMem.Disj m.scratch_ptr 112 m.vinv_ptr (8 * (c.k * c.k * c.L_W))
  hd_su    : CompRoundMem.Disj m.scratch_ptr 112 m.u_ptr (8 * halfWordsFor (colUpperCount c.k))
  hd_sdes  : CompRoundMem.Disj m.scratch_ptr 112 m.desc_ptr 48

end BlockWrowMem

def wvOffAddSmall : Nat := 88
def wvOffSubSmall : Nat := 108
def wvOffCopy     : Nat := 128

def wvProCode : List Instruction :=
  [ .base (.LD .x5 .x10 (40 : BitVec 12)) ] ++ blSave14Code ++
  [ .base (.ADDI .x8  .x10 (0 : BitVec 12)), .base (.ADDI .x9  .x5  (0 : BitVec 12))
  , .base (.LD   .x18 .x8  (0 : BitVec 12)), .base (.LD   .x19 .x8  (8 : BitVec 12))
  , .base (.SLLI .x27 .x19 (3#6)),           .base (.ADDI .x20 .x0  (0 : BitVec 12)) ]

def wvRowCopy1Code : List Instruction :=
  [ .base (.BGEU .x20 .x18 (relBranchOff 21 73))       -- 21 (0):  if r >= k goto epi (73)
  , .base (.SUB  .x5  .x18 .x20)                       -- 22 (1):  k - r
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))     -- 23 (2):  k - 1 - r
  , .base (.MUL  .x5  .x5  .x18)                       -- 24 (3):  (k - 1 - r) * k
  , .base (.MUL  .x5  .x5  .x27)                       -- 25 (4):  (k - 1 - r) * k * 8*L_W
  , .base (.LD   .x6  .x8  (32 : BitVec 12))           -- 26 (5):  wrow_ptr
  , .base (.ADD  .x21 .x6  .x5)                        -- 27 (6):  W_row[k-1-r, 0]
  , .base (.MUL  .x5  .x20 .x18)                       -- 28 (7):  r * k
  , .base (.MUL  .x5  .x5  .x27)                       -- 29 (8):  r * k * 8*L_W
  , .base (.LD   .x6  .x8  (16 : BitVec 12))           -- 30 (9):  vinv_ptr
  , .base (.ADD  .x22 .x6  .x5)                        -- 31 (10): V_inv[r, 0]
  , .base (.ADDI .x23 .x0  (0  : BitVec 12)) ]         -- 32 (11): j = 0

def wvRowCopy2Code : List Instruction :=
  [ .base (.BGEU .x23 .x18 (relBranchOff 33 44))       -- 33 (12): if j >= k goto fwd (44)
  , .base (.SUB  .x5  .x18 .x23)                       -- 34 (13): k - j
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))     -- 35 (14): k - 1 - j
  , .base (.MUL  .x5  .x5  .x27)                       -- 36 (15): (k - 1 - j) * 8*L_W
  , .base (.ADD  .x10 .x21 .x5)                        -- 37 (16): W_row[k-1-r, k-1-j]
  , .base (.MUL  .x6  .x23 .x27)                       -- 38 (17): j * 8*L_W
  , .base (.ADD  .x11 .x22 .x6)                        -- 39 (18): V_inv[r, j]
  , .base (.ADDI .x12 .x19 (0  : BitVec 12))           -- 40 (19): L_W
  , .base (.JAL  .x1  (relJalOff 41 wvOffCopy))        -- 41 (20): biCopy
  , .base (.ADDI .x23 .x23 (1  : BitVec 12))           -- 42 (21): j++
  , .base (.JAL  .x0  (relJalOff 43 33)) ]             -- 43 (22): goto 33

def wvRowCopyCode : List Instruction := wvRowCopy1Code ++ wvRowCopy2Code

def wvFwdSub1Code : List Instruction :=
  [ .base (.LD   .x25 .x8  (24 : BitVec 12))           -- 44 (0):  u_cur = u_ptr
  , .base (.ADDI .x23 .x0  (1  : BitVec 12))           -- 45 (1):  j = 1
  , .base (.BGEU .x23 .x18 (relBranchOff 46 71))       -- 46 (2):  if j >= k goto r++ (71)
  , .base (.SUB  .x5  .x18 .x23)                       -- 47 (3):  k - j
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))     -- 48 (4):  k - 1 - j
  , .base (.MUL  .x5  .x5  .x27)                       -- 49 (5):  (k - 1 - j) * 8*L_W
  , .base (.ADD  .x26 .x21 .x5)                        -- 50 (6):  W_row[k-1-r, k-1-j]
  , .base (.ADDI .x24 .x0  (0  : BitVec 12))           -- 51 (7):  i = 0
  , .base (.BGEU .x24 .x23 (relBranchOff 52 69))       -- 52 (8):  if i >= j goto j++ (69)
  , .base (.LH   .x13 .x25 (0  : BitVec 12))           -- 53 (9):  u = sext16(U[i, j])
  , .base (.ADDI .x25 .x25 (2  : BitVec 12))           -- 54 (10): u_cur += 2
  , .base (.BEQ  .x13 .x0  (relBranchOff 55 67))       -- 55 (11): if u == 0 goto i++ (67)
  , .base (.ADDI .x10 .x26 (0  : BitVec 12))           -- 56 (12): py = W_row[k-1-r, k-1-j]
  , .base (.SUB  .x5  .x18 .x24)                       -- 57 (13): k - i
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1))) ]   -- 58 (14): k - 1 - i

def wvFwdSub2Code : List Instruction :=
  [ .base (.MUL  .x5  .x5  .x27)                       -- 59 (15): (k - 1 - i) * 8*L_W
  , .base (.ADD  .x11 .x21 .x5)                        -- 60 (16): pz = W_row[k-1-r, k-1-i]
  , .base (.ADDI .x12 .x19 (0  : BitVec 12))           -- 61 (17): L_W
  , .base (.BLT  .x13 .x0  (relBranchOff 62 65))       -- 62 (18): if u < 0 goto 65
  , .base (.JAL  .x1  (relJalOff 63 wvOffSubSmall))    -- 63 (19): u > 0 ⇒ py -= u * pz
  , .base (.JAL  .x0  (relJalOff 64 67))               -- 64 (20): goto i++ (67)
  , .base (.SUB  .x13 .x0  .x13)                       -- 65 (21): au = -u
  , .base (.JAL  .x1  (relJalOff 66 wvOffAddSmall))    -- 66 (22): u < 0 ⇒ py += (-u) * pz
  , .base (.ADDI .x24 .x24 (1  : BitVec 12))           -- 67 (23): i++
  , .base (.JAL  .x0  (relJalOff 68 52))               -- 68 (24): goto 52
  , .base (.ADDI .x23 .x23 (1  : BitVec 12))           -- 69 (25): j++
  , .base (.JAL  .x0  (relJalOff 70 46))               -- 70 (26): goto 46
  , .base (.ADDI .x20 .x20 (1  : BitVec 12))           -- 71 (27): r++
  , .base (.JAL  .x0  (relJalOff 72 21)) ]             -- 72 (28): goto 21

def wvFwdSubCode : List Instruction := wvFwdSub1Code ++ wvFwdSub2Code

def wvMainCode : List Instruction := wvProCode ++ wvRowCopyCode ++ wvFwdSubCode ++ blEpilogue14Code

/-- Full relocatable `dualBlockWrowFromVinvCode` (138 instrs): division-free forward substitution
computing `W_row = P * V_inv * U⁻¹ * P`, preserving `IsFullCalleeSaved` with ONLY 112 B scratch! -/
def dualBlockWrowFromVinvCode : List Instruction :=
  wvMainCode ++ biAddMulSmallCode ++ biSubMulSmallCode ++ biCopyCode

theorem wvMainCode_length : wvMainCode.length = 88 := rfl
theorem dualBlockWrowFromVinvCode_length : dualBlockWrowFromVinvCode.length = 138 := by
  unfold dualBlockWrowFromVinvCode
  simp only [List.length_append, wvMainCode_length, show biAddMulSmallCode.length = 20 from rfl,
    show biSubMulSmallCode.length = 20 from rfl, show biCopyCode.length = 10 from rfl]
theorem dualBlockWrowFromVinvCode_encodable : dualBlockWrowFromVinvCode.all isEncodable = true := by
  have hmain : wvMainCode.all isEncodable = true := by
    unfold wvMainCode wvProCode wvRowCopyCode wvFwdSubCode
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨by decide, blSave14Code_encodable⟩, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨by decide, by decide⟩⟩, blEpilogue14Code_encodable⟩
  unfold dualBlockWrowFromVinvCode
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨hmain, biAddMulSmallCode_encodable⟩, biSubMulSmallCode_encodable⟩, biCopyCode_encodable⟩

def wvRowCyc (c : BlockWrowCfg) : Nat :=
  25 + c.k * (26 + 8 * c.L_W) + colUpperCount c.k * (22 + 19 * c.L_W)

def wvTotalCyc (c : BlockWrowCfg) : Nat := 40 + c.k * wvRowCyc c

-- =====================================================================
-- Section 3: Verification of `dualBlockWrowFromVinvCode`
-- =====================================================================

private structure WVCtx (regions : MemoryRegions) (image : Image) (base : Nat)
    (c : BlockWrowCfg) (m : BlockWrowMem) (s0 : State) : Prop where
  hslice : SliceAt image base dualBlockWrowFromVinvCode
  hc     : c.Valid
  hm     : m.Ok regions image c
  hdesc  : m.DescMatches c s0
  hbase  : 0x1000 + 4 * (base + 138) < 2 ^ 64

private theorem WVCtx.sl_main {regions image base c m s0} (ctx : WVCtx regions image base c m s0) :
    SliceAt image base wvMainCode := ctx.hslice.left.left.left
private theorem WVCtx.sl_add {regions image base c m s0} (ctx : WVCtx regions image base c m s0) :
    SliceAt image (base + wvOffAddSmall) biAddMulSmallCode :=
  blSliceShift ctx.hslice.left.left.right (by rw [wvMainCode_length]; rfl)
private theorem WVCtx.sl_sub {regions image base c m s0} (ctx : WVCtx regions image base c m s0) :
    SliceAt image (base + wvOffSubSmall) biSubMulSmallCode :=
  blSliceShift ctx.hslice.left.right (by rw [List.length_append, wvMainCode_length]; rfl)
private theorem WVCtx.sl_copy {regions image base c m s0} (ctx : WVCtx regions image base c m s0) :
    SliceAt image (base + wvOffCopy) biCopyCode :=
  blSliceShift ctx.hslice.right (by rw [List.length_append, List.length_append, wvMainCode_length]; rfl)
private theorem WVCtx.sl_pro {regions image base c m s0} (ctx : WVCtx regions image base c m s0) :
    SliceAt image (base + 0) wvProCode := blSliceShift ctx.sl_main.left.left.left (Nat.add_zero base).symm
private theorem WVCtx.sl_rcp {regions image base c m s0} (ctx : WVCtx regions image base c m s0) :
    SliceAt image (base + 21) wvRowCopyCode := blSliceShift ctx.sl_main.left.left.right rfl
private theorem WVCtx.sl_fwd {regions image base c m s0} (ctx : WVCtx regions image base c m s0) :
    SliceAt image (base + 44) wvFwdSubCode := blSliceShift ctx.sl_main.left.right rfl
private theorem WVCtx.sl_epi {regions image base c m s0} (ctx : WVCtx regions image base c m s0) :
    SliceAt image (base + 73) blEpilogue14Code := blSliceShift ctx.sl_main.right rfl

private structure WVInv (c : BlockWrowCfg) (m : BlockWrowMem) (s0 st : State) : Prop where
  hs0   : st.getReg .x8  = BitVec.ofNat 64 m.desc_ptr
  hs1   : st.getReg .x9  = BitVec.ofNat 64 m.scratch_ptr
  hs2   : st.getReg .x18 = BitVec.ofNat 64 c.k
  hs3   : st.getReg .x19 = BitVec.ofNat 64 c.L_W
  hs11  : st.getReg .x27 = BitVec.ofNat 64 (8 * c.L_W)
  hsave : ∀ j < 14, rdW st (m.scratch_ptr + 8 * j) = s0.getReg (blSaveReg14 j)
  hmod  : MemExcept s0 st (m.ModRange c)

private theorem WVInv.desc_rdW {regions image base c m s0 st} (inv : WVInv c m s0 st)
    (ctx : WVCtx regions image base c m s0) {idx : Nat} (hidx : idx < 6) :
    rdW st (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases ctx.hm.hd_wdes with h | h <;> omega
    · rcases ctx.hm.hd_sdes with h | h <;> omega)

private theorem WVInv.rdH_u {regions image base c m s0 st} (inv : WVInv c m s0 st)
    (ctx : WVCtx regions image base c m s0) {idx : Nat} (hidx : idx < colUpperCount c.k) :
    rdH st (m.u_ptr + 2 * idx) = rdH s0 (m.u_ptr + 2 * idx) :=
  blRdHOfMemExcept inv.hmod (by have := ctx.hm.hu.lt_pow64; unfold halfWordsFor at this; omega) (by
    have hu8 := ctx.hm.hu.1
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases ctx.hm.hd_wu with h | h
      · omega
      · unfold halfWordsFor at h; omega
    · rcases ctx.hm.hd_su with h | h
      · omega
      · unfold halfWordsFor at h; omega)

private theorem wv_prologue {regions image base c m s0} (ctx : WVCtx regions image base c m s0)
    (hpc : s0.pc = pcAt base) (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ p : State, GuardedRuns regions image s0 p 21 21 ∧ p.pc = pcAt (base + 21) ∧
      WVInv c m s0 p ∧ p.getReg .x20 = BitVec.ofNat 64 0 := by
  have hslSave : SliceAt image (base + 1) blSave14Code := blSliceShift ctx.sl_pro.left.right rfl
  obtain ⟨a0, r0, pa0, ma0, v0, g0⟩ := step_ld_off (i := 5) (fetch_sub ctx.sl_pro (k := 0) (by decide) rfl (by omega) hpc) hpc ctx.hm.hdesc (by decide) hx10 (by decide) (by decide)
  have hx5s : a0.getReg .x5 = BitVec.ofNat 64 m.scratch_ptr := v0.trans ctx.hdesc.2.2.2.2.2
  obtain ⟨a1, r1, pa1, hm1, hsv1, g1⟩ := blSave14_spec hslSave ctx.hm.hscr le_rfl pa0 hx5s
  obtain ⟨a2, r2, pa2, ma2, v2, g2⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 15) (by decide) rfl (by omega) pa1) pa1 (by decide)
  obtain ⟨a3, r3, pa3, ma3, v3, g3⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 16) (by decide) rfl (by omega) pa2) pa2 (by decide)
  have hx8_3 : a3.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (g3 .x8 (by decide)).trans (v2.trans ((g1 .x10).trans ((g0 .x10 (by decide)).trans hx10)))
  obtain ⟨a4, r4, pa4, ma4, v4, g4⟩ := step_ld_off (i := 0) (fetch_sub ctx.sl_pro (k := 17) (by decide) rfl (by omega) pa3) pa3 ctx.hm.hdesc (by decide) hx8_3 (by decide) (by decide)
  obtain ⟨a5, r5, pa5, ma5, v5, g5⟩ := step_ld_off (i := 1) (fetch_sub ctx.sl_pro (k := 18) (by decide) rfl (by omega) pa4) pa4 ctx.hm.hdesc (by decide) ((g4 .x8 (by decide)).trans hx8_3) (by decide) (by decide)
  obtain ⟨a6, r6, pa6, ma6, v6, g6⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 19) (by decide) rfl (by omega) pa5) pa5 (by decide)
  obtain ⟨a7, r7, pa7, ma7, v7, g7⟩ := step_li12_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 20) (by decide) rfl (by omega) pa6) pa6 (by decide)
  rw [sext12_zero] at v7
  have hm71 : a7.mem = a1.mem := ma7.trans (ma6.trans (ma5.trans (ma4.trans (ma3.trans ma2))))
  have hm_all : MemOnlyIn s0 a7 m.scratch_ptr (m.scratch_ptr + 112) := ((MemOnlyIn.of_mem_eq ma0 _ _).trans hm1).trans (MemOnlyIn.of_mem_eq hm71 _ _)
  have hd_eq : ∀ idx < 6, rdW a1 (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) := fun idx hi =>
    ((MemOnlyIn.of_mem_eq ma0 _ _).trans hm1) _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_sdes with h | h <;> omega)
  have hLW61 : c.L_W < 2 ^ 61 := by have := ctx.hc.2.2.2; omega
  have hv4 : a4.getReg .x18 = BitVec.ofNat 64 c.k := by rw [v4, show rdW a3 _ = rdW a1 _ by unfold rdW MachineState.getMem; rw [ma3, ma2], hd_eq 0 (by decide)]; exact ctx.hdesc.1
  have hv5 : a5.getReg .x19 = BitVec.ofNat 64 c.L_W := by rw [v5, show rdW a4 _ = rdW a1 _ by unfold rdW MachineState.getMem; rw [ma4, ma3, ma2], hd_eq 1 (by decide)]; exact ctx.hdesc.2.1
  have hv6 : a6.getReg .x27 = BitVec.ofNat 64 (8 * c.L_W) := by rw [v6, hv5, slli3_eq_mul8' hLW61]
  refine ⟨a7, ((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7, by rw [pa7],
    ⟨(g7 .x8 (by decide)).trans ((g6 .x8 (by decide)).trans ((g5 .x8 (by decide)).trans ((g4 .x8 (by decide)).trans hx8_3))),
     (g7 .x9 (by decide)).trans ((g6 .x9 (by decide)).trans ((g5 .x9 (by decide)).trans ((g4 .x9 (by decide)).trans (v3.trans ((g2 .x5 (by decide)).trans ((g1 .x5).trans hx5s)))))),
     (g7 .x18 (by decide)).trans ((g6 .x18 (by decide)).trans ((g5 .x18 (by decide)).trans hv4)),
     (g7 .x19 (by decide)).trans ((g6 .x19 (by decide)).trans hv5),
     (g7 .x27 (by decide)).trans hv6,
     fun j hj => by
       rw [show rdW a7 _ = rdW a1 _ by unfold rdW MachineState.getMem; rw [hm71], hsv1 j hj]
       have hne : blSaveReg14 j ≠ .x5 := by
         have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
       exact g0 _ hne,
     MemExcept.of_memOnlyIn hm_all fun _ h1 h2 => Or.inr ⟨h1, h2⟩⟩, v7⟩

private theorem wv_inner_step {regions image base c m s0 st r j i}
    (ctx : WVCtx regions image base c m s0) (inv : WVInv c m s0 st)
    (hr : r < c.k) (hj : j < c.k) (hi : i < j)
    (hpc : st.pc = pcAt (base + 52))
    (hx20 : st.getReg .x20 = BitVec.ofNat 64 r)
    (hx21 : st.getReg .x21 = BitVec.ofNat 64 (m.wrowEntry c (c.k - 1 - r) 0))
    (hx23 : st.getReg .x23 = BitVec.ofNat 64 j) (hx24 : st.getReg .x24 = BitVec.ofNat 64 i)
    (hx25 : st.getReg .x25 = BitVec.ofNat 64 (m.u_ptr + 2 * colUpperIdx i j))
    (hx26 : st.getReg .x26 = BitVec.ofNat 64 (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)))
    (hxi : ((getU st (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - i)) c.L_W : Nat) : Int) % (2 ^ (64 * c.L_W) : Int) =
      wvXRef (readUnitUpperH16Mat s0 m.u_ptr c.k) (readRowMajorIntMat s0 m.vinv_ptr c.L_W c.k) ⟨r, hr⟩ i % (2 ^ (64 * c.L_W) : Int))
    (hcur : ((getU st (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W : Nat) : Int) % (2 ^ (64 * c.L_W) : Int) =
      wvPartial (readUnitUpperH16Mat s0 m.u_ptr c.k) (readRowMajorIntMat s0 m.vinv_ptr c.L_W c.k) ⟨r, hr⟩ ⟨j, hj⟩ i % (2 ^ (64 * c.L_W) : Int)) :
    ∃ st' : State, GuardedRunsLe regions image st st' (20 + 17 * c.L_W) (22 + 19 * c.L_W) ∧
      st'.pc = pcAt (base + 52) ∧ WVInv c m s0 st' ∧
      st'.getReg .x20 = BitVec.ofNat 64 r ∧ st'.getReg .x21 = BitVec.ofNat 64 (m.wrowEntry c (c.k - 1 - r) 0) ∧
      st'.getReg .x23 = BitVec.ofNat 64 j ∧ st'.getReg .x24 = BitVec.ofNat 64 (i + 1) ∧
      st'.getReg .x25 = BitVec.ofNat 64 (m.u_ptr + 2 * (colUpperIdx i j + 1)) ∧
      st'.getReg .x26 = BitVec.ofNat 64 (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) ∧
      MemOnlyIn st st' (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j) + 8 * c.L_W) ∧
      ((getU st' (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W : Nat) : Int) % (2 ^ (64 * c.L_W) : Int) =
        wvPartial (readUnitUpperH16Mat s0 m.u_ptr c.k) (readRowMajorIntMat s0 m.vinv_ptr c.L_W c.k) ⟨r, hr⟩ ⟨j, hj⟩ (i + 1) % (2 ^ (64 * c.L_W) : Int) := by
  have hk_b := ctx.hc.2.1; have hLW_b := ctx.hc.2.2.2; have hik : i < c.k := lt_trans hi hj
  set U := readUnitUpperH16Mat s0 m.u_ptr c.k
  set V_inv := readRowMajorIntMat s0 m.vinv_ptr c.L_W c.k
  set M := (2 ^ (64 * c.L_W) : Int)
  have hlt_ij : (st.getReg .x24).toNat < (st.getReg .x23).toNat := by rw [hx24, hx23, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
  obtain ⟨t0, r0, p0, m0, g0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 8) (by decide) rfl (by omega) hpc) hpc hlt_ij
  have hhalf := ctx.hm.hu.half (colUpperIdx_lt hi hj)
  obtain ⟨t1, r1, p1, m1, v1, g1⟩ := step_lh_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 9) (by decide) rfl (by omega) p0) p0
    (by rw [g0 .x25, hx25, sext12_zero, BitVec.add_zero]) hhalf.1 hhalf.2.1 hhalf.2.2 (by decide)
  obtain ⟨t2, r2, p2, m2, v2, g2⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 10) (by decide) rfl (by omega) p1) p1 (by decide) ((g1 .x25 (by decide)).trans ((g0 .x25).trans hx25)) (by decide)
  have hu_bv : t2.getReg .x13 = (rdH s0 (m.u_ptr + 2 * colUpperIdx i j)).signExtend 64 := by
    rw [g2 .x13 (by decide), v1, show rdH t0 _ = rdH st _ by unfold rdH MachineState.getHalfword MachineState.getMem; rw [m0], inv.rdH_u ctx (colUpperIdx_lt hi hj)]
  have hu_int : (t2.getReg .x13).toInt = U ⟨i, hik⟩ ⟨j, hj⟩ := by
    rw [hu_bv, signExtend64_toInt_eq_toInt16]
    simp only [U, readUnitUpperH16Mat, Matrix.of_apply, show i ≠ j by omega, hi, ↓reduceIte]; rfl
  have hm2 : t2.mem = st.mem := m2.trans (m1.trans m0)
  have hidx_r : (c.k - 1 - r) * c.k + (c.k - 1 - j) + 1 ≤ c.k * c.k := by
    have : (c.k - 1 - r + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k (by omega); rw [Nat.succ_mul] at this; omega
  have hpy_buf : BufOk regions image (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W true :=
    ctx.hm.hwrow.sub (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_W hidx_r)
  have hidx_ri : (c.k - 1 - r) * c.k + (c.k - 1 - i) + 1 ≤ c.k * c.k := by
    have : (c.k - 1 - r + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k (by omega); rw [Nat.succ_mul] at this; omega
  have hpz_buf : BufOk regions image (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - i)) c.L_W false :=
    (ctx.hm.hwrow.sub (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_W hidx_ri)).toRead
  have hdisj_yz : m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j) + 8 * c.L_W ≤ m.wrowEntry c (c.k - 1 - r) (c.k - 1 - i) ∨
      m.wrowEntry c (c.k - 1 - r) (c.k - 1 - i) + 8 * c.L_W ≤ m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j) := by
    left; unfold BlockWrowMem.wrowEntry
    have : ((c.k - 1 - r) * c.k + (c.k - 1 - j) + 1) * c.L_W ≤ ((c.k - 1 - r) * c.k + (c.k - 1 - i)) * c.L_W :=
      Nat.mul_le_mul_right c.L_W (by omega)
    rw [Nat.succ_mul] at this; omega
  have hmid : ∃ u : State, GuardedRunsLe regions image t2 u (15 + 17 * c.L_W) (17 + 19 * c.L_W) ∧
      u.pc = pcAt (base + 67) ∧ (∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u.getReg reg = t2.getReg reg) ∧
      MemOnlyIn t2 u (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j) + 8 * c.L_W) ∧
      ((getU u (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W : Nat) : Int) % M =
        wvPartial U V_inv ⟨r, hr⟩ ⟨j, hj⟩ (i + 1) % M := by
    by_cases hu0 : t2.getReg .x13 = 0#64
    · obtain ⟨u, ru, pu, mu, gu⟩ := step_beq_taken_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 11) (by decide) rfl (by omega) p2) p2 (by rw [hu0, getReg_x0]) (blPcAtBr base (by omega) (by decide) (by decide))
      have hu_z : U ⟨i, hik⟩ ⟨j, hj⟩ = 0 := by rw [← hu_int, hu0]; rfl
      refine ⟨u, (GuardedRunsLe.of_exact ru).mono (by omega) (by omega), pu, fun reg _ _ => gu reg, MemOnlyIn.of_mem_eq mu _ _, ?_⟩
      rw [show getU u _ _ = getU st _ _ from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [mu, hm2],
          hcur, wvPartial_succ U V_inv ⟨r, hr⟩ ⟨j, hj⟩ hik, hu_z, mul_zero, sub_zero]
    · obtain ⟨a0, s0', q0, n0, f0⟩ := step_beq_nt_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 11) (by decide) rfl (by omega) p2) p2 (by rw [getReg_x0]; exact hu0)
      obtain ⟨a1, s1', q1, n1, w1, f1⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 12) (by decide) rfl (by omega) q0) q0 (by decide)
      obtain ⟨a2, s2', q2, n2, w2, f2⟩ := step_sub_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 13) (by decide) rfl (by omega) q1) q1 (by decide)
      obtain ⟨a3, s3', q3, n3, w3, f3⟩ := step_addi_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 14) (by decide) rfl (by omega) q2) q2 (by decide)
      obtain ⟨a4, s4', q4, n4, w4, f4⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 15) (by decide) rfl (by omega) q3) q3 (by decide)
      obtain ⟨a5, s5', q5, n5, w5, f5⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 16) (by decide) rfl (by omega) q4) q4 (by decide)
      obtain ⟨a6, s6', q6, n6, w6, f6⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 17) (by decide) rfl (by omega) q5) q5 (by decide)
      have hma6 : a6.mem = t2.mem := n6.trans (n5.trans (n4.trans (n3.trans (n2.trans (n1.trans n0)))))
      have hcs6 : ∀ reg, IsCalleeSaved reg → a6.getReg reg = t2.getReg reg := fun reg hr' => by
        have hne : reg ≠ .x5 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (f6 reg hne.2.2.2).trans ((f5 reg hne.2.2.1).trans ((f4 reg hne.1).trans ((f3 reg hne.1).trans ((f2 reg hne.1).trans ((f1 reg hne.2.1).trans (f0 reg))))))
      have ha6_10 : a6.getReg .x10 = BitVec.ofNat 64 (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) := by
        rw [f6 .x10 (by decide), f5 .x10 (by decide), f4 .x10 (by decide), f3 .x10 (by decide), f2 .x10 (by decide), w1, f0 .x26, g2 .x26 (by decide), g1 .x26 (by decide), g0 .x26, hx26]
      have ha6_11 : a6.getReg .x11 = BitVec.ofNat 64 (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - i)) := by
        have hki : a2.getReg .x5 = BitVec.ofNat 64 (c.k - i) := by
          rw [w2, f1 .x18 (by decide), f0 .x18, g2 .x18 (by decide), g1 .x18 (by decide), g0 .x18, inv.hs2, f1 .x24 (by decide), f0 .x24, g2 .x24 (by decide), g1 .x24 (by decide), g0 .x24, hx24]
          exact blBv64SubNat (by omega) (by omega)
        have hk1i : a3.getReg .x5 = BitVec.ofNat 64 (c.k - 1 - i) := by rw [w3, hki, bv64_sub_one (by omega) (by omega), show c.k - i - 1 = c.k - 1 - i by omega]
        rw [f6 .x11 (by decide), w5, f4 .x21 (by decide), f3 .x21 (by decide), f2 .x21 (by decide), f1 .x21 (by decide), f0 .x21, g2 .x21 (by decide), g1 .x21 (by decide), g0 .x21, hx21, w4, hk1i, f3 .x27 (by decide), f2 .x27 (by decide), f1 .x27 (by decide), f0 .x27, g2 .x27 (by decide), g1 .x27 (by decide), g0 .x27, inv.hs11, bv64_mul_nat, bv64_add]
        unfold BlockWrowMem.wrowEntry; congr 1; ring
      have ha6_12 : a6.getReg .x12 = BitVec.ofNat 64 c.L_W := by
        rw [w6, f5 .x19 (by decide), f4 .x19 (by decide), f3 .x19 (by decide), f2 .x19 (by decide), f1 .x19 (by decide), f0 .x19, g2 .x19 (by decide), g1 .x19 (by decide), g0 .x19, inv.hs3]
      have ha6_13 : a6.getReg .x13 = t2.getReg .x13 := (f6 .x13 (by decide)).trans ((f5 .x13 (by decide)).trans ((f4 .x13 (by decide)).trans ((f3 .x13 (by decide)).trans ((f2 .x13 (by decide)).trans ((f1 .x13 (by decide)).trans (f0 .x13))))))
      have hru_a6 := ((((((s0'.thenDo s1').thenDo s2').thenDo s3').thenDo s4').thenDo s5').thenDo s6')
      have hu_b : -(2 ^ 15 : Int) ≤ (t2.getReg .x13).toInt ∧ (t2.getReg .x13).toInt < (2 ^ 15 : Int) := by
        rw [hu_bv, signExtend64_toInt_eq_toInt16]
        have hlo := (rdH s0 (m.u_ptr + 2 * colUpperIdx i j)).le_toInt
        have hhi := (rdH s0 (m.u_ptr + 2 * colUpperIdx i j)).toInt_lt
        exact ⟨by omega, by omega⟩
      by_cases hneg : (t2.getReg .x13).toInt < 0
      · obtain ⟨b0, t0', qb0, mb0, fb0⟩ := step_blt_taken_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 18) (by decide) rfl (by omega) q6) q6 (by rw [ha6_13, getReg_x0]; exact hneg) (blPcAtBr base (by omega) (by decide) (by decide))
        obtain ⟨b1, t1', qb1, mb1, wb1, fb1⟩ := step_sub_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 21) (by decide) rfl (by omega) qb0) qb0 (by decide)
        obtain ⟨b2, t2', qb2, mb2, wb2, fb2⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 22) (by decide) rfl (by omega) qb1) qb1 (blPcAtJl base (by omega) (by decide) (by decide)) (by decide)
        set au : Nat := (-(t2.getReg .x13).toInt).toNat
        have hau_eq : (au : Int) = -U ⟨i, hik⟩ ⟨j, hj⟩ := by rw [← hu_int]; dsimp only [au]; omega
        have hau_bv : b2.getReg .x13 = BitVec.ofNat 64 au := by
          rw [fb2 .x13 (by decide), wb1, getReg_x0, fb0 .x13, ha6_13]; apply BitVec.eq_of_toInt_eq
          have hof : (BitVec.ofNat 64 au).toInt = (au : Int) := by
            rw [BitVec.toInt_eq_toNat_of_lt (by rw [bv64_toNat_eq (by dsimp only [au]; omega)]; dsimp only [au]; omega),
                bv64_toNat_eq (by dsimp only [au]; omega)]
          rw [hof, BitVec.toInt_sub, show (0#64).toInt = 0 by decide, Int.zero_sub, Int.bmod_eq_of_le (by omega) (by omega)]
          dsimp only [au]; omega
        obtain ⟨u, carry, radd, pu, hcs_u, hmu, _, hadd_eq⟩ := biAddMulSmall_spec (ret := base + 67) ctx.sl_add hpy_buf hpz_buf hdisj_yz (by omega) (by dsimp only [au]; omega)
          (blRetLt ctx.hbase (by decide)) qb2 (by rw [wb2])
          ((fb2 .x10 (by decide)).trans ((fb1 .x10 (by decide)).trans ((fb0 .x10).trans ha6_10)))
          ((fb2 .x11 (by decide)).trans ((fb1 .x11 (by decide)).trans ((fb0 .x11).trans ha6_11)))
          ((fb2 .x12 (by decide)).trans ((fb1 .x12 (by decide)).trans ((fb0 .x12).trans ha6_12))) hau_bv
        refine ⟨u, ((GuardedRunsLe.of_exact (hru_a6.thenDo ((t0'.thenDo t1').thenDo t2'))).thenDo radd).mono (by omega) (by omega), pu,
          fun reg hr' h1 => (hcs_u reg hr').trans ((fb2 reg h1).trans ((fb1 reg (by rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans ((fb0 reg).trans (hcs6 reg hr')))),
          (MemOnlyIn.of_mem_eq ((mb2.trans (mb1.trans mb0)).trans hma6) _ _).trans hmu, ?_⟩
        have hmb2 : b2.mem = st.mem := (mb2.trans (mb1.trans mb0)).trans (hma6.trans hm2)
        have hadd_i : ((getU u (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W : Nat) : Int) + (carry : Int) * M =
            ((getU st (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W : Nat) : Int) +
            (au : Int) * ((getU st (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - i)) c.L_W : Nat) : Int) := by
          have h1 : getU b2 (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W = getU st (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb2]
          have h2 : getU b2 (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - i)) c.L_W = getU st (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - i)) c.L_W := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb2]
          rw [h1, h2] at hadd_eq
          have hcast := congrArg (Nat.cast (R := Int)) hadd_eq
          push_cast at hcast; dsimp only [M]; exact hcast
        have hmod1 : ((getU u (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W : Nat) : Int) % M =
            (((getU st (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W : Nat) : Int) +
            (au : Int) * ((getU st (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - i)) c.L_W : Nat) : Int)) % M := by
          rw [← hadd_i, Int.add_mul_emod_self_right]
        rw [hmod1, Int.add_emod, Int.mul_emod, hcur, hxi, ← Int.mul_emod, ← Int.add_emod, hau_eq, wvPartial_succ U V_inv ⟨r, hr⟩ ⟨j, hj⟩ hik]
        congr 1; ring
      · obtain ⟨b0, t0', qb0, mb0, fb0⟩ := step_blt_nt_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 18) (by decide) rfl (by omega) q6) q6 (by rw [ha6_13, getReg_x0, show (0#64).toInt = 0 by decide]; omega)
        obtain ⟨b1, t1', qb1, mb1, wb1, fb1⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 19) (by decide) rfl (by omega) qb0) qb0 (blPcAtJl base (by omega) (by decide) (by decide)) (by decide)
        set au : Nat := (t2.getReg .x13).toInt.toNat
        have hau_eq : (au : Int) = U ⟨i, hik⟩ ⟨j, hj⟩ := by rw [← hu_int]; dsimp only [au]; omega
        have hau_bv : b1.getReg .x13 = BitVec.ofNat 64 au := by
          rw [fb1 .x13 (by decide), fb0 .x13, ha6_13]; apply BitVec.eq_of_toInt_eq
          have hof : (BitVec.ofNat 64 au).toInt = (au : Int) := by
            rw [BitVec.toInt_eq_toNat_of_lt (by rw [bv64_toNat_eq (by dsimp only [au]; omega)]; dsimp only [au]; omega),
                bv64_toNat_eq (by dsimp only [au]; omega)]
          rw [hof]; dsimp only [au]; omega
        obtain ⟨b2, borrow, rsub, qb2, hcs_2, hmu, _, hsub_eq⟩ := biSubMulSmall_spec (ret := base + 64) ctx.sl_sub hpy_buf hpz_buf hdisj_yz (by omega) (by dsimp only [au]; omega)
          (blRetLt ctx.hbase (by decide)) qb1 (by rw [wb1])
          ((fb1 .x10 (by decide)).trans ((fb0 .x10).trans ha6_10))
          ((fb1 .x11 (by decide)).trans ((fb0 .x11).trans ha6_11))
          ((fb1 .x12 (by decide)).trans ((fb0 .x12).trans ha6_12)) hau_bv
        obtain ⟨u, rj, pu, muj, guj⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 20) (by decide) rfl (by omega) qb2) qb2 (blPcAtJl base (by omega) (by decide) (by decide))
        refine ⟨u, (((GuardedRunsLe.of_exact (hru_a6.thenDo (t0'.thenDo t1'))).thenDo rsub).thenDo (GuardedRunsLe.of_exact rj)).mono (by omega) (by omega), pu,
          fun reg hr' h1 => (guj reg).trans ((hcs_2 reg hr').trans ((fb1 reg h1).trans ((fb0 reg).trans (hcs6 reg hr')))),
          ((MemOnlyIn.of_mem_eq ((mb1.trans mb0).trans hma6) _ _).trans hmu).trans (MemOnlyIn.of_mem_eq muj _ _), ?_⟩
        have hmb1 : b1.mem = st.mem := (mb1.trans mb0).trans (hma6.trans hm2)
        have hsub_i : ((getU u (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W : Nat) : Int) +
            (au : Int) * ((getU st (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - i)) c.L_W : Nat) : Int) =
            ((getU st (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W : Nat) : Int) + (borrow : Int) * M := by
          have h1 : getU u (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W = getU b2 (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [muj]
          have h2 : getU b1 (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W = getU st (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb1]
          have h3 : getU b1 (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - i)) c.L_W = getU st (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - i)) c.L_W := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb1]
          rw [h1]; rw [h2, h3] at hsub_eq
          have hcast := congrArg (Nat.cast (R := Int)) hsub_eq
          push_cast at hcast; dsimp only [M]; exact hcast
        have hmod1 : ((getU u (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W : Nat) : Int) % M =
            (((getU st (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W : Nat) : Int) -
            (au : Int) * ((getU st (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - i)) c.L_W : Nat) : Int)) % M := by
          have : ((getU u (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W : Nat) : Int) =
              (((getU st (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W : Nat) : Int) -
               (au : Int) * ((getU st (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - i)) c.L_W : Nat) : Int)) + (borrow : Int) * M := by linarith
          rw [this, Int.add_mul_emod_self_right]
        rw [hmod1, Int.sub_emod, Int.mul_emod, hcur, hxi, ← Int.mul_emod, ← Int.sub_emod, hau_eq, wvPartial_succ U V_inv ⟨r, hr⟩ ⟨j, hj⟩ hik]
        congr 1; ring
  obtain ⟨u, rmid, pu, hcs_u, hmu, hmod_u⟩ := hmid
  obtain ⟨u1, ru1, pu1, mu1, vu1, gu1⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 23) (by decide) rfl (by omega) pu) pu (by decide) ((hcs_u .x24 (by decide) (by decide)).trans ((g2 .x24 (by decide)).trans ((g1 .x24 (by decide)).trans ((g0 .x24).trans hx24)))) (by decide)
  obtain ⟨u2, ru2, pu2, mu2, gu2⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 24) (by decide) rfl (by omega) pu1) pu1 (blPcAtJl base (by omega) (by decide) (by decide))
  have hmem_tot : MemOnlyIn st u2 (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j) + 8 * c.L_W) :=
    ((MemOnlyIn.of_mem_eq hm2 _ _).trans hmu).trans (MemOnlyIn.of_mem_eq (mu2.trans mu1) _ _)
  have hmem_ex : MemExcept st u2 (m.ModRange c) :=
    MemExcept.of_memOnlyIn hmem_tot fun _ h1 h2 => Or.inl ⟨by unfold BlockWrowMem.wrowEntry at h1; omega, by have := Nat.mul_le_mul_right c.L_W hidx_r; rw [Nat.succ_mul] at this; unfold BlockWrowMem.wrowEntry at h2; omega⟩
  have hrun := ((GuardedRunsLe.of_exact ((r0.thenDo r1).thenDo r2)).thenDo rmid).thenDo (GuardedRunsLe.of_exact (ru1.thenDo ru2))
  refine ⟨u2, hrun.mono (by omega) (by omega), pu2,
    ⟨(gu2 .x8).trans ((gu1 .x8 (by decide)).trans ((hcs_u .x8 (by decide) (by decide)).trans ((g2 .x8 (by decide)).trans ((g1 .x8 (by decide)).trans ((g0 .x8).trans inv.hs0))))),
     (gu2 .x9).trans ((gu1 .x9 (by decide)).trans ((hcs_u .x9 (by decide) (by decide)).trans ((g2 .x9 (by decide)).trans ((g1 .x9 (by decide)).trans ((g0 .x9).trans inv.hs1))))),
     (gu2 .x18).trans ((gu1 .x18 (by decide)).trans ((hcs_u .x18 (by decide) (by decide)).trans ((g2 .x18 (by decide)).trans ((g1 .x18 (by decide)).trans ((g0 .x18).trans inv.hs2))))),
     (gu2 .x19).trans ((gu1 .x19 (by decide)).trans ((hcs_u .x19 (by decide) (by decide)).trans ((g2 .x19 (by decide)).trans ((g1 .x19 (by decide)).trans ((g0 .x19).trans inv.hs3))))),
     (gu2 .x27).trans ((gu1 .x27 (by decide)).trans ((hcs_u .x27 (by decide) (by decide)).trans ((g2 .x27 (by decide)).trans ((g1 .x27 (by decide)).trans ((g0 .x27).trans inv.hs11))))),
     fun k' hk' => (hmem_tot _ (by have := ctx.hm.hscr.lt_pow64; omega) (by have := Nat.mul_le_mul_right c.L_W hidx_r; rw [Nat.succ_mul] at this; rcases ctx.hm.hd_ws with h | h <;> unfold BlockWrowMem.wrowEntry at * <;> omega)).trans (inv.hsave k' hk'),
     inv.hmod.trans hmem_ex⟩,
    (gu2 .x20).trans ((gu1 .x20 (by decide)).trans ((hcs_u .x20 (by decide) (by decide)).trans ((g2 .x20 (by decide)).trans ((g1 .x20 (by decide)).trans ((g0 .x20).trans hx20))))),
    (gu2 .x21).trans ((gu1 .x21 (by decide)).trans ((hcs_u .x21 (by decide) (by decide)).trans ((g2 .x21 (by decide)).trans ((g1 .x21 (by decide)).trans ((g0 .x21).trans hx21))))),
    (gu2 .x23).trans ((gu1 .x23 (by decide)).trans ((hcs_u .x23 (by decide) (by decide)).trans ((g2 .x23 (by decide)).trans ((g1 .x23 (by decide)).trans ((g0 .x23).trans hx23))))),
    (gu2 .x24).trans vu1,
    by rw [gu2 .x25, gu1 .x25 (by decide), hcs_u .x25 (by decide) (by decide), v2]; congr 1,
    (gu2 .x26).trans ((gu1 .x26 (by decide)).trans ((hcs_u .x26 (by decide) (by decide)).trans ((g2 .x26 (by decide)).trans ((g1 .x26 (by decide)).trans ((g0 .x26).trans hx26))))),
    hmem_tot,
    by rw [show getU u2 _ _ = getU u _ _ from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [mu2, mu1]]; exact hmod_u⟩

private theorem wv_copy_loop {regions image base c m s0 a11 r}
    (ctx : WVCtx regions image base c m s0) (inv11 : WVInv c m s0 a11) (hr : r < c.k)
    (hpc : a11.pc = pcAt (base + 33)) (hx20 : a11.getReg .x20 = BitVec.ofNat 64 r)
    (hx21 : a11.getReg .x21 = BitVec.ofNat 64 (m.wrowEntry c (c.k - 1 - r) 0))
    (hx22 : a11.getReg .x22 = BitVec.ofNat 64 (m.vinvEntry c r 0))
    (hx23 : a11.getReg .x23 = BitVec.ofNat 64 0) :
    ∃ cp1 : State, GuardedRunsLe regions image a11 cp1 (c.k * (14 + 8 * c.L_W)) (c.k * (16 + 8 * c.L_W)) ∧
      cp1.pc = pcAt (base + 33) ∧ WVInv c m s0 cp1 ∧
      cp1.getReg .x20 = BitVec.ofNat 64 r ∧
      cp1.getReg .x21 = BitVec.ofNat 64 (m.wrowEntry c (c.k - 1 - r) 0) ∧
      cp1.getReg .x23 = BitVec.ofNat 64 c.k ∧
      MemOnlyIn a11 cp1 (m.wrowEntry c (c.k - 1 - r) 0) (m.wrowEntry c (c.k - 1 - r) 0 + 8 * (c.k * c.L_W)) ∧
      (∀ l < c.k, getU cp1 (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - l)) c.L_W = getU s0 (m.vinvEntry c r l) c.L_W) := by
  have hk_b := ctx.hc.2.1; have hLW_b := ctx.hc.2.2.2
  set rowW := m.wrowEntry c (c.k - 1 - r) 0
  set rowV := m.vinvEntry c r 0
  have hrowW_buf : BufOk regions image rowW (c.k * c.L_W) true := by
    have h1 : (c.k - 1 - r + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k (by omega)
    rw [Nat.succ_mul] at h1
    have h2 := Nat.mul_le_mul_right c.L_W h1; rw [Nat.add_mul] at h2
    exact ctx.hm.hwrow.sub (by rw [Nat.add_zero]; exact h2)
  have hrowV_buf : BufOk regions image rowV (c.k * c.L_W) false := by
    have h1 : (r + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hr
    rw [Nat.succ_mul] at h1
    have h2 := Nat.mul_le_mul_right c.L_W h1; rw [Nat.add_mul] at h2
    exact ctx.hm.hvinv.sub (by rw [Nat.add_zero]; exact h2)
  let CpInv : Nat → State → Prop := fun j u =>
    u.pc = pcAt (base + 33) ∧ WVInv c m s0 u ∧ u.getReg .x20 = BitVec.ofNat 64 r ∧
    u.getReg .x21 = BitVec.ofNat 64 rowW ∧ u.getReg .x22 = BitVec.ofNat 64 rowV ∧ u.getReg .x23 = BitVec.ofNat 64 j ∧
    ∀ l < j, getU u (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - l)) c.L_W = getU s0 (m.vinvEntry c r l) c.L_W
  have hcp_step : ∀ j u, j < c.k → CpInv j u →
      ∃ u', GuardedRunsLe regions image u u' (14 + 8 * c.L_W) (16 + 8 * c.L_W) ∧
        MemOnlyIn u u' rowW (rowW + 8 * (c.k * c.L_W)) ∧ CpInv (j + 1) u' := by
    intro j u hj ⟨hp, ui, hr_u, hW_u, hV_u, hj_u, hdone⟩
    have hlt : (u.getReg .x23).toNat < (u.getReg .x18).toNat := by rw [hj_u, ui.hs2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
    obtain ⟨t0, s0', q0, n0, f0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 12) (by decide) rfl (by omega) hp) hp hlt
    obtain ⟨t1, s1', q1, n1, w1, f1⟩ := step_sub_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 13) (by decide) rfl (by omega) q0) q0 (by decide)
    obtain ⟨t2, s2', q2, n2, w2, f2⟩ := step_addi_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 14) (by decide) rfl (by omega) q1) q1 (by decide)
    obtain ⟨t3, s3', q3, n3, w3, f3⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 15) (by decide) rfl (by omega) q2) q2 (by decide)
    obtain ⟨t4, s4', q4, n4, w4, f4⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 16) (by decide) rfl (by omega) q3) q3 (by decide)
    obtain ⟨t5, s5', q5, n5, w5, f5⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 17) (by decide) rfl (by omega) q4) q4 (by decide)
    obtain ⟨t6, s6', q6, n6, w6, f6⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 18) (by decide) rfl (by omega) q5) q5 (by decide)
    obtain ⟨t7, s7', q7, n7, w7, f7⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 19) (by decide) rfl (by omega) q6) q6 (by decide)
    obtain ⟨t8, s8', q8, n8, w8, f8⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 20) (by decide) rfl (by omega) q7) q7 (blPcAtJl base (by omega) (by decide) (by decide)) (by decide)
    have hm8 : t8.mem = u.mem := n8.trans (n7.trans (n6.trans (n5.trans (n4.trans (n3.trans (n2.trans (n1.trans n0)))))))
    have ht8_10 : t8.getReg .x10 = BitVec.ofNat 64 (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) := by
      have h1 : t1.getReg .x5 = BitVec.ofNat 64 (c.k - j) := by rw [w1, f0 .x18, ui.hs2, f0 .x23, hj_u]; exact blBv64SubNat (by omega) (by omega)
      have h2 : t2.getReg .x5 = BitVec.ofNat 64 (c.k - 1 - j) := by rw [w2, h1, bv64_sub_one (by omega) (by omega), show c.k - j - 1 = c.k - 1 - j by omega]
      rw [f8 .x10 (by decide), f7 .x10 (by decide), f6 .x10 (by decide), f5 .x10 (by decide), w4, f3 .x21 (by decide), f2 .x21 (by decide), f1 .x21 (by decide), f0 .x21, hW_u, w3, h2, f2 .x27 (by decide), f1 .x27 (by decide), f0 .x27, ui.hs11, bv64_mul_nat, bv64_add]
      dsimp only [rowW]; unfold BlockWrowMem.wrowEntry; congr 1; ring
    have ht8_11 : t8.getReg .x11 = BitVec.ofNat 64 (m.vinvEntry c r j) := by
      rw [f8 .x11 (by decide), f7 .x11 (by decide), w6, f5 .x22 (by decide), f4 .x22 (by decide), f3 .x22 (by decide), f2 .x22 (by decide), f1 .x22 (by decide), f0 .x22, hV_u, w5, f4 .x23 (by decide), f3 .x23 (by decide), f2 .x23 (by decide), f1 .x23 (by decide), f0 .x23, hj_u, f4 .x27 (by decide), f3 .x27 (by decide), f2 .x27 (by decide), f1 .x27 (by decide), f0 .x27, ui.hs11, bv64_mul_nat, bv64_add]
      dsimp only [rowV]; unfold BlockWrowMem.vinvEntry; congr 1; ring
    have ht8_12 : t8.getReg .x12 = BitVec.ofNat 64 c.L_W := by
      rw [f8 .x12 (by decide), w7, f6 .x19 (by decide), f5 .x19 (by decide), f4 .x19 (by decide), f3 .x19 (by decide), f2 .x19 (by decide), f1 .x19 (by decide), f0 .x19, ui.hs3]
    have hw_j : BufOk regions image (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) c.L_W true := by
      rw [show m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j) = rowW + 8 * ((c.k - 1 - j) * c.L_W) by dsimp only [rowW]; unfold BlockWrowMem.wrowEntry; ring]
      exact hrowW_buf.sub (by have : (c.k - 1 - j + 1) * c.L_W ≤ c.k * c.L_W := Nat.mul_le_mul_right c.L_W (by omega); rw [Nat.succ_mul] at this; omega)
    have hv_j : BufOk regions image (m.vinvEntry c r j) c.L_W false := by
      rw [show m.vinvEntry c r j = rowV + 8 * (j * c.L_W) by dsimp only [rowV]; unfold BlockWrowMem.vinvEntry; ring]
      exact hrowV_buf.sub (by have : (j + 1) * c.L_W ≤ c.k * c.L_W := Nat.mul_le_mul_right c.L_W hj; rw [Nat.succ_mul] at this; omega)
    have hd_cp : m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j) = m.vinvEntry c r j ∨ m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j) + 8 * c.L_W ≤ m.vinvEntry c r j ∨ m.vinvEntry c r j + 8 * c.L_W ≤ m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j) := by
      right
      have h1 : ((c.k - 1 - r) * c.k + (c.k - 1 - j) + 1) * c.L_W ≤ c.k * c.k * c.L_W := Nat.mul_le_mul_right c.L_W (by have : (c.k - 1 - r + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k (by omega); rw [Nat.succ_mul] at this; omega)
      have h2 : (r * c.k + j + 1) * c.L_W ≤ c.k * c.k * c.L_W := Nat.mul_le_mul_right c.L_W (by have : (r + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hr; rw [Nat.succ_mul] at this; omega)
      rw [Nat.succ_mul] at h1 h2; rcases ctx.hm.hd_wv with h | h <;> [left; right] <;> unfold BlockWrowMem.wrowEntry BlockWrowMem.vinvEntry at * <;> omega
    obtain ⟨t9, rcp, q9, nt9, hm9, hcp⟩ := biCopy_spec (ret := base + 42) ctx.sl_copy hw_j hv_j hd_cp (by omega) (blRetLt ctx.hbase (by decide)) q8 (by rw [w8]) ht8_10 ht8_11 ht8_12
    have hcs9 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → t9.getReg reg = u.getReg reg := fun reg hr' h1 => by
      have hnt : IsNotTemp reg := by rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (nt9 reg hnt).trans ((f8 reg h1).trans ((f7 reg hne.2.2.2.2).trans ((f6 reg hne.2.2.2.1).trans ((f5 reg hne.2.1).trans ((f4 reg hne.2.2.1).trans ((f3 reg hne.1).trans ((f2 reg hne.1).trans ((f1 reg hne.1).trans (f0 reg)))))))))
    obtain ⟨t10, s10', q10, n10, w10, f10⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 21) (by decide) rfl (by omega) q9) q9 (by decide) ((hcs9 .x23 (by decide) (by decide)).trans hj_u) (by decide)
    obtain ⟨t11, s11', q11, n11, f11⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 22) (by decide) rfl (by omega) q10) q10 (blPcAtJl base (by omega) (by decide) (by decide))
    have hm_j : MemOnlyIn u t11 (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j) + 8 * c.L_W) :=
      ((MemOnlyIn.of_mem_eq hm8 _ _).trans hm9).trans (MemOnlyIn.of_mem_eq (n11.trans n10) _ _)
    have hm_row : MemOnlyIn u t11 rowW (rowW + 8 * (c.k * c.L_W)) :=
      hm_j.mono (by dsimp only [rowW, BlockWrowMem.wrowEntry]; rw [Nat.add_zero, Nat.add_mul]; omega)
        (by have : (c.k - 1 - j + 1) * c.L_W ≤ c.k * c.L_W := Nat.mul_le_mul_right c.L_W (by omega); rw [Nat.succ_mul] at this; dsimp only [rowW, BlockWrowMem.wrowEntry]; rw [Nat.add_zero, Nat.add_mul]; omega)
    have hrun := ((GuardedRunsLe.of_exact ((((((((s0'.thenDo s1').thenDo s2').thenDo s3').thenDo s4').thenDo s5').thenDo s6').thenDo s7').thenDo s8')).thenDo rcp).thenDo (GuardedRunsLe.of_exact (s10'.thenDo s11'))
    refine ⟨t11, hrun.mono (by omega) (by omega), hm_row, q11,
      ⟨(f11 .x8).trans ((f10 .x8 (by decide)).trans ((hcs9 .x8 (by decide) (by decide)).trans ui.hs0)),
       (f11 .x9).trans ((f10 .x9 (by decide)).trans ((hcs9 .x9 (by decide) (by decide)).trans ui.hs1)),
       (f11 .x18).trans ((f10 .x18 (by decide)).trans ((hcs9 .x18 (by decide) (by decide)).trans ui.hs2)),
       (f11 .x19).trans ((f10 .x19 (by decide)).trans ((hcs9 .x19 (by decide) (by decide)).trans ui.hs3)),
       (f11 .x27).trans ((f10 .x27 (by decide)).trans ((hcs9 .x27 (by decide) (by decide)).trans ui.hs11)),
       fun k' hk' => (hm_row _ (by have := ctx.hm.hscr.lt_pow64; omega) (by have hle : (c.k - 1 - r + 1) * c.k * c.L_W ≤ c.k * c.k * c.L_W := Nat.mul_le_mul_right c.L_W (Nat.mul_le_mul_right c.k (by omega)); rw [Nat.succ_mul, Nat.add_mul] at hle; rcases ctx.hm.hd_ws with h | h <;> dsimp only [rowW, BlockWrowMem.wrowEntry] at * <;> rw [Nat.add_zero] <;> omega)).trans (ui.hsave k' hk'),
       ui.hmod.trans (MemExcept.of_memOnlyIn hm_row fun _ h1 h2 => Or.inl ⟨by dsimp only [rowW, BlockWrowMem.wrowEntry] at h1; omega, by have hle : (c.k - 1 - r + 1) * c.k * c.L_W ≤ c.k * c.k * c.L_W := Nat.mul_le_mul_right c.L_W (Nat.mul_le_mul_right c.k (by omega)); rw [Nat.succ_mul, Nat.add_mul] at hle; dsimp only [rowW, BlockWrowMem.wrowEntry] at h2; rw [Nat.add_zero] at h2; omega⟩)⟩,
      (f11 .x20).trans ((f10 .x20 (by decide)).trans ((hcs9 .x20 (by decide) (by decide)).trans hr_u)),
      (f11 .x21).trans ((f10 .x21 (by decide)).trans ((hcs9 .x21 (by decide) (by decide)).trans hW_u)),
      (f11 .x22).trans ((f10 .x22 (by decide)).trans ((hcs9 .x22 (by decide) (by decide)).trans hV_u)),
      (f11 .x23).trans w10, fun l hl => ?_⟩
    by_cases hlj : l = j
    · subst hlj
      have hcopy_eq : getU t11 (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - l)) c.L_W = getU u (m.vinvEntry c r l) c.L_W :=
        getU_congr_ptr fun w hw => by
          rw [show rdW t11 (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - l) + 8 * w) =
                rdW t9 (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - l) + 8 * w) by unfold rdW MachineState.getMem; rw [n11, n10],
              hcp w hw,
              show rdW t8 (m.vinvEntry c r l + 8 * w) = rdW u (m.vinvEntry c r l + 8 * w) by unfold rdW MachineState.getMem; rw [hm8]]
      rw [hcopy_eq]
      exact getU_congr fun w hw => by
        refine ui.hmod.rdW_eq ?_ ?_
        · have := ctx.hm.hvinv.lt_pow64
          have h2 : (r * c.k + l + 1) * c.L_W ≤ c.k * c.k * c.L_W :=
            Nat.mul_le_mul_right c.L_W (by have : (r + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hr; rw [Nat.succ_mul] at this; omega)
          rw [Nat.succ_mul] at h2; unfold BlockWrowMem.vinvEntry; omega
        · have h2 : (r * c.k + l + 1) * c.L_W ≤ c.k * c.k * c.L_W :=
            Nat.mul_le_mul_right c.L_W (by have : (r + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hr; rw [Nat.succ_mul] at this; omega)
          rw [Nat.succ_mul] at h2; rintro (⟨h1, h3⟩ | ⟨h1, h3⟩)
          · rcases ctx.hm.hd_wv with h | h <;> unfold BlockWrowMem.vinvEntry at * <;> omega
          · rcases ctx.hm.hd_sv with h | h <;> unfold BlockWrowMem.vinvEntry at * <;> omega
    · have hlt_l : ((c.k - 1 - r) * c.k + (c.k - 1 - j) + 1) * c.L_W ≤ ((c.k - 1 - r) * c.k + (c.k - 1 - l)) * c.L_W := Nat.mul_le_mul_right c.L_W (by omega)
      rw [Nat.succ_mul] at hlt_l
      exact (getU_congr fun w hw => hm_j _ (by have := ctx.hm.hwrow.lt_pow64; have : ((c.k - 1 - r) * c.k + (c.k - 1 - l) + 1) * c.L_W ≤ c.k * c.k * c.L_W := Nat.mul_le_mul_right c.L_W (by have : (c.k - 1 - r + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k (by omega); rw [Nat.succ_mul] at this; omega); rw [Nat.succ_mul] at this; unfold BlockWrowMem.wrowEntry; omega) (Or.inr (by unfold BlockWrowMem.wrowEntry; omega))).trans (hdone l (by omega))
  obtain ⟨cp1, rcp_l, hmcp_l, hpcp1, invcp1, hrcp1, hWcp1, _, hjcp1, hcp_done⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b rowW (rowW + 8 * (c.k * c.L_W)))
      (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) c.k hcp_step
      ⟨hpc, inv11, hx20, hx21, hx22, hx23, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨cp1, rcp_l, hpcp1, invcp1, hrcp1, hWcp1, hjcp1, hmcp_l, hcp_done⟩

private theorem wv_fwd_step {regions image base c m s0 u r j}
    (ctx : WVCtx regions image base c m s0) (uinv : WVInv c m s0 u)
    (hr : r < c.k) (hj : j < c.k)
    (hpu : u.pc = pcAt (base + 46)) (hru : u.getReg .x20 = BitVec.ofNat 64 r)
    (hWu : u.getReg .x21 = BitVec.ofNat 64 (m.wrowEntry c (c.k - 1 - r) 0))
    (hju : u.getReg .x23 = BitVec.ofNat 64 j)
    (huu : u.getReg .x25 = BitVec.ofNat 64 (m.u_ptr + 2 * colUpperCount j))
    (hvals : ∀ l : Fin c.k, ((getU u (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - l.val)) c.L_W : Nat) : Int) % (2 ^ (64 * c.L_W) : Int) =
      (if l.val < j then wvXRef (readUnitUpperH16Mat s0 m.u_ptr c.k) (readRowMajorIntMat s0 m.vinv_ptr c.L_W c.k) ⟨r, hr⟩ l.val
       else readRowMajorIntMat s0 m.vinv_ptr c.L_W c.k ⟨r, hr⟩ l) % (2 ^ (64 * c.L_W) : Int)) :
    ∃ sf : State, GuardedRunsLe regions image u sf (9 + j * (20 + 17 * c.L_W)) (10 + j * (22 + 19 * c.L_W)) ∧
      sf.pc = pcAt (base + 46) ∧ WVInv c m s0 sf ∧
      sf.getReg .x20 = BitVec.ofNat 64 r ∧
      sf.getReg .x21 = BitVec.ofNat 64 (m.wrowEntry c (c.k - 1 - r) 0) ∧
      sf.getReg .x23 = BitVec.ofNat 64 (j + 1) ∧
      sf.getReg .x25 = BitVec.ofNat 64 (m.u_ptr + 2 * colUpperCount (j + 1)) ∧
      MemOnlyIn u sf (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)) (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j) + 8 * c.L_W) ∧
      (∀ l : Fin c.k, ((getU sf (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - l.val)) c.L_W : Nat) : Int) % (2 ^ (64 * c.L_W) : Int) =
        (if l.val < j + 1 then wvXRef (readUnitUpperH16Mat s0 m.u_ptr c.k) (readRowMajorIntMat s0 m.vinv_ptr c.L_W c.k) ⟨r, hr⟩ l.val
         else readRowMajorIntMat s0 m.vinv_ptr c.L_W c.k ⟨r, hr⟩ l) % (2 ^ (64 * c.L_W) : Int)) := by
  have hk_b := ctx.hc.2.1; have hLW_b := ctx.hc.2.2.2
  set U := readUnitUpperH16Mat s0 m.u_ptr c.k
  set V_inv := readRowMajorIntMat s0 m.vinv_ptr c.L_W c.k
  set M := (2 ^ (64 * c.L_W) : Int)
  set rowW := m.wrowEntry c (c.k - 1 - r) 0
  set curW := m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j)
  have hlt_jk : (u.getReg .x23).toNat < (u.getReg .x18).toNat := by rw [hju, uinv.hs2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  obtain ⟨g0, rg0, pg0, mg0, gg0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 2) (by decide) rfl (by omega) hpu) hpu hlt_jk
  obtain ⟨g1, rg1, pg1, mg1, vg1, gg1⟩ := step_sub_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 3) (by decide) rfl (by omega) pg0) pg0 (by decide)
  obtain ⟨g2, rg2, pg2, mg2, vg2, gg2⟩ := step_addi_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 4) (by decide) rfl (by omega) pg1) pg1 (by decide)
  obtain ⟨g3, rg3, pg3, mg3, vg3, gg3⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 5) (by decide) rfl (by omega) pg2) pg2 (by decide)
  obtain ⟨g4, rg4, pg4, mg4, vg4, gg4⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 6) (by decide) rfl (by omega) pg3) pg3 (by decide)
  obtain ⟨g5, rg5, pg5, mg5, vg5, gg5⟩ := step_li12_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 7) (by decide) rfl (by omega) pg4) pg4 (by decide)
  rw [sext12_zero] at vg5
  have hmg5 : g5.mem = u.mem := mg5.trans (mg4.trans (mg3.trans (mg2.trans (mg1.trans mg0))))
  have hx26_g5 : g5.getReg .x26 = BitVec.ofNat 64 curW := by
    have h1 : g1.getReg .x5 = BitVec.ofNat 64 (c.k - j) := by rw [vg1, gg0 .x18, uinv.hs2, gg0 .x23, hju]; exact blBv64SubNat (by omega) (by omega)
    have h2 : g2.getReg .x5 = BitVec.ofNat 64 (c.k - 1 - j) := by rw [vg2, h1, bv64_sub_one (by omega) (by omega), show c.k - j - 1 = c.k - 1 - j by omega]
    rw [gg5 .x26 (by decide), vg4, gg3 .x21 (by decide), gg2 .x21 (by decide), gg1 .x21 (by decide), gg0 .x21, hWu, vg3, h2, gg2 .x27 (by decide), gg1 .x27 (by decide), gg0 .x27, uinv.hs11, bv64_mul_nat, bv64_add]
    dsimp only [rowW, curW]; unfold BlockWrowMem.wrowEntry; congr 1; ring
  have invg5 : WVInv c m s0 g5 :=
    ⟨(gg5 .x8 (by decide)).trans ((gg4 .x8 (by decide)).trans ((gg3 .x8 (by decide)).trans ((gg2 .x8 (by decide)).trans ((gg1 .x8 (by decide)).trans ((gg0 .x8).trans uinv.hs0))))),
     (gg5 .x9 (by decide)).trans ((gg4 .x9 (by decide)).trans ((gg3 .x9 (by decide)).trans ((gg2 .x9 (by decide)).trans ((gg1 .x9 (by decide)).trans ((gg0 .x9).trans uinv.hs1))))),
     (gg5 .x18 (by decide)).trans ((gg4 .x18 (by decide)).trans ((gg3 .x18 (by decide)).trans ((gg2 .x18 (by decide)).trans ((gg1 .x18 (by decide)).trans ((gg0 .x18).trans uinv.hs2))))),
     (gg5 .x19 (by decide)).trans ((gg4 .x19 (by decide)).trans ((gg3 .x19 (by decide)).trans ((gg2 .x19 (by decide)).trans ((gg1 .x19 (by decide)).trans ((gg0 .x19).trans uinv.hs3))))),
     (gg5 .x27 (by decide)).trans ((gg4 .x27 (by decide)).trans ((gg3 .x27 (by decide)).trans ((gg2 .x27 (by decide)).trans ((gg1 .x27 (by decide)).trans ((gg0 .x27).trans uinv.hs11))))),
     fun k' hk' => by rw [show rdW g5 _ = rdW u _ by unfold rdW MachineState.getMem; rw [hmg5]]; exact uinv.hsave k' hk',
     uinv.hmod.trans (MemExcept.of_mem_eq hmg5 _)⟩
  let InInv : Nat → State → Prop := fun i ist =>
    ist.pc = pcAt (base + 52) ∧ WVInv c m s0 ist ∧ ist.getReg .x20 = BitVec.ofNat 64 r ∧
    ist.getReg .x21 = BitVec.ofNat 64 rowW ∧ ist.getReg .x23 = BitVec.ofNat 64 j ∧
    ist.getReg .x24 = BitVec.ofNat 64 i ∧ ist.getReg .x25 = BitVec.ofNat 64 (m.u_ptr + 2 * (colUpperCount j + i)) ∧
    ist.getReg .x26 = BitVec.ofNat 64 curW ∧
    MemOnlyIn u ist curW (curW + 8 * c.L_W) ∧
    ((getU ist curW c.L_W : Nat) : Int) % M = wvPartial U V_inv ⟨r, hr⟩ ⟨j, hj⟩ i % M
  have hIn_step : ∀ i ist, i < j → InInv i ist →
      ∃ ist', GuardedRunsLe regions image ist ist' (20 + 17 * c.L_W) (22 + 19 * c.L_W) ∧
        MemOnlyIn ist ist' curW (curW + 8 * c.L_W) ∧ InInv (i + 1) ist' := by
    intro i ist hi ⟨hpi, iinv, hri, hWi, hji, hii, hui, hx26i, hmui, hcuri⟩
    have hi_lt : i < c.k := lt_trans hi hj
    have hxi_st : ((getU ist (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - i)) c.L_W : Nat) : Int) % M = wvXRef U V_inv ⟨r, hr⟩ i % M := by
      have hv_i := hvals ⟨i, hi_lt⟩; simp only [hi, ↓reduceIte] at hv_i
      have hlt_i : ((c.k - 1 - r) * c.k + (c.k - 1 - j) + 1) * c.L_W ≤ ((c.k - 1 - r) * c.k + (c.k - 1 - i)) * c.L_W := Nat.mul_le_mul_right c.L_W (by omega)
      have hbd_i : ((c.k - 1 - r) * c.k + (c.k - 1 - i) + 1) * c.L_W ≤ c.k * c.k * c.L_W :=
        Nat.mul_le_mul_right c.L_W (by have : (c.k - 1 - r + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k (by omega); rw [Nat.succ_mul] at this; omega)
      rw [Nat.succ_mul] at hlt_i hbd_i
      have heq_u : getU ist (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - i)) c.L_W = getU u (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - i)) c.L_W :=
        getU_congr fun w hw => hmui _ (by have := ctx.hm.hwrow.lt_pow64; unfold BlockWrowMem.wrowEntry; omega) (Or.inr (by dsimp only [curW]; unfold BlockWrowMem.wrowEntry; omega))
      rw [heq_u]; exact hv_i
    obtain ⟨ist', rist, hpi', iinv', hri', hWi', hji', hii', hui', hx26i', hmi', hcuri'⟩ :=
      wv_inner_step ctx iinv hr hj hi hpi hri hWi hji hii (by rw [hui]; rfl) hx26i hxi_st hcuri
    exact ⟨ist', rist, hmi', hpi', iinv', hri', hWi', hji', hii',
      by rw [hui']; unfold colUpperIdx colUpperCount; congr 1, hx26i', hmui.trans hmi', hcuri'⟩
  have hIn0 : InInv 0 g5 :=
    ⟨pg5, invg5,
     (gg5 .x20 (by decide)).trans ((gg4 .x20 (by decide)).trans ((gg3 .x20 (by decide)).trans ((gg2 .x20 (by decide)).trans ((gg1 .x20 (by decide)).trans ((gg0 .x20).trans hru))))),
     (gg5 .x21 (by decide)).trans ((gg4 .x21 (by decide)).trans ((gg3 .x21 (by decide)).trans ((gg2 .x21 (by decide)).trans ((gg1 .x21 (by decide)).trans ((gg0 .x21).trans hWu))))),
     (gg5 .x23 (by decide)).trans ((gg4 .x23 (by decide)).trans ((gg3 .x23 (by decide)).trans ((gg2 .x23 (by decide)).trans ((gg1 .x23 (by decide)).trans ((gg0 .x23).trans hju))))),
     vg5,
     by rw [gg5 .x25 (by decide), gg4 .x25 (by decide), gg3 .x25 (by decide), gg2 .x25 (by decide), gg1 .x25 (by decide), gg0 .x25, huu]; congr 1,
     hx26_g5, MemOnlyIn.of_mem_eq hmg5 _ _,
     by rw [show getU g5 _ _ = getU u _ _ from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmg5]]
        have hvj := hvals ⟨j, hj⟩; simp only [Nat.lt_irrefl, ↓reduceIte] at hvj; rw [hvj, wvPartial_zero]⟩
  obtain ⟨in1, rin, hmin, hpin, invin, hrin, hWin, hjin, hiin, huin, _, hmuin, hcurin⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b curW (curW + 8 * c.L_W))
      (fun s => MemOnlyIn.refl s _ _) (fun _ _ _ => MemOnlyIn.trans) j hIn_step hIn0
  obtain ⟨e0, re0, pe0, me0, ge0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 8) (by decide) rfl (by omega) hpin) hpin (by rw [hiin, hjin]) (blPcAtBr base (by omega) (by decide) (by decide))
  obtain ⟨e1, re1, pe1, me1, ve1, ge1⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 25) (by decide) rfl (by omega) pe0) pe0 (by decide) ((ge0 .x23).trans hjin) (by decide)
  obtain ⟨e2, re2, pe2, me2, ge2⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 26) (by decide) rfl (by omega) pe1) pe1 (blPcAtJl base (by omega) (by decide) (by decide))
  have hme2 : e2.mem = in1.mem := me2.trans (me1.trans me0)
  have hmem_sf : MemOnlyIn u e2 curW (curW + 8 * c.L_W) := hmuin.trans (MemOnlyIn.of_mem_eq hme2 _ _)
  have hrun_pre := (((((rg0.thenDo rg1).thenDo rg2).thenDo rg3).thenDo rg4).thenDo rg5)
  have hrun := ((GuardedRunsLe.of_exact hrun_pre).thenDo rin).thenDo (GuardedRunsLe.of_exact ((re0.thenDo re1).thenDo re2))
  refine ⟨e2, hrun.mono (by omega) (by omega), pe2,
    ⟨(ge2 .x8).trans ((ge1 .x8 (by decide)).trans ((ge0 .x8).trans invin.hs0)),
     (ge2 .x9).trans ((ge1 .x9 (by decide)).trans ((ge0 .x9).trans invin.hs1)),
     (ge2 .x18).trans ((ge1 .x18 (by decide)).trans ((ge0 .x18).trans invin.hs2)),
     (ge2 .x19).trans ((ge1 .x19 (by decide)).trans ((ge0 .x19).trans invin.hs3)),
     (ge2 .x27).trans ((ge1 .x27 (by decide)).trans ((ge0 .x27).trans invin.hs11)),
     fun k' hk' => by rw [show rdW e2 _ = rdW in1 _ by unfold rdW MachineState.getMem; rw [hme2]]; exact invin.hsave k' hk',
     invin.hmod.trans (MemExcept.of_mem_eq hme2 _)⟩,
    (ge2 .x20).trans ((ge1 .x20 (by decide)).trans ((ge0 .x20).trans hrin)),
    (ge2 .x21).trans ((ge1 .x21 (by decide)).trans ((ge0 .x21).trans hWin)),
    (ge2 .x23).trans ve1,
    by rw [ge2 .x25, ge1 .x25 (by decide), ge0 .x25, huin, colUpperCount_succ],
    hmem_sf, fun l => ?_⟩
  by_cases hlj : l.val = j
  · have hl_eq : l = ⟨j, hj⟩ := Fin.ext hlj; subst hl_eq
    simp only [Nat.lt_succ_self, ↓reduceIte]
    rw [show getU e2 _ _ = getU in1 _ _ from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme2],
        hcurin, wvPartial_full U V_inv ⟨r, hr⟩ ⟨j, hj⟩]
  · have hlt_iff : (l.val < j + 1) ↔ (l.val < j) := by omega
    have hbd_l : ((c.k - 1 - r) * c.k + (c.k - 1 - l.val) + 1) * c.L_W ≤ c.k * c.k * c.L_W :=
      Nat.mul_le_mul_right c.L_W (by have : (c.k - 1 - r + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k (by omega); rw [Nat.succ_mul] at this; omega)
    rw [Nat.succ_mul] at hbd_l
    have hdisj_l : m.wrowEntry c (c.k - 1 - r) (c.k - 1 - l.val) + 8 * c.L_W ≤ curW ∨
        curW + 8 * c.L_W ≤ m.wrowEntry c (c.k - 1 - r) (c.k - 1 - l.val) := by
      by_cases hlt' : l.val < j
      · right; have : ((c.k - 1 - r) * c.k + (c.k - 1 - j) + 1) * c.L_W ≤ ((c.k - 1 - r) * c.k + (c.k - 1 - l.val)) * c.L_W := Nat.mul_le_mul_right c.L_W (by omega)
        rw [Nat.succ_mul] at this; dsimp only [curW]; unfold BlockWrowMem.wrowEntry; omega
      · left; have : ((c.k - 1 - r) * c.k + (c.k - 1 - l.val) + 1) * c.L_W ≤ ((c.k - 1 - r) * c.k + (c.k - 1 - j)) * c.L_W := Nat.mul_le_mul_right c.L_W (by omega)
        rw [Nat.succ_mul] at this; dsimp only [curW]; unfold BlockWrowMem.wrowEntry; omega
    have heq_l : getU e2 (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - l.val)) c.L_W = getU u (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - l.val)) c.L_W :=
      getU_congr fun w hw => hmem_sf _ (by have := ctx.hm.hwrow.lt_pow64; unfold BlockWrowMem.wrowEntry; omega) (by rcases hdisj_l with h | h <;> [left; right] <;> omega)
    rw [heq_l, hvals l]; simp only [hlt_iff]

private theorem wv_row_step {regions image base c m s0 st r}
    (ctx : WVCtx regions image base c m s0) (inv : WVInv c m s0 st) (hr : r < c.k)
    (hpc : st.pc = pcAt (base + 21)) (hx20 : st.getReg .x20 = BitVec.ofNat 64 r) :
    ∃ st' : State, GuardedRunsLe regions image st st' (wvRowCyc c) (wvRowCyc c) ∧
      st'.pc = pcAt (base + 21) ∧ WVInv c m s0 st' ∧ st'.getReg .x20 = BitVec.ofNat 64 (r + 1) ∧
      MemOnlyIn st st' (m.wrowEntry c (c.k - 1 - r) 0) (m.wrowEntry c (c.k - 1 - r) 0 + 8 * (c.k * c.L_W)) ∧
      (∀ j : Fin c.k, ((getU st' (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - j.val)) c.L_W : Nat) : Int) % (2 ^ (64 * c.L_W) : Int) =
        wvXRef (readUnitUpperH16Mat s0 m.u_ptr c.k) (readRowMajorIntMat s0 m.vinv_ptr c.L_W c.k) ⟨r, hr⟩ j.val % (2 ^ (64 * c.L_W) : Int)) := by
  have hk_b := ctx.hc.2.1; have hLW_b := ctx.hc.2.2.2; have hkpos := ctx.hc.1
  set U := readUnitUpperH16Mat s0 m.u_ptr c.k
  set V_inv := readRowMajorIntMat s0 m.vinv_ptr c.L_W c.k
  set M := (2 ^ (64 * c.L_W) : Int)
  set rowW := m.wrowEntry c (c.k - 1 - r) 0
  set rowV := m.vinvEntry c r 0
  have hlt_r : (st.getReg .x20).toNat < (st.getReg .x18).toNat := by rw [hx20, inv.hs2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hr
  obtain ⟨a0, r0, p0, m0, g0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 0) (by decide) rfl (by omega) hpc) hpc hlt_r
  obtain ⟨a1, r1, p1, m1, v1, g1⟩ := step_sub_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 1) (by decide) rfl (by omega) p0) p0 (by decide)
  obtain ⟨a2, r2, p2, m2, v2, g2⟩ := step_addi_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 2) (by decide) rfl (by omega) p1) p1 (by decide)
  obtain ⟨a3, r3, p3, m3, v3, g3⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 3) (by decide) rfl (by omega) p2) p2 (by decide)
  obtain ⟨a4, r4, p4, m4, v4, g4⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 4) (by decide) rfl (by omega) p3) p3 (by decide)
  obtain ⟨a5, r5, p5, m5, v5, g5⟩ := step_ld_off (i := 4) (fetch_sub ctx.sl_rcp (k := 5) (by decide) rfl (by omega) p4) p4 ctx.hm.hdesc (by decide) ((g4 .x8 (by decide)).trans ((g3 .x8 (by decide)).trans ((g2 .x8 (by decide)).trans ((g1 .x8 (by decide)).trans ((g0 .x8).trans inv.hs0))))) (by decide) (by decide)
  obtain ⟨a6, r6, p6, m6, v6, g6⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 6) (by decide) rfl (by omega) p5) p5 (by decide)
  obtain ⟨a7, r7, p7, m7, v7, g7⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 7) (by decide) rfl (by omega) p6) p6 (by decide)
  obtain ⟨a8, r8, p8, m8, v8, g8⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 8) (by decide) rfl (by omega) p7) p7 (by decide)
  obtain ⟨a9, r9, p9, m9, v9, g9⟩ := step_ld_off (i := 2) (fetch_sub ctx.sl_rcp (k := 9) (by decide) rfl (by omega) p8) p8 ctx.hm.hdesc (by decide) ((g8 .x8 (by decide)).trans ((g7 .x8 (by decide)).trans ((g6 .x8 (by decide)).trans ((g5 .x8 (by decide)).trans ((g4 .x8 (by decide)).trans ((g3 .x8 (by decide)).trans ((g2 .x8 (by decide)).trans ((g1 .x8 (by decide)).trans ((g0 .x8).trans inv.hs0))))))))) (by decide) (by decide)
  obtain ⟨a10, r10, p10, m10, v10, g10⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 10) (by decide) rfl (by omega) p9) p9 (by decide)
  obtain ⟨a11, r11, p11, m11, v11, g11⟩ := step_li12_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 11) (by decide) rfl (by omega) p10) p10 (by decide)
  rw [sext12_zero] at v11
  have hma11 : a11.mem = st.mem := m11.trans (m10.trans (m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans (m1.trans m0))))))))))
  have hrowW_eq : a11.getReg .x21 = BitVec.ofNat 64 rowW := by
    have h1 : a1.getReg .x5 = BitVec.ofNat 64 (c.k - r) := by rw [v1, g0 .x18, inv.hs2, g0 .x20, hx20]; exact blBv64SubNat (by omega) (by omega)
    have h2 : a2.getReg .x5 = BitVec.ofNat 64 (c.k - 1 - r) := by rw [v2, h1, bv64_sub_one (by omega) (by omega), show c.k - r - 1 = c.k - 1 - r by omega]
    have hwp : rdW a4 (m.desc_ptr + 8 * 4) = BitVec.ofNat 64 m.wrow_ptr := by rw [show rdW a4 _ = rdW st _ by unfold rdW MachineState.getMem; rw [m4, m3, m2, m1, m0], inv.desc_rdW ctx (by decide)]; exact ctx.hdesc.2.2.2.2.1
    rw [g11 .x21 (by decide), g10 .x21 (by decide), g9 .x21 (by decide), g8 .x21 (by decide), g7 .x21 (by decide), v6, v5, hwp, g5 .x5 (by decide), v4, v3, h2, g2 .x18 (by decide), g1 .x18 (by decide), g0 .x18, inv.hs2, g3 .x27 (by decide), g2 .x27 (by decide), g1 .x27 (by decide), g0 .x27, inv.hs11, bv64_mul_nat, bv64_mul_nat, bv64_add]
    dsimp only [rowW]; unfold BlockWrowMem.wrowEntry; congr 1; ring
  have hrowV_eq : a11.getReg .x22 = BitVec.ofNat 64 rowV := by
    have hvp : rdW a8 (m.desc_ptr + 8 * 2) = BitVec.ofNat 64 m.vinv_ptr := by rw [show rdW a8 _ = rdW st _ by unfold rdW MachineState.getMem; rw [m8, m7, m6, m5, m4, m3, m2, m1, m0], inv.desc_rdW ctx (by decide)]; exact ctx.hdesc.2.2.1
    rw [g11 .x22 (by decide), v10, v9, hvp, g9 .x5 (by decide), v8, v7, g6 .x20 (by decide), g5 .x20 (by decide), g4 .x20 (by decide), g3 .x20 (by decide), g2 .x20 (by decide), g1 .x20 (by decide), g0 .x20, hx20, g6 .x18 (by decide), g5 .x18 (by decide), g4 .x18 (by decide), g3 .x18 (by decide), g2 .x18 (by decide), g1 .x18 (by decide), g0 .x18, inv.hs2, g7 .x27 (by decide), g6 .x27 (by decide), g5 .x27 (by decide), g4 .x27 (by decide), g3 .x27 (by decide), g2 .x27 (by decide), g1 .x27 (by decide), g0 .x27, inv.hs11, bv64_mul_nat, bv64_mul_nat, bv64_add]
    dsimp only [rowV]; unfold BlockWrowMem.vinvEntry; congr 1; ring
  have inv11 : WVInv c m s0 a11 := ⟨(g11 .x8 (by decide)).trans ((g10 .x8 (by decide)).trans ((g9 .x8 (by decide)).trans ((g8 .x8 (by decide)).trans ((g7 .x8 (by decide)).trans ((g6 .x8 (by decide)).trans ((g5 .x8 (by decide)).trans ((g4 .x8 (by decide)).trans ((g3 .x8 (by decide)).trans ((g2 .x8 (by decide)).trans ((g1 .x8 (by decide)).trans ((g0 .x8).trans inv.hs0))))))))))),
    (g11 .x9 (by decide)).trans ((g10 .x9 (by decide)).trans ((g9 .x9 (by decide)).trans ((g8 .x9 (by decide)).trans ((g7 .x9 (by decide)).trans ((g6 .x9 (by decide)).trans ((g5 .x9 (by decide)).trans ((g4 .x9 (by decide)).trans ((g3 .x9 (by decide)).trans ((g2 .x9 (by decide)).trans ((g1 .x9 (by decide)).trans ((g0 .x9).trans inv.hs1))))))))))),
    (g11 .x18 (by decide)).trans ((g10 .x18 (by decide)).trans ((g9 .x18 (by decide)).trans ((g8 .x18 (by decide)).trans ((g7 .x18 (by decide)).trans ((g6 .x18 (by decide)).trans ((g5 .x18 (by decide)).trans ((g4 .x18 (by decide)).trans ((g3 .x18 (by decide)).trans ((g2 .x18 (by decide)).trans ((g1 .x18 (by decide)).trans ((g0 .x18).trans inv.hs2))))))))))),
    (g11 .x19 (by decide)).trans ((g10 .x19 (by decide)).trans ((g9 .x19 (by decide)).trans ((g8 .x19 (by decide)).trans ((g7 .x19 (by decide)).trans ((g6 .x19 (by decide)).trans ((g5 .x19 (by decide)).trans ((g4 .x19 (by decide)).trans ((g3 .x19 (by decide)).trans ((g2 .x19 (by decide)).trans ((g1 .x19 (by decide)).trans ((g0 .x19).trans inv.hs3))))))))))),
    (g11 .x27 (by decide)).trans ((g10 .x27 (by decide)).trans ((g9 .x27 (by decide)).trans ((g8 .x27 (by decide)).trans ((g7 .x27 (by decide)).trans ((g6 .x27 (by decide)).trans ((g5 .x27 (by decide)).trans ((g4 .x27 (by decide)).trans ((g3 .x27 (by decide)).trans ((g2 .x27 (by decide)).trans ((g1 .x27 (by decide)).trans ((g0 .x27).trans inv.hs11))))))))))),
    fun k' hk' => by rw [show rdW a11 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hma11]]; exact inv.hsave k' hk',
    inv.hmod.trans (MemExcept.of_mem_eq hma11 _)⟩
  have hr11 : a11.getReg .x20 = BitVec.ofNat 64 r := (g11 .x20 (by decide)).trans ((g10 .x20 (by decide)).trans ((g9 .x20 (by decide)).trans ((g8 .x20 (by decide)).trans ((g7 .x20 (by decide)).trans ((g6 .x20 (by decide)).trans ((g5 .x20 (by decide)).trans ((g4 .x20 (by decide)).trans ((g3 .x20 (by decide)).trans ((g2 .x20 (by decide)).trans ((g1 .x20 (by decide)).trans ((g0 .x20).trans hx20)))))))))))
  obtain ⟨cp1, rcp_l, hpcp1, invcp1, hrcp1, hWcp1, hjcp1, hmcp_l, hcp_done⟩ := wv_copy_loop ctx inv11 hr p11 hr11 hrowW_eq hrowV_eq v11
  obtain ⟨f0, rf0, pf0, mf0, gf0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 12) (by decide) rfl (by omega) hpcp1) hpcp1 (by rw [hjcp1, invcp1.hs2]) (blPcAtBr base (by omega) (by decide) (by decide))
  obtain ⟨f1, rf1, pf1, mf1, vf1, gf1⟩ := step_ld_off (i := 3) (fetch_sub ctx.sl_fwd (k := 0) (by decide) rfl (by omega) pf0) pf0 ctx.hm.hdesc (by decide) ((gf0 .x8).trans invcp1.hs0) (by decide) (by decide)
  obtain ⟨f2, rf2, pf2, mf2, vf2, gf2⟩ := step_li12_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 1) (by decide) rfl (by omega) pf1) pf1 (by decide)
  rw [sext12_one] at vf2
  have hmf2 : f2.mem = cp1.mem := mf2.trans (mf1.trans mf0)
  have invf2 : WVInv c m s0 f2 := ⟨(gf2 .x8 (by decide)).trans ((gf1 .x8 (by decide)).trans ((gf0 .x8).trans invcp1.hs0)),
    (gf2 .x9 (by decide)).trans ((gf1 .x9 (by decide)).trans ((gf0 .x9).trans invcp1.hs1)),
    (gf2 .x18 (by decide)).trans ((gf1 .x18 (by decide)).trans ((gf0 .x18).trans invcp1.hs2)),
    (gf2 .x19 (by decide)).trans ((gf1 .x19 (by decide)).trans ((gf0 .x19).trans invcp1.hs3)),
    (gf2 .x27 (by decide)).trans ((gf1 .x27 (by decide)).trans ((gf0 .x27).trans invcp1.hs11)),
    fun k' hk' => by rw [show rdW f2 _ = rdW cp1 _ by unfold rdW MachineState.getMem; rw [hmf2]]; exact invcp1.hsave k' hk',
    invcp1.hmod.trans (MemExcept.of_mem_eq hmf2 _)⟩
  let MidInv : Nat → State → Prop := fun step u =>
    u.pc = pcAt (base + 46) ∧ WVInv c m s0 u ∧ u.getReg .x20 = BitVec.ofNat 64 r ∧
    u.getReg .x21 = BitVec.ofNat 64 rowW ∧ u.getReg .x23 = BitVec.ofNat 64 (step + 1) ∧
    u.getReg .x25 = BitVec.ofNat 64 (m.u_ptr + 2 * colUpperCount (step + 1)) ∧
    MemOnlyIn cp1 u rowW (rowW + 8 * (c.k * c.L_W)) ∧
    (∀ l : Fin c.k, ((getU u (m.wrowEntry c (c.k - 1 - r) (c.k - 1 - l.val)) c.L_W : Nat) : Int) % M =
      (if l.val < step + 1 then wvXRef U V_inv ⟨r, hr⟩ l.val else V_inv ⟨r, hr⟩ l) % M)
  have hmid0 : MidInv 0 f2 := ⟨pf2, invf2, (gf2 .x20 (by decide)).trans ((gf1 .x20 (by decide)).trans ((gf0 .x20).trans hrcp1)),
    (gf2 .x21 (by decide)).trans ((gf1 .x21 (by decide)).trans ((gf0 .x21).trans hWcp1)), vf2,
    by rw [gf2 .x25 (by decide), vf1, show rdW f0 _ = rdW cp1 _ by unfold rdW MachineState.getMem; rw [mf0], invcp1.desc_rdW ctx (by decide)]; exact ctx.hdesc.2.2.2.1,
    MemOnlyIn.of_mem_eq hmf2 _ _, fun l => by
      rw [show getU f2 _ _ = getU cp1 _ _ from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf2], hcp_done l.val l.isLt,
          ← getS_modEq_getU s0 (m.vinvEntry c r l.val) c.L_W, Int.emod_emod]
      by_cases hl : l.val < 1
      · have hl_eq : l = ⟨0, hkpos⟩ := Fin.ext (show l.val = 0 by omega)
        subst hl_eq; simp only [show (0 : Nat) < 1 by decide, ↓reduceIte]
        rw [← wvPartial_full U V_inv ⟨r, hr⟩ ⟨0, hkpos⟩, wvPartial_zero]; rfl
      · simp only [hl, ↓reduceIte]; rfl⟩
  have hmid_run : ∀ n, n ≤ c.k - 1 →
      ∃ sf, GuardedRunsLe regions image f2 sf (9 * n + colUpperCount (n + 1) * (20 + 17 * c.L_W))
        (10 * n + colUpperCount (n + 1) * (22 + 19 * c.L_W)) ∧ MidInv n sf := by
    intro n; induction n with
    | zero => intro _; exact ⟨f2, (GuardedRunsLe.zero regions image f2).mono (by omega) (by omega), hmid0⟩
    | succ d ih =>
      intro hd
      obtain ⟨u, ru, hpu, uinv, hru, hWu, hju, huu, hmu, hvals⟩ := ih (by omega)
      have hj : d + 1 < c.k := by omega
      obtain ⟨u', ru', hpu', uinv', hru', hWu', hju', huu', hmu', hvals'⟩ := wv_fwd_step ctx uinv hr hj hpu hru hWu hju huu hvals
      have hmu_row : MemOnlyIn u u' rowW (rowW + 8 * (c.k * c.L_W)) :=
        hmu'.mono (by dsimp only [rowW, BlockWrowMem.wrowEntry]; simp only [Nat.add_zero, Nat.add_mul]; omega)
          (by have : (c.k - 1 - (d + 1) + 1) * c.L_W ≤ c.k * c.L_W := Nat.mul_le_mul_right c.L_W (by omega); rw [Nat.succ_mul] at this; dsimp only [rowW, BlockWrowMem.wrowEntry]; simp only [Nat.add_zero, Nat.add_mul]; omega)
      refine ⟨u', (ru.thenDo ru').mono ?_ ?_, hpu', uinv', hru', hWu', hju', huu', hmu.trans hmu_row, hvals'⟩
      · rw [colUpperCount_succ (d + 1)]; nlinarith
      · rw [colUpperCount_succ (d + 1)]; nlinarith
  obtain ⟨mf, rmid, hpmf, invmf, hrmf, _, hjmf, _, hmmf, hvalsf⟩ := hmid_run (c.k - 1) le_rfl
  rw [show c.k - 1 + 1 = c.k by omega] at hjmf hvalsf rmid
  obtain ⟨z0, rz0, pz0, mz0, gz0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 2) (by decide) rfl (by omega) hpmf) hpmf (by rw [hjmf, invmf.hs2]) (blPcAtBr base (by omega) (by decide) (by decide))
  obtain ⟨z1, rz1, pz1, mz1, vz1, gz1⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 27) (by decide) rfl (by omega) pz0) pz0 (by decide) ((gz0 .x20).trans hrmf) (by decide)
  obtain ⟨z2, rz2, pz2, mz2, gz2⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_fwd (k := 28) (by decide) rfl (by omega) pz1) pz1 (blPcAtJl base (by omega) (by decide) (by decide))
  have hmz2 : z2.mem = mf.mem := mz2.trans (mz1.trans mz0)
  have hrun_a := (((((((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11)
  have hrun := ((((GuardedRunsLe.of_exact hrun_a).thenDo rcp_l).thenDo (GuardedRunsLe.of_exact ((rf0.thenDo rf1).thenDo rf2))).thenDo rmid).thenDo (GuardedRunsLe.of_exact ((rz0.thenDo rz1).thenDo rz2))
  have hk_sub : c.k - 1 ≤ c.k := Nat.sub_le c.k 1
  have hmul_s : c.k * (14 + 8 * c.L_W) + 9 * (c.k - 1) ≤ c.k * (26 + 8 * c.L_W) := by nlinarith
  have hmul_c : c.k * (16 + 8 * c.L_W) + 10 * (c.k - 1) ≤ c.k * (26 + 8 * c.L_W) := by nlinarith
  have hcu_le : colUpperCount c.k * (20 + 17 * c.L_W) ≤ colUpperCount c.k * (22 + 19 * c.L_W) :=
    Nat.mul_le_mul_left _ (by omega)
  refine ⟨z2, hrun.mono (by unfold wvRowCyc; omega) (by unfold wvRowCyc; omega), pz2,
    ⟨(gz2 .x8).trans ((gz1 .x8 (by decide)).trans ((gz0 .x8).trans invmf.hs0)),
     (gz2 .x9).trans ((gz1 .x9 (by decide)).trans ((gz0 .x9).trans invmf.hs1)),
     (gz2 .x18).trans ((gz1 .x18 (by decide)).trans ((gz0 .x18).trans invmf.hs2)),
     (gz2 .x19).trans ((gz1 .x19 (by decide)).trans ((gz0 .x19).trans invmf.hs3)),
     (gz2 .x27).trans ((gz1 .x27 (by decide)).trans ((gz0 .x27).trans invmf.hs11)),
     fun k' hk' => by rw [show rdW z2 _ = rdW mf _ by unfold rdW MachineState.getMem; rw [hmz2]]; exact invmf.hsave k' hk',
     invmf.hmod.trans (MemExcept.of_mem_eq hmz2 _)⟩,
    (gz2 .x20).trans vz1,
    ((MemOnlyIn.of_mem_eq hma11 _ _).trans hmcp_l).trans (hmmf.trans (MemOnlyIn.of_mem_eq hmz2 _ _)),
    fun j => by
      rw [show getU z2 _ _ = getU mf _ _ from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmz2]]
      have h := hvalsf j; simp only [j.isLt, ↓reduceIte] at h; exact h⟩

/-- **Master Relocatable Spec for `dualBlockWrowFromVinvCode` (138 instrs):**
Given `V_inv : IntMat c.k` and compact `int16_t` `U ∈ SL_k(ℤ)`:
- Computes `readRowMajorIntMat sf m.wrow_ptr c.L_W c.k = dualBlockWrowOfVinv U V_inv` (`P * V_inv * U⁻¹ * P`),
- Requires **ZERO divisions**, **ZERO intermediate overflow bounds**, and ONLY 112 B scratch,
- Preserves **`IsFullCalleeSaved`** (`sp` + all 13 `IsCalleeSaved`), zero stack, strict `MemExcept`! -/
theorem dualBlockWrowFromVinv_spec {regions : MemoryRegions} {image : Image}
    {base ret : Nat} {c : BlockWrowCfg} {m : BlockWrowMem} {s0 : State}
    (hslice : SliceAt image base dualBlockWrowFromVinvCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + dualBlockWrowFromVinvCode.length) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hpc : s0.pc = pcAt base)
    (hra : s0.getReg .x1 = pcAt ret) (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hW_fit : ∀ r j : Fin c.k,
      -(2 ^ (64 * c.L_W - 1) : Int) ≤ dualBlockWrowOfVinv (readUnitUpperH16Mat s0 m.u_ptr c.k) (readRowMajorIntMat s0 m.vinv_ptr c.L_W c.k) r j ∧
      dualBlockWrowOfVinv (readUnitUpperH16Mat s0 m.u_ptr c.k) (readRowMajorIntMat s0 m.vinv_ptr c.L_W c.k) r j < (2 ^ (64 * c.L_W - 1) : Int)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (wvTotalCyc c) (wvTotalCyc c) ∧
      sf.pc = pcAt ret ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      readRowMajorIntMat sf m.wrow_ptr c.L_W c.k =
        dualBlockWrowOfVinv (readUnitUpperH16Mat s0 m.u_ptr c.k) (readRowMajorIntMat s0 m.vinv_ptr c.L_W c.k) := by
  have ctx : WVCtx regions image base c m s0 := ⟨hslice, hc, hm, hdesc, by rw [dualBlockWrowFromVinvCode_length] at hbase; exact hbase⟩
  set U := readUnitUpperH16Mat s0 m.u_ptr c.k
  set V_inv := readRowMajorIntMat s0 m.vinv_ptr c.L_W c.k
  set M := (2 ^ (64 * c.L_W) : Int)
  obtain ⟨p, rp, hp, inv0, hr0⟩ := wv_prologue ctx hpc hx10
  let RowInv : Nat → State → Prop := fun r u =>
    u.pc = pcAt (base + 21) ∧ WVInv c m s0 u ∧ u.getReg .x20 = BitVec.ofNat 64 r ∧
    ∀ r' : Fin c.k, r'.val < r → ∀ j : Fin c.k,
      ((getU u (m.wrowEntry c (c.k - 1 - r'.val) (c.k - 1 - j.val)) c.L_W : Nat) : Int) % M =
        wvXRef U V_inv r' j.val % M
  have hstep : ∀ r u, r < c.k → RowInv r u →
      ∃ u', GuardedRunsLe regions image u u' (wvRowCyc c) (wvRowCyc c) ∧ True ∧ RowInv (r + 1) u' := by
    intro r u hr ⟨hpu, invu, hru, hdone⟩
    obtain ⟨u', ru', hpu', invu', hru', hmu', hrow⟩ := wv_row_step ctx invu hr hpu hru
    refine ⟨u', ru', trivial, hpu', invu', hru', fun r' hr' j => ?_⟩
    by_cases heq : r'.val = r
    · have hreq : r' = ⟨r, hr⟩ := Fin.ext heq; subst hreq; exact hrow j
    · have hlt : r'.val < r := by omega
      have hdisj : ((c.k - 1 - r) * c.k + c.k) * c.L_W ≤ ((c.k - 1 - r'.val) * c.k + (c.k - 1 - j.val)) * c.L_W := by
        refine Nat.mul_le_mul_right c.L_W ?_
        have : (c.k - 1 - r + 1) * c.k ≤ (c.k - 1 - r'.val) * c.k := Nat.mul_le_mul_right c.k (by omega)
        rw [Nat.succ_mul] at this; omega
      have hbd : ((c.k - 1 - r'.val) * c.k + (c.k - 1 - j.val) + 1) * c.L_W ≤ c.k * c.k * c.L_W :=
        Nat.mul_le_mul_right c.L_W (by have : (c.k - 1 - r'.val + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k (by omega); rw [Nat.succ_mul] at this; omega)
      rw [Nat.succ_mul] at hbd; rw [Nat.add_mul] at hdisj
      have hsame : getU u' (m.wrowEntry c (c.k - 1 - r'.val) (c.k - 1 - j.val)) c.L_W = getU u (m.wrowEntry c (c.k - 1 - r'.val) (c.k - 1 - j.val)) c.L_W :=
        getU_congr fun w hw => hmu' _ (by have := hm.hwrow.lt_pow64; dsimp only [BlockWrowMem.wrowEntry]; omega) (Or.inr (by dsimp only [BlockWrowMem.wrowEntry]; rw [Nat.add_zero]; omega))
      rw [hsame]; exact hdone r' hlt j
  obtain ⟨pf, rloop, _, hpf, invf, hrf, hdone⟩ :=
    GuardedRunsLe.loop_up (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) c.k hstep
      ⟨hp, inv0, hr0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨e0, re0, pe0, me0, ge0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_rcp (k := 0) (by decide) rfl (by omega) hpf) hpf (by rw [hrf, invf.hs2]) (blPcAtBr base (by omega) (by decide) (by decide))
  obtain ⟨sf, repi, psf, msf, hcs_sf⟩ := blEpilogue14_spec ctx.sl_epi hm.hscr.toRead le_rfl hret pe0 ((ge0 .x9).trans invf.hs1)
    (fun j hj => by rw [show rdW e0 _ = rdW pf _ by unfold rdW MachineState.getMem; rw [me0]]; exact invf.hsave j hj) hra
  have hrun := (((GuardedRunsLe.of_exact rp).thenDo rloop).thenDo (GuardedRunsLe.of_exact re0)).thenDo (GuardedRunsLe.of_exact repi)
  refine ⟨sf, hrun.mono (by unfold wvTotalCyc; omega) (by unfold wvTotalCyc; omega), psf, hcs_sf,
    invf.hmod.trans (MemExcept.of_mem_eq (msf.trans me0) _), ?_⟩
  have hUtri : U.IsUpperTriangular := fun i j hij => by
    have hgt : j.val < i.val := hij
    simp only [U, readUnitUpperH16Mat, Matrix.of_apply, show i.val ≠ j.val by omega, show ¬(i.val < j.val) by omega, ↓reduceIte]
  have hUdiag : ∀ i : Fin c.k, U i i = 1 := fun i => by
    simp only [U, readUnitUpperH16Mat, Matrix.of_apply, ↓reduceIte]
  ext r j; simp only [readRowMajorIntMat, Matrix.of_apply]
  have hr_rev : c.k - 1 - (Fin.rev r).val = r.val := by simp only [Fin.val_rev]; omega
  have hj_rev : c.k - 1 - (Fin.rev j).val = j.val := by simp only [Fin.val_rev]; omega
  have hmod := hdone (Fin.rev r) (Fin.rev r).isLt (Fin.rev j)
  rw [hr_rev, hj_rev, wvXRef_eq_dualBlockWrow U V_inv hUtri hUdiag r j] at hmod
  have hget : getU sf (m.wrow_ptr + 8 * ((r.val * c.k + j.val) * c.L_W)) c.L_W =
      getU pf (m.wrowEntry c r.val j.val) c.L_W :=
    getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [msf, me0]
  exact getS_eq_of_modEq hc.2.2.1 (by rw [hget]; exact hmod) (hW_fit r j).1 (hW_fit r j).2

end Compressor.Adapters
