import Submission.Bkz.BkzEncode
import Submission.Bkz.BkzLayout

/-!
# Constructive Parameterized BKZ RV64IM Program & Image

Mirrors `generate_bkz_image` in `gen_bkz_rv64.py` instruction-for-instruction
for any `cfg : BkzConfig`:
- Patches ONLY instruction `2989` (`ADDI x21, x0, 0` → `JAL x0, pcAt 3524`).
- Appends 23 fixed-length blocks totaling exactly `1562` instructions at `3524..5085`
  whose block/loop/jump indices are 100% invariant across all `(n, beta, tours)`.
- Proves `PatchedImage (bkzImage cfg)`, `bkzImage_code_at_appended`, all 23
  per-block decoded slice theorems, `jalOff_lands`, and leaf placements for all 7
  reused `CellImage64Leaves` subroutines without ever unfolding `CellImage64.image.code`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

namespace HermiteSVP.Bkz.Program

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll ControlLoop64 CellLayout64
open HermiteSVP.Bkz.Encode HermiteSVP.Bkz.Layout HermiteSVP.Bkz.Transport

/-! ## Fixed Instruction Indices (Config-Invariant Across All `cfg : BkzConfig`) -/

def BASE_CODE_LEN : Nat := 3524
def PATCH_IDX : Nat := 2989
def RESUME_OUTPUT_IDX : Nat := 2990
def REENTRY_INIT_IDX : Nat := 337

def LEAF_SET_SMALL : Nat := 3025
def LEAF_OUTPUT_WORD : Nat := 3040
def LEAF_COPY : Nat := 3052
def LEAF_MUL : Nat := 3065
def LEAF_ADD : Nat := 3119
def LEAF_SUB : Nat := 3121
def LEAF_FLOOR : Nat := 3241
def LEAF_INPUT_WORD : Nat := 3493

def IDX_ENTRY : Nat := 3524
def IDX_ENTRY_FIRST : Nat := 3540
def IDX_ENTRY_GUARDS : Nat := 3545
def IDX_POS_LOOP : Nat := 3563
def IDX_BLOCK_SETUP : Nat := 3567
def IDX_COMPUTE_WEIGHTS : Nat := 3580
def IDX_W_PREF_HEAD : Nat := 3590
def IDX_W_PREF_TAIL : Nat := 3638
def IDX_W_PREF_EXIT : Nat := 3642
def IDX_W_SUFF_HEAD : Nat := 3655
def IDX_W_SUFF_TAIL : Nat := 3753
def IDX_W_SUFF_EXIT : Nat := 3757
def IDX_BUDGET_INIT : Nat := 3757
def IDX_INIT_BZ_HEAD : Nat := 3836
def IDX_INIT_BZ_TAIL : Nat := 3850
def IDX_INIT_BZ_EXIT : Nat := 3854
def IDX_ENUM_INIT : Nat := 3862
def IDX_ENUM_ENTER : Nat := 3866
def IDX_ENUM_ENTER_ZIGZAG : Nat := 3910
def IDX_COMPUTE_CU_HEAD : Nat := 3939
def IDX_COMPUTE_CU_TAIL : Nat := 4050
def IDX_COMPUTE_CU_EXIT : Nat := 4054
def IDX_ENUM_CENTER : Nat := 4054
def IDX_ENUM_TEST_N : Nat := 4273
def IDX_ENUM_NEW_BEST : Nat := 4403
def IDX_COPY_BZ_HEAD : Nat := 4426
def IDX_COPY_BZ_TAIL : Nat := 4449
def IDX_COPY_BZ_EXIT : Nat := 4453
def IDX_ENUM_PRUNE : Nat := 4454
def IDX_ENUM_RESET_TOP_NZ : Nat := 4459
def IDX_ENUM_BACKTRACK : Nat := 4461
def IDX_ENUM_ADV_SYM : Nat := 4478
def IDX_ENUM_ADV_ZIGZAG : Nat := 4536
def IDX_ENUM_DONE : Nat := 4634
def IDX_INSERT_COPY_NEG : Nat := 4637
def IDX_IN_ROWS_HEAD : Nat := 4639
def IDX_IN_NEG_Z : Nat := 4658
def IDX_IN_COPY_COLS : Nat := 4660
def IDX_IN_COL_HEAD : Nat := 4662
def IDX_IN_COL_TAIL : Nat := 4713
def IDX_IN_COL_EXIT : Nat := 4717
def IDX_IN_ROWS_TAIL : Nat := 4717
def IDX_IN_ROWS_EXIT : Nat := 4721
def IDX_INSERT_EUCLID : Nat := 4721
def IDX_EU_OUTER_HEAD : Nat := 4726
def IDX_EU_WHILE : Nat := 4736
def IDX_EU_SWAP_HEAD : Nat := 4762
def IDX_EU_SWAP_TAIL : Nat := 4848
def IDX_EU_SWAP_EXIT : Nat := 4852
def IDX_EU_AXPY_HEAD : Nat := 4895
def IDX_EU_AXPY_TAIL : Nat := 4983
def IDX_EU_AXPY_EXIT : Nat := 4987
def IDX_EU_OUTER_TAIL : Nat := 4988
def IDX_EU_OUTER_EXIT : Nat := 4992
def IDX_INSERT_COMMIT : Nat := 4992
def IDX_COM_ROWS_HEAD : Nat := 4994
def IDX_COM_COLS_HEAD : Nat := 5000
def IDX_COM_COLS_TAIL : Nat := 5039
def IDX_COM_COLS_EXIT : Nat := 5043
def IDX_COM_ROWS_TAIL : Nat := 5043
def IDX_COM_ROWS_EXIT : Nat := 5047
def IDX_REENTER_LLL : Nat := 5047
def IDX_NO_IMPROVE : Nat := 5064
def IDX_TOUR_END : Nat := 5068
def IDX_EXIT : Nat := 5084
def TOTAL_CODE_LEN : Nat := 5086

/-! ## Jump Offset Helper & Fixed-Width Macro Emitters -/

def jalOff (cur tgt : Nat) : BitVec 21 :=
  BitVec.ofInt 21 (4 * ((tgt : Int) - (cur : Int)))

theorem jalOff_even (cur tgt : Nat) : (jalOff cur tgt)[0] = false := by
  unfold jalOff
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofInt]
  have hdiv : ((4 * ((tgt : Int) - (cur : Int))) % 2097152).toNat % 2 = 0 := by
    omega
  rw [Nat.testBit_zero]
  exact (by simpa using hdiv)

theorem pcAt_add_jalOff {cur tgt : Nat} (hc : cur < 2 ^ 18) (ht : tgt < 2 ^ 18) :
    pcAt cur + signExtend21 (jalOff cur tgt) = pcAt tgt := by
  have hrange : -(2 ^ 20 : Int) ≤ 4 * ((tgt : Int) - (cur : Int)) ∧
      4 * ((tgt : Int) - (cur : Int)) < (2 ^ 20 : Int) := by omega
  have hse : signExtend21 (jalOff cur tgt) = BitVec.ofInt 64 (4 * ((tgt : Int) - (cur : Int))) := by
    unfold signExtend21 jalOff
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by decide),
      BitVec.toInt_ofInt_eq_self (by decide) hrange.1 hrange.2,
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  rw [hse]
  apply BitVec.eq_of_toNat_eq
  unfold pcAt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have h1 : (4096 + 4 * cur) % 2 ^ 64 = 4096 + 4 * cur := Nat.mod_eq_of_lt (by omega)
  have h2 : (4096 + 4 * tgt) % 2 ^ 64 = 4096 + 4 * tgt := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  by_cases hle : cur ≤ tgt
  · have hpos : (4 * ((tgt : Int) - (cur : Int)) % ((2 ^ 64 : Nat) : Int)).toNat = 4 * (tgt - cur) := by omega
    rw [hpos]
    have hsum : 4096 + 4 * cur + 4 * (tgt - cur) = 4096 + 4 * tgt := by omega
    rw [hsum]
    exact Nat.mod_eq_of_lt (by omega)
  · have hneg : (4 * ((tgt : Int) - (cur : Int)) % ((2 ^ 64 : Nat) : Int)).toNat = 2 ^ 64 - 4 * (cur - tgt) := by omega
    rw [hneg]
    have hsum : 4096 + 4 * cur + (2 ^ 64 - 4 * (cur - tgt)) = (4096 + 4 * tgt) + 2 ^ 64 := by omega
    rw [hsum, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

/-- Always 5 instructions: loads `0 ≤ v < 2^33` into `rd`. -/
def loadConst5 (rd : Reg) (v : Nat) : List Instr :=
  [ .ADDI rd .x0 (BitVec.ofNat 12 (v / 4194304)),
    .SLLI rd rd 11#6,
    .ADDI rd rd (BitVec.ofNat 12 ((v / 2048) % 2048)),
    .SLLI rd rd 11#6,
    .ADDI rd rd (BitVec.ofNat 12 (v % 2048)) ]

/-- Always 13 instructions: `rd := x29 + base + 16 + stride * idxReg` (clobbers `x31`). -/
def loadCellPtrReg (rd idxReg : Reg) (base stride : Nat) : List Instr :=
  loadConst5 rd (base + 16) ++ loadConst5 .x31 stride ++
  [ .MUL .x31 idxReg .x31, .ADD .x31 .x29 .x31, .ADD rd rd .x31 ]

/-- Always 6 instructions: `rd := x29 + base + 16 + stride * idx`. -/
def loadCellPtrConst (rd : Reg) (base stride idx : Nat) : List Instr :=
  loadConst5 rd (base + 16 + stride * idx) ++ [ .ADD rd .x29 rd ]

/-- Always 8 instructions: `rd := x29 + base + 8 * idxReg` (clobbers `x31`). -/
def loadWordAddrReg (rd idxReg : Reg) (base : Nat) : List Instr :=
  loadConst5 rd base ++ [ .SLLI .x31 idxReg 3#6, .ADD .x31 .x29 .x31, .ADD rd rd .x31 ]

/-- Always 6 instructions: `rd := x29 + base + 8 * idx`. -/
def loadWordAddrConst (rd : Reg) (base idx : Nat) : List Instr :=
  loadConst5 rd (base + 8 * idx) ++ [ .ADD rd .x29 rd ]

/-- Always 2 instructions: `rd := (rowReg << 7) + colReg`. -/
def matrixIdx (rd rowReg colReg : Reg) : List Instr :=
  [ .SLLI rd rowReg 7#6, .ADD rd rd colReg ]

/-- Always 14 instructions: signed int64 `valReg` → `bkzSmall[smallIdx]`. `JAL` at `cur + 13`. -/
def int64ToSmall (cfg : BkzConfig) (valReg : Reg) (smallIdx cur : Nat) : List Instr :=
  loadWordAddrConst .x18 (BkzWordKind.bkzScalarTmp.base cfg) 0 ++
  [ .SD .x18 valReg 0 ] ++
  loadCellPtrConst .x20 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) smallIdx ++
  [ .JAL .x1 (jalOff (cur + 13) LEAF_INPUT_WORD) ]

/-- Always 14 instructions: Digit32 cell at `x18` → signed int64 `rd`. `JAL` at `cur + 6`. -/
def cellX18ToInt64 (cfg : BkzConfig) (rd : Reg) (cur : Nat) : List Instr :=
  loadWordAddrConst .x20 (BkzWordKind.bkzScalarTmp.base cfg) 0 ++
  [ .JAL .x1 (jalOff (cur + 6) LEAF_OUTPUT_WORD) ] ++
  loadWordAddrConst .x20 (BkzWordKind.bkzScalarTmp.base cfg) 0 ++
  [ .LD rd .x20 0 ]

/-- Exact 7-instruction negative test on Digit32 cell at `x20` → `x2 ∈ {0, 1}`. -/
def isNegativeX20 : List Instr :=
  [ .LD .x2 .x20 (-8), .LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0,
    .OR .x3 .x3 .x4, .SLTU .x3 .x0 .x3, .AND .x2 .x2 .x3 ]

/-- Exact 8-instruction positive test on Digit32 cell at `x20` → `x2 ∈ {0, 1}`. -/
def isPositiveX20 : List Instr :=
  [ .LD .x2 .x20 (-8), .XORI .x2 .x2 1, .LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0,
    .OR .x3 .x3 .x4, .SLTU .x3 .x0 .x3, .AND .x2 .x2 .x3 ]

/-- 2-instruction `ControlGate64` conditional gates (`JAL` at `cur + 1`). -/
def gateEq (r1 r2 : Reg) (cur tgt : Nat) : List Instr :=
  [ .BEQ r1 r2 8, .JAL .x0 (jalOff (cur + 1) tgt) ]

def gateNe (r1 r2 : Reg) (cur tgt : Nat) : List Instr :=
  [ .BNE r1 r2 8, .JAL .x0 (jalOff (cur + 1) tgt) ]

def gateLtu (r1 r2 : Reg) (cur tgt : Nat) : List Instr :=
  [ .BLTU r1 r2 8, .JAL .x0 (jalOff (cur + 1) tgt) ]

/-- 4-instruction `ControlLoop64` header (`headIdx..headIdx+3`) & tail (`tailIdx..tailIdx+3`). -/
def loopHead (slotIdx slotBound headIdx exitIdx : Nat) : List Instr :=
  [ .LD .x21 .x29 (immediate slotIdx), .LD .x22 .x29 (immediate slotBound),
    .BLTU .x21 .x22 8, .JAL .x0 (jalOff (headIdx + 3) exitIdx) ]

def loopTail (slotIdx tailIdx headIdx : Nat) : List Instr :=
  [ .LD .x21 .x29 (immediate slotIdx), .ADDI .x21 .x21 1,
    .SD .x29 .x21 (immediate slotIdx), .JAL .x0 (jalOff (tailIdx + 3) headIdx) ]

/-! ## Macro Length & Encodability Lemmas -/

@[simp] theorem len_loadConst5 (rd : Reg) (v : Nat) : (loadConst5 rd v).length = 5 := rfl
@[simp] theorem len_loadCellPtrReg (rd idx : Reg) (b s : Nat) : (loadCellPtrReg rd idx b s).length = 13 := rfl
@[simp] theorem len_loadCellPtrConst (rd : Reg) (b s i : Nat) : (loadCellPtrConst rd b s i).length = 6 := rfl
@[simp] theorem len_loadWordAddrReg (rd idx : Reg) (b : Nat) : (loadWordAddrReg rd idx b).length = 8 := rfl
@[simp] theorem len_loadWordAddrConst (rd : Reg) (b i : Nat) : (loadWordAddrConst rd b i).length = 6 := rfl
@[simp] theorem len_matrixIdx (rd r c : Reg) : (matrixIdx rd r c).length = 2 := rfl
@[simp] theorem len_int64ToSmall (cfg : BkzConfig) (v : Reg) (i c : Nat) : (int64ToSmall cfg v i c).length = 14 := rfl
@[simp] theorem len_cellX18ToInt64 (cfg : BkzConfig) (rd : Reg) (c : Nat) : (cellX18ToInt64 cfg rd c).length = 14 := rfl
@[simp] theorem len_isNegativeX20 : isNegativeX20.length = 7 := rfl
@[simp] theorem len_isPositiveX20 : isPositiveX20.length = 8 := rfl
@[simp] theorem len_gateEq (r1 r2 : Reg) (c t : Nat) : (gateEq r1 r2 c t).length = 2 := rfl
@[simp] theorem len_gateNe (r1 r2 : Reg) (c t : Nat) : (gateNe r1 r2 c t).length = 2 := rfl
@[simp] theorem len_gateLtu (r1 r2 : Reg) (c t : Nat) : (gateLtu r1 r2 c t).length = 2 := rfl
@[simp] theorem len_loopHead (i b h e : Nat) : (loopHead i b h e).length = 4 := rfl
@[simp] theorem len_loopTail (i t h : Nat) : (loopTail i t h).length = 4 := rfl

private theorem enc_loadConst5 (rd : Reg) (v : Nat) : ∀ x ∈ loadConst5 rd v, Encodable x := by
  intro x hx; simp only [loadConst5, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> trivial

private theorem enc_loadCellPtrReg (rd idx : Reg) (b s : Nat) : ∀ x ∈ loadCellPtrReg rd idx b s, Encodable x := by
  intro x hx; simp only [loadCellPtrReg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (h | h) | rfl | rfl | rfl
  · exact enc_loadConst5 _ _ x h
  · exact enc_loadConst5 _ _ x h
  · trivial
  · trivial
  · trivial

private theorem enc_loadCellPtrConst (rd : Reg) (b s i : Nat) : ∀ x ∈ loadCellPtrConst rd b s i, Encodable x := by
  intro x hx; simp only [loadCellPtrConst, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | rfl
  · exact enc_loadConst5 _ _ x h
  · trivial

private theorem enc_loadWordAddrReg (rd idx : Reg) (b : Nat) : ∀ x ∈ loadWordAddrReg rd idx b, Encodable x := by
  intro x hx; simp only [loadWordAddrReg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | rfl | rfl | rfl
  · exact enc_loadConst5 _ _ x h
  · trivial
  · trivial
  · trivial

private theorem enc_loadWordAddrConst (rd : Reg) (b i : Nat) : ∀ x ∈ loadWordAddrConst rd b i, Encodable x := by
  intro x hx; simp only [loadWordAddrConst, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | rfl
  · exact enc_loadConst5 _ _ x h
  · trivial

private theorem enc_matrixIdx (rd r c : Reg) : ∀ x ∈ matrixIdx rd r c, Encodable x := by
  intro x hx; simp only [matrixIdx, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> trivial

private theorem enc_int64ToSmall (cfg : BkzConfig) (v : Reg) (i c : Nat) :
    ∀ x ∈ int64ToSmall cfg v i c, Encodable x := by
  intro x hx; simp only [int64ToSmall, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((h | rfl) | h) | rfl
  · exact enc_loadWordAddrConst _ _ _ x h
  · trivial
  · exact enc_loadCellPtrConst _ _ _ _ x h
  · exact jalOff_even _ _

private theorem enc_cellX18ToInt64 (cfg : BkzConfig) (rd : Reg) (c : Nat) :
    ∀ x ∈ cellX18ToInt64 cfg rd c, Encodable x := by
  intro x hx; simp only [cellX18ToInt64, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((h | rfl) | h) | rfl
  · exact enc_loadWordAddrConst _ _ _ x h
  · exact jalOff_even _ _
  · exact enc_loadWordAddrConst _ _ _ x h
  · trivial

private theorem enc_isNegativeX20 : ∀ x ∈ isNegativeX20, Encodable x := by
  intro x hx; simp only [isNegativeX20, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

private theorem enc_isPositiveX20 : ∀ x ∈ isPositiveX20, Encodable x := by
  intro x hx; simp only [isPositiveX20, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

private theorem enc_gateEq (r1 r2 : Reg) (c t : Nat) : ∀ x ∈ gateEq r1 r2 c t, Encodable x := by
  intro x hx; simp only [gateEq, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact (by decide : (8#13)[0] = false)
  · exact jalOff_even _ _

private theorem enc_gateNe (r1 r2 : Reg) (c t : Nat) : ∀ x ∈ gateNe r1 r2 c t, Encodable x := by
  intro x hx; simp only [gateNe, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact (by decide : (8#13)[0] = false)
  · exact jalOff_even _ _

private theorem enc_gateLtu (r1 r2 : Reg) (c t : Nat) : ∀ x ∈ gateLtu r1 r2 c t, Encodable x := by
  intro x hx; simp only [gateLtu, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact (by decide : (8#13)[0] = false)
  · exact jalOff_even _ _

private theorem enc_loopHead (i b h e : Nat) : ∀ x ∈ loopHead i b h e, Encodable x := by
  intro x hx; simp only [loopHead, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · exact (by decide : (8#13)[0] = false)
  · exact jalOff_even _ _

private theorem enc_loopTail (i t h : Nat) : ∀ x ∈ loopTail i t h, Encodable x := by
  intro x hx; simp only [loopTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · exact jalOff_even _ _

private theorem enc_append {xs ys : List Instr}
    (hx : ∀ x ∈ xs, Encodable x) (hy : ∀ x ∈ ys, Encodable x) :
    ∀ x ∈ xs ++ ys, Encodable x := by
  intro x h; rcases List.mem_append.mp h with h1 | h2
  · exact hx x h1
  · exact hy x h2

/-- Fast linear-time list concatenation for multi-part instruction blocks (avoids `HAppend` elaboration blowup). -/
def seq (parts : List (List Instr)) : List Instr := parts.flatten

@[simp] theorem len_seq (ps : List (List Instr)) :
    (seq ps).length = (ps.map List.length).sum := List.length_flatten

theorem forall_mem_seq {P : Instr → Prop} {ps : List (List Instr)} :
    (∀ x ∈ seq ps, P x) ↔ ∀ p ∈ ps, ∀ x ∈ p, P x := by
  simp only [seq, List.mem_flatten, forall_exists_index, and_imp]
  exact ⟨fun h p hp x hx => h x p hp hx, fun h x p hp hx => h p hp x hx⟩

/-! ## The 23 Fixed-Offset BKZ Blocks (Exact Match to `gen_bkz_rv64.py`) -/

/-- Block 0: `bkz_entry` (`3524..3562`, len 39). -/
def blk00_entry (cfg : BkzConfig) : List Instr :=
  seq [
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .LD .x21 .x18 0 ],
    gateNe .x21 .x0 3531 IDX_ENTRY_FIRST,
    [ .LD .x21 .x18 8,  .SD .x29 .x21 (immediate SLOT_TOUR),
      .LD .x22 .x18 16, .SD .x29 .x22 (immediate SLOT_POS),
      .LD .x23 .x18 24, .SD .x29 .x23 (immediate SLOT_CHANGED),
      .JAL .x0 (jalOff 3539 IDX_ENTRY_GUARDS),
      -- 3540: bkz_entry_first
      .SD .x29 .x0 (immediate SLOT_TOUR),
      .SD .x29 .x0 (immediate SLOT_POS),
      .SD .x29 .x0 (immediate SLOT_CHANGED),
      .ADDI .x21 .x0 1,
      .SD .x18 .x21 0,
      -- 3545: bkz_entry_guards
      .ADDI .x21 .x0 1 ],
    gateLtu .x21 .x30 3546 IDX_EXIT,
    loadConst5 .x22 cfg.beta,
    gateLtu .x21 .x22 3553 IDX_EXIT,
    [ .LD .x21 .x29 (immediate SLOT_TOUR) ],
    loadConst5 .x22 cfg.tours,
    gateLtu .x21 .x22 3561 IDX_EXIT
  ]

/-- Block 1: `bkz_pos_loop` (`3563..3566`, len 4). -/
def blk01_posLoop : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_POS), .ADDI .x22 .x30 (-1) ],
    gateLtu .x21 .x22 3565 IDX_TOUR_END
  ]

/-- Block 2: `bkz_block_setup` (`3567..3579`, len 13). -/
def blk02_blockSetup (cfg : BkzConfig) : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_POS) ],
    loadConst5 .x22 cfg.beta,
    [ .ADD .x22 .x21 .x22,
      .BLTU .x22 .x30 8,
      .ADDI .x22 .x30 0,
      .SD .x29 .x22 (immediate SLOT_STOP),
      .SUB .x23 .x22 .x21,
      .SD .x29 .x23 (immediate SLOT_S),
      .SD .x29 .x0 (immediate SLOT_FOUND) ]
  ]

/-- Block 3: `bkz_compute_weights` (`3580..3756`, len 177). -/
def blk03_computeWeights (cfg : BkzConfig) : List Instr :=
  seq [
    loadCellPtrConst .x20 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg) 0,
    [ .ADDI .x10 .x0 1,
      .JAL .x1 (jalOff 3587 LEAF_SET_SMALL),
      .ADDI .x21 .x0 1,
      .SD .x29 .x21 (immediate SLOT_U) ],
    loopHead SLOT_U SLOT_S IDX_W_PREF_HEAD IDX_W_PREF_EXIT,
    [ .LD .x21 .x29 (immediate SLOT_U), .ADDI .x22 .x21 (-1) ],
    loadCellPtrReg .x18 .x22 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg),
    [ .LD .x23 .x29 (immediate SLOT_POS), .ADD .x22 .x23 .x22 ],
    loadCellPtrReg .x19 .x22 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrReg .x20 .x21 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg),
    [ .JAL .x1 (jalOff 3637 LEAF_MUL) ],
    loopTail SLOT_U IDX_W_PREF_TAIL IDX_W_PREF_HEAD,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .ADDI .x10 .x0 1,
      .JAL .x1 (jalOff 3649 LEAF_SET_SMALL),
      .LD .x21 .x29 (immediate SLOT_S),
      .ADDI .x21 .x21 (-1),
      .SD .x29 .x21 (immediate SLOT_LIMIT),
      .ADDI .x21 .x0 0,
      .SD .x29 .x21 (immediate SLOT_R) ],
    loopHead SLOT_R SLOT_LIMIT IDX_W_SUFF_HEAD IDX_W_SUFF_EXIT,
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0,
    [ .LD .x21 .x29 (immediate SLOT_STOP), .LD .x22 .x29 (immediate SLOT_R), .SUB .x21 .x21 .x22 ],
    loadCellPtrReg .x19 .x21 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [ .JAL .x1 (jalOff 3687 LEAF_MUL) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 3700 LEAF_COPY),
      .LD .x21 .x29 (immediate SLOT_LIMIT),
      .ADDI .x21 .x21 (-1),
      .LD .x22 .x29 (immediate SLOT_R),
      .SUB .x21 .x21 .x22,
      .SD .x29 .x21 (immediate SLOT_TMP0) ],
    loadCellPtrReg .x18 .x21 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg),
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2,
    [ .JAL .x1 (jalOff 3731 LEAF_MUL) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 2,
    [ .LD .x21 .x29 (immediate SLOT_TMP0) ],
    loadCellPtrReg .x20 .x21 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg),
    [ .JAL .x1 (jalOff 3752 LEAF_COPY) ],
    loopTail SLOT_R IDX_W_SUFF_TAIL IDX_W_SUFF_HEAD
  ]

/-- Block 4: `bkz_budget_init` (`3757..3861`, len 105). -/
def blk04_budgetInit (cfg : BkzConfig) : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_POS), .ADDI .x21 .x21 1 ],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    [ .ADDI .x19 .x18 0 ],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 3779 LEAF_MUL) ],
    loadCellPtrConst .x18 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg) 0,
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [ .JAL .x1 (jalOff 3798 LEAF_MUL) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1,
    loadCellPtrConst .x19 Kind.constant.base Kind.constant.stride 1,
    loadCellPtrConst .x20 (BkzCellKind.bkzBudget.base cfg) (BkzCellKind.bkzBudget.stride cfg) 0,
    [ .JAL .x1 (jalOff 3817 LEAF_SUB),
      .LD .x21 .x29 (immediate SLOT_S) ],
    loadCellPtrReg .x20 .x21 (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg),
    [ .ADDI .x10 .x0 0,
      .JAL .x1 (jalOff 3833 LEAF_SET_SMALL),
      .ADDI .x21 .x0 0,
      .SD .x29 .x21 (immediate SLOT_R) ],
    loopHead SLOT_R SLOT_S IDX_INIT_BZ_HEAD IDX_INIT_BZ_EXIT,
    [ .LD .x21 .x29 (immediate SLOT_R) ],
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzBestZ.base cfg),
    [ .SD .x20 .x0 0 ],
    loopTail SLOT_R IDX_INIT_BZ_TAIL IDX_INIT_BZ_HEAD,
    loadWordAddrConst .x20 (BkzWordKind.bkzBestZ.base cfg) 0,
    [ .ADDI .x21 .x0 1, .SD .x20 .x21 0 ]
  ]

/-- Block 5: `bkz_enum_init` (`3862..3865`, len 4). -/
def blk05_enumInit : List Instr :=
  [ .LD .x21 .x29 (immediate SLOT_S),
    .SD .x29 .x21 (immediate SLOT_TOP_NZ),
    .ADDI .x21 .x21 (-1),
    .SD .x29 .x21 (immediate SLOT_U) ]

/-- Block 6: `bkz_enum_enter` (`3866..3909`, len 44). -/
def blk06_enumEnter (cfg : BkzConfig) : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_TOP_NZ), .LD .x22 .x29 (immediate SLOT_S) ],
    gateEq .x21 .x22 3868 IDX_ENUM_ENTER_ZIGZAG,
    [ .LD .x21 .x29 (immediate SLOT_U) ],
    gateNe .x21 .x0 3871 IDX_ENUM_BACKTRACK,
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzZ.base cfg),
    [ .SD .x20 .x0 0 ],
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzMode.base cfg),
    [ .SD .x20 .x0 0 ],
    loadCellPtrReg .x20 .x21 (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg),
    [ .ADDI .x10 .x0 0,
      .JAL .x1 (jalOff 3905 LEAF_SET_SMALL),
      .LD .x21 .x29 (immediate SLOT_U),
      .ADDI .x21 .x21 (-1),
      .SD .x29 .x21 (immediate SLOT_U),
      .JAL .x0 (jalOff 3909 IDX_ENUM_ENTER) ]
  ]

/-- Block 7: `bkz_enum_enter_zigzag` (`3910..4053`, len 144). -/
def blk07_enumEnterZigzag (cfg : BkzConfig) : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_U) ],
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzMode.base cfg),
    [ .ADDI .x22 .x0 1, .SD .x20 .x22 0 ],
    loadCellPtrReg .x20 .x21 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg),
    [ .ADDI .x10 .x0 0,
      .JAL .x1 (jalOff 3935 LEAF_SET_SMALL),
      .LD .x21 .x29 (immediate SLOT_U),
      .ADDI .x21 .x21 1,
      .SD .x29 .x21 (immediate SLOT_R) ],
    loopHead SLOT_R SLOT_S IDX_COMPUTE_CU_HEAD IDX_COMPUTE_CU_EXIT,
    [ .LD .x21 .x29 (immediate SLOT_R) ],
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzZ.base cfg),
    [ .LD .x22 .x20 0 ],
    gateNe .x22 .x0 3953 IDX_COMPUTE_CU_TAIL,
    int64ToSmall cfg .x22 0 3955,
    loadCellPtrConst .x18 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0,
    [ .LD .x21 .x29 (immediate SLOT_POS),
      .LD .x22 .x29 (immediate SLOT_R),
      .ADD .x22 .x21 .x22,
      .LD .x23 .x29 (immediate SLOT_U),
      .ADD .x23 .x21 .x23 ],
    matrixIdx .x21 .x22 .x23,
    loadCellPtrReg .x19 .x21 Kind.nu.base Kind.nu.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 4001 LEAF_MUL),
      .LD .x21 .x29 (immediate SLOT_U) ],
    loadCellPtrReg .x18 .x21 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg),
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [ .JAL .x1 (jalOff 4028 LEAF_ADD) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1,
    [ .LD .x21 .x29 (immediate SLOT_U) ],
    loadCellPtrReg .x20 .x21 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg),
    [ .JAL .x1 (jalOff 4049 LEAF_COPY) ],
    loopTail SLOT_R IDX_COMPUTE_CU_TAIL IDX_COMPUTE_CU_HEAD
  ]

/-- Block 8: `bkz_enum_center` (`4054..4272`, len 219). -/
def blk08_enumCenter (cfg : BkzConfig) : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_POS),
      .LD .x22 .x29 (immediate SLOT_U),
      .ADD .x21 .x21 .x22,
      .ADDI .x21 .x21 1,
      .SD .x29 .x21 (immediate SLOT_TMP0) ],
    loadCellPtrReg .x18 .x22 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg),
    [ .ADDI .x19 .x18 0 ],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 4079 LEAF_ADD),
      .LD .x21 .x29 (immediate SLOT_TMP0) ],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [ .JAL .x1 (jalOff 4106 LEAF_SUB),
      .LD .x21 .x29 (immediate SLOT_TMP0) ],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    [ .ADDI .x19 .x18 0 ],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2,
    [ .JAL .x1 (jalOff 4128 LEAF_ADD) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1,
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 2,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 3,
    [ .ADDI .x17 .x29 512,
      .JAL .x1 (jalOff 4148 LEAF_FLOOR) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 3,
    cellX18ToInt64 cfg .x22 4155,
    [ .LD .x21 .x29 (immediate SLOT_U) ],
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzZ.base cfg),
    [ .SD .x20 .x22 0 ],
    loadWordAddrConst .x18 (BkzWordKind.bkzScalarTmp.base cfg) 0,
    loadCellPtrConst .x20 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0,
    [ .JAL .x1 (jalOff 4191 LEAF_INPUT_WORD) ],
    loadCellPtrConst .x18 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0,
    [ .LD .x21 .x29 (immediate SLOT_TMP0) ],
    loadCellPtrReg .x19 .x21 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 4218 LEAF_MUL) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0,
    [ .LD .x21 .x29 (immediate SLOT_U) ],
    loadCellPtrReg .x19 .x21 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg),
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [ .JAL .x1 (jalOff 4245 LEAF_ADD) ],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    isPositiveX20,
    [ .ADD .x2 .x2 .x2,
      .ADDI .x3 .x0 1,
      .SUB .x3 .x3 .x2,
      .LD .x21 .x29 (immediate SLOT_U) ],
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzStep.base cfg),
    [ .SD .x20 .x3 0 ]
  ]

/-- Block 9: `bkz_enum_test_N` (`4273..4402`, len 130). -/
def blk09_enumTestN (cfg : BkzConfig) : List Instr :=
  seq [
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1,
    [ .ADDI .x19 .x18 0 ],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2,
    [ .JAL .x1 (jalOff 4286 LEAF_MUL),
      .LD .x21 .x29 (immediate SLOT_U) ],
    loadCellPtrReg .x18 .x21 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg),
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 2,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 4313 LEAF_MUL),
      .LD .x21 .x29 (immediate SLOT_U),
      .ADDI .x21 .x21 1 ],
    loadCellPtrReg .x18 .x21 (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg),
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2,
    [ .JAL .x1 (jalOff 4341 LEAF_ADD) ],
    loadCellPtrConst .x18 (BkzCellKind.bkzBudget.base cfg) (BkzCellKind.bkzBudget.stride cfg) 0,
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 2,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 3,
    [ .JAL .x1 (jalOff 4360 LEAF_SUB) ],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 3,
    isNegativeX20,
    gateEq .x2 .x0 4374 IDX_ENUM_PRUNE,
    [ .LD .x21 .x29 (immediate SLOT_U) ],
    gateNe .x21 .x0 4377 IDX_ENUM_NEW_BEST,
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 2,
    loadCellPtrReg .x20 .x21 (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg),
    [ .JAL .x1 (jalOff 4398 LEAF_COPY),
      .LD .x21 .x29 (immediate SLOT_U),
      .ADDI .x21 .x21 (-1),
      .SD .x29 .x21 (immediate SLOT_U),
      .JAL .x0 (jalOff 4402 IDX_ENUM_ENTER) ]
  ]

/-- Block 10: `bkz_enum_new_best` (`4403..4453`, len 51). -/
def blk10_enumNewBest (cfg : BkzConfig) : List Instr :=
  seq [
    [ .ADDI .x21 .x0 1, .SD .x29 .x21 (immediate SLOT_FOUND) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 2,
    loadCellPtrConst .x19 Kind.constant.base Kind.constant.stride 1,
    loadCellPtrConst .x20 (BkzCellKind.bkzBudget.base cfg) (BkzCellKind.bkzBudget.stride cfg) 0,
    [ .JAL .x1 (jalOff 4423 LEAF_SUB),
      .ADDI .x21 .x0 0,
      .SD .x29 .x21 (immediate SLOT_R) ],
    loopHead SLOT_R SLOT_S IDX_COPY_BZ_HEAD IDX_COPY_BZ_EXIT,
    [ .LD .x21 .x29 (immediate SLOT_R) ],
    loadWordAddrReg .x18 .x21 (BkzWordKind.bkzZ.base cfg),
    [ .LD .x22 .x18 0 ],
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzBestZ.base cfg),
    [ .SD .x20 .x22 0 ],
    loopTail SLOT_R IDX_COPY_BZ_TAIL IDX_COPY_BZ_HEAD,
    [ .JAL .x0 (jalOff 4453 IDX_ENUM_BACKTRACK) ]
  ]

/-- Block 11: `bkz_enum_prune` (`4454..4460`, len 7). -/
def blk11_enumPrune : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_U), .LD .x22 .x29 (immediate SLOT_TOP_NZ) ],
    gateNe .x21 .x22 4456 IDX_ENUM_RESET_TOP_NZ,
    [ .JAL .x0 (jalOff 4458 IDX_ENUM_BACKTRACK),
      -- 4459: bkz_enum_reset_top_nz
      .LD .x23 .x29 (immediate SLOT_S),
      .SD .x29 .x23 (immediate SLOT_TOP_NZ) ]
  ]

/-- Block 12: `bkz_enum_backtrack` (`4461..4477`, len 17). -/
def blk12_enumBacktrack (cfg : BkzConfig) : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_U),
      .ADDI .x21 .x21 1,
      .SD .x29 .x21 (immediate SLOT_U),
      .LD .x22 .x29 (immediate SLOT_S) ],
    gateLtu .x21 .x22 4465 IDX_ENUM_DONE,
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzMode.base cfg),
    [ .LD .x23 .x20 0 ],
    gateEq .x23 .x0 4476 IDX_ENUM_ADV_ZIGZAG
  ]

/-- Block 13: `bkz_enum_adv_sym` (`4478..4535`, len 58). -/
def blk13_enumAdvSym (cfg : BkzConfig) : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_U),
      .SD .x29 .x21 (immediate SLOT_TOP_NZ) ],
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzZ.base cfg),
    [ .LD .x22 .x20 0, .ADDI .x22 .x22 1, .SD .x20 .x22 0 ],
    int64ToSmall cfg .x22 0 4491,
    loadCellPtrConst .x18 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0,
    [ .LD .x21 .x29 (immediate SLOT_POS),
      .LD .x22 .x29 (immediate SLOT_U),
      .ADD .x21 .x21 .x22,
      .ADDI .x21 .x21 1 ],
    loadCellPtrReg .x19 .x21 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [ .JAL .x1 (jalOff 4534 LEAF_MUL),
      .JAL .x0 (jalOff 4535 IDX_ENUM_TEST_N) ]
  ]

/-- Block 14: `bkz_enum_adv_zigzag` (`4536..4633`, len 98). -/
def blk14_enumAdvZigzag (cfg : BkzConfig) : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_U) ],
    loadWordAddrReg .x18 .x21 (BkzWordKind.bkzZ.base cfg),
    [ .LD .x22 .x18 0 ],
    loadWordAddrReg .x19 .x21 (BkzWordKind.bkzStep.base cfg),
    [ .LD .x23 .x19 0,
      .ADD .x22 .x22 .x23,
      .SD .x18 .x22 0,
      .SRLI .x4 .x23 63#6,
      .ADD .x4 .x4 .x4,
      .ADDI .x4 .x4 (-1),
      .SUB .x23 .x4 .x23,
      .SD .x19 .x23 0 ],
    int64ToSmall cfg .x22 0 4562,
    loadCellPtrConst .x18 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0,
    [ .LD .x21 .x29 (immediate SLOT_POS),
      .LD .x22 .x29 (immediate SLOT_U),
      .ADD .x21 .x21 .x22,
      .ADDI .x21 .x21 1 ],
    loadCellPtrReg .x19 .x21 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 4605 LEAF_MUL) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0,
    [ .LD .x21 .x29 (immediate SLOT_U) ],
    loadCellPtrReg .x19 .x21 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg),
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [ .JAL .x1 (jalOff 4632 LEAF_ADD),
      .JAL .x0 (jalOff 4633 IDX_ENUM_TEST_N) ]
  ]

/-- Block 15: `bkz_enum_done` (`4634..4636`, len 3). -/
def blk15_enumDone : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_FOUND) ],
    gateNe .x21 .x0 4635 IDX_NO_IMPROVE
  ]

/-- Block 16: `bkz_insert_copy_neg` (`4637..4720`, len 84). -/
def blk16_insertCopyNeg (cfg : BkzConfig) : List Instr :=
  seq [
    [ .ADDI .x21 .x0 0, .SD .x29 .x21 (immediate SLOT_U) ],
    loopHead SLOT_U SLOT_S IDX_IN_ROWS_HEAD IDX_IN_ROWS_EXIT,
    [ .LD .x21 .x29 (immediate SLOT_U) ],
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzBestZ.base cfg),
    [ .LD .x22 .x20 0,
      .SRLI .x23 .x22 63#6,
      .SD .x29 .x23 (immediate SLOT_TMP0) ],
    gateEq .x23 .x0 4655 IDX_IN_NEG_Z,
    [ .JAL .x0 (jalOff 4657 IDX_IN_COPY_COLS),
      -- 4658: bkz_insert_neg_z
      .SUB .x22 .x0 .x22,
      .SD .x20 .x22 0,
      -- 4660: bkz_insert_copy_cols
      .ADDI .x21 .x0 0,
      .SD .x29 .x21 (immediate SLOT_R) ],
    loopHead SLOT_R SLOT_K IDX_IN_COL_HEAD IDX_IN_COL_EXIT,
    [ .LD .x21 .x29 (immediate SLOT_POS),
      .LD .x22 .x29 (immediate SLOT_U),
      .ADD .x21 .x21 .x22,
      .LD .x23 .x29 (immediate SLOT_R) ],
    matrixIdx .x24 .x21 .x23,
    loadCellPtrReg .x18 .x24 Kind.basis.base Kind.basis.stride,
    matrixIdx .x24 .x22 .x23,
    loadCellPtrReg .x20 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg),
    [ .JAL .x1 (jalOff 4700 LEAF_COPY),
      .LD .x21 .x29 (immediate SLOT_TMP0) ],
    gateNe .x21 .x0 4702 IDX_IN_COL_TAIL,
    [ .LD .x3 .x20 (-16),
      .ADDI .x3 .x3 (-1),
      .LD .x4 .x20 0,
      .OR .x3 .x3 .x4 ],
    gateNe .x3 .x0 4708 IDX_IN_COL_TAIL,
    [ .LD .x2 .x20 (-8), .XORI .x2 .x2 1, .SD .x20 .x2 (-8) ],
    loopTail SLOT_R IDX_IN_COL_TAIL IDX_IN_COL_HEAD,
    loopTail SLOT_U IDX_IN_ROWS_TAIL IDX_IN_ROWS_HEAD
  ]

/-- Block 17: `bkz_insert_euclid` (`4721..4991`, len 271). -/
def blk17_insertEuclid (cfg : BkzConfig) : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_S),
      .ADDI .x21 .x21 (-1),
      .SD .x29 .x21 (immediate SLOT_LIMIT),
      .ADDI .x21 .x0 0,
      .SD .x29 .x21 (immediate SLOT_U) ],
    loopHead SLOT_U SLOT_LIMIT IDX_EU_OUTER_HEAD IDX_EU_OUTER_EXIT,
    [ .LD .x21 .x29 (immediate SLOT_LIMIT),
      .LD .x22 .x29 (immediate SLOT_U),
      .SUB .x21 .x21 .x22,
      .SD .x29 .x21 (immediate SLOT_TMP0),
      .ADDI .x22 .x21 (-1),
      .SD .x29 .x22 (immediate SLOT_TMP1),
      -- 4736: bkz_euclid_while
      .LD .x21 .x29 (immediate SLOT_TMP0) ],
    loadWordAddrReg .x18 .x21 (BkzWordKind.bkzBestZ.base cfg),
    [ .LD .x23 .x18 0 ],
    gateNe .x23 .x0 4746 IDX_EU_OUTER_TAIL,
    [ .LD .x22 .x29 (immediate SLOT_TMP1) ],
    loadWordAddrReg .x19 .x22 (BkzWordKind.bkzBestZ.base cfg),
    [ .LD .x24 .x19 0,
      .SD .x19 .x23 0,
      .SD .x18 .x24 0,
      .ADDI .x21 .x0 0,
      .SD .x29 .x21 (immediate SLOT_R) ],
    loopHead SLOT_R SLOT_K IDX_EU_SWAP_HEAD IDX_EU_SWAP_EXIT,
    [ .LD .x21 .x29 (immediate SLOT_TMP1), .LD .x23 .x29 (immediate SLOT_R) ],
    matrixIdx .x24 .x21 .x23,
    loadCellPtrReg .x18 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg),
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 4789 LEAF_COPY),
      .LD .x21 .x29 (immediate SLOT_TMP0),
      .LD .x23 .x29 (immediate SLOT_R) ],
    matrixIdx .x24 .x21 .x23,
    loadCellPtrReg .x18 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg),
    [ .LD .x21 .x29 (immediate SLOT_TMP1) ],
    matrixIdx .x24 .x21 .x23,
    loadCellPtrReg .x20 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg),
    [ .JAL .x1 (jalOff 4823 LEAF_COPY) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0,
    [ .LD .x21 .x29 (immediate SLOT_TMP0), .LD .x23 .x29 (immediate SLOT_R) ],
    matrixIdx .x24 .x21 .x23,
    loadCellPtrReg .x20 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg),
    [ .JAL .x1 (jalOff 4847 LEAF_COPY) ],
    loopTail SLOT_R IDX_EU_SWAP_TAIL IDX_EU_SWAP_HEAD,
    [ .LD .x21 .x29 (immediate SLOT_TMP0) ],
    loadWordAddrReg .x18 .x21 (BkzWordKind.bkzBestZ.base cfg),
    [ .LD .x24 .x18 0 ],
    gateNe .x24 .x0 4862 IDX_EU_OUTER_TAIL,
    [ .LD .x22 .x29 (immediate SLOT_TMP1) ],
    loadWordAddrReg .x19 .x22 (BkzWordKind.bkzBestZ.base cfg),
    [ .LD .x23 .x19 0,
      .DIVU .x25 .x24 .x23,
      .REMU .x26 .x24 .x23,
      .SD .x18 .x26 0 ],
    gateNe .x25 .x0 4877 IDX_EU_WHILE,
    int64ToSmall cfg .x25 0 4879,
    [ .ADDI .x21 .x0 0, .SD .x29 .x21 (immediate SLOT_R) ],
    loopHead SLOT_R SLOT_K IDX_EU_AXPY_HEAD IDX_EU_AXPY_EXIT,
    loadCellPtrConst .x18 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0,
    [ .LD .x21 .x29 (immediate SLOT_TMP0), .LD .x23 .x29 (immediate SLOT_R) ],
    matrixIdx .x24 .x21 .x23,
    loadCellPtrReg .x19 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg),
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 4928 LEAF_MUL),
      .LD .x21 .x29 (immediate SLOT_TMP1),
      .LD .x23 .x29 (immediate SLOT_R) ],
    matrixIdx .x24 .x21 .x23,
    loadCellPtrReg .x18 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg),
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [ .JAL .x1 (jalOff 4958 LEAF_ADD) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1,
    [ .LD .x21 .x29 (immediate SLOT_TMP1), .LD .x23 .x29 (immediate SLOT_R) ],
    matrixIdx .x24 .x21 .x23,
    loadCellPtrReg .x20 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg),
    [ .JAL .x1 (jalOff 4982 LEAF_COPY) ],
    loopTail SLOT_R IDX_EU_AXPY_TAIL IDX_EU_AXPY_HEAD,
    [ .JAL .x0 (jalOff 4987 IDX_EU_WHILE) ],
    loopTail SLOT_U IDX_EU_OUTER_TAIL IDX_EU_OUTER_HEAD
  ]

/-- Block 18: `bkz_insert_commit` (`4992..5046`, len 55). -/
def blk18_insertCommit (cfg : BkzConfig) : List Instr :=
  seq [
    [ .ADDI .x21 .x0 0, .SD .x29 .x21 (immediate SLOT_U) ],
    loopHead SLOT_U SLOT_S IDX_COM_ROWS_HEAD IDX_COM_ROWS_EXIT,
    [ .ADDI .x21 .x0 0, .SD .x29 .x21 (immediate SLOT_R) ],
    loopHead SLOT_R SLOT_K IDX_COM_COLS_HEAD IDX_COM_COLS_EXIT,
    [ .LD .x22 .x29 (immediate SLOT_U), .LD .x23 .x29 (immediate SLOT_R) ],
    matrixIdx .x24 .x22 .x23,
    loadCellPtrReg .x18 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg),
    [ .LD .x21 .x29 (immediate SLOT_POS), .ADD .x21 .x21 .x22 ],
    matrixIdx .x24 .x21 .x23,
    loadCellPtrReg .x20 .x24 Kind.basis.base Kind.basis.stride,
    [ .JAL .x1 (jalOff 5038 LEAF_COPY) ],
    loopTail SLOT_R IDX_COM_COLS_TAIL IDX_COM_COLS_HEAD,
    loopTail SLOT_U IDX_COM_ROWS_TAIL IDX_COM_ROWS_HEAD
  ]

/-- Block 19: `bkz_reenter_lll` (`5047..5063`, len 17). -/
def blk19_reenterLll (cfg : BkzConfig) : List Instr :=
  seq [
    [ .ADDI .x21 .x0 1,
      .SD .x29 .x21 (immediate SLOT_CHANGED),
      .LD .x22 .x29 (immediate SLOT_POS),
      .ADDI .x22 .x22 1,
      .SD .x29 .x22 (immediate SLOT_POS) ],
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .SD .x18 .x21 0,
      .LD .x23 .x29 (immediate SLOT_TOUR),
      .SD .x18 .x23 8,
      .SD .x18 .x22 16,
      .SD .x18 .x21 24,
      .JAL .x0 (jalOff 5063 REENTRY_INIT_IDX) ]
  ]

/-- Block 20: `bkz_no_improve` (`5064..5067`, len 4). -/
def blk20_noImprove : List Instr :=
  [ .LD .x21 .x29 (immediate SLOT_POS),
    .ADDI .x21 .x21 1,
    .SD .x29 .x21 (immediate SLOT_POS),
    .JAL .x0 (jalOff 5067 IDX_POS_LOOP) ]

/-- Block 21: `bkz_tour_end` (`5068..5083`, len 16). -/
def blk21_tourEnd (cfg : BkzConfig) : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_TOUR),
      .ADDI .x21 .x21 1,
      .SD .x29 .x21 (immediate SLOT_TOUR),
      .LD .x22 .x29 (immediate SLOT_CHANGED) ],
    gateNe .x22 .x0 5072 IDX_EXIT,
    loadConst5 .x22 cfg.tours,
    gateLtu .x21 .x22 5079 IDX_EXIT,
    [ .SD .x29 .x0 (immediate SLOT_POS),
      .SD .x29 .x0 (immediate SLOT_CHANGED),
      .JAL .x0 (jalOff 5083 IDX_POS_LOOP) ]
  ]

/-- Block 22: `bkz_exit` (`5084..5085`, len 2). -/
def blk22_exit : List Instr :=
  [ .ADDI .x21 .x0 0, .JAL .x0 (jalOff 5085 RESUME_OUTPUT_IDX) ]

/-! ## Exact Block Lengths, Full Appended List & Patched Image -/

local macro "solve_len" : tactic => `(tactic| (
  simp only [len_seq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_append, List.length_cons, List.length_nil,
    len_loadConst5, len_loadCellPtrReg, len_loadCellPtrConst, len_loadWordAddrReg,
    len_loadWordAddrConst, len_matrixIdx, len_int64ToSmall, len_cellX18ToInt64,
    len_isNegativeX20, len_isPositiveX20, len_gateEq, len_gateNe, len_gateLtu,
    len_loopHead, len_loopTail]; try rfl))

@[simp] theorem len_blk00 (cfg : BkzConfig) : (blk00_entry cfg).length = 39 := by unfold blk00_entry; solve_len
@[simp] theorem len_blk01 : blk01_posLoop.length = 4 := by unfold blk01_posLoop; solve_len
@[simp] theorem len_blk02 (cfg : BkzConfig) : (blk02_blockSetup cfg).length = 13 := by unfold blk02_blockSetup; solve_len
@[simp] theorem len_blk03 (cfg : BkzConfig) : (blk03_computeWeights cfg).length = 177 := by unfold blk03_computeWeights; solve_len
@[simp] theorem len_blk04 (cfg : BkzConfig) : (blk04_budgetInit cfg).length = 105 := by unfold blk04_budgetInit; solve_len
@[simp] theorem len_blk05 : blk05_enumInit.length = 4 := by unfold blk05_enumInit; solve_len
@[simp] theorem len_blk06 (cfg : BkzConfig) : (blk06_enumEnter cfg).length = 44 := by unfold blk06_enumEnter; solve_len
@[simp] theorem len_blk07 (cfg : BkzConfig) : (blk07_enumEnterZigzag cfg).length = 144 := by unfold blk07_enumEnterZigzag; solve_len
@[simp] theorem len_blk08 (cfg : BkzConfig) : (blk08_enumCenter cfg).length = 219 := by unfold blk08_enumCenter; solve_len
@[simp] theorem len_blk09 (cfg : BkzConfig) : (blk09_enumTestN cfg).length = 130 := by unfold blk09_enumTestN; solve_len
@[simp] theorem len_blk10 (cfg : BkzConfig) : (blk10_enumNewBest cfg).length = 51 := by unfold blk10_enumNewBest; solve_len
@[simp] theorem len_blk11 : blk11_enumPrune.length = 7 := by unfold blk11_enumPrune; solve_len
@[simp] theorem len_blk12 (cfg : BkzConfig) : (blk12_enumBacktrack cfg).length = 17 := by unfold blk12_enumBacktrack; solve_len
@[simp] theorem len_blk13 (cfg : BkzConfig) : (blk13_enumAdvSym cfg).length = 58 := by unfold blk13_enumAdvSym; solve_len
@[simp] theorem len_blk14 (cfg : BkzConfig) : (blk14_enumAdvZigzag cfg).length = 98 := by unfold blk14_enumAdvZigzag; solve_len
@[simp] theorem len_blk15 : blk15_enumDone.length = 3 := by unfold blk15_enumDone; solve_len
@[simp] theorem len_blk16 (cfg : BkzConfig) : (blk16_insertCopyNeg cfg).length = 84 := by unfold blk16_insertCopyNeg; solve_len
@[simp] theorem len_blk17 (cfg : BkzConfig) : (blk17_insertEuclid cfg).length = 271 := by unfold blk17_insertEuclid; solve_len
@[simp] theorem len_blk18 (cfg : BkzConfig) : (blk18_insertCommit cfg).length = 55 := by unfold blk18_insertCommit; solve_len
@[simp] theorem len_blk19 (cfg : BkzConfig) : (blk19_reenterLll cfg).length = 17 := by unfold blk19_reenterLll; solve_len
@[simp] theorem len_blk20 : blk20_noImprove.length = 4 := by unfold blk20_noImprove; solve_len
@[simp] theorem len_blk21 (cfg : BkzConfig) : (blk21_tourEnd cfg).length = 16 := by unfold blk21_tourEnd; solve_len
@[simp] theorem len_blk22 : blk22_exit.length = 2 := by unfold blk22_exit; solve_len

def bkzBlocks (cfg : BkzConfig) : List (List Instr) :=
  [ blk00_entry cfg, blk01_posLoop, blk02_blockSetup cfg, blk03_computeWeights cfg,
    blk04_budgetInit cfg, blk05_enumInit, blk06_enumEnter cfg, blk07_enumEnterZigzag cfg,
    blk08_enumCenter cfg, blk09_enumTestN cfg, blk10_enumNewBest cfg, blk11_enumPrune,
    blk12_enumBacktrack cfg, blk13_enumAdvSym cfg, blk14_enumAdvZigzag cfg, blk15_enumDone,
    blk16_insertCopyNeg cfg, blk17_insertEuclid cfg, blk18_insertCommit cfg,
    blk19_reenterLll cfg, blk20_noImprove, blk21_tourEnd cfg, blk22_exit ]

def bkzInstrs (cfg : BkzConfig) : List Instr :=
  (bkzBlocks cfg).flatten

theorem bkzInstrs_length (cfg : BkzConfig) : (bkzInstrs cfg).length = 1562 := by
  simp only [bkzInstrs, bkzBlocks, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append, len_blk00, len_blk01, len_blk02, len_blk03, len_blk04, len_blk05,
    len_blk06, len_blk07, len_blk08, len_blk09, len_blk10, len_blk11, len_blk12, len_blk13,
    len_blk14, len_blk15, len_blk16, len_blk17, len_blk18, len_blk19, len_blk20, len_blk21,
    len_blk22]

def patchWord : BitVec 32 :=
  encodeInstr (.JAL .x0 (jalOff PATCH_IDX BASE_CODE_LEN))

def bkzImage (cfg : BkzConfig) : Image :=
  { code := CellImage64.image.code.take PATCH_IDX ++ [patchWord] ++
            CellImage64.image.code.drop RESUME_OUTPUT_IDX ++
            (bkzInstrs cfg).map encodeInstr
    data := [] }

theorem bkzImage_length (cfg : BkzConfig) : (bkzImage cfg).code.length = TOTAL_CODE_LEN := by
  simp only [bkzImage, List.length_append, List.length_take, List.length_drop, List.length_map,
    List.length_cons, List.length_nil, CellImage64.code_length, bkzInstrs_length,
    PATCH_IDX, RESUME_OUTPUT_IDX, TOTAL_CODE_LEN]; decide

theorem bkzImage_byteSize (cfg : BkzConfig) : (bkzImage cfg).byteSize = 20344 := by
  rw [Image.byteSize, bkzImage_length]
  change 4 * TOTAL_CODE_LEN + 0 = 20344
  rfl

theorem bkzImage_patched (cfg : BkzConfig) : PatchedImage (bkzImage cfg) := by
  refine ⟨rfl, fun i hi hne => ?_⟩
  have htake_len : (CellImage64.image.code.take 2989).length = 2989 := by
    rw [List.length_take, CellImage64.code_length]; rfl
  have hdrop_len : (CellImage64.image.code.drop 2990).length = 534 := by
    rw [List.length_drop, CellImage64.code_length]
  unfold bkzImage PATCH_IDX RESUME_OUTPUT_IDX
  dsimp only
  have hlen1 : (CellImage64.image.code.take 2989 ++ [patchWord] ++ CellImage64.image.code.drop 2990).length = 3524 := by
    simp only [List.length_append, List.length_cons, List.length_nil, htake_len, hdrop_len]
  have hlen2 : (CellImage64.image.code.take 2989 ++ [patchWord]).length = 2990 := by
    simp only [List.length_append, List.length_cons, List.length_nil, htake_len]
  rw [List.getElem?_append_left (by omega)]
  by_cases hlt : i < 2989
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt hlt]
  · have hge : 2990 ≤ i := by omega
    rw [List.getElem?_append_right (by omega), hlen2, List.getElem?_drop]
    congr 1; omega

theorem bkzImage_patch_2989 (cfg : BkzConfig) :
    ((bkzImage cfg).code[PATCH_IDX]?).bind decodeInstruction =
      some (.base (.JAL .x0 (jalOff PATCH_IDX BASE_CODE_LEN))) := by
  have htake_len : (CellImage64.image.code.take 2989).length = 2989 := by
    rw [List.length_take, CellImage64.code_length]; rfl
  have hdrop_len : (CellImage64.image.code.drop 2990).length = 534 := by
    rw [List.length_drop, CellImage64.code_length]
  have hlen1 : (CellImage64.image.code.take 2989 ++ [patchWord] ++ CellImage64.image.code.drop 2990).length = 3524 := by
    simp only [List.length_append, List.length_cons, List.length_nil, htake_len, hdrop_len]
  have hlen2 : (CellImage64.image.code.take 2989 ++ [patchWord]).length = 2990 := by
    simp only [List.length_append, List.length_cons, List.length_nil, htake_len]
  have hget : (bkzImage cfg).code[PATCH_IDX]? = some patchWord := by
    unfold bkzImage PATCH_IDX RESUME_OUTPUT_IDX
    dsimp only
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_right (by omega)]
    simp [htake_len]
  rw [hget]
  exact decode_encode (.JAL .x0 (jalOff PATCH_IDX BASE_CODE_LEN)) (jalOff_even _ _)

/-! ## Encodability & Decoded Access to All Appended Instructions -/

private theorem enc_jalOff (rd : Reg) (c t : Nat) : Encodable (.JAL rd (jalOff c t)) :=
  jalOff_even c t

private theorem enc_bltu8 (r1 r2 : Reg) : Encodable (.BLTU r1 r2 8) := by exact (by decide : (8#13)[0] = false)
private theorem enc_beq8 (r1 r2 : Reg) : Encodable (.BEQ r1 r2 8) := by exact (by decide : (8#13)[0] = false)
private theorem enc_bne8 (r1 r2 : Reg) : Encodable (.BNE r1 r2 8) := by exact (by decide : (8#13)[0] = false)

private abbrev AllEnc (xs : List Instr) : Prop := ∀ x ∈ xs, Encodable x

private theorem allEnc_nil : AllEnc [] := fun _ h => nomatch h

private theorem allEnc_cons {a : Instr} {xs : List Instr} (ha : Encodable a) (hxs : AllEnc xs) :
    AllEnc (a :: xs) := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | h
  · exact ha
  · exact hxs x h

private theorem allEnc_seq_nil : AllEnc (seq []) := allEnc_nil

private theorem allEnc_seq_cons {p : List Instr} {ps : List (List Instr)}
    (hp : AllEnc p) (hps : AllEnc (seq ps)) : AllEnc (seq (p :: ps)) := fun x hx => by
  rcases List.mem_append.mp hx with h | h
  · exact hp x h
  · exact hps x h

private inductive ForallList {α : Type*} (P : α → Prop) : List α → Prop
  | nil : ForallList P []
  | cons {a : α} {xs : List α} : P a → ForallList P xs → ForallList P (a :: xs)

private theorem allEnc_of_list {xs : List Instr} (h : ForallList Encodable xs) : AllEnc xs := by
  induction h with
  | nil => exact allEnc_nil
  | cons ha _ ih => exact allEnc_cons ha ih

private theorem allEnc_of_seq {ps : List (List Instr)} (h : ForallList AllEnc ps) :
    AllEnc (seq ps) := by
  induction h with
  | nil => exact allEnc_seq_nil
  | cons hp _ ih => exact allEnc_seq_cons hp ih

private theorem bit0_eight : (8 : BitVec 13)[0] = false := by decide

local macro "solve_enc_atom" : tactic => `(tactic| (
  first
  | exact True.intro
  | exact jalOff_even _ _
  | exact bit0_eight))

local macro "solve_enc_piece" : tactic => `(tactic| (
  first
  | with_reducible exact enc_loadConst5 _ _
  | with_reducible exact enc_loadCellPtrReg _ _ _ _
  | with_reducible exact enc_loadCellPtrConst _ _ _ _
  | with_reducible exact enc_loadWordAddrReg _ _ _
  | with_reducible exact enc_loadWordAddrConst _ _ _
  | with_reducible exact enc_matrixIdx _ _ _
  | with_reducible exact enc_int64ToSmall _ _ _ _
  | with_reducible exact enc_cellX18ToInt64 _ _ _
  | with_reducible exact enc_isNegativeX20
  | with_reducible exact enc_isPositiveX20
  | with_reducible exact enc_gateEq _ _ _ _
  | with_reducible exact enc_gateNe _ _ _ _
  | with_reducible exact enc_gateLtu _ _ _ _
  | with_reducible exact enc_loopHead _ _ _ _
  | with_reducible exact enc_loopTail _ _ _
  | (apply allEnc_of_list; (repeat (apply ForallList.cons; · solve_enc_atom)); exact ForallList.nil)))

local macro "solve_enc" : tactic => `(tactic| (
  change AllEnc _
  first
  | (with_reducible apply allEnc_of_seq; (repeat (apply ForallList.cons; · solve_enc_piece)); exact ForallList.nil)
  | solve_enc_piece))

private theorem enc_blk00 (cfg : BkzConfig) : AllEnc (blk00_entry cfg) := by unfold blk00_entry; solve_enc
private theorem enc_blk01 : AllEnc blk01_posLoop := by unfold blk01_posLoop; solve_enc
private theorem enc_blk02 (cfg : BkzConfig) : AllEnc (blk02_blockSetup cfg) := by unfold blk02_blockSetup; solve_enc
private theorem enc_blk03 (cfg : BkzConfig) : AllEnc (blk03_computeWeights cfg) := by unfold blk03_computeWeights; solve_enc
private theorem enc_blk04 (cfg : BkzConfig) : AllEnc (blk04_budgetInit cfg) := by unfold blk04_budgetInit; solve_enc
private theorem enc_blk05 : AllEnc blk05_enumInit := by unfold blk05_enumInit; solve_enc
private theorem enc_blk06 (cfg : BkzConfig) : AllEnc (blk06_enumEnter cfg) := by unfold blk06_enumEnter; solve_enc
private theorem enc_blk07 (cfg : BkzConfig) : AllEnc (blk07_enumEnterZigzag cfg) := by unfold blk07_enumEnterZigzag; solve_enc
private theorem enc_blk08 (cfg : BkzConfig) : AllEnc (blk08_enumCenter cfg) := by unfold blk08_enumCenter; solve_enc
private theorem enc_blk09 (cfg : BkzConfig) : AllEnc (blk09_enumTestN cfg) := by unfold blk09_enumTestN; solve_enc
private theorem enc_blk10 (cfg : BkzConfig) : AllEnc (blk10_enumNewBest cfg) := by unfold blk10_enumNewBest; solve_enc
private theorem enc_blk11 : AllEnc blk11_enumPrune := by unfold blk11_enumPrune; solve_enc
private theorem enc_blk12 (cfg : BkzConfig) : AllEnc (blk12_enumBacktrack cfg) := by unfold blk12_enumBacktrack; solve_enc
private theorem enc_blk13 (cfg : BkzConfig) : AllEnc (blk13_enumAdvSym cfg) := by unfold blk13_enumAdvSym; solve_enc
private theorem enc_blk14 (cfg : BkzConfig) : AllEnc (blk14_enumAdvZigzag cfg) := by unfold blk14_enumAdvZigzag; solve_enc
private theorem enc_blk15 : AllEnc blk15_enumDone := by unfold blk15_enumDone; solve_enc
private theorem enc_blk16 (cfg : BkzConfig) : AllEnc (blk16_insertCopyNeg cfg) := by unfold blk16_insertCopyNeg; solve_enc
private theorem enc_blk17 (cfg : BkzConfig) : AllEnc (blk17_insertEuclid cfg) := by unfold blk17_insertEuclid; solve_enc
private theorem enc_blk18 (cfg : BkzConfig) : AllEnc (blk18_insertCommit cfg) := by unfold blk18_insertCommit; solve_enc
private theorem enc_blk19 (cfg : BkzConfig) : AllEnc (blk19_reenterLll cfg) := by unfold blk19_reenterLll; solve_enc
private theorem enc_blk20 : AllEnc blk20_noImprove := by unfold blk20_noImprove; solve_enc
private theorem enc_blk21 (cfg : BkzConfig) : AllEnc (blk21_tourEnd cfg) := by unfold blk21_tourEnd; solve_enc
private theorem enc_blk22 : AllEnc blk22_exit := by unfold blk22_exit; solve_enc

theorem bkzInstrs_encodable (cfg : BkzConfig) : ∀ x ∈ bkzInstrs cfg, Encodable x := by
  intro x hx
  simp only [bkzInstrs, bkzBlocks, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨b, hb, hxb⟩
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_blk00 cfg x hxb
  · exact enc_blk01 x hxb
  · exact enc_blk02 cfg x hxb
  · exact enc_blk03 cfg x hxb
  · exact enc_blk04 cfg x hxb
  · exact enc_blk05 x hxb
  · exact enc_blk06 cfg x hxb
  · exact enc_blk07 cfg x hxb
  · exact enc_blk08 cfg x hxb
  · exact enc_blk09 cfg x hxb
  · exact enc_blk10 cfg x hxb
  · exact enc_blk11 x hxb
  · exact enc_blk12 cfg x hxb
  · exact enc_blk13 cfg x hxb
  · exact enc_blk14 cfg x hxb
  · exact enc_blk15 x hxb
  · exact enc_blk16 cfg x hxb
  · exact enc_blk17 cfg x hxb
  · exact enc_blk18 cfg x hxb
  · exact enc_blk19 cfg x hxb
  · exact enc_blk20 x hxb
  · exact enc_blk21 cfg x hxb
  · exact enc_blk22 x hxb

/-- Core appended-code fetch lemma: any offset `i < 1562` decodes directly to `(bkzInstrs cfg)[i]`. -/
theorem bkzImage_appended_at (cfg : BkzConfig) (i : Nat) (hi : i < (bkzInstrs cfg).length) :
    ((bkzImage cfg).code[BASE_CODE_LEN + i]?).bind decodeInstruction =
      some (.base (bkzInstrs cfg)[i]) := by
  have hpref : (CellImage64.image.code.take PATCH_IDX ++ [patchWord] ++
      CellImage64.image.code.drop RESUME_OUTPUT_IDX).length = BASE_CODE_LEN := by
    simp only [List.length_append, List.length_take, List.length_drop, List.length_cons,
      List.length_nil, CellImage64.code_length, PATCH_IDX, RESUME_OUTPUT_IDX, BASE_CODE_LEN]; decide
  unfold bkzImage
  dsimp only
  rw [List.getElem?_append_right (by omega), hpref, Nat.add_sub_cancel_left]
  rw [List.getElem?_map, List.getElem?_eq_getElem hi]
  simp only [Option.map_some, Option.bind_some]
  exact decode_encode (bkzInstrs cfg)[i] (bkzInstrs_encodable cfg _ (List.getElem_mem hi))

/-- Extract any contiguous sub-block from `bkzInstrs cfg = pref ++ blk ++ suff` without unfolding `CellImage64`. -/
theorem block_decoded_at (cfg : BkzConfig) {pref blk suff : List Instr} {start : Nat}
    (hsplit : bkzInstrs cfg = pref ++ blk ++ suff)
    (hstart : BASE_CODE_LEN + pref.length = start)
    (i : Nat) (hi : i < blk.length) :
    ((bkzImage cfg).code[start + i]?).bind decodeInstruction = some (.base blk[i]) := by
  have hlt : pref.length + i < (bkzInstrs cfg).length := by
    rw [hsplit]; simp only [List.length_append]; omega
  have heq : start + i = BASE_CODE_LEN + (pref.length + i) := by omega
  rw [heq, bkzImage_appended_at cfg (pref.length + i) hlt]
  congr 2
  have hget : (bkzInstrs cfg)[pref.length + i]? = some blk[i] := by
    rw [hsplit, List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi]
  have hget2 : (bkzInstrs cfg)[pref.length + i]? = some (bkzInstrs cfg)[pref.length + i] :=
    List.getElem?_eq_getElem hlt
  rw [hget2] at hget
  exact Option.some.inj hget

/-! ## `CodeSlice` Abstraction & Per-Block Decoded Slices -/

/-- `ops` sits contiguously at instruction indices `[start, start + ops.length)` in `img`. -/
def CodeSlice (img : Image) (start : Nat) (ops : List Instr) : Prop :=
  ∀ i (hi : i < ops.length),
    (img.code[start + i]?).bind decodeInstruction = some (.base ops[i])

theorem CodeSlice.at {img : Image} {start : Nat} {ops : List Instr}
    (h : CodeSlice img start ops) (i : Nat) (hi : i < ops.length) :
    (img.code[start + i]?).bind decodeInstruction = some (.base ops[i]) :=
  h i hi

theorem CodeSlice.head {img : Image} {start : Nat} {op : Instr} {ops : List Instr}
    (h : CodeSlice img start (op :: ops)) :
    (img.code[start]?).bind decodeInstruction = some (.base op) := by
  simpa using h 0 (Nat.zero_lt_succ _)

theorem CodeSlice.tail {img : Image} {start : Nat} {op : Instr} {ops : List Instr}
    (h : CodeSlice img start (op :: ops)) :
    CodeSlice img (start + 1) ops := by
  intro i hi
  have := h (i + 1) (Nat.succ_lt_succ hi)
  have heq : start + 1 + i = start + (i + 1) := by omega
  rw [heq]
  exact this

theorem CodeSlice.left {img : Image} {start : Nat} {xs ys : List Instr}
    (h : CodeSlice img start (xs ++ ys)) :
    CodeSlice img start xs := by
  intro i hi
  have := h i (by simp only [List.length_append]; omega)
  simpa [List.getElem_append_left hi] using this

theorem CodeSlice.right {img : Image} {start : Nat} {xs ys : List Instr}
    (h : CodeSlice img start (xs ++ ys)) :
    CodeSlice img (start + xs.length) ys := by
  intro i hi
  have hlt : xs.length + i < (xs ++ ys).length := by simp only [List.length_append]; omega
  have := h (xs.length + i) hlt
  rw [Nat.add_assoc]
  simpa [List.getElem_append_right (Nat.le_add_right xs.length i)] using this

theorem CodeSlice.of_eq {img : Image} {start start' : Nat} {ops : List Instr}
    (h : CodeSlice img start ops) (heq : start = start') :
    CodeSlice img start' ops := heq ▸ h

theorem CodeSlice.seq_cons {img : Image} {start : Nat} {p : List Instr} {ps : List (List Instr)}
    (h : CodeSlice img start (seq (p :: ps))) :
    CodeSlice img start p ∧ CodeSlice img (start + p.length) (seq ps) := by
  change CodeSlice img start (p ++ seq ps) at h
  exact ⟨h.left, h.right⟩

theorem CodeSlice.seq_cons_eq {img : Image} {start next : Nat} {p : List Instr} {ps : List (List Instr)}
    (h : CodeSlice img start (seq (p :: ps))) (hlen : start + p.length = next) :
    CodeSlice img start p ∧ CodeSlice img next (seq ps) :=
  let ⟨hl, hr⟩ := h.seq_cons
  ⟨hl, hr.of_eq hlen⟩

private theorem slice_step {img : Image} {start : Nat} (next : Nat) {b : List Instr} {bs : List (List Instr)}
    (h : CodeSlice img start (b :: bs).flatten) (hlen : start + b.length = next) :
    CodeSlice img start b ∧ CodeSlice img next bs.flatten := by
  rw [List.flatten_cons] at h
  exact ⟨h.left, h.right.of_eq hlen⟩

theorem bkzInstrs_slice (cfg : BkzConfig) :
    CodeSlice (bkzImage cfg) BASE_CODE_LEN (bkzInstrs cfg) :=
  fun i hi => bkzImage_appended_at cfg i hi

/-- All 23 block slices bundled once in linear time. -/
structure BkzBlockSlices (cfg : BkzConfig) : Prop where
  b00 : CodeSlice (bkzImage cfg) IDX_ENTRY (blk00_entry cfg)
  b01 : CodeSlice (bkzImage cfg) IDX_POS_LOOP blk01_posLoop
  b02 : CodeSlice (bkzImage cfg) IDX_BLOCK_SETUP (blk02_blockSetup cfg)
  b03 : CodeSlice (bkzImage cfg) IDX_COMPUTE_WEIGHTS (blk03_computeWeights cfg)
  b04 : CodeSlice (bkzImage cfg) IDX_BUDGET_INIT (blk04_budgetInit cfg)
  b05 : CodeSlice (bkzImage cfg) IDX_ENUM_INIT blk05_enumInit
  b06 : CodeSlice (bkzImage cfg) IDX_ENUM_ENTER (blk06_enumEnter cfg)
  b07 : CodeSlice (bkzImage cfg) IDX_ENUM_ENTER_ZIGZAG (blk07_enumEnterZigzag cfg)
  b08 : CodeSlice (bkzImage cfg) IDX_ENUM_CENTER (blk08_enumCenter cfg)
  b09 : CodeSlice (bkzImage cfg) IDX_ENUM_TEST_N (blk09_enumTestN cfg)
  b10 : CodeSlice (bkzImage cfg) IDX_ENUM_NEW_BEST (blk10_enumNewBest cfg)
  b11 : CodeSlice (bkzImage cfg) IDX_ENUM_PRUNE blk11_enumPrune
  b12 : CodeSlice (bkzImage cfg) IDX_ENUM_BACKTRACK (blk12_enumBacktrack cfg)
  b13 : CodeSlice (bkzImage cfg) IDX_ENUM_ADV_SYM (blk13_enumAdvSym cfg)
  b14 : CodeSlice (bkzImage cfg) IDX_ENUM_ADV_ZIGZAG (blk14_enumAdvZigzag cfg)
  b15 : CodeSlice (bkzImage cfg) IDX_ENUM_DONE blk15_enumDone
  b16 : CodeSlice (bkzImage cfg) IDX_INSERT_COPY_NEG (blk16_insertCopyNeg cfg)
  b17 : CodeSlice (bkzImage cfg) IDX_INSERT_EUCLID (blk17_insertEuclid cfg)
  b18 : CodeSlice (bkzImage cfg) IDX_INSERT_COMMIT (blk18_insertCommit cfg)
  b19 : CodeSlice (bkzImage cfg) IDX_REENTER_LLL (blk19_reenterLll cfg)
  b20 : CodeSlice (bkzImage cfg) IDX_NO_IMPROVE blk20_noImprove
  b21 : CodeSlice (bkzImage cfg) IDX_TOUR_END (blk21_tourEnd cfg)
  b22 : CodeSlice (bkzImage cfg) IDX_EXIT blk22_exit

theorem bkzBlockSlices (cfg : BkzConfig) : BkzBlockSlices cfg := by
  have h := bkzInstrs_slice cfg
  unfold bkzInstrs bkzBlocks at h
  have ⟨s00, h⟩ := slice_step IDX_POS_LOOP h (by rw [len_blk00]; rfl)
  have ⟨s01, h⟩ := slice_step IDX_BLOCK_SETUP h (by rw [len_blk01]; rfl)
  have ⟨s02, h⟩ := slice_step IDX_COMPUTE_WEIGHTS h (by rw [len_blk02]; rfl)
  have ⟨s03, h⟩ := slice_step IDX_BUDGET_INIT h (by rw [len_blk03]; rfl)
  have ⟨s04, h⟩ := slice_step IDX_ENUM_INIT h (by rw [len_blk04]; rfl)
  have ⟨s05, h⟩ := slice_step IDX_ENUM_ENTER h (by rw [len_blk05]; rfl)
  have ⟨s06, h⟩ := slice_step IDX_ENUM_ENTER_ZIGZAG h (by rw [len_blk06]; rfl)
  have ⟨s07, h⟩ := slice_step IDX_ENUM_CENTER h (by rw [len_blk07]; rfl)
  have ⟨s08, h⟩ := slice_step IDX_ENUM_TEST_N h (by rw [len_blk08]; rfl)
  have ⟨s09, h⟩ := slice_step IDX_ENUM_NEW_BEST h (by rw [len_blk09]; rfl)
  have ⟨s10, h⟩ := slice_step IDX_ENUM_PRUNE h (by rw [len_blk10]; rfl)
  have ⟨s11, h⟩ := slice_step IDX_ENUM_BACKTRACK h (by rw [len_blk11]; rfl)
  have ⟨s12, h⟩ := slice_step IDX_ENUM_ADV_SYM h (by rw [len_blk12]; rfl)
  have ⟨s13, h⟩ := slice_step IDX_ENUM_ADV_ZIGZAG h (by rw [len_blk13]; rfl)
  have ⟨s14, h⟩ := slice_step IDX_ENUM_DONE h (by rw [len_blk14]; rfl)
  have ⟨s15, h⟩ := slice_step IDX_INSERT_COPY_NEG h (by rw [len_blk15]; rfl)
  have ⟨s16, h⟩ := slice_step IDX_INSERT_EUCLID h (by rw [len_blk16]; rfl)
  have ⟨s17, h⟩ := slice_step IDX_INSERT_COMMIT h (by rw [len_blk17]; rfl)
  have ⟨s18, h⟩ := slice_step IDX_REENTER_LLL h (by rw [len_blk18]; rfl)
  have ⟨s19, h⟩ := slice_step IDX_NO_IMPROVE h (by rw [len_blk19]; rfl)
  have ⟨s20, h⟩ := slice_step IDX_TOUR_END h (by rw [len_blk20]; rfl)
  have ⟨s21, h⟩ := slice_step IDX_EXIT h (by rw [len_blk21]; rfl)
  have ⟨s22, _⟩ := slice_step TOTAL_CODE_LEN h (by rw [len_blk22]; rfl)
  exact ⟨s00, s01, s02, s03, s04, s05, s06, s07, s08, s09, s10, s11,
         s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22⟩

/-! ## Transported Leaf Subroutines (Zero Edits to `CellImage64Leaves`) -/

theorem leaf_set_small_placed (cfg : BkzConfig) :
    ∀ j < 4, (bkzImage cfg).code[LEAF_SET_SMALL + j]? = CellSetSmall64.image.code[j]? := by
  intro j hj
  rw [(bkzImage_patched cfg).agree (LEAF_SET_SMALL + j) (by unfold LEAF_SET_SMALL; omega) (by unfold LEAF_SET_SMALL; omega)]
  exact CellImage64.cell_set_small_placed j hj

theorem leaf_set_small_return (cfg : BkzConfig) :
    ((bkzImage cfg).code[LEAF_SET_SMALL + 4]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)) := by
  rw [(bkzImage_patched cfg).agree (LEAF_SET_SMALL + 4) (by unfold LEAF_SET_SMALL; omega) (by unfold LEAF_SET_SMALL; omega)]
  exact CellImage64.cell_set_small_return

theorem leaf_output_placed (cfg : BkzConfig) :
    ∀ j < 11, (bkzImage cfg).code[LEAF_OUTPUT_WORD + j]? = Digit32OutputWord.image.code[j]? := by
  intro j hj
  rw [(bkzImage_patched cfg).agree (LEAF_OUTPUT_WORD + j) (by unfold LEAF_OUTPUT_WORD; omega) (by unfold LEAF_OUTPUT_WORD; omega)]
  exact CellImage64.digit32_output_placed j hj

theorem leaf_output_return (cfg : BkzConfig) :
    ((bkzImage cfg).code[LEAF_OUTPUT_WORD + 11]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)) := by
  rw [(bkzImage_patched cfg).agree (LEAF_OUTPUT_WORD + 11) (by unfold LEAF_OUTPUT_WORD; omega) (by unfold LEAF_OUTPUT_WORD; omega)]
  exact CellImage64.digit32_output_return

theorem leaf_copy_placed (cfg : BkzConfig) :
    Digit32CellCopy.Placed (bkzImage cfg) LEAF_COPY := by
  intro j hj
  rw [(bkzImage_patched cfg).agree (LEAF_COPY + j) (by unfold LEAF_COPY; omega) (by unfold LEAF_COPY; omega)]
  exact CellImage64.digit32_copy_placed j hj

theorem leaf_copy_return (cfg : BkzConfig) :
    ((bkzImage cfg).code[LEAF_COPY + 12]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)) := by
  rw [(bkzImage_patched cfg).agree (LEAF_COPY + 12) (by unfold LEAF_COPY; omega) (by unfold LEAF_COPY; omega)]
  exact CellImage64.digit32_copy_return

theorem leaf_mul_placed (cfg : BkzConfig) :
    ∀ j < 53, (bkzImage cfg).code[LEAF_MUL + j]? = Digit32FullMultiply.image.code[j]? := by
  intro j hj
  rw [(bkzImage_patched cfg).agree (LEAF_MUL + j) (by unfold LEAF_MUL; omega) (by unfold LEAF_MUL; omega)]
  exact CellImage64.digit32_mul_placed j hj

theorem leaf_mul_return (cfg : BkzConfig) :
    ((bkzImage cfg).code[LEAF_MUL + 53]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)) := by
  rw [(bkzImage_patched cfg).agree (LEAF_MUL + 53) (by unfold LEAF_MUL; omega) (by unfold LEAF_MUL; omega)]
  exact CellImage64.digit32_mul_return

theorem leaf_add_placed (cfg : BkzConfig) :
    Digit32SignedAdd.Placed (bkzImage cfg) LEAF_ADD := by
  intro j hj
  rw [(bkzImage_patched cfg).agree (LEAF_ADD + j) (by unfold LEAF_ADD; omega) (by unfold LEAF_ADD; omega)]
  exact CellImage64.digit32_add_placed j hj

theorem leaf_add_return (cfg : BkzConfig) :
    ((bkzImage cfg).code[LEAF_ADD + 121]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)) := by
  rw [(bkzImage_patched cfg).agree (LEAF_ADD + 121) (by unfold LEAF_ADD; omega) (by unfold LEAF_ADD; omega)]
  exact CellImage64.digit32_add_return

theorem leaf_floor_placed (cfg : BkzConfig) :
    Digit32FloorEntry.Placed (bkzImage cfg) LEAF_FLOOR := by
  intro j hj
  rw [(bkzImage_patched cfg).agree (LEAF_FLOOR + j) (by unfold LEAF_FLOOR; omega) (by unfold LEAF_FLOOR; omega)]
  exact CellImage64.digit32_floor_placed j hj

theorem leaf_floor_return (cfg : BkzConfig) :
    ((bkzImage cfg).code[LEAF_FLOOR + 251]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)) := by
  rw [(bkzImage_patched cfg).agree (LEAF_FLOOR + 251) (by unfold LEAF_FLOOR; omega) (by unfold LEAF_FLOOR; omega)]
  exact CellImage64.digit32_floor_return

theorem leaf_input_placed (cfg : BkzConfig) :
    ∀ j < 14, (bkzImage cfg).code[LEAF_INPUT_WORD + j]? = Digit32InputWord.image.code[j]? := by
  intro j hj
  rw [(bkzImage_patched cfg).agree (LEAF_INPUT_WORD + j) (by unfold LEAF_INPUT_WORD; omega) (by unfold LEAF_INPUT_WORD; omega)]
  exact CellImage64.digit32_input_placed j hj

theorem leaf_input_return (cfg : BkzConfig) :
    ((bkzImage cfg).code[LEAF_INPUT_WORD + 14]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)) := by
  rw [(bkzImage_patched cfg).agree (LEAF_INPUT_WORD + 14) (by unfold LEAF_INPUT_WORD; omega) (by unfold LEAF_INPUT_WORD; omega)]
  exact CellImage64.digit32_input_return

end HermiteSVP.Bkz.Program

#print axioms HermiteSVP.Bkz.Program.bkzImage_patched
#print axioms HermiteSVP.Bkz.Program.bkzImage_appended_at
#print axioms HermiteSVP.Bkz.Program.pcAt_add_jalOff
