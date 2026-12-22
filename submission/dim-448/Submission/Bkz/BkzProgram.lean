import Submission.Bkz.BkzEncode
import Submission.Bkz.BkzLayout
import Submission.Bkz.BkzW3Layout

/-!
# Constructive Parameterized BKZ RV64IM Program & Image (`ref-dim-512-99`)

Mirrors `generate_bkz_image(..., base_name="ref-dim-512-99", tighten_lll="none")`
in `gen_bkz_rv64_w2.py` instruction-for-instruction for any `cfg : BkzConfig`:
- Patches ONLY instruction `2989` (`ADDI x21, x0, 0` → `JAL x0, pcAt 3562`).
- Appends 24 fixed-length blocks totaling exactly `1836` instructions at `3562..5397`
  (using 7-insn 44-bit `loadConst7` for offsets and `<< 9` matrix pitch, including the
  embedded 15-insn 64-bit `Digit32InputWord` leaf at `5383..5397`)
  whose block/loop/jump indices are 100% invariant across all `(n, beta, tours)`.
- Proves `PatchedImage (bkzImage cfg)`, `bkzImage_appended_at`, all 24
  per-block decoded slice theorems, `pcAt_add_jalOff`, and leaf placements for all 7
  reused `CellImage64Leaves` subroutines plus the embedded 64-bit input-word leaf
  without ever unfolding `CellImage64.image.code`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

namespace HermiteSVP.Bkz.Program

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll ControlLoop64 CellLayout64
open HermiteSVP.Bkz.Encode HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Transport

/-! ## Fixed Instruction Indices (Config-Invariant Across All `cfg : BkzConfig`) -/

def BASE_CODE_LEN : Nat := 3562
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
def LEAF_INPUT_WORD : Nat := 5383

def IDX_ENTRY : Nat := 3562
def IDX_ENTRY_FIRST : Nat := 3580
def IDX_ENTRY_GUARD_K : Nat := 3585
def IDX_ENTRY_GUARDS : Nat := 3588
def IDX_POS_LOOP : Nat := 3604
def IDX_BLOCK_SETUP : Nat := 3608
def IDX_COMPUTE_WEIGHTS : Nat := 3621
def IDX_W_PREF_HEAD : Nat := 3633
def IDX_W_PREF_TAIL : Nat := 3687
def IDX_W_PREF_EXIT : Nat := 3691
def IDX_W_SUFF_HEAD : Nat := 3706
def IDX_W_SUFF_TAIL : Nat := 3824
def IDX_W_SUFF_EXIT : Nat := 3828
def IDX_BUDGET_INIT : Nat := 3828
def IDX_INIT_BZ_HEAD : Nat := 3925
def IDX_INIT_BZ_TAIL : Nat := 3941
def IDX_INIT_BZ_EXIT : Nat := 3945
def IDX_ENUM_INIT : Nat := 3955
def IDX_ENUM_ENTER : Nat := 3959
def IDX_ENUM_ENTER_ZIGZAG : Nat := 4009
def IDX_COMPUTE_CU_HEAD : Nat := 4042
def IDX_COMPUTE_CU_TAIL : Nat := 4175
def IDX_COMPUTE_CU_EXIT : Nat := 4179
def IDX_ENUM_CENTER : Nat := 4179
def IDX_ENUM_TEST_N : Nat := 4446
def IDX_ENUM_NEW_BEST : Nat := 4604
def IDX_COPY_BZ_HEAD : Nat := 4633
def IDX_COPY_BZ_TAIL : Nat := 4660
def IDX_COPY_BZ_EXIT : Nat := 4664
def IDX_ENUM_PRUNE : Nat := 4665
def IDX_ENUM_RESET_TOP_NZ : Nat := 4670
def IDX_ENUM_BACKTRACK : Nat := 4672
def IDX_ENUM_ADV_SYM : Nat := 4691
def IDX_ENUM_ADV_ZIGZAG : Nat := 4761
def IDX_ENUM_DONE : Nat := 4879
def IDX_INSERT_COPY_NEG : Nat := 4882
def IDX_IN_ROWS_HEAD : Nat := 4884
def IDX_IN_NEG_Z : Nat := 4905
def IDX_IN_COPY_COLS : Nat := 4907
def IDX_IN_COL_HEAD : Nat := 4909
def IDX_IN_COL_TAIL : Nat := 4964
def IDX_IN_COL_EXIT : Nat := 4968
def IDX_IN_ROWS_TAIL : Nat := 4968
def IDX_IN_ROWS_EXIT : Nat := 4972
def IDX_INSERT_EUCLID : Nat := 4972
def IDX_EU_OUTER_HEAD : Nat := 4977
def IDX_EU_WHILE : Nat := 4987
def IDX_EU_SWAP_HEAD : Nat := 5017
def IDX_EU_SWAP_TAIL : Nat := 5115
def IDX_EU_SWAP_EXIT : Nat := 5119
def IDX_EU_AXPY_HEAD : Nat := 5170
def IDX_EU_AXPY_TAIL : Nat := 5274
def IDX_EU_AXPY_EXIT : Nat := 5278
def IDX_EU_OUTER_TAIL : Nat := 5279
def IDX_EU_OUTER_EXIT : Nat := 5283
def IDX_INSERT_COMMIT : Nat := 5283
def IDX_COM_ROWS_HEAD : Nat := 5285
def IDX_COM_COLS_HEAD : Nat := 5291
def IDX_COM_COLS_TAIL : Nat := 5334
def IDX_COM_COLS_EXIT : Nat := 5338
def IDX_COM_ROWS_TAIL : Nat := 5338
def IDX_COM_ROWS_EXIT : Nat := 5342
def IDX_REENTER_LLL : Nat := 5342
def IDX_NO_IMPROVE : Nat := 5361
def IDX_TOUR_END : Nat := 5365
def IDX_EXIT : Nat := 5381
def IDX_LEAF_INPUT_WORD : Nat := 5383
def W2_STAGE1_BETA : Nat := 40
def W2_STAGE1_TOURS : Nat := 4

def IDX_W2_ENTRY : Nat := 5398
def IDX_W2_ENTRY_FIRST : Nat := 5413
def IDX_W2_OUTER_LOOP : Nat := 5445
def IDX_W2_STAGEB_SETUP : Nat := 5475
def IDX_W2_STAGEB_DIRECT : Nat := 5503
def IDX_W2_INNER_LOOP : Nat := 5508
def IDX_W2_INNER_RESUME : Nat := 5531
def IDX_W2_INNER_RESET : Nat := 5659
def IDX_W2_INNER_TOUR_END : Nat := 5672
def IDX_W2_TRIM_CHECK : Nat := 5693
def IDX_W2_STAGE2_LAUNCH : Nat := 5856
def IDX_W2_AFTER_INSERT : Nat := 5874
def IDX_W2_AFTER_INS_OUTER : Nat := 5947
def IDX_W2_AFTER_NOIMP : Nat := 5951
def IDX_W2_NOIMP_OUTER : Nat := 5967
def IDX_W2_OUTER_TOUR_END : Nat := 5971
def IDX_W2_OUTER_CHECK_DONE : Nat := 5994
def TOTAL_CODE_LEN : Nat := 6004

/-! ## Wave-3 Self-Dual BKZ & Dual-SVP Extension Blocks (`blk36..blk44`, `6004..8527`) -/

def IDX_W3_START : Nat := 6004
def IDX_W3_DUAL_PREP : Nat := 6004
def IDX_W3_DBS_U_HEAD : Nat := 6005
def IDX_W3_DBS_I_HEAD : Nat := 6052
def IDX_W3_DBS_T_HEAD : Nat := 6077
def IDX_W3_DBS_T_EXIT : Nat := 6182
def IDX_W3_DBS_I_EXIT : Nat := 6291
def IDX_W3_DBS_U_EXIT : Nat := 6295
def LEAF_DUAL_TOGGLE : Nat := 6297
def IDX_W3_TOG_R_HEAD : Nat := 6300
def IDX_W3_TOG_U_HEAD : Nat := 6305
def IDX_W3_TOG_U_EXIT : Nat := 6416
def IDX_W3_TOG_R_EXIT : Nat := 6420
def IDX_W3_TOG_D_HEAD : Nat := 6425
def IDX_W3_TOG_D_EXIT : Nat := 6522
def IDX_W3_DUAL_INSERT : Nat := 6524
def IDX_W3_DI_NEG_HEAD : Nat := 6525
def IDX_W3_DI_NCOL_HEAD : Nat := 6560
def IDX_W3_DI_NCOL_TAIL : Nat := 6594
def IDX_W3_DI_NCOL_EXIT : Nat := 6598
def IDX_W3_DI_STORE_POS : Nat := 6599
def IDX_W3_DI_NEG_TAIL : Nat := 6610
def IDX_W3_DI_NEG_EXIT : Nat := 6614
def IDX_W3_DI_WHILE : Nat := 6614
def IDX_W3_DI_INIT_01 : Nat := 6630
def IDX_W3_DI_SCAN_INIT : Nat := 6633
def IDX_W3_DI_SCAN_HEAD : Nat := 6635
def IDX_W3_DI_CHK_J : Nat := 6668
def IDX_W3_DI_SCAN_TAIL : Nat := 6683
def IDX_W3_DI_SCAN_EXIT : Nat := 6687
def IDX_W3_DI_AXPY_HEAD : Nat := 6735
def IDX_W3_DI_AXPY_EXIT : Nat := 6845
def IDX_W3_DI_SWAP_LAST : Nat := 6846
def IDX_W3_DI_SWP_HEAD : Nat := 6853
def IDX_W3_DI_SWP_EXIT : Nat := 6956
def IDX_W3_DI_DONE : Nat := 6956
def IDX_W3_ENUM_DONE : Nat := 6957
def IDX_W3_ED_RESTORE : Nat := 7149
def IDX_W3_ED_DISPATCH : Nat := 7161
def IDX_W3_ENTRY : Nat := 7176
def IDX_W3_W3_FIRST : Nat := 7191
def IDX_W3_OUTER_LOOP : Nat := 7225
def IDX_W3_W3_OUTER_STAGEB : Nat := 7251
def IDX_W3_W3_OUTER_LAUNCH : Nat := 7256
def IDX_W3_W3_OUTER_TOUR_END : Nat := 7262
def IDX_W3_W3_OUTER_CHK_DONE : Nat := 7285
def IDX_W3_LAUNCH_SUB : Nat := 7295
def IDX_W3_W3_LS_B1_OK : Nat := 7324
def IDX_W3_W3_LS_DIRECT : Nat := 7363
def IDX_W3_W3_LS_DO_ENUM : Nat := 7386
def IDX_W3_FRAME_START : Nat := 7389
def IDX_W3_FS_CUT_SLIDE : Nat := 7435
def IDX_W3_FS_CUT_DONE : Nat := 7436
def IDX_W3_FS_P0 : Nat := 7571
def IDX_W3_AFTER_INSERT : Nat := 7574
def IDX_W3_AI_OUTER : Nat := 7589
def IDX_W3_AFTER_NOIMP : Nat := 7593
def IDX_W3_AN_OUTER : Nat := 7606
def IDX_W3_SUB_RESUME : Nat := 7612
def IDX_W3_SR_CHECK_SP : Nat := 7628
def IDX_W3_FRAME_STEP : Nat := 7632
def IDX_W3_BW_CUT_SLIDE : Nat := 7681
def IDX_W3_BW_CUT_DONE : Nat := 7682
def IDX_W3_PH_0_DONE : Nat := 7902
def IDX_W3_PH_1_STEP : Nat := 7910
def IDX_W3_PH_1_LAUNCH : Nat := 7913
def IDX_W3_PH_1_SLIDE : Nat := 7928
def IDX_W3_PH_1_TO_2 : Nat := 7934
def IDX_W3_PH_2_STEP : Nat := 7938
def IDX_W3_PH_2_LAUNCH : Nat := 7941
def IDX_W3_PH_2_DO : Nat := 7946
def IDX_W3_PH_2_SLIDE : Nat := 7957
def IDX_W3_PH_2_TO_3 : Nat := 7963
def IDX_W3_PH_3_SLIDE : Nat := 7982
def IDX_W3_PH_4_TRIM : Nat := 7988
def IDX_W3_TRIM_DUAL_LOOP : Nat := 8019
def IDX_W3_TRIM_DUAL_POP0 : Nat := 8219
def IDX_W3_TRIM_DUAL_LAUNCH : Nat := 8229
def IDX_W3_TRIM_SLIDE_INIT : Nat := 8256
def IDX_W3_TRIM_SLIDE_LOOP : Nat := 8257
def IDX_W3_TRIM_SLIDE_POP0 : Nat := 8457
def IDX_W3_TRIM_SLIDE_LAUNCH : Nat := 8467
def IDX_W3_FS_AFTER_FINAL : Nat := 8494
def IDX_W3_FRAME_POP : Nat := 8531
def W3_TOTAL_CODE_LEN : Nat := 8545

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

/-- Always 5 instructions: loads `0 ≤ v < 2^33` into `rd` (used for `beta`, `tours`, and cell strides). -/
def loadConst5 (rd : Reg) (v : Nat) : List Instr :=
  [ .ADDI rd .x0 (BitVec.ofNat 12 (v / 4194304)),
    .SLLI rd rd 11#6,
    .ADDI rd rd (BitVec.ofNat 12 ((v / 2048) % 2048)),
    .SLLI rd rd 11#6,
    .ADDI rd rd (BitVec.ofNat 12 (v % 2048)) ]

/-- Always 7 instructions: loads `0 ≤ v < 2^44` into `rd` via four 11-bit positive chunks (`ref-dim-512-99`). -/
def loadConst7 (rd : Reg) (v : Nat) : List Instr :=
  [ .ADDI rd .x0 (BitVec.ofNat 12 (v / 8589934592)),
    .SLLI rd rd 11#6,
    .ADDI rd rd (BitVec.ofNat 12 ((v / 4194304) % 2048)),
    .SLLI rd rd 11#6,
    .ADDI rd rd (BitVec.ofNat 12 ((v / 2048) % 2048)),
    .SLLI rd rd 11#6,
    .ADDI rd rd (BitVec.ofNat 12 (v % 2048)) ]

/-- Always 15 instructions: `rd := x29 + base + 16 + stride * idxReg` (clobbers `x31`). -/
def loadCellPtrReg (rd idxReg : Reg) (base stride : Nat) : List Instr :=
  loadConst7 rd (base + 16) ++ loadConst5 .x31 stride ++
  [ .MUL .x31 idxReg .x31, .ADD .x31 .x29 .x31, .ADD rd rd .x31 ]

/-- Always 8 instructions: `rd := x29 + base + 16 + stride * idx`. -/
def loadCellPtrConst (rd : Reg) (base stride idx : Nat) : List Instr :=
  loadConst7 rd (base + 16 + stride * idx) ++ [ .ADD rd .x29 rd ]

/-- Always 10 instructions: `rd := x29 + base + 8 * idxReg` (clobbers `x31`). -/
def loadWordAddrReg (rd idxReg : Reg) (base : Nat) : List Instr :=
  loadConst7 rd base ++ [ .SLLI .x31 idxReg 3#6, .ADD .x31 .x29 .x31, .ADD rd rd .x31 ]

/-- Always 8 instructions: `rd := x29 + base + 8 * idx`. -/
def loadWordAddrConst (rd : Reg) (base idx : Nat) : List Instr :=
  loadConst7 rd (base + 8 * idx) ++ [ .ADD rd .x29 rd ]

/-- Always 2 instructions: `rd := (rowReg << 9) + colReg` (512-column pitch on `ref-dim-512-99`). -/
def matrixIdx (rd rowReg colReg : Reg) : List Instr :=
  [ .SLLI rd rowReg 10#6, .ADD rd rd colReg ]

/-- Always 18 instructions: signed int64 `valReg` → `bkzSmall[smallIdx]`. `JAL` at `cur + 17`. -/
def int64ToSmall (cfg : BkzConfig) (valReg : Reg) (smallIdx cur : Nat) : List Instr :=
  loadWordAddrConst .x18 (BkzWordKind.bkzScalarTmp.base cfg) 0 ++
  [ .SD .x18 valReg 0 ] ++
  loadCellPtrConst .x20 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) smallIdx ++
  [ .JAL .x1 (jalOff (cur + 17) LEAF_INPUT_WORD) ]

/-- Always 18 instructions: Digit32 cell at `x18` → signed int64 `rd`. `JAL` at `cur + 8`. -/
def cellX18ToInt64 (cfg : BkzConfig) (rd : Reg) (cur : Nat) : List Instr :=
  loadWordAddrConst .x20 (BkzWordKind.bkzScalarTmp.base cfg) 0 ++
  [ .JAL .x1 (jalOff (cur + 8) LEAF_OUTPUT_WORD) ] ++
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

/-- Exact 14-instruction 64-bit `Digit32InputWord` body (from `ref-dim-128.code[3493:3507]`). -/
def inputWord64Body : List Instr :=
  [ .LD .x10 .x18 0, .SRLI .x11 .x10 63#6, .SUB .x12 .x0 .x11,
    .XOR .x13 .x10 .x12, .SUB .x13 .x13 .x12,
    .SLLI .x14 .x13 32#6, .SRLI .x14 .x14 32#6, .SD .x20 .x14 0,
    .SRLI .x13 .x13 32#6, .SD .x20 .x13 8, .SLTU .x14 .x0 .x13,
    .ADDI .x14 .x14 1, .SD .x20 .x11 (-8), .SD .x20 .x14 (-16) ]

/-! ## Macro Length & Encodability Lemmas -/

@[simp] theorem len_loadConst5 (rd : Reg) (v : Nat) : (loadConst5 rd v).length = 5 := rfl
@[simp] theorem len_loadConst7 (rd : Reg) (v : Nat) : (loadConst7 rd v).length = 7 := rfl
@[simp] theorem len_loadCellPtrReg (rd idx : Reg) (b s : Nat) : (loadCellPtrReg rd idx b s).length = 15 := rfl
@[simp] theorem len_loadCellPtrConst (rd : Reg) (b s i : Nat) : (loadCellPtrConst rd b s i).length = 8 := rfl
@[simp] theorem len_loadWordAddrReg (rd idx : Reg) (b : Nat) : (loadWordAddrReg rd idx b).length = 10 := rfl
@[simp] theorem len_loadWordAddrConst (rd : Reg) (b i : Nat) : (loadWordAddrConst rd b i).length = 8 := rfl
@[simp] theorem len_matrixIdx (rd r c : Reg) : (matrixIdx rd r c).length = 2 := rfl
@[simp] theorem len_int64ToSmall (cfg : BkzConfig) (v : Reg) (i c : Nat) : (int64ToSmall cfg v i c).length = 18 := rfl
@[simp] theorem len_cellX18ToInt64 (cfg : BkzConfig) (rd : Reg) (c : Nat) : (cellX18ToInt64 cfg rd c).length = 18 := rfl
@[simp] theorem len_isNegativeX20 : isNegativeX20.length = 7 := rfl
@[simp] theorem len_isPositiveX20 : isPositiveX20.length = 8 := rfl
@[simp] theorem len_gateEq (r1 r2 : Reg) (c t : Nat) : (gateEq r1 r2 c t).length = 2 := rfl
@[simp] theorem len_gateNe (r1 r2 : Reg) (c t : Nat) : (gateNe r1 r2 c t).length = 2 := rfl
@[simp] theorem len_gateLtu (r1 r2 : Reg) (c t : Nat) : (gateLtu r1 r2 c t).length = 2 := rfl
@[simp] theorem len_loopHead (i b h e : Nat) : (loopHead i b h e).length = 4 := rfl
@[simp] theorem len_loopTail (i t h : Nat) : (loopTail i t h).length = 4 := rfl
@[simp] theorem len_inputWord64Body : inputWord64Body.length = 14 := rfl

private theorem enc_loadConst5 (rd : Reg) (v : Nat) : ∀ x ∈ loadConst5 rd v, Encodable x := by
  intro x hx; simp only [loadConst5, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> trivial

private theorem enc_loadConst7 (rd : Reg) (v : Nat) : ∀ x ∈ loadConst7 rd v, Encodable x := by
  intro x hx; simp only [loadConst7, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

private theorem enc_loadCellPtrReg (rd idx : Reg) (b s : Nat) : ∀ x ∈ loadCellPtrReg rd idx b s, Encodable x := by
  intro x hx; simp only [loadCellPtrReg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (h | h) | rfl | rfl | rfl
  · exact enc_loadConst7 _ _ x h
  · exact enc_loadConst5 _ _ x h
  · trivial
  · trivial
  · trivial

private theorem enc_loadCellPtrConst (rd : Reg) (b s i : Nat) : ∀ x ∈ loadCellPtrConst rd b s i, Encodable x := by
  intro x hx; simp only [loadCellPtrConst, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | rfl
  · exact enc_loadConst7 _ _ x h
  · trivial

private theorem enc_loadWordAddrReg (rd idx : Reg) (b : Nat) : ∀ x ∈ loadWordAddrReg rd idx b, Encodable x := by
  intro x hx; simp only [loadWordAddrReg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | rfl | rfl | rfl
  · exact enc_loadConst7 _ _ x h
  · trivial
  · trivial
  · trivial

private theorem enc_loadWordAddrConst (rd : Reg) (b i : Nat) : ∀ x ∈ loadWordAddrConst rd b i, Encodable x := by
  intro x hx; simp only [loadWordAddrConst, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | rfl
  · exact enc_loadConst7 _ _ x h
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

private theorem enc_inputWord64Body : ∀ x ∈ inputWord64Body, Encodable x := by
  intro x hx; simp only [inputWord64Body, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

/-- Fast linear-time list concatenation for multi-part instruction blocks (avoids `HAppend` elaboration blowup). -/
def seq (parts : List (List Instr)) : List Instr := parts.flatten

@[simp] theorem len_seq (ps : List (List Instr)) :
    (seq ps).length = (ps.map List.length).sum := List.length_flatten

theorem forall_mem_seq {P : Instr → Prop} {ps : List (List Instr)} :
    (∀ x ∈ seq ps, P x) ↔ ∀ p ∈ ps, ∀ x ∈ p, P x := by
  simp only [seq, List.mem_flatten, forall_exists_index, and_imp]
  exact ⟨fun h p hp x hx => h x p hp hx, fun h x p hp hx => h p hp x hx⟩

/-! ## The 24 Fixed-Offset BKZ Blocks (Exact Match to `gen_bkz_rv64_w2.py --base ref-dim-512-99 --tighten-lll none`) -/

/-- Block 0: `bkz_entry` trampoline (`3562..3603`, len 42): jumps to `IDX_W2_ENTRY`. -/
def blk00_entry (_cfg : BkzConfig) : List Instr :=
  [ .JAL .x0 (jalOff 3562 IDX_W2_ENTRY) ] ++ List.replicate 41 (.ADDI .x0 .x0 0)

/-- Block 1: `bkz_pos_loop` trampoline (`3604..3607`, len 4): jumps to `IDX_W2_OUTER_LOOP`. -/
def blk01_posLoop : List Instr :=
  [ .JAL .x0 (jalOff 3604 IDX_W2_OUTER_LOOP) ] ++ List.replicate 3 (.ADDI .x0 .x0 0)

/-- Block 2: `bkz_block_setup` NOP pad (`3608..3620`, len 13, unused). -/
def blk02_blockSetup (_cfg : BkzConfig) : List Instr :=
  List.replicate 13 (.ADDI .x0 .x0 0)

/-- Block 3: `bkz_compute_weights` (`3621..3827`, len 207). -/
def blk03_computeWeights (cfg : BkzConfig) : List Instr :=
  seq [
    loadCellPtrConst .x20 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg) 0,
    [ .ADDI .x10 .x0 1,
      .JAL .x1 (jalOff 3630 LEAF_SET_SMALL),
      .ADDI .x21 .x0 1,
      .SD .x29 .x21 (immediate SLOT_U) ],
    loopHead SLOT_U SLOT_S IDX_W_PREF_HEAD IDX_W_PREF_EXIT,
    [ .LD .x21 .x29 (immediate SLOT_U), .ADDI .x22 .x21 (-1) ],
    loadCellPtrReg .x18 .x22 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg),
    [ .LD .x23 .x29 (immediate SLOT_POS), .ADD .x22 .x23 .x22 ],
    loadCellPtrReg .x19 .x22 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrReg .x20 .x21 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg),
    [ .JAL .x1 (jalOff 3686 LEAF_MUL) ],
    loopTail SLOT_U IDX_W_PREF_TAIL IDX_W_PREF_HEAD,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .ADDI .x10 .x0 1,
      .JAL .x1 (jalOff 3700 LEAF_SET_SMALL),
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
    [ .JAL .x1 (jalOff 3744 LEAF_MUL) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 3761 LEAF_COPY),
      .LD .x21 .x29 (immediate SLOT_LIMIT),
      .ADDI .x21 .x21 (-1),
      .LD .x22 .x29 (immediate SLOT_R),
      .SUB .x21 .x21 .x22,
      .SD .x29 .x21 (immediate SLOT_TMP0) ],
    loadCellPtrReg .x18 .x21 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg),
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2,
    [ .JAL .x1 (jalOff 3798 LEAF_MUL) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 2,
    [ .LD .x21 .x29 (immediate SLOT_TMP0) ],
    loadCellPtrReg .x20 .x21 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg),
    [ .JAL .x1 (jalOff 3823 LEAF_COPY) ],
    loopTail SLOT_R IDX_W_SUFF_TAIL IDX_W_SUFF_HEAD
  ]

/-- Block 4: `bkz_budget_init` (`3828..3954`, len 127). -/
def blk04_budgetInit (cfg : BkzConfig) : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_POS), .ADDI .x21 .x21 1 ],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    [ .ADDI .x19 .x18 0 ],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 3854 LEAF_MUL) ],
    loadCellPtrConst .x18 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg) 0,
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [ .JAL .x1 (jalOff 3879 LEAF_MUL) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1,
    loadCellPtrConst .x19 Kind.constant.base Kind.constant.stride 1,
    loadCellPtrConst .x20 (BkzCellKind.bkzBudget.base cfg) (BkzCellKind.bkzBudget.stride cfg) 0,
    [ .JAL .x1 (jalOff 3904 LEAF_SUB),
      .LD .x21 .x29 (immediate SLOT_S) ],
    loadCellPtrReg .x20 .x21 (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg),
    [ .ADDI .x10 .x0 0,
      .JAL .x1 (jalOff 3922 LEAF_SET_SMALL),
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

/-- Block 5: `bkz_enum_init` (`3955..3958`, len 4). -/
def blk05_enumInit : List Instr :=
  [ .LD .x21 .x29 (immediate SLOT_S),
    .SD .x29 .x21 (immediate SLOT_TOP_NZ),
    .ADDI .x21 .x21 (-1),
    .SD .x29 .x21 (immediate SLOT_U) ]

/-- Block 6: `bkz_enum_enter` (`3959..4008`, len 50). -/
def blk06_enumEnter (cfg : BkzConfig) : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_TOP_NZ), .LD .x22 .x29 (immediate SLOT_S) ],
    gateEq .x21 .x22 3961 IDX_ENUM_ENTER_ZIGZAG,
    [ .LD .x21 .x29 (immediate SLOT_U) ],
    gateNe .x21 .x0 3964 IDX_ENUM_BACKTRACK,
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzZ.base cfg),
    [ .SD .x20 .x0 0 ],
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzMode.base cfg),
    [ .SD .x20 .x0 0 ],
    loadCellPtrReg .x20 .x21 (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg),
    [ .ADDI .x10 .x0 0,
      .JAL .x1 (jalOff 4004 LEAF_SET_SMALL),
      .LD .x21 .x29 (immediate SLOT_U),
      .ADDI .x21 .x21 (-1),
      .SD .x29 .x21 (immediate SLOT_U),
      .JAL .x0 (jalOff 4008 IDX_ENUM_ENTER) ]
  ]

/-- Block 7: `bkz_enum_enter_zigzag` (`4009..4178`, len 170). -/
def blk07_enumEnterZigzag (cfg : BkzConfig) : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_U) ],
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzMode.base cfg),
    [ .ADDI .x22 .x0 1, .SD .x20 .x22 0 ],
    loadCellPtrReg .x20 .x21 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg),
    [ .ADDI .x10 .x0 0,
      .JAL .x1 (jalOff 4038 LEAF_SET_SMALL),
      .LD .x21 .x29 (immediate SLOT_U),
      .ADDI .x21 .x21 1,
      .SD .x29 .x21 (immediate SLOT_R) ],
    loopHead SLOT_R SLOT_S IDX_COMPUTE_CU_HEAD IDX_COMPUTE_CU_EXIT,
    [ .LD .x21 .x29 (immediate SLOT_R) ],
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzZ.base cfg),
    [ .LD .x22 .x20 0 ],
    gateNe .x22 .x0 4058 IDX_COMPUTE_CU_TAIL,
    int64ToSmall cfg .x22 0 4060,
    loadCellPtrConst .x18 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0,
    [ .LD .x21 .x29 (immediate SLOT_POS),
      .LD .x22 .x29 (immediate SLOT_R),
      .ADD .x22 .x21 .x22,
      .LD .x23 .x29 (immediate SLOT_U),
      .ADD .x23 .x21 .x23 ],
    matrixIdx .x21 .x22 .x23,
    loadCellPtrReg .x19 .x21 Kind.nu.base Kind.nu.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 4116 LEAF_MUL),
      .LD .x21 .x29 (immediate SLOT_U) ],
    loadCellPtrReg .x18 .x21 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg),
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [ .JAL .x1 (jalOff 4149 LEAF_ADD) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1,
    [ .LD .x21 .x29 (immediate SLOT_U) ],
    loadCellPtrReg .x20 .x21 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg),
    [ .JAL .x1 (jalOff 4174 LEAF_COPY) ],
    loopTail SLOT_R IDX_COMPUTE_CU_TAIL IDX_COMPUTE_CU_HEAD
  ]

/-- Block 8: `bkz_enum_center` (`4179..4445`, len 267). -/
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
    [ .JAL .x1 (jalOff 4208 LEAF_ADD),
      .LD .x21 .x29 (immediate SLOT_TMP0) ],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [ .JAL .x1 (jalOff 4241 LEAF_SUB),
      .LD .x21 .x29 (immediate SLOT_TMP0) ],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    [ .ADDI .x19 .x18 0 ],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2,
    [ .JAL .x1 (jalOff 4267 LEAF_ADD) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1,
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 2,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 3,
    [ .ADDI .x17 .x29 512,
      .JAL .x1 (jalOff 4293 LEAF_FLOOR) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 3,
    cellX18ToInt64 cfg .x22 4302,
    [ .LD .x21 .x29 (immediate SLOT_U) ],
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzZ.base cfg),
    [ .SD .x20 .x22 0 ],
    loadWordAddrConst .x18 (BkzWordKind.bkzScalarTmp.base cfg) 0,
    loadCellPtrConst .x20 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0,
    [ .JAL .x1 (jalOff 4348 LEAF_INPUT_WORD) ],
    loadCellPtrConst .x18 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0,
    [ .LD .x21 .x29 (immediate SLOT_TMP0) ],
    loadCellPtrReg .x19 .x21 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 4381 LEAF_MUL) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0,
    [ .LD .x21 .x29 (immediate SLOT_U) ],
    loadCellPtrReg .x19 .x21 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg),
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [ .JAL .x1 (jalOff 4414 LEAF_ADD) ],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    isPositiveX20,
    [ .ADD .x2 .x2 .x2,
      .ADDI .x3 .x0 1,
      .SUB .x3 .x3 .x2,
      .LD .x21 .x29 (immediate SLOT_U) ],
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzStep.base cfg),
    [ .SD .x20 .x3 0 ]
  ]

/-- Block 9: `bkz_enum_test_N` (`4446..4603`, len 158). -/
def blk09_enumTestN (cfg : BkzConfig) : List Instr :=
  seq [
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1,
    [ .ADDI .x19 .x18 0 ],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2,
    [ .JAL .x1 (jalOff 4463 LEAF_MUL),
      .LD .x21 .x29 (immediate SLOT_U) ],
    loadCellPtrReg .x18 .x21 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg),
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 2,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 4496 LEAF_MUL),
      .LD .x21 .x29 (immediate SLOT_U),
      .ADDI .x21 .x21 1 ],
    loadCellPtrReg .x18 .x21 (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg),
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2,
    [ .JAL .x1 (jalOff 4530 LEAF_ADD) ],
    loadCellPtrConst .x18 (BkzCellKind.bkzBudget.base cfg) (BkzCellKind.bkzBudget.stride cfg) 0,
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 2,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 3,
    [ .JAL .x1 (jalOff 4555 LEAF_SUB) ],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 3,
    isNegativeX20,
    gateEq .x2 .x0 4571 IDX_ENUM_PRUNE,
    [ .LD .x21 .x29 (immediate SLOT_U) ],
    gateNe .x21 .x0 4574 IDX_ENUM_NEW_BEST,
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 2,
    loadCellPtrReg .x20 .x21 (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg),
    [ .JAL .x1 (jalOff 4599 LEAF_COPY),
      .LD .x21 .x29 (immediate SLOT_U),
      .ADDI .x21 .x21 (-1),
      .SD .x29 .x21 (immediate SLOT_U),
      .JAL .x0 (jalOff 4603 IDX_ENUM_ENTER) ]
  ]

/-- Block 10: `bkz_enum_new_best` (`4604..4664`, len 61). -/
def blk10_enumNewBest (cfg : BkzConfig) : List Instr :=
  seq [
    [ .ADDI .x21 .x0 1, .SD .x29 .x21 (immediate SLOT_FOUND) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 2,
    loadCellPtrConst .x19 Kind.constant.base Kind.constant.stride 1,
    loadCellPtrConst .x20 (BkzCellKind.bkzBudget.base cfg) (BkzCellKind.bkzBudget.stride cfg) 0,
    [ .JAL .x1 (jalOff 4630 LEAF_SUB),
      .ADDI .x21 .x0 0,
      .SD .x29 .x21 (immediate SLOT_R) ],
    loopHead SLOT_R SLOT_S IDX_COPY_BZ_HEAD IDX_COPY_BZ_EXIT,
    [ .LD .x21 .x29 (immediate SLOT_R) ],
    loadWordAddrReg .x18 .x21 (BkzWordKind.bkzZ.base cfg),
    [ .LD .x22 .x18 0 ],
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzBestZ.base cfg),
    [ .SD .x20 .x22 0 ],
    loopTail SLOT_R IDX_COPY_BZ_TAIL IDX_COPY_BZ_HEAD,
    [ .JAL .x0 (jalOff 4664 IDX_ENUM_BACKTRACK) ]
  ]

/-- Block 11: `bkz_enum_prune` (`4665..4671`, len 7). -/
def blk11_enumPrune : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_U), .LD .x22 .x29 (immediate SLOT_TOP_NZ) ],
    gateNe .x21 .x22 4667 IDX_ENUM_RESET_TOP_NZ,
    [ .JAL .x0 (jalOff 4669 IDX_ENUM_BACKTRACK),
      -- 4670: bkz_enum_reset_top_nz
      .LD .x23 .x29 (immediate SLOT_S),
      .SD .x29 .x23 (immediate SLOT_TOP_NZ) ]
  ]

/-- Block 12: `bkz_enum_backtrack` (`4672..4690`, len 19). -/
def blk12_enumBacktrack (cfg : BkzConfig) : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_U),
      .ADDI .x21 .x21 1,
      .SD .x29 .x21 (immediate SLOT_U),
      .LD .x22 .x29 (immediate SLOT_S) ],
    gateLtu .x21 .x22 4676 IDX_ENUM_DONE,
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzMode.base cfg),
    [ .LD .x23 .x20 0 ],
    gateEq .x23 .x0 4689 IDX_ENUM_ADV_ZIGZAG
  ]

/-- Block 13: `bkz_enum_adv_sym` (`4691..4760`, len 70). -/
def blk13_enumAdvSym (cfg : BkzConfig) : List Instr :=
  seq [
    [ .LD .x21 .x29 (immediate SLOT_U),
      .SD .x29 .x21 (immediate SLOT_TOP_NZ) ],
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzZ.base cfg),
    [ .LD .x22 .x20 0, .ADDI .x22 .x22 1, .SD .x20 .x22 0 ],
    int64ToSmall cfg .x22 0 4706,
    loadCellPtrConst .x18 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0,
    [ .LD .x21 .x29 (immediate SLOT_POS),
      .LD .x22 .x29 (immediate SLOT_U),
      .ADD .x21 .x21 .x22,
      .ADDI .x21 .x21 1 ],
    loadCellPtrReg .x19 .x21 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [ .JAL .x1 (jalOff 4759 LEAF_MUL),
      .JAL .x0 (jalOff 4760 IDX_ENUM_TEST_N) ]
  ]

/-- Block 14: `bkz_enum_adv_zigzag` (`4761..4878`, len 118). -/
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
    int64ToSmall cfg .x22 0 4791,
    loadCellPtrConst .x18 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0,
    [ .LD .x21 .x29 (immediate SLOT_POS),
      .LD .x22 .x29 (immediate SLOT_U),
      .ADD .x21 .x21 .x22,
      .ADDI .x21 .x21 1 ],
    loadCellPtrReg .x19 .x21 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 4844 LEAF_MUL) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0,
    [ .LD .x21 .x29 (immediate SLOT_U) ],
    loadCellPtrReg .x19 .x21 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg),
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [ .JAL .x1 (jalOff 4877 LEAF_ADD),
      .JAL .x0 (jalOff 4878 IDX_ENUM_TEST_N) ]
  ]

/-- Block 15: `bkz_enum_done` (`4879..4881`, len 3). -/
def blk15_enumDone (cfg : BkzConfig) : List Instr :=
  if cfg.w3Mode then
    [ .JAL .x0 (jalOff 4879 IDX_W3_ENUM_DONE) ] ++ List.replicate 2 (.ADDI .x0 .x0 0)
  else
    seq [
      [ .LD .x21 .x29 (immediate SLOT_FOUND) ],
      gateNe .x21 .x0 4880 IDX_NO_IMPROVE
    ]

/-- Block 16: `bkz_insert_copy_neg` (`4882..4971`, len 90). -/
def blk16_insertCopyNeg (cfg : BkzConfig) : List Instr :=
  seq [
    [ .ADDI .x21 .x0 0, .SD .x29 .x21 (immediate SLOT_U) ],
    loopHead SLOT_U SLOT_S IDX_IN_ROWS_HEAD IDX_IN_ROWS_EXIT,
    [ .LD .x21 .x29 (immediate SLOT_U) ],
    loadWordAddrReg .x20 .x21 (BkzWordKind.bkzBestZ.base cfg),
    [ .LD .x22 .x20 0,
      .SRLI .x23 .x22 63#6,
      .SD .x29 .x23 (immediate SLOT_TMP0) ],
    gateEq .x23 .x0 4902 IDX_IN_NEG_Z,
    [ .JAL .x0 (jalOff 4904 IDX_IN_COPY_COLS),
      -- 4905: bkz_insert_neg_z
      .SUB .x22 .x0 .x22,
      .SD .x20 .x22 0,
      -- 4907: bkz_insert_copy_cols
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
    [ .JAL .x1 (jalOff 4951 LEAF_COPY),
      .LD .x21 .x29 (immediate SLOT_TMP0) ],
    gateNe .x21 .x0 4953 IDX_IN_COL_TAIL,
    [ .LD .x3 .x20 (-16),
      .ADDI .x3 .x3 (-1),
      .LD .x4 .x20 0,
      .OR .x3 .x3 .x4 ],
    gateNe .x3 .x0 4959 IDX_IN_COL_TAIL,
    [ .LD .x2 .x20 (-8), .XORI .x2 .x2 1, .SD .x20 .x2 (-8) ],
    loopTail SLOT_R IDX_IN_COL_TAIL IDX_IN_COL_HEAD,
    loopTail SLOT_U IDX_IN_ROWS_TAIL IDX_IN_ROWS_HEAD
  ]

/-- Block 17: `bkz_insert_euclid` (`4972..5282`, len 311). -/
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
      -- 4987: bkz_euclid_while
      .LD .x21 .x29 (immediate SLOT_TMP0) ],
    loadWordAddrReg .x18 .x21 (BkzWordKind.bkzBestZ.base cfg),
    [ .LD .x23 .x18 0 ],
    gateNe .x23 .x0 4999 IDX_EU_OUTER_TAIL,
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
    [ .JAL .x1 (jalOff 5048 LEAF_COPY),
      .LD .x21 .x29 (immediate SLOT_TMP0),
      .LD .x23 .x29 (immediate SLOT_R) ],
    matrixIdx .x24 .x21 .x23,
    loadCellPtrReg .x18 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg),
    [ .LD .x21 .x29 (immediate SLOT_TMP1) ],
    matrixIdx .x24 .x21 .x23,
    loadCellPtrReg .x20 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg),
    [ .JAL .x1 (jalOff 5086 LEAF_COPY) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0,
    [ .LD .x21 .x29 (immediate SLOT_TMP0), .LD .x23 .x29 (immediate SLOT_R) ],
    matrixIdx .x24 .x21 .x23,
    loadCellPtrReg .x20 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg),
    [ .JAL .x1 (jalOff 5114 LEAF_COPY) ],
    loopTail SLOT_R IDX_EU_SWAP_TAIL IDX_EU_SWAP_HEAD,
    [ .LD .x21 .x29 (immediate SLOT_TMP0) ],
    loadWordAddrReg .x18 .x21 (BkzWordKind.bkzBestZ.base cfg),
    [ .LD .x24 .x18 0 ],
    gateNe .x24 .x0 5131 IDX_EU_OUTER_TAIL,
    [ .LD .x22 .x29 (immediate SLOT_TMP1) ],
    loadWordAddrReg .x19 .x22 (BkzWordKind.bkzBestZ.base cfg),
    [ .LD .x23 .x19 0,
      .DIVU .x25 .x24 .x23,
      .REMU .x26 .x24 .x23,
      .SD .x18 .x26 0 ],
    gateNe .x25 .x0 5148 IDX_EU_WHILE,
    int64ToSmall cfg .x25 0 5150,
    [ .ADDI .x21 .x0 0, .SD .x29 .x21 (immediate SLOT_R) ],
    loopHead SLOT_R SLOT_K IDX_EU_AXPY_HEAD IDX_EU_AXPY_EXIT,
    loadCellPtrConst .x18 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0,
    [ .LD .x21 .x29 (immediate SLOT_TMP0), .LD .x23 .x29 (immediate SLOT_R) ],
    matrixIdx .x24 .x21 .x23,
    loadCellPtrReg .x19 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg),
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 5209 LEAF_MUL),
      .LD .x21 .x29 (immediate SLOT_TMP1),
      .LD .x23 .x29 (immediate SLOT_R) ],
    matrixIdx .x24 .x21 .x23,
    loadCellPtrReg .x18 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg),
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [ .JAL .x1 (jalOff 5245 LEAF_ADD) ],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1,
    [ .LD .x21 .x29 (immediate SLOT_TMP1), .LD .x23 .x29 (immediate SLOT_R) ],
    matrixIdx .x24 .x21 .x23,
    loadCellPtrReg .x20 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg),
    [ .JAL .x1 (jalOff 5273 LEAF_COPY) ],
    loopTail SLOT_R IDX_EU_AXPY_TAIL IDX_EU_AXPY_HEAD,
    [ .JAL .x0 (jalOff 5278 IDX_EU_WHILE) ],
    loopTail SLOT_U IDX_EU_OUTER_TAIL IDX_EU_OUTER_HEAD
  ]

/-- Block 18: `bkz_insert_commit` (`5283..5341`, len 59). -/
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
    [ .JAL .x1 (jalOff 5333 LEAF_COPY) ],
    loopTail SLOT_R IDX_COM_COLS_TAIL IDX_COM_COLS_HEAD,
    loopTail SLOT_U IDX_COM_ROWS_TAIL IDX_COM_ROWS_HEAD
  ]

/-- Block 19: `bkz_reenter_lll` trampoline (`5342..5360`, len 19): jumps to `IDX_W2_AFTER_INSERT`. -/
def blk19_reenterLll (_cfg : BkzConfig) : List Instr :=
  [ .JAL .x0 (jalOff 5342 IDX_W2_AFTER_INSERT) ] ++ List.replicate 18 (.ADDI .x0 .x0 0)

/-- Block 20: `bkz_no_improve` trampoline (`5361..5364`, len 4): jumps to `IDX_W2_AFTER_NOIMP`. -/
def blk20_noImprove : List Instr :=
  [ .JAL .x0 (jalOff 5361 IDX_W2_AFTER_NOIMP) ] ++ List.replicate 3 (.ADDI .x0 .x0 0)

/-- Block 21: `bkz_tour_end` NOP pad (`5365..5380`, len 16, unused). -/
def blk21_tourEnd (_cfg : BkzConfig) : List Instr :=
  List.replicate 16 (.ADDI .x0 .x0 0)

/-- Block 22: `bkz_exit` (`5381..5382`, len 2). -/
def blk22_exit : List Instr :=
  [ .ADDI .x21 .x0 0, .JAL .x0 (jalOff 5382 RESUME_OUTPUT_IDX) ]

/-- Block 23: `bkz_leaf_input_word64` (`5383..5397`, len 15). -/
def blk23_leafInputWord64 : List Instr :=
  seq [ inputWord64Body, [ .JALR .x0 .x1 0 ] ]

/-! ## Wave-2B Global Progressive + Balanced-LLL Preconditioning Blocks (`blk24..blk35`, `5398..6003`) -/

/-- Block 24: `w2_entry` (`5398..5412`, len 15): dispatch `mode ∈ {0, 1, 2}`. -/
def blk24_w2Entry (cfg : BkzConfig) : List Instr :=
  if cfg.w3Mode then
    [ .JAL .x0 (jalOff 5398 IDX_W3_ENTRY) ] ++ List.replicate 14 (.ADDI .x0 .x0 0)
  else
    seq [
      loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
      [ .LD .x21 .x18 0 ],
      gateNe .x21 .x0 5407 IDX_W2_ENTRY_FIRST,
      [ .ADDI .x22 .x0 1 ],
      gateNe .x21 .x22 5410 IDX_W2_OUTER_LOOP,
      [ .JAL .x0 (jalOff 5412 IDX_W2_INNER_RESUME) ]
    ]

/-- Block 25: `w2_entry_first` (`5413..5444`, len 32): guards + init `persist[0..3]`. -/
def blk25_w2EntryFirst (cfg : BkzConfig) : List Instr :=
  seq [
    [ .ADDI .x21 .x0 1 ],
    gateLtu .x21 .x30 5414 IDX_EXIT,
    [ .ADDI .x21 .x0 1 ],
    loadConst5 .x22 cfg.beta,
    gateLtu .x21 .x22 5422 IDX_EXIT,
    loadConst5 .x22 cfg.tours,
    gateLtu .x0 .x22 5429 IDX_EXIT,
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .ADDI .x21 .x0 1,
      .SD .x18 .x21 0,
      .SD .x18 .x0 8,
      .SD .x18 .x0 16,
      .SD .x18 .x0 24,
      .JAL .x0 (jalOff 5444 IDX_W2_OUTER_LOOP) ]
  ]

/-- Block 26: `w2_outer_loop` (`5445..5474`, len 30): check `outerPos < k - 1`, Stage-A `BKZ-40` vs Stage-B dispatch. -/
def blk26_w2OuterLoop (cfg : BkzConfig) : List Instr :=
  seq [
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .LD .x21 .x18 16,
      .ADDI .x22 .x30 (-1) ],
    gateLtu .x21 .x22 5455 IDX_W2_OUTER_TOUR_END,
    [ .LD .x22 .x18 8 ],
    loadConst5 .x23 cfg.tours1,
    gateLtu .x22 .x23 5463 IDX_W2_STAGEB_SETUP,
    [ .ADDI .x24 .x0 40,
      .ADD .x22 .x21 .x24,
      .BLTU .x22 .x30 8,
      .ADDI .x22 .x30 0,
      .SD .x29 .x21 (immediate SLOT_POS),
      .SD .x29 .x22 (immediate SLOT_STOP),
      .SUB .x23 .x22 .x21,
      .SD .x29 .x23 (immediate SLOT_S),
      .SD .x29 .x0 (immediate SLOT_FOUND),
      .JAL .x0 (jalOff 5474 IDX_COMPUTE_WEIGHTS) ]
  ]

/-- Block 27: `w2_stageB_setup` (`5475..5507`, len 33): Stage-B direct (`s ≤ 40`) vs Balanced-LLL inner Stage-1 (`40 < s`). -/
def blk27_w2StageBSetup (cfg : BkzConfig) : List Instr :=
  seq [
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .LD .x21 .x18 16 ],
    loadConst5 .x24 cfg.beta,
    [ .ADD .x22 .x21 .x24,
      .BLTU .x22 .x30 8,
      .ADDI .x22 .x30 0,
      .SUB .x23 .x22 .x21,
      .ADDI .x24 .x0 40 ],
    gateLtu .x24 .x23 5494 IDX_W2_STAGEB_DIRECT,
    [ .ADDI .x24 .x0 2,
      .SD .x18 .x24 0,
      .SD .x18 .x22 32,
      .SD .x18 .x0 40,
      .SD .x18 .x21 48,
      .SD .x18 .x0 56,
      .JAL .x0 (jalOff 5502 IDX_W2_INNER_LOOP),
      -- 5503: IDX_W2_STAGEB_DIRECT
      .SD .x29 .x21 (immediate SLOT_POS),
      .SD .x29 .x22 (immediate SLOT_STOP),
      .SD .x29 .x23 (immediate SLOT_S),
      .SD .x29 .x0 (immediate SLOT_FOUND),
      .JAL .x0 (jalOff 5507 IDX_COMPUTE_WEIGHTS) ]
  ]

/-- Block 28: `w2_inner_loop` (`5508..5530`, len 23): inner Stage-1 `BKZ-40` on `[outerPos, activeM)`. -/
def blk28_w2InnerLoop (cfg : BkzConfig) : List Instr :=
  seq [
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .LD .x21 .x18 48,
      .LD .x23 .x18 32,
      .ADDI .x22 .x23 (-1) ],
    gateLtu .x21 .x22 5519 IDX_W2_INNER_TOUR_END,
    [ .ADDI .x24 .x0 40,
      .ADD .x22 .x21 .x24,
      .BLTU .x22 .x23 8,
      .ADDI .x22 .x23 0,
      .SD .x29 .x21 (immediate SLOT_POS),
      .SD .x29 .x22 (immediate SLOT_STOP),
      .SUB .x23 .x22 .x21,
      .SD .x29 .x23 (immediate SLOT_S),
      .SD .x29 .x0 (immediate SLOT_FOUND),
      .JAL .x0 (jalOff 5530 IDX_COMPUTE_WEIGHTS) ]
  ]

/-- Block 29: `w2_inner_resume` (`5531..5671`, len 141): dual boundary watch `(D[activeM], D[outerPos])` + reset or advance. -/
def blk29_w2InnerResume (cfg : BkzConfig) : List Instr :=
  seq [
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .LD .x21 .x18 32 ],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x19 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg) 0,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 5571 LEAF_SUB) ],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    isNegativeX20,
    gateEq .x2 .x0 5587 IDX_W2_INNER_RESET,
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .LD .x21 .x18 16 ],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x19 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg) 1,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 5629 LEAF_SUB) ],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    isNegativeX20,
    gateEq .x2 .x0 5645 IDX_W2_INNER_RESET,
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .LD .x21 .x18 48,
      .ADDI .x21 .x21 1,
      .SD .x18 .x21 48,
      .JAL .x0 (jalOff 5658 IDX_W2_INNER_LOOP) ],
    -- 5659: IDX_W2_INNER_RESET
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .LD .x21 .x18 16,
      .SD .x18 .x0 40,
      .SD .x18 .x21 48,
      .SD .x18 .x0 56,
      .JAL .x0 (jalOff 5671 IDX_W2_INNER_LOOP) ]
  ]

/-- Block 30: `w2_inner_tour_end` (`5672..5692`, len 21): advance inner Stage-1 tour (`T₁ = 4`) or go to tail-trim. -/
def blk30_w2InnerTourEnd (cfg : BkzConfig) : List Instr :=
  seq [
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .LD .x21 .x18 40,
      .ADDI .x21 .x21 1,
      .SD .x18 .x21 40,
      .LD .x22 .x18 56 ],
    gateNe .x22 .x0 5684 IDX_W2_TRIM_CHECK,
    [ .ADDI .x23 .x0 4 ],
    gateLtu .x21 .x23 5687 IDX_W2_TRIM_CHECK,
    [ .LD .x24 .x18 16,
      .SD .x18 .x24 48,
      .SD .x18 .x0 56,
      .JAL .x0 (jalOff 5692 IDX_W2_INNER_LOOP) ]
  ]

/-- Block 31: `w2_trim_check` (`5693..5855`, len 163): check `D[activeM]*D[outerPos] > D[activeM-1]*D[outerPos+1]`. -/
def blk31_w2TrimCheck (cfg : BkzConfig) : List Instr :=
  seq [
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .LD .x21 .x18 32,
      .LD .x22 .x18 16 ],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrReg .x19 .x22 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x20 (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg) 0,
    [ .JAL .x1 (jalOff 5741 LEAF_MUL) ],
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .LD .x21 .x18 32,
      .ADDI .x21 .x21 (-1),
      .LD .x22 .x18 16,
      .ADDI .x22 .x22 1 ],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrReg .x19 .x22 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x20 (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg) 1,
    [ .JAL .x1 (jalOff 5792 LEAF_MUL) ],
    loadCellPtrConst .x18 (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg) 0,
    loadCellPtrConst .x19 (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg) 1,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [ .JAL .x1 (jalOff 5817 LEAF_SUB) ],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    isPositiveX20,
    gateNe .x2 .x0 5834 IDX_W2_STAGE2_LAUNCH,
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .LD .x21 .x18 32,
      .ADDI .x21 .x21 (-1),
      .SD .x18 .x21 32,
      .LD .x22 .x18 16,
      .SUB .x23 .x21 .x22,
      .ADDI .x24 .x0 40 ],
    gateLtu .x24 .x23 5850 IDX_W2_STAGE2_LAUNCH,
    [ .SD .x18 .x0 40,
      .SD .x18 .x22 48,
      .SD .x18 .x0 56,
      .JAL .x0 (jalOff 5855 IDX_W2_INNER_LOOP) ]
  ]

/-- Block 32: `w2_stage2_launch` (`5856..5873`, len 18): launch Stage-2 exact SVP on `[outerPos, activeM)` with `mode := 1`. -/
def blk32_w2Stage2Launch (cfg : BkzConfig) : List Instr :=
  seq [
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .ADDI .x24 .x0 1,
      .SD .x18 .x24 0,
      .LD .x21 .x18 16,
      .LD .x22 .x18 32,
      .SD .x29 .x21 (immediate SLOT_POS),
      .SD .x29 .x22 (immediate SLOT_STOP),
      .SUB .x23 .x22 .x21,
      .SD .x29 .x23 (immediate SLOT_S),
      .SD .x29 .x0 (immediate SLOT_FOUND),
      .JAL .x0 (jalOff 5873 IDX_COMPUTE_WEIGHTS) ]
  ]

/-- Block 33: `w2_after_insert` (`5874..5950`, len 77): post-insertion `mode ∈ {1, 2}` + snapshot `(D[activeM], D[outerPos])` + LLL re-entry. -/
def blk33_w2AfterInsert (cfg : BkzConfig) : List Instr :=
  if cfg.w3Mode then
    [ .JAL .x0 (jalOff 5874 IDX_W3_AFTER_INSERT) ] ++ List.replicate 76 (.ADDI .x0 .x0 0)
  else seq [
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .ADDI .x21 .x0 1,
      .SD .x18 .x21 24,
      .LD .x22 .x18 0 ],
    gateNe .x22 .x21 5885 IDX_W2_AFTER_INS_OUTER,
    [ .SD .x18 .x21 56,
      .LD .x23 .x18 32 ],
    loadCellPtrReg .x18 .x23 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x20 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg) 0,
    [ .JAL .x1 (jalOff 5912 LEAF_COPY) ],
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .LD .x23 .x18 16 ],
    loadCellPtrReg .x18 .x23 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x20 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg) 1,
    [ .JAL .x1 (jalOff 5945 LEAF_COPY),
      .JAL .x0 (jalOff 5946 REENTRY_INIT_IDX),
      -- 5947: IDX_W2_AFTER_INS_OUTER
      .LD .x22 .x18 16,
      .ADDI .x22 .x22 1,
      .SD .x18 .x22 16,
      .JAL .x0 (jalOff 5950 REENTRY_INIT_IDX) ]
  ]

/-- Block 34: `w2_after_noimp` (`5951..5970`, len 20): post-no-improve `mode ∈ {1, 2}` dispatch. -/
def blk34_w2AfterNoImp (cfg : BkzConfig) : List Instr :=
  if cfg.w3Mode then
    [ .JAL .x0 (jalOff 5951 IDX_W3_AFTER_NOIMP) ] ++ List.replicate 19 (.ADDI .x0 .x0 0)
  else seq [
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .LD .x21 .x18 0,
      .ADDI .x22 .x0 1 ],
    gateNe .x21 .x22 5961 IDX_W2_NOIMP_OUTER,
    [ .LD .x23 .x18 48,
      .ADDI .x23 .x23 1,
      .SD .x18 .x23 48,
      .JAL .x0 (jalOff 5966 IDX_W2_INNER_LOOP),
      -- 5967: IDX_W2_NOIMP_OUTER
      .LD .x23 .x18 16,
      .ADDI .x23 .x23 1,
      .SD .x18 .x23 16,
      .JAL .x0 (jalOff 5970 IDX_W2_OUTER_LOOP) ]
  ]

/-- Block 35: `w2_outer_tour_end` (`5971..6003`, len 33): advance outer tour + progressive Stage-A -> Stage-B fast-forward or exit. -/
def blk35_w2OuterTourEnd (cfg : BkzConfig) : List Instr :=
  seq [
    loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0,
    [ .LD .x21 .x18 8,
      .ADDI .x21 .x21 1,
      .SD .x18 .x21 8,
      .LD .x22 .x18 24 ],
    gateEq .x22 .x0 5983 IDX_W2_OUTER_CHECK_DONE,
    loadConst5 .x23 (cfg.tours1 + 1),
    gateLtu .x21 .x23 5990 IDX_EXIT,
    [ .ADDI .x21 .x23 (-1),
      .SD .x18 .x21 8 ],
    -- 5994: IDX_W2_OUTER_CHECK_DONE
    loadConst5 .x22 cfg.tours,
    gateLtu .x21 .x22 5999 IDX_EXIT,
    [ .SD .x18 .x0 16,
      .SD .x18 .x0 24,
      .JAL .x0 (jalOff 6003 IDX_W2_OUTER_LOOP) ]
  ]

/-! ## Exact Block Lengths, Full Appended List & Patched Image -/

local macro "solve_len" : tactic => `(tactic| (
  simp only [len_seq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    len_loadConst5, len_loadConst7, len_loadCellPtrReg, len_loadCellPtrConst, len_loadWordAddrReg,
    len_loadWordAddrConst, len_matrixIdx, len_int64ToSmall, len_cellX18ToInt64,
    len_isNegativeX20, len_isPositiveX20, len_gateEq, len_gateNe, len_gateLtu,
    len_loopHead, len_loopTail, len_inputWord64Body]; try rfl))

@[simp] theorem len_blk00 (cfg : BkzConfig) : (blk00_entry cfg).length = 42 := by unfold blk00_entry; solve_len
@[simp] theorem len_blk01 : blk01_posLoop.length = 4 := by unfold blk01_posLoop; solve_len
@[simp] theorem len_blk02 (cfg : BkzConfig) : (blk02_blockSetup cfg).length = 13 := by unfold blk02_blockSetup; solve_len
@[simp] theorem len_blk03 (cfg : BkzConfig) : (blk03_computeWeights cfg).length = 207 := by unfold blk03_computeWeights; solve_len
@[simp] theorem len_blk04 (cfg : BkzConfig) : (blk04_budgetInit cfg).length = 127 := by unfold blk04_budgetInit; solve_len
@[simp] theorem len_blk05 : blk05_enumInit.length = 4 := by unfold blk05_enumInit; solve_len
@[simp] theorem len_blk06 (cfg : BkzConfig) : (blk06_enumEnter cfg).length = 50 := by unfold blk06_enumEnter; solve_len
@[simp] theorem len_blk07 (cfg : BkzConfig) : (blk07_enumEnterZigzag cfg).length = 170 := by unfold blk07_enumEnterZigzag; solve_len
@[simp] theorem len_blk08 (cfg : BkzConfig) : (blk08_enumCenter cfg).length = 267 := by unfold blk08_enumCenter; solve_len
@[simp] theorem len_blk09 (cfg : BkzConfig) : (blk09_enumTestN cfg).length = 158 := by unfold blk09_enumTestN; solve_len
@[simp] theorem len_blk10 (cfg : BkzConfig) : (blk10_enumNewBest cfg).length = 61 := by unfold blk10_enumNewBest; solve_len
@[simp] theorem len_blk11 : blk11_enumPrune.length = 7 := by unfold blk11_enumPrune; solve_len
@[simp] theorem len_blk12 (cfg : BkzConfig) : (blk12_enumBacktrack cfg).length = 19 := by unfold blk12_enumBacktrack; solve_len
@[simp] theorem len_blk13 (cfg : BkzConfig) : (blk13_enumAdvSym cfg).length = 70 := by unfold blk13_enumAdvSym; solve_len
@[simp] theorem len_blk14 (cfg : BkzConfig) : (blk14_enumAdvZigzag cfg).length = 118 := by unfold blk14_enumAdvZigzag; solve_len
@[simp] theorem len_blk15 (cfg : BkzConfig) : (blk15_enumDone cfg).length = 3 := by unfold blk15_enumDone; split <;> solve_len
@[simp] theorem len_blk16 (cfg : BkzConfig) : (blk16_insertCopyNeg cfg).length = 90 := by unfold blk16_insertCopyNeg; solve_len
@[simp] theorem len_blk17 (cfg : BkzConfig) : (blk17_insertEuclid cfg).length = 311 := by unfold blk17_insertEuclid; solve_len
@[simp] theorem len_blk18 (cfg : BkzConfig) : (blk18_insertCommit cfg).length = 59 := by unfold blk18_insertCommit; solve_len
@[simp] theorem len_blk19 (cfg : BkzConfig) : (blk19_reenterLll cfg).length = 19 := by unfold blk19_reenterLll; solve_len
@[simp] theorem len_blk20 : blk20_noImprove.length = 4 := by unfold blk20_noImprove; solve_len
@[simp] theorem len_blk21 (cfg : BkzConfig) : (blk21_tourEnd cfg).length = 16 := by unfold blk21_tourEnd; solve_len
@[simp] theorem len_blk22 : blk22_exit.length = 2 := by unfold blk22_exit; solve_len
@[simp] theorem len_blk23 : blk23_leafInputWord64.length = 15 := by unfold blk23_leafInputWord64; solve_len
@[simp] theorem len_blk24 (cfg : BkzConfig) : (blk24_w2Entry cfg).length = 15 := by unfold blk24_w2Entry; split <;> solve_len
@[simp] theorem len_blk25 (cfg : BkzConfig) : (blk25_w2EntryFirst cfg).length = 32 := by unfold blk25_w2EntryFirst; solve_len
@[simp] theorem len_blk26 (cfg : BkzConfig) : (blk26_w2OuterLoop cfg).length = 30 := by unfold blk26_w2OuterLoop; solve_len
@[simp] theorem len_blk27 (cfg : BkzConfig) : (blk27_w2StageBSetup cfg).length = 33 := by unfold blk27_w2StageBSetup; solve_len
@[simp] theorem len_blk28 (cfg : BkzConfig) : (blk28_w2InnerLoop cfg).length = 23 := by unfold blk28_w2InnerLoop; solve_len
@[simp] theorem len_blk29 (cfg : BkzConfig) : (blk29_w2InnerResume cfg).length = 141 := by unfold blk29_w2InnerResume; solve_len
@[simp] theorem len_blk30 (cfg : BkzConfig) : (blk30_w2InnerTourEnd cfg).length = 21 := by unfold blk30_w2InnerTourEnd; solve_len
@[simp] theorem len_blk31 (cfg : BkzConfig) : (blk31_w2TrimCheck cfg).length = 163 := by unfold blk31_w2TrimCheck; solve_len
@[simp] theorem len_blk32 (cfg : BkzConfig) : (blk32_w2Stage2Launch cfg).length = 18 := by unfold blk32_w2Stage2Launch; solve_len
@[simp] theorem len_blk33 (cfg : BkzConfig) : (blk33_w2AfterInsert cfg).length = 77 := by unfold blk33_w2AfterInsert; split <;> solve_len
@[simp] theorem len_blk34 (cfg : BkzConfig) : (blk34_w2AfterNoImp cfg).length = 20 := by unfold blk34_w2AfterNoImp; split <;> solve_len
@[simp] theorem len_blk35 (cfg : BkzConfig) : (blk35_w2OuterTourEnd cfg).length = 33 := by unfold blk35_w2OuterTourEnd; solve_len

/-- Wave-3 block `blk36_dualBackSub` (`6004..6296`, len 293). -/
def blk36_dualBackSub (cfg : BkzConfig) : List Instr :=
  seq [
    [.SD .x29 .x0 432, .LD .x21 .x29 432, .LD .x22 .x29 408, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6008 IDX_W3_DBS_U_EXIT), .LD .x21 .x29 392, .LD .x22 .x29 432, .ADD .x21 .x21 .x22],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    [.LD .x22 .x29 432],
    loadConst5 .x31 (dualNuDim cfg),
    [.MUL .x31 .x22 .x31, .ADD .x24 .x31 .x22],
    loadCellPtrReg .x20 .x24 (W3CellKind.w3DualNu.base cfg) (W3CellKind.w3DualNu.stride cfg),
    [.JAL .x1 (jalOff 6050 LEAF_COPY), .SD .x29 .x0 496, .LD .x21 .x29 496, .LD .x22 .x29 432, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6055 IDX_W3_DBS_I_EXIT), .LD .x21 .x29 432, .LD .x22 .x29 496, .ADDI .x21 .x21 (-1), .SUB .x21 .x21 .x22, .SD .x29 .x21 464],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [.ADDI .x10 .x0 0, .JAL .x1 (jalOff 6070 LEAF_SET_SMALL), .LD .x21 .x29 464, .ADDI .x21 .x21 1, .SD .x29 .x21 440, .LD .x22 .x29 432, .ADDI .x22 .x22 1, .SD .x29 .x22 456, .LD .x21 .x29 440, .LD .x22 .x29 456, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6080 IDX_W3_DBS_T_EXIT), .LD .x21 .x29 432, .LD .x22 .x29 440],
    loadConst5 .x31 (dualNuDim cfg),
    [.MUL .x31 .x21 .x31, .ADD .x24 .x31 .x22],
    loadCellPtrReg .x18 .x24 (W3CellKind.w3DualNu.base cfg) (W3CellKind.w3DualNu.stride cfg),
    [.LD .x21 .x29 392, .LD .x22 .x29 440, .ADD .x22 .x21 .x22, .LD .x23 .x29 464, .ADD .x23 .x21 .x23],
    matrixIdx .x24 .x22 .x23,
    loadCellPtrReg .x19 .x24 Kind.nu.base Kind.nu.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [.JAL .x1 (jalOff 6135 LEAF_MUL)],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 1,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2,
    [.JAL .x1 (jalOff 6160 LEAF_ADD)],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 2,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [.JAL .x1 (jalOff 6177 LEAF_COPY), .LD .x21 .x29 440, .ADDI .x21 .x21 1, .SD .x29 .x21 440, .JAL .x0 (jalOff 6181 IDX_W3_DBS_T_HEAD)],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [.ADDI .x10 .x0 0, .JAL .x1 (jalOff 6191 LEAF_SET_SMALL)],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1,
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2,
    [.JAL .x1 (jalOff 6216 LEAF_SUB)],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 2,
    [.LD .x21 .x29 392, .LD .x22 .x29 464, .ADD .x21 .x21 .x22, .ADDI .x21 .x21 1],
    loadCellPtrReg .x19 .x21 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 3,
    [.ADDI .x17 .x29 512, .JAL .x1 (jalOff 6253 LEAF_FLOOR)],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 3,
    [.LD .x21 .x29 432, .LD .x22 .x29 464],
    loadConst5 .x31 (dualNuDim cfg),
    [.MUL .x31 .x21 .x31, .ADD .x24 .x31 .x22],
    loadCellPtrReg .x20 .x24 (W3CellKind.w3DualNu.base cfg) (W3CellKind.w3DualNu.stride cfg),
    [.JAL .x1 (jalOff 6286 LEAF_COPY), .LD .x21 .x29 496, .ADDI .x21 .x21 1, .SD .x29 .x21 496, .JAL .x0 (jalOff 6290 IDX_W3_DBS_I_HEAD), .LD .x21 .x29 432, .ADDI .x21 .x21 1, .SD .x29 .x21 432, .JAL .x0 (jalOff 6294 IDX_W3_DBS_U_HEAD), .JAL .x1 (jalOff 6295 LEAF_DUAL_TOGGLE), .JAL .x0 (jalOff 6296 IDX_COMPUTE_WEIGHTS)]
  ]

@[simp] theorem len_blk36_dualBackSub (cfg : BkzConfig) : (blk36_dualBackSub cfg).length = 293 := by unfold blk36_dualBackSub; solve_len

/-- Wave-3 block `blk37_leafDualToggle` (`6297..6523`, len 227). -/
def blk37_leafDualToggle (cfg : BkzConfig) : List Instr :=
  seq [
    [.SD .x29 .x1 488, .ADDI .x21 .x0 1, .SD .x29 .x21 440, .LD .x21 .x29 440, .LD .x22 .x29 408, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6303 IDX_W3_TOG_R_EXIT), .SD .x29 .x0 432, .LD .x21 .x29 432, .LD .x22 .x29 440, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6308 IDX_W3_TOG_U_EXIT), .LD .x21 .x29 392, .LD .x22 .x29 440, .ADD .x22 .x21 .x22, .LD .x23 .x29 432, .ADD .x23 .x21 .x23],
    matrixIdx .x24 .x22 .x23,
    [.SD .x29 .x24 464],
    loadCellPtrReg .x18 .x24 Kind.nu.base Kind.nu.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [.JAL .x1 (jalOff 6340 LEAF_COPY), .LD .x21 .x29 408, .ADDI .x21 .x21 (-1), .LD .x22 .x29 432, .SUB .x22 .x21 .x22, .LD .x23 .x29 440, .SUB .x23 .x21 .x23],
    loadConst5 .x31 (dualNuDim cfg),
    [.MUL .x31 .x22 .x31, .ADD .x24 .x31 .x23, .SD .x29 .x24 472],
    loadCellPtrReg .x18 .x24 (W3CellKind.w3DualNu.base cfg) (W3CellKind.w3DualNu.stride cfg),
    [.LD .x24 .x29 464],
    loadCellPtrReg .x20 .x24 Kind.nu.base Kind.nu.stride,
    [.JAL .x1 (jalOff 6386 LEAF_COPY)],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0,
    [.LD .x24 .x29 472],
    loadCellPtrReg .x20 .x24 (W3CellKind.w3DualNu.base cfg) (W3CellKind.w3DualNu.stride cfg),
    [.JAL .x1 (jalOff 6411 LEAF_COPY), .LD .x21 .x29 432, .ADDI .x21 .x21 1, .SD .x29 .x21 432, .JAL .x0 (jalOff 6415 IDX_W3_TOG_U_HEAD), .LD .x21 .x29 440, .ADDI .x21 .x21 1, .SD .x29 .x21 440, .JAL .x0 (jalOff 6419 IDX_W3_TOG_R_HEAD), .LD .x21 .x29 408, .ADDI .x21 .x21 1, .SRLI .x21 .x21 1#6, .SD .x29 .x21 456, .SD .x29 .x0 432, .LD .x21 .x29 432, .LD .x22 .x29 456, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6428 IDX_W3_TOG_D_EXIT), .LD .x21 .x29 392, .LD .x22 .x29 432, .ADD .x21 .x21 .x22, .SD .x29 .x21 464, .LD .x23 .x29 400, .SUB .x23 .x23 .x22, .SD .x29 .x23 472],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [.JAL .x1 (jalOff 6459 LEAF_COPY), .LD .x23 .x29 472],
    loadCellPtrReg .x18 .x23 Kind.determinant.base Kind.determinant.stride,
    [.LD .x21 .x29 464],
    loadCellPtrReg .x20 .x21 Kind.determinant.base Kind.determinant.stride,
    [.JAL .x1 (jalOff 6492 LEAF_COPY)],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0,
    [.LD .x23 .x29 472],
    loadCellPtrReg .x20 .x23 Kind.determinant.base Kind.determinant.stride,
    [.JAL .x1 (jalOff 6517 LEAF_COPY), .LD .x21 .x29 432, .ADDI .x21 .x21 1, .SD .x29 .x21 432, .JAL .x0 (jalOff 6521 IDX_W3_TOG_D_HEAD), .LD .x1 .x29 488, .JALR .x0 .x1 0]
  ]

@[simp] theorem len_blk37_leafDualToggle (cfg : BkzConfig) : (blk37_leafDualToggle cfg).length = 227 := by unfold blk37_leafDualToggle; solve_len

/-- Wave-3 block `blk38_dualInsert` (`6524..6956`, len 433). -/
def blk38_dualInsert (cfg : BkzConfig) : List Instr :=
  seq [
    [.SD .x29 .x0 432, .LD .x21 .x29 432, .LD .x22 .x29 408, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6528 IDX_W3_DI_NEG_EXIT), .LD .x21 .x29 408, .ADDI .x21 .x21 (-1), .LD .x22 .x29 432, .SUB .x21 .x21 .x22],
    loadWordAddrReg .x18 .x21 (BkzWordKind.bkzBestZ.base cfg),
    [.LD .x23 .x18 0, .SRLI .x24 .x23 63#6, .BNE .x24 .x0 8, .JAL .x0 (jalOff 6546 IDX_W3_DI_STORE_POS), .SUB .x23 .x0 .x23],
    loadWordAddrReg .x19 .x22 (W3WordKind.w3DualY.base cfg),
    [.SD .x19 .x23 0, .SD .x29 .x0 440, .LD .x21 .x29 440, .LD .x22 .x29 16, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6563 IDX_W3_DI_NCOL_EXIT), .LD .x21 .x29 392, .LD .x22 .x29 432, .ADD .x21 .x21 .x22, .LD .x23 .x29 440],
    matrixIdx .x24 .x21 .x23,
    loadCellPtrReg .x20 .x24 Kind.basis.base Kind.basis.stride,
    [.LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0, .OR .x3 .x3 .x4, .BNE .x3 .x0 8, .JAL .x0 (jalOff 6590 IDX_W3_DI_NCOL_TAIL), .LD .x2 .x20 (-8), .XORI .x2 .x2 1, .SD .x20 .x2 (-8), .LD .x21 .x29 440, .ADDI .x21 .x21 1, .SD .x29 .x21 440, .JAL .x0 (jalOff 6597 IDX_W3_DI_NCOL_HEAD), .JAL .x0 (jalOff 6598 IDX_W3_DI_NEG_TAIL)],
    loadWordAddrReg .x19 .x22 (W3WordKind.w3DualY.base cfg),
    [.SD .x19 .x23 0, .LD .x21 .x29 432, .ADDI .x21 .x21 1, .SD .x29 .x21 432, .JAL .x0 (jalOff 6613 IDX_W3_DI_NEG_HEAD)],
    loadWordAddrConst .x18 (W3WordKind.w3DualY.base cfg) 0,
    [.LD .x21 .x18 0, .LD .x22 .x18 8, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6625 IDX_W3_DI_INIT_01), .ADDI .x23 .x0 1, .SD .x29 .x23 496, .SD .x29 .x0 504, .JAL .x0 (jalOff 6629 IDX_W3_DI_SCAN_INIT), .SD .x29 .x0 496, .ADDI .x23 .x0 1, .SD .x29 .x23 504, .ADDI .x21 .x0 2, .SD .x29 .x21 432, .LD .x21 .x29 432, .LD .x22 .x29 408, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6638 IDX_W3_DI_SCAN_EXIT), .LD .x21 .x29 432],
    loadWordAddrReg .x18 .x21 (W3WordKind.w3DualY.base cfg),
    [.LD .x22 .x18 0, .LD .x23 .x29 496],
    loadWordAddrReg .x19 .x23 (W3WordKind.w3DualY.base cfg),
    [.LD .x24 .x19 0, .BLTU .x24 .x22 8, .JAL .x0 (jalOff 6664 IDX_W3_DI_CHK_J), .SD .x29 .x23 504, .SD .x29 .x21 496, .JAL .x0 (jalOff 6667 IDX_W3_DI_SCAN_TAIL), .LD .x23 .x29 504],
    loadWordAddrReg .x19 .x23 (W3WordKind.w3DualY.base cfg),
    [.LD .x24 .x19 0, .BLTU .x24 .x22 8, .JAL .x0 (jalOff 6681 IDX_W3_DI_SCAN_TAIL), .SD .x29 .x21 504, .LD .x21 .x29 432, .ADDI .x21 .x21 1, .SD .x29 .x21 432, .JAL .x0 (jalOff 6686 IDX_W3_DI_SCAN_HEAD), .LD .x22 .x29 504],
    loadWordAddrReg .x19 .x22 (W3WordKind.w3DualY.base cfg),
    [.LD .x24 .x19 0, .BNE .x24 .x0 8, .JAL .x0 (jalOff 6700 IDX_W3_DI_SWAP_LAST), .LD .x21 .x29 496],
    loadWordAddrReg .x18 .x21 (W3WordKind.w3DualY.base cfg),
    [.LD .x23 .x18 0, .DIVU .x25 .x23 .x24, .REMU .x26 .x23 .x24, .SD .x18 .x26 0],
    loadWordAddrConst .x18 (BkzWordKind.bkzScalarTmp.base cfg) 0,
    [.SD .x18 .x25 0],
    loadCellPtrConst .x20 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0,
    [.JAL .x1 (jalOff 6733 LEAF_INPUT_WORD), .SD .x29 .x0 440, .LD .x21 .x29 440, .LD .x22 .x29 16, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6738 IDX_W3_DI_AXPY_EXIT)],
    loadCellPtrConst .x18 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0,
    [.LD .x21 .x29 392, .LD .x22 .x29 504, .ADD .x21 .x21 .x22, .LD .x23 .x29 440],
    matrixIdx .x24 .x21 .x23,
    loadCellPtrReg .x19 .x24 Kind.basis.base Kind.basis.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [.JAL .x1 (jalOff 6776 LEAF_MUL), .LD .x21 .x29 392, .LD .x22 .x29 496, .ADD .x21 .x21 .x22, .LD .x23 .x29 440],
    matrixIdx .x24 .x21 .x23,
    [.SD .x29 .x24 464],
    loadCellPtrReg .x18 .x24 Kind.basis.base Kind.basis.stride,
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [.JAL .x1 (jalOff 6815 LEAF_SUB)],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1,
    [.LD .x24 .x29 464],
    loadCellPtrReg .x20 .x24 Kind.basis.base Kind.basis.stride,
    [.JAL .x1 (jalOff 6840 LEAF_COPY), .LD .x21 .x29 440, .ADDI .x21 .x21 1, .SD .x29 .x21 440, .JAL .x0 (jalOff 6844 IDX_W3_DI_AXPY_HEAD), .JAL .x0 (jalOff 6845 IDX_W3_DI_WHILE), .LD .x21 .x29 496, .LD .x22 .x29 408, .ADDI .x22 .x22 (-1), .BNE .x21 .x22 8, .JAL .x0 (jalOff 6850 IDX_W3_DI_DONE), .SD .x29 .x22 504, .SD .x29 .x0 440, .LD .x21 .x29 440, .LD .x22 .x29 16, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6856 IDX_W3_DI_SWP_EXIT), .LD .x21 .x29 392, .LD .x22 .x29 496, .ADD .x21 .x21 .x22, .LD .x23 .x29 440],
    matrixIdx .x24 .x21 .x23,
    [.SD .x29 .x24 464],
    loadCellPtrReg .x18 .x24 Kind.basis.base Kind.basis.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [.JAL .x1 (jalOff 6887 LEAF_COPY), .LD .x21 .x29 392, .LD .x22 .x29 504, .ADD .x21 .x21 .x22, .LD .x23 .x29 440],
    matrixIdx .x24 .x21 .x23,
    [.SD .x29 .x24 472],
    loadCellPtrReg .x18 .x24 Kind.basis.base Kind.basis.stride,
    [.LD .x24 .x29 464],
    loadCellPtrReg .x20 .x24 Kind.basis.base Kind.basis.stride,
    [.JAL .x1 (jalOff 6926 LEAF_COPY)],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0,
    [.LD .x24 .x29 472],
    loadCellPtrReg .x20 .x24 Kind.basis.base Kind.basis.stride,
    [.JAL .x1 (jalOff 6951 LEAF_COPY), .LD .x21 .x29 440, .ADDI .x21 .x21 1, .SD .x29 .x21 440, .JAL .x0 (jalOff 6955 IDX_W3_DI_SWP_HEAD), .JAL .x0 (jalOff 6956 IDX_W3_AFTER_INSERT)]
  ]

@[simp] theorem len_blk38_dualInsert (cfg : BkzConfig) : (blk38_dualInsert cfg).length = 433 := by unfold blk38_dualInsert; solve_len

/-- Wave-3 block `blk39_w3EnumDone` (`6957..7175`, len 219). -/
def blk39_w3EnumDone (cfg : BkzConfig) : List Instr :=
  seq [
    [.SD .x29 .x0 480, .LD .x21 .x29 424, .BNE .x21 .x0 8, .JAL .x0 (jalOff 6960 IDX_W3_ED_RESTORE)],
    loadCellPtrConst .x18 (BkzCellKind.bkzBudget.base cfg) (BkzCellKind.bkzBudget.stride cfg) 0,
    loadCellPtrConst .x19 Kind.constant.base Kind.constant.stride 1,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [.JAL .x1 (jalOff 6985 LEAF_ADD)],
    loadCellPtrConst .x20 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0,
    [.ADDI .x10 .x0 100, .JAL .x1 (jalOff 6995 LEAF_SET_SMALL)],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x19 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [.JAL .x1 (jalOff 7020 LEAF_MUL), .LD .x21 .x29 392, .ADDI .x21 .x21 1],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    [.ADDI .x19 .x18 0],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2,
    [.JAL .x1 (jalOff 7047 LEAF_MUL)],
    loadCellPtrConst .x18 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg) 0,
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 2,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 3,
    [.JAL .x1 (jalOff 7072 LEAF_MUL)],
    loadCellPtrConst .x20 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0,
    [.ADDI .x10 .x0 99, .JAL .x1 (jalOff 7082 LEAF_SET_SMALL)],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 3,
    loadCellPtrConst .x19 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [.JAL .x1 (jalOff 7107 LEAF_MUL)],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1,
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2,
    [.JAL .x1 (jalOff 7132 LEAF_SUB)],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2,
    [.LD .x2 .x20 (-8), .LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0, .OR .x3 .x3 .x4, .SLTU .x3 .x0 .x3, .AND .x2 .x2 .x3, .SD .x29 .x2 480],
    loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 5,
    [.LD .x21 .x18 0, .BNE .x21 .x0 8, .JAL .x0 (jalOff 7159 IDX_W3_ED_DISPATCH), .JAL .x1 (jalOff 7160 LEAF_DUAL_TOGGLE), .LD .x21 .x29 480, .BNE .x21 .x0 8, .JAL .x0 (jalOff 7163 IDX_W3_AFTER_NOIMP)],
    loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 5,
    [.LD .x21 .x18 0, .BNE .x21 .x0 8, .JAL .x0 (jalOff 7174 IDX_INSERT_COPY_NEG), .JAL .x0 (jalOff 7175 IDX_W3_DUAL_INSERT)]
  ]

@[simp] theorem len_blk39_w3EnumDone (cfg : BkzConfig) : (blk39_w3EnumDone cfg).length = 219 := by unfold blk39_w3EnumDone; solve_len

/-- Wave-3 block `blk40_w3Entry` (`7176..7224`, len 49). -/
def blk40_w3Entry (cfg : BkzConfig) : List Instr :=
  seq [
    loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0,
    [.LD .x21 .x18 0, .BNE .x21 .x0 8, .JAL .x0 (jalOff 7186 IDX_W3_W3_FIRST), .ADDI .x22 .x0 1, .BNE .x21 .x22 8, .JAL .x0 (jalOff 7189 IDX_W3_OUTER_LOOP), .JAL .x0 (jalOff 7190 IDX_W3_SUB_RESUME), .ADDI .x21 .x0 1, .BLTU .x21 .x30 8, .JAL .x0 (jalOff 7193 IDX_EXIT)],
    loadConst5 .x22 cfg.beta,
    [.BLTU .x21 .x22 8, .JAL .x0 (jalOff 7200 IDX_EXIT)],
    loadConst5 .x22 cfg.tours,
    [.BLTU .x0 .x22 8, .JAL .x0 (jalOff 7207 IDX_EXIT)],
    loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0,
    [.ADDI .x21 .x0 1, .SD .x18 .x21 0, .SD .x18 .x0 8, .SD .x18 .x0 16, .SD .x18 .x0 24, .SD .x18 .x0 32, .SD .x18 .x0 40, .SD .x18 .x0 48, .JAL .x0 (jalOff 7224 IDX_W3_OUTER_LOOP)]
  ]

@[simp] theorem len_blk40_w3Entry (cfg : BkzConfig) : (blk40_w3Entry cfg).length = 49 := by unfold blk40_w3Entry; solve_len

/-- Wave-3 block `blk41_w3OuterLoop` (`7225..7294`, len 70). -/
def blk41_w3OuterLoop (cfg : BkzConfig) : List Instr :=
  seq [
    loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0,
    [.LD .x21 .x18 16, .ADDI .x22 .x30 (-1), .BLTU .x21 .x22 8, .JAL .x0 (jalOff 7236 IDX_W3_W3_OUTER_TOUR_END), .LD .x22 .x18 8],
    loadConst5 .x23 cfg.tours1,
    [.BLTU .x22 .x23 8, .JAL .x0 (jalOff 7244 IDX_W3_W3_OUTER_STAGEB)],
    loadConst5 .x24 cfg.betaLvl1,
    [.JAL .x0 (jalOff 7250 IDX_W3_W3_OUTER_LAUNCH)],
    loadConst5 .x24 cfg.beta,
    [.ADD .x22 .x21 .x24, .BLTU .x22 .x30 8, .ADDI .x22 .x30 0, .ADDI .x23 .x0 0, .ADDI .x24 .x0 0, .JAL .x0 (jalOff 7261 IDX_W3_LAUNCH_SUB)],
    loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0,
    [.LD .x21 .x18 8, .ADDI .x21 .x21 1, .SD .x18 .x21 8, .LD .x22 .x18 24, .BEQ .x22 .x0 8, .JAL .x0 (jalOff 7275 IDX_W3_W3_OUTER_CHK_DONE)],
    loadConst5 .x23 (cfg.tours1 + 1),
    [.BLTU .x21 .x23 8, .JAL .x0 (jalOff 7282 IDX_EXIT), .ADDI .x21 .x23 (-1), .SD .x18 .x21 8],
    loadConst5 .x22 cfg.tours,
    [.BLTU .x21 .x22 8, .JAL .x0 (jalOff 7291 IDX_EXIT), .SD .x18 .x0 16, .SD .x18 .x0 24, .JAL .x0 (jalOff 7294 IDX_W3_OUTER_LOOP)]
  ]

@[simp] theorem len_blk41_w3OuterLoop (cfg : BkzConfig) : (blk41_w3OuterLoop cfg).length = 70 := by unfold blk41_w3OuterLoop; solve_len

/-- Wave-3 block `blk42_w3LaunchSub` (`7295..7388`, len 94). -/
def blk42_w3LaunchSub (cfg : BkzConfig) : List Instr :=
  seq [
    [.SUB .x25 .x22 .x21],
    loadConst5 .x26 cfg.betaLvl1,
    [.BLTU .x26 .x25 8, .JAL .x0 (jalOff 7302 IDX_W3_W3_LS_DIRECT)],
    loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0,
    [.LD .x27 .x18 32, .ADDI .x28 .x27 1, .SD .x18 .x28 32, .ADDI .x28 .x0 2, .SD .x18 .x28 0, .ADD .x28 .x26 .x26, .BLTU .x28 .x25 8, .JAL .x0 (jalOff 7318 IDX_W3_W3_LS_B1_OK)],
    loadConst5 .x26 cfg.betaLvl2,
    [.SD .x29 .x21 464, .SD .x29 .x22 472, .SD .x29 .x23 496, .SD .x29 .x24 504],
    loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4,
    [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10],
    loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg),
    [.LD .x21 .x29 464, .LD .x22 .x29 472, .LD .x23 .x29 496, .LD .x24 .x29 504, .SD .x18 .x23 0, .SD .x18 .x21 8, .SD .x18 .x22 16, .SD .x18 .x26 24, .SD .x18 .x0 32, .SD .x18 .x0 40, .SD .x18 .x0 48, .SD .x18 .x24 56, .JAL .x0 (jalOff 7362 IDX_W3_FRAME_START)],
    loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0,
    [.SD .x18 .x23 40, .SD .x18 .x24 48, .SD .x18 .x21 56, .SD .x18 .x22 64, .SD .x29 .x21 392, .SD .x29 .x22 400, .SUB .x25 .x22 .x21, .SD .x29 .x25 408, .SD .x29 .x0 424, .LD .x26 .x18 32, .OR .x26 .x26 .x24, .BNE .x26 .x0 8, .JAL .x0 (jalOff 7383 IDX_W3_W3_LS_DO_ENUM), .ADDI .x26 .x0 2, .SD .x18 .x26 0, .BNE .x23 .x0 8, .JAL .x0 (jalOff 7387 IDX_COMPUTE_WEIGHTS), .JAL .x0 (jalOff 7388 IDX_W3_DUAL_PREP)]
  ]

@[simp] theorem len_blk42_w3LaunchSub (cfg : BkzConfig) : (blk42_w3LaunchSub cfg).length = 94 := by unfold blk42_w3LaunchSub; solve_len

/-- Wave-3 block `blk43_w3FrameStart` (`7389..7573`, len 185). -/
def blk43_w3FrameStart (cfg : BkzConfig) : List Instr :=
  seq [
    loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 4,
    [.LD .x21 .x18 0, .ADDI .x21 .x21 (-1), .ADD .x22 .x21 .x21, .ADD .x21 .x21 .x22, .SD .x29 .x21 480],
    loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4,
    [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10],
    loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg),
    [.LD .x21 .x18 8, .LD .x22 .x18 16, .LD .x23 .x18 24, .LD .x24 .x18 0, .SD .x18 .x0 32, .SD .x29 .x21 464, .SD .x29 .x22 472, .BNE .x24 .x0 8, .JAL .x0 (jalOff 7432 IDX_W3_FS_CUT_SLIDE), .SUB .x25 .x22 .x23, .JAL .x0 (jalOff 7434 IDX_W3_FS_CUT_DONE), .ADD .x25 .x21 .x23, .SD .x29 .x25 496, .LD .x21 .x29 464],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    [.LD .x22 .x29 480],
    loadCellPtrReg .x20 .x22 (W3CellKind.w3SavedDet.base cfg) (W3CellKind.w3SavedDet.stride cfg),
    [.JAL .x1 (jalOff 7469 LEAF_COPY), .LD .x21 .x29 496],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    [.LD .x22 .x29 480, .ADDI .x22 .x22 1],
    loadCellPtrReg .x20 .x22 (W3CellKind.w3SavedDet.base cfg) (W3CellKind.w3SavedDet.stride cfg),
    [.JAL .x1 (jalOff 7503 LEAF_COPY), .LD .x21 .x29 472],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    [.LD .x22 .x29 480, .ADDI .x22 .x22 2],
    loadCellPtrReg .x20 .x22 (W3CellKind.w3SavedDet.base cfg) (W3CellKind.w3SavedDet.stride cfg),
    [.JAL .x1 (jalOff 7537 LEAF_COPY)],
    loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4,
    [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10],
    loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg),
    [.LD .x24 .x18 0, .LD .x21 .x29 464, .LD .x22 .x29 496, .LD .x25 .x29 472, .BNE .x24 .x0 8, .JAL .x0 (jalOff 7565 IDX_W3_FS_P0), .ADDI .x21 .x22 0, .ADDI .x22 .x25 0, .ADDI .x23 .x0 1, .ADDI .x24 .x0 1, .JAL .x0 (jalOff 7570 IDX_W3_LAUNCH_SUB), .ADDI .x23 .x0 0, .ADDI .x24 .x0 1, .JAL .x0 (jalOff 7573 IDX_W3_LAUNCH_SUB)]
  ]

@[simp] theorem len_blk43_w3FrameStart (cfg : BkzConfig) : (blk43_w3FrameStart cfg).length = 185 := by unfold blk43_w3FrameStart; solve_len

/-- Wave-3 block `blk44_w3FrameStep` (`7574..8544`, len 971). -/
def blk44_w3FrameStep (cfg : BkzConfig) : List Instr :=
  seq [
    loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0,
    [.ADDI .x21 .x0 1, .SD .x18 .x21 24, .SD .x18 .x21 72, .LD .x22 .x18 0, .BNE .x22 .x21 8, .JAL .x0 (jalOff 7587 IDX_W3_AI_OUTER), .JAL .x0 (jalOff 7588 REENTRY_INIT_IDX), .LD .x22 .x18 16, .ADDI .x22 .x22 1, .SD .x18 .x22 16, .JAL .x0 (jalOff 7592 REENTRY_INIT_IDX)],
    loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0,
    [.SD .x18 .x0 72, .LD .x21 .x18 32, .BNE .x21 .x0 8, .JAL .x0 (jalOff 7604 IDX_W3_AN_OUTER), .JAL .x0 (jalOff 7605 IDX_W3_FRAME_STEP), .ADDI .x21 .x0 1, .SD .x18 .x21 0, .LD .x22 .x18 16, .ADDI .x22 .x22 1, .SD .x18 .x22 16, .JAL .x0 (jalOff 7611 IDX_W3_OUTER_LOOP)],
    loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0,
    [.LD .x21 .x18 48, .BNE .x21 .x0 8, .JAL .x0 (jalOff 7622 IDX_W3_SR_CHECK_SP), .LD .x21 .x18 56, .LD .x22 .x18 64, .LD .x23 .x18 40, .ADDI .x24 .x0 1, .JAL .x0 (jalOff 7627 IDX_W3_W3_LS_DIRECT), .LD .x21 .x18 32, .BNE .x21 .x0 8, .JAL .x0 (jalOff 7630 IDX_W3_AN_OUTER), .JAL .x0 (jalOff 7631 IDX_W3_FRAME_STEP)],
    loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4,
    [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10],
    loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg),
    [.LD .x24 .x18 32, .ADDI .x25 .x0 4, .BNE .x24 .x25 8, .JAL .x0 (jalOff 7657 IDX_W3_FS_AFTER_FINAL)],
    loadWordAddrConst .x19 (W3WordKind.w3Persist.base cfg) 4,
    [.LD .x21 .x19 0, .ADDI .x21 .x21 (-1), .ADD .x22 .x21 .x21, .ADD .x21 .x21 .x22, .SD .x29 .x21 480, .LD .x21 .x18 8, .LD .x22 .x18 16, .LD .x23 .x18 24, .LD .x24 .x18 0, .SD .x29 .x21 464, .SD .x29 .x22 472, .BNE .x24 .x0 8, .JAL .x0 (jalOff 7678 IDX_W3_BW_CUT_SLIDE), .SUB .x25 .x22 .x23, .JAL .x0 (jalOff 7680 IDX_W3_BW_CUT_DONE), .ADD .x25 .x21 .x23, .SD .x29 .x25 496, .LD .x21 .x29 464],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    [.LD .x22 .x29 480],
    loadCellPtrReg .x19 .x22 (W3CellKind.w3SavedDet.base cfg) (W3CellKind.w3SavedDet.stride cfg),
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [.JAL .x1 (jalOff 7723 LEAF_SUB)],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [.LD .x2 .x20 (-8), .LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0, .OR .x3 .x3 .x4, .SLTU .x3 .x0 .x3, .AND .x2 .x2 .x3, .BEQ .x2 .x0 8, .JAL .x0 (jalOff 7740 IDX_W3_FRAME_START), .LD .x21 .x29 496],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    [.LD .x22 .x29 480, .ADDI .x22 .x22 1],
    loadCellPtrReg .x19 .x22 (W3CellKind.w3SavedDet.base cfg) (W3CellKind.w3SavedDet.stride cfg),
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [.JAL .x1 (jalOff 7782 LEAF_SUB)],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [.LD .x2 .x20 (-8), .LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0, .OR .x3 .x3 .x4, .SLTU .x3 .x0 .x3, .AND .x2 .x2 .x3, .BEQ .x2 .x0 8, .JAL .x0 (jalOff 7799 IDX_W3_FRAME_START), .LD .x21 .x29 472],
    loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride,
    [.LD .x22 .x29 480, .ADDI .x22 .x22 2],
    loadCellPtrReg .x19 .x22 (W3CellKind.w3SavedDet.base cfg) (W3CellKind.w3SavedDet.stride cfg),
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [.JAL .x1 (jalOff 7841 LEAF_SUB)],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [.LD .x2 .x20 (-8), .LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0, .OR .x3 .x3 .x4, .SLTU .x3 .x0 .x3, .AND .x2 .x2 .x3, .BEQ .x2 .x0 8, .JAL .x0 (jalOff 7858 IDX_W3_FRAME_START)],
    loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4,
    [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10],
    loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg),
    [.LD .x24 .x18 32, .BNE .x24 .x0 8, .JAL .x0 (jalOff 7883 IDX_W3_PH_0_DONE), .ADDI .x25 .x0 1, .BNE .x24 .x25 8, .JAL .x0 (jalOff 7886 IDX_W3_PH_1_STEP), .ADDI .x25 .x0 2, .BNE .x24 .x25 8, .JAL .x0 (jalOff 7889 IDX_W3_PH_2_STEP)],
    loadWordAddrConst .x19 (W3WordKind.w3Persist.base cfg) 9,
    [.LD .x21 .x19 0, .BEQ .x21 .x0 8, .JAL .x0 (jalOff 7900 IDX_W3_FRAME_START), .JAL .x0 (jalOff 7901 IDX_W3_PH_4_TRIM), .LD .x21 .x18 8, .LD .x22 .x18 16, .SUB .x22 .x22 .x21, .ADDI .x22 .x22 (-1), .ADDI .x23 .x0 1, .SD .x18 .x23 32, .SD .x18 .x22 40, .JAL .x0 (jalOff 7909 IDX_W3_PH_1_LAUNCH), .LD .x22 .x18 40, .ADDI .x22 .x22 (-1), .SD .x18 .x22 40, .LD .x22 .x18 40, .LD .x23 .x18 24, .BLTU .x23 .x22 8, .JAL .x0 (jalOff 7916 IDX_W3_PH_1_TO_2), .LD .x25 .x18 0, .LD .x26 .x18 8, .LD .x27 .x18 16, .BNE .x25 .x0 8, .JAL .x0 (jalOff 7921 IDX_W3_PH_1_SLIDE), .ADDI .x21 .x27 (-1), .SUB .x21 .x21 .x22, .SUB .x22 .x27 .x23, .ADDI .x23 .x0 0, .ADDI .x24 .x0 1, .JAL .x0 (jalOff 7927 IDX_W3_LAUNCH_SUB), .ADD .x21 .x26 .x23, .ADD .x22 .x26 .x22, .ADDI .x22 .x22 1, .ADDI .x23 .x0 1, .ADDI .x24 .x0 1, .JAL .x0 (jalOff 7933 IDX_W3_LAUNCH_SUB), .ADDI .x24 .x0 2, .SD .x18 .x24 32, .SD .x18 .x23 40, .JAL .x0 (jalOff 7937 IDX_W3_PH_2_LAUNCH), .LD .x22 .x18 40, .ADDI .x22 .x22 (-1), .SD .x18 .x22 40, .LD .x22 .x18 40, .ADDI .x23 .x0 2, .BLTU .x22 .x23 8, .JAL .x0 (jalOff 7944 IDX_W3_PH_2_DO), .JAL .x0 (jalOff 7945 IDX_W3_PH_2_TO_3), .LD .x25 .x18 0, .LD .x26 .x18 8, .LD .x27 .x18 16, .BNE .x25 .x0 8, .JAL .x0 (jalOff 7950 IDX_W3_PH_2_SLIDE), .ADDI .x21 .x27 (-1), .SUB .x21 .x21 .x22, .ADDI .x22 .x27 (-1), .ADDI .x23 .x0 0, .ADDI .x24 .x0 1, .JAL .x0 (jalOff 7956 IDX_W3_LAUNCH_SUB), .ADDI .x21 .x26 1, .ADD .x22 .x26 .x22, .ADDI .x22 .x22 1, .ADDI .x23 .x0 1, .ADDI .x24 .x0 1, .JAL .x0 (jalOff 7962 IDX_W3_LAUNCH_SUB), .ADDI .x24 .x0 3, .SD .x18 .x24 32, .LD .x25 .x18 0, .LD .x26 .x18 8, .LD .x27 .x18 16, .LD .x23 .x18 24, .ADDI .x28 .x23 (BitVec.ofNat 12 cfg.betaLvl1), .ADDI .x28 .x28 (-1), .SUB .x22 .x27 .x26, .BLTU .x28 .x22 8, .ADDI .x28 .x22 0, .BNE .x25 .x0 8, .JAL .x0 (jalOff 7975 IDX_W3_PH_3_SLIDE), .SUB .x21 .x27 .x28, .SUB .x22 .x27 .x23, .ADDI .x22 .x22 1, .ADDI .x23 .x0 1, .ADDI .x24 .x0 0, .JAL .x0 (jalOff 7981 IDX_W3_LAUNCH_SUB), .ADD .x21 .x26 .x23, .ADDI .x21 .x21 (-1), .ADD .x22 .x26 .x28, .ADDI .x23 .x0 0, .ADDI .x24 .x0 0, .JAL .x0 (jalOff 7987 IDX_W3_LAUNCH_SUB)],
    loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4,
    [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10],
    loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg),
    [.ADDI .x24 .x0 4, .SD .x18 .x24 32, .LD .x25 .x18 0, .LD .x26 .x18 8, .LD .x27 .x18 16, .LD .x23 .x18 24, .BNE .x25 .x0 8, .JAL .x0 (jalOff 8017 IDX_W3_TRIM_SLIDE_INIT), .SD .x18 .x26 48],
    loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4,
    [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10],
    loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg),
    [.LD .x21 .x18 48, .LD .x22 .x18 16, .LD .x23 .x18 24, .SUB .x24 .x22 .x21, .BLTU .x23 .x24 8, .JAL .x0 (jalOff 8046 IDX_W3_TRIM_DUAL_POP0), .ADDI .x25 .x22 (-1)],
    loadCellPtrReg .x18 .x25 Kind.determinant.base Kind.determinant.stride,
    [.ADDI .x26 .x21 1],
    loadCellPtrReg .x19 .x26 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [.JAL .x1 (jalOff 8087 LEAF_MUL)],
    loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4,
    [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10],
    loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg),
    [.LD .x21 .x18 48, .LD .x22 .x18 16],
    loadCellPtrReg .x18 .x22 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrReg .x19 .x21 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [.JAL .x1 (jalOff 8150 LEAF_MUL)],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 1,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2,
    [.JAL .x1 (jalOff 8175 LEAF_SUB)],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2,
    [.LD .x2 .x20 (-8), .LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0, .OR .x3 .x3 .x4, .SLTU .x3 .x0 .x3, .AND .x2 .x2 .x3, .BNE .x2 .x0 8, .JAL .x0 (jalOff 8192 IDX_W3_TRIM_DUAL_LAUNCH)],
    loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4,
    [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10],
    loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg),
    [.LD .x21 .x18 48, .ADDI .x21 .x21 1, .SD .x18 .x21 48, .JAL .x0 (jalOff 8218 IDX_W3_TRIM_DUAL_LOOP)],
    loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 9,
    [.SD .x18 .x0 0, .JAL .x0 (jalOff 8228 IDX_W3_FRAME_POP)],
    loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4,
    [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10],
    loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg),
    [.LD .x21 .x18 48, .LD .x22 .x18 16, .ADDI .x23 .x0 1, .ADDI .x24 .x0 0, .JAL .x0 (jalOff 8255 IDX_W3_W3_LS_DIRECT), .SD .x18 .x27 48],
    loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4,
    [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10],
    loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg),
    [.LD .x21 .x18 8, .LD .x22 .x18 48, .LD .x23 .x18 24, .SUB .x24 .x22 .x21, .BLTU .x23 .x24 8, .JAL .x0 (jalOff 8284 IDX_W3_TRIM_SLIDE_POP0), .ADDI .x25 .x22 (-1)],
    loadCellPtrReg .x18 .x25 Kind.determinant.base Kind.determinant.stride,
    [.ADDI .x26 .x21 1],
    loadCellPtrReg .x19 .x26 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0,
    [.JAL .x1 (jalOff 8325 LEAF_MUL)],
    loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4,
    [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10],
    loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg),
    [.LD .x21 .x18 8, .LD .x22 .x18 48],
    loadCellPtrReg .x18 .x22 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrReg .x19 .x21 Kind.determinant.base Kind.determinant.stride,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1,
    [.JAL .x1 (jalOff 8388 LEAF_MUL)],
    loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0,
    loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 1,
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2,
    [.JAL .x1 (jalOff 8413 LEAF_SUB)],
    loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2,
    [.LD .x2 .x20 (-8), .LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0, .OR .x3 .x3 .x4, .SLTU .x3 .x0 .x3, .AND .x2 .x2 .x3, .BNE .x2 .x0 8, .JAL .x0 (jalOff 8430 IDX_W3_TRIM_SLIDE_LAUNCH)],
    loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4,
    [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10],
    loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg),
    [.LD .x22 .x18 48, .ADDI .x22 .x22 (-1), .SD .x18 .x22 48, .JAL .x0 (jalOff 8456 IDX_W3_TRIM_SLIDE_LOOP)],
    loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 9,
    [.SD .x18 .x0 0, .JAL .x0 (jalOff 8466 IDX_W3_FRAME_POP)],
    loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4,
    [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10],
    loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg),
    [.LD .x21 .x18 8, .LD .x22 .x18 48, .ADDI .x23 .x0 0, .ADDI .x24 .x0 0, .JAL .x0 (jalOff 8493 IDX_W3_W3_LS_DIRECT)],
    loadWordAddrConst .x19 (W3WordKind.w3Persist.base cfg) 9,
    [.LD .x21 .x19 0, .BNE .x21 .x0 8, .JAL .x0 (jalOff 8504 IDX_W3_FRAME_POP)],
    loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4,
    [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10],
    loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg),
    [.LD .x22 .x18 56, .BNE .x22 .x0 8, .JAL .x0 (jalOff 8529 IDX_W3_FRAME_POP), .JAL .x0 (jalOff 8530 IDX_W3_FRAME_START)],
    loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0,
    [.LD .x21 .x18 32, .ADDI .x21 .x21 (-1), .SD .x18 .x21 32, .BNE .x21 .x0 8, .JAL .x0 (jalOff 8543 IDX_W3_AN_OUTER), .JAL .x0 (jalOff 8544 IDX_W3_FRAME_STEP)]
  ]

@[simp] theorem len_blk44_w3FrameStep (cfg : BkzConfig) : (blk44_w3FrameStep cfg).length = 971 := by unfold blk44_w3FrameStep; solve_len


def w3Blocks (cfg : BkzConfig) : List (List Instr) :=
  [ blk36_dualBackSub cfg, blk37_leafDualToggle cfg, blk38_dualInsert cfg,
    blk39_w3EnumDone cfg, blk40_w3Entry cfg, blk41_w3OuterLoop cfg,
    blk42_w3LaunchSub cfg, blk43_w3FrameStart cfg, blk44_w3FrameStep cfg ]

theorem w3Blocks_flatten_length (cfg : BkzConfig) : (w3Blocks cfg).flatten.length = 2541 := by
  simp only [w3Blocks, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
    len_blk36_dualBackSub, len_blk37_leafDualToggle, len_blk38_dualInsert, len_blk39_w3EnumDone,
    len_blk40_w3Entry, len_blk41_w3OuterLoop, len_blk42_w3LaunchSub, len_blk43_w3FrameStart,
    len_blk44_w3FrameStep]

def bkzBaseBlocks (cfg : BkzConfig) : List (List Instr) :=
  [ blk00_entry cfg, blk01_posLoop, blk02_blockSetup cfg, blk03_computeWeights cfg,
    blk04_budgetInit cfg, blk05_enumInit, blk06_enumEnter cfg, blk07_enumEnterZigzag cfg,
    blk08_enumCenter cfg, blk09_enumTestN cfg, blk10_enumNewBest cfg, blk11_enumPrune,
    blk12_enumBacktrack cfg, blk13_enumAdvSym cfg, blk14_enumAdvZigzag cfg, blk15_enumDone cfg,
    blk16_insertCopyNeg cfg, blk17_insertEuclid cfg, blk18_insertCommit cfg,
    blk19_reenterLll cfg, blk20_noImprove, blk21_tourEnd cfg, blk22_exit,
    blk23_leafInputWord64,
    blk24_w2Entry cfg, blk25_w2EntryFirst cfg, blk26_w2OuterLoop cfg, blk27_w2StageBSetup cfg,
    blk28_w2InnerLoop cfg, blk29_w2InnerResume cfg, blk30_w2InnerTourEnd cfg, blk31_w2TrimCheck cfg,
    blk32_w2Stage2Launch cfg, blk33_w2AfterInsert cfg, blk34_w2AfterNoImp cfg, blk35_w2OuterTourEnd cfg ]

def bkzBlocks (cfg : BkzConfig) : List (List Instr) :=
  bkzBaseBlocks cfg ++ (if cfg.w3Mode then w3Blocks cfg else [])

def bkzInstrs (cfg : BkzConfig) : List Instr :=
  (bkzBlocks cfg).flatten

theorem bkzBaseBlocks_flatten_length (cfg : BkzConfig) : (bkzBaseBlocks cfg).flatten.length = 2442 := by
  simp only [bkzBaseBlocks, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append, len_blk00, len_blk01, len_blk02, len_blk03, len_blk04, len_blk05,
    len_blk06, len_blk07, len_blk08, len_blk09, len_blk10, len_blk11, len_blk12, len_blk13,
    len_blk14, len_blk15, len_blk16, len_blk17, len_blk18, len_blk19, len_blk20, len_blk21,
    len_blk22, len_blk23, len_blk24, len_blk25, len_blk26, len_blk27, len_blk28, len_blk29, len_blk30, len_blk31, len_blk32, len_blk33, len_blk34, len_blk35]

theorem bkzInstrs_length (cfg : BkzConfig) :
    (bkzInstrs cfg).length = if cfg.w3Mode then 4983 else 2442 := by
  unfold bkzInstrs bkzBlocks
  rw [List.flatten_append, List.length_append, bkzBaseBlocks_flatten_length]
  cases cfg.w3Mode
  · simp
  · simp only [↓reduceIte, w3Blocks_flatten_length]

def patchWord : BitVec 32 :=
  encodeInstr (.JAL .x0 (jalOff PATCH_IDX BASE_CODE_LEN))

def bkzImage (cfg : BkzConfig) : Image :=
  { code := CellImage64.image.code.take PATCH_IDX ++ [patchWord] ++
            CellImage64.image.code.drop RESUME_OUTPUT_IDX ++
            (bkzInstrs cfg).map encodeInstr
    data := [] }

theorem bkzImage_length_eq (cfg : BkzConfig) :
    (bkzImage cfg).code.length = if cfg.w3Mode then W3_TOTAL_CODE_LEN else TOTAL_CODE_LEN := by
  simp only [bkzImage, List.length_append, List.length_take, List.length_drop, List.length_map,
    List.length_cons, List.length_nil, CellImage64.code_length, bkzInstrs_length,
    PATCH_IDX, RESUME_OUTPUT_IDX, TOTAL_CODE_LEN, W3_TOTAL_CODE_LEN]
  cases cfg.w3Mode <;> decide

theorem bkzImage_length (cfg : BkzConfig) (hw3 : cfg.w3Mode = false := by rfl) :
    (bkzImage cfg).code.length = TOTAL_CODE_LEN := by
  rw [bkzImage_length_eq, hw3]; rfl

theorem bkzImage_byteSize_eq (cfg : BkzConfig) :
    (bkzImage cfg).byteSize = if cfg.w3Mode then 34180 else 24016 := by
  rw [Image.byteSize, bkzImage_length_eq]
  cases cfg.w3Mode <;> rfl

theorem bkzImage_byteSize (cfg : BkzConfig) (hw3 : cfg.w3Mode = false := by rfl) :
    (bkzImage cfg).byteSize = 24016 := by
  rw [bkzImage_byteSize_eq, hw3]; rfl

theorem bkzImage_patched (cfg : BkzConfig) : PatchedImage (bkzImage cfg) := by
  refine ⟨rfl, fun i hi hne => ?_⟩
  have htake_len : (CellImage64.image.code.take 2989).length = 2989 := by
    rw [List.length_take, CellImage64.code_length]; rfl
  have hdrop_len : (CellImage64.image.code.drop 2990).length = 572 := by
    rw [List.length_drop, CellImage64.code_length]
  unfold bkzImage PATCH_IDX RESUME_OUTPUT_IDX
  dsimp only
  have hlen1 : (CellImage64.image.code.take 2989 ++ [patchWord] ++ CellImage64.image.code.drop 2990).length = 3562 := by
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
  have hdrop_len : (CellImage64.image.code.drop 2990).length = 572 := by
    rw [List.length_drop, CellImage64.code_length]
  have hlen1 : (CellImage64.image.code.take 2989 ++ [patchWord] ++ CellImage64.image.code.drop 2990).length = 3562 := by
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
  | with_reducible exact enc_loadConst7 _ _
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
  | with_reducible exact enc_inputWord64Body
  | (apply allEnc_of_list; (repeat (apply ForallList.cons; · solve_enc_atom)); exact ForallList.nil)))

local macro "solve_enc" : tactic => `(tactic| (
  change AllEnc _
  first
  | (with_reducible apply allEnc_of_seq; (repeat (apply ForallList.cons; · solve_enc_piece)); exact ForallList.nil)
  | solve_enc_piece))

private theorem allEnc_replicate (n : Nat) (x : Instr) (hx : Encodable x) : AllEnc (List.replicate n x) := by
  intro y hy; rw [List.mem_replicate.mp hy |>.2]; exact hx

private theorem allEnc_trampoline (cur tgt n : Nat) :
    AllEnc ([ .JAL .x0 (jalOff cur tgt) ] ++ List.replicate n (.ADDI .x0 .x0 0)) := by
  intro y hy
  rcases List.mem_append.mp hy with h1 | h2
  · simp only [List.mem_singleton] at h1; rw [h1]; exact jalOff_even cur tgt
  · exact allEnc_replicate n (.ADDI .x0 .x0 0) trivial y h2

private theorem enc_blk00 (cfg : BkzConfig) : AllEnc (blk00_entry cfg) := allEnc_trampoline 3562 IDX_W2_ENTRY 41
private theorem enc_blk01 : AllEnc blk01_posLoop := allEnc_trampoline 3604 IDX_W2_OUTER_LOOP 3
private theorem enc_blk02 (cfg : BkzConfig) : AllEnc (blk02_blockSetup cfg) := allEnc_replicate 13 (.ADDI .x0 .x0 0) trivial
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
private theorem enc_blk15 (cfg : BkzConfig) : AllEnc (blk15_enumDone cfg) := by unfold blk15_enumDone; split; exact allEnc_trampoline 4879 IDX_W3_ENUM_DONE 2; solve_enc
private theorem enc_blk16 (cfg : BkzConfig) : AllEnc (blk16_insertCopyNeg cfg) := by unfold blk16_insertCopyNeg; solve_enc
private theorem enc_blk17 (cfg : BkzConfig) : AllEnc (blk17_insertEuclid cfg) := by unfold blk17_insertEuclid; solve_enc
private theorem enc_blk18 (cfg : BkzConfig) : AllEnc (blk18_insertCommit cfg) := by unfold blk18_insertCommit; solve_enc
private theorem enc_blk19 (cfg : BkzConfig) : AllEnc (blk19_reenterLll cfg) := allEnc_trampoline 5342 IDX_W2_AFTER_INSERT 18
private theorem enc_blk20 : AllEnc blk20_noImprove := allEnc_trampoline 5361 IDX_W2_AFTER_NOIMP 3
private theorem enc_blk21 (cfg : BkzConfig) : AllEnc (blk21_tourEnd cfg) := allEnc_replicate 16 (.ADDI .x0 .x0 0) trivial
private theorem enc_blk22 : AllEnc blk22_exit := by unfold blk22_exit; solve_enc
private theorem enc_blk23 : AllEnc blk23_leafInputWord64 := by unfold blk23_leafInputWord64; solve_enc
private theorem enc_blk24 (cfg : BkzConfig) : AllEnc (blk24_w2Entry cfg) := by unfold blk24_w2Entry; split; exact allEnc_trampoline 5398 IDX_W3_ENTRY 14; solve_enc
private theorem enc_blk25 (cfg : BkzConfig) : AllEnc (blk25_w2EntryFirst cfg) := by unfold blk25_w2EntryFirst; solve_enc
private theorem enc_blk26 (cfg : BkzConfig) : AllEnc (blk26_w2OuterLoop cfg) := by unfold blk26_w2OuterLoop; solve_enc
private theorem enc_blk27 (cfg : BkzConfig) : AllEnc (blk27_w2StageBSetup cfg) := by unfold blk27_w2StageBSetup; solve_enc
private theorem enc_blk28 (cfg : BkzConfig) : AllEnc (blk28_w2InnerLoop cfg) := by unfold blk28_w2InnerLoop; solve_enc
private theorem enc_blk29 (cfg : BkzConfig) : AllEnc (blk29_w2InnerResume cfg) := by unfold blk29_w2InnerResume; solve_enc
private theorem enc_blk30 (cfg : BkzConfig) : AllEnc (blk30_w2InnerTourEnd cfg) := by unfold blk30_w2InnerTourEnd; solve_enc
private theorem enc_blk31 (cfg : BkzConfig) : AllEnc (blk31_w2TrimCheck cfg) := by unfold blk31_w2TrimCheck; solve_enc
private theorem enc_blk32 (cfg : BkzConfig) : AllEnc (blk32_w2Stage2Launch cfg) := by unfold blk32_w2Stage2Launch; solve_enc
private theorem enc_blk33 (cfg : BkzConfig) : AllEnc (blk33_w2AfterInsert cfg) := by unfold blk33_w2AfterInsert; split; exact allEnc_trampoline 5874 IDX_W3_AFTER_INSERT 76; solve_enc
private theorem enc_blk34 (cfg : BkzConfig) : AllEnc (blk34_w2AfterNoImp cfg) := by unfold blk34_w2AfterNoImp; split; exact allEnc_trampoline 5951 IDX_W3_AFTER_NOIMP 19; solve_enc
private theorem enc_blk35 (cfg : BkzConfig) : AllEnc (blk35_w2OuterTourEnd cfg) := by unfold blk35_w2OuterTourEnd; solve_enc


private theorem enc_blk36 (cfg : BkzConfig) : AllEnc (blk36_dualBackSub cfg) := by unfold blk36_dualBackSub; solve_enc
private theorem enc_blk37 (cfg : BkzConfig) : AllEnc (blk37_leafDualToggle cfg) := by unfold blk37_leafDualToggle; solve_enc
private theorem enc_blk38 (cfg : BkzConfig) : AllEnc (blk38_dualInsert cfg) := by unfold blk38_dualInsert; solve_enc
private theorem enc_blk39 (cfg : BkzConfig) : AllEnc (blk39_w3EnumDone cfg) := by unfold blk39_w3EnumDone; solve_enc
private theorem enc_blk40 (cfg : BkzConfig) : AllEnc (blk40_w3Entry cfg) := by unfold blk40_w3Entry; solve_enc
private theorem enc_blk41 (cfg : BkzConfig) : AllEnc (blk41_w3OuterLoop cfg) := by unfold blk41_w3OuterLoop; solve_enc
private theorem enc_blk42 (cfg : BkzConfig) : AllEnc (blk42_w3LaunchSub cfg) := by unfold blk42_w3LaunchSub; solve_enc
private theorem enc_blk43 (cfg : BkzConfig) : AllEnc (blk43_w3FrameStart cfg) := by unfold blk43_w3FrameStart; solve_enc
private theorem enc_blk44 (cfg : BkzConfig) : AllEnc (blk44_w3FrameStep cfg) := by unfold blk44_w3FrameStep; solve_enc

private theorem w3Blocks_encodable (cfg : BkzConfig) : ∀ x ∈ (w3Blocks cfg).flatten, Encodable x := by
  intro x hx
  simp only [w3Blocks, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨b, hb, hxb⟩
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_blk36 cfg x hxb
  · exact enc_blk37 cfg x hxb
  · exact enc_blk38 cfg x hxb
  · exact enc_blk39 cfg x hxb
  · exact enc_blk40 cfg x hxb
  · exact enc_blk41 cfg x hxb
  · exact enc_blk42 cfg x hxb
  · exact enc_blk43 cfg x hxb
  · exact enc_blk44 cfg x hxb

private theorem bkzBaseInstrs_encodable (cfg : BkzConfig) : ∀ x ∈ (bkzBaseBlocks cfg).flatten, Encodable x := by
  intro x hx
  simp only [bkzBaseBlocks, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨b, hb, hxb⟩
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact enc_blk15 cfg x hxb
  · exact enc_blk16 cfg x hxb
  · exact enc_blk17 cfg x hxb
  · exact enc_blk18 cfg x hxb
  · exact enc_blk19 cfg x hxb
  · exact enc_blk20 x hxb
  · exact enc_blk21 cfg x hxb
  · exact enc_blk22 x hxb
  · exact enc_blk23 x hxb
  · exact enc_blk24 cfg x hxb
  · exact enc_blk25 cfg x hxb
  · exact enc_blk26 cfg x hxb
  · exact enc_blk27 cfg x hxb
  · exact enc_blk28 cfg x hxb
  · exact enc_blk29 cfg x hxb
  · exact enc_blk30 cfg x hxb
  · exact enc_blk31 cfg x hxb
  · exact enc_blk32 cfg x hxb
  · exact enc_blk33 cfg x hxb
  · exact enc_blk34 cfg x hxb
  · exact enc_blk35 cfg x hxb

theorem bkzInstrs_encodable (cfg : BkzConfig) : ∀ x ∈ bkzInstrs cfg, Encodable x := by
  intro x hx
  unfold bkzInstrs bkzBlocks at hx
  rw [List.flatten_append, List.mem_append] at hx
  rcases hx with hbase | hw3
  · exact bkzBaseInstrs_encodable cfg x hbase
  · cases h : cfg.w3Mode
    · simp [h] at hw3
    · simp only [h, ↓reduceIte] at hw3; exact w3Blocks_encodable cfg x hw3

/-- Core appended-code fetch lemma: any offset `i < 1836` decodes directly to `(bkzInstrs cfg)[i]`. -/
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

/-- All 24 block slices bundled once in linear time. -/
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
  b15 : CodeSlice (bkzImage cfg) IDX_ENUM_DONE (blk15_enumDone cfg)
  b16 : CodeSlice (bkzImage cfg) IDX_INSERT_COPY_NEG (blk16_insertCopyNeg cfg)
  b17 : CodeSlice (bkzImage cfg) IDX_INSERT_EUCLID (blk17_insertEuclid cfg)
  b18 : CodeSlice (bkzImage cfg) IDX_INSERT_COMMIT (blk18_insertCommit cfg)
  b19 : CodeSlice (bkzImage cfg) IDX_REENTER_LLL (blk19_reenterLll cfg)
  b20 : CodeSlice (bkzImage cfg) IDX_NO_IMPROVE blk20_noImprove
  b21 : CodeSlice (bkzImage cfg) IDX_TOUR_END (blk21_tourEnd cfg)
  b22 : CodeSlice (bkzImage cfg) IDX_EXIT blk22_exit
  b23 : CodeSlice (bkzImage cfg) IDX_LEAF_INPUT_WORD blk23_leafInputWord64
  b24 : CodeSlice (bkzImage cfg) IDX_W2_ENTRY (blk24_w2Entry cfg)
  b25 : CodeSlice (bkzImage cfg) IDX_W2_ENTRY_FIRST (blk25_w2EntryFirst cfg)
  b26 : CodeSlice (bkzImage cfg) IDX_W2_OUTER_LOOP (blk26_w2OuterLoop cfg)
  b27 : CodeSlice (bkzImage cfg) IDX_W2_STAGEB_SETUP (blk27_w2StageBSetup cfg)
  b28 : CodeSlice (bkzImage cfg) IDX_W2_INNER_LOOP (blk28_w2InnerLoop cfg)
  b29 : CodeSlice (bkzImage cfg) IDX_W2_INNER_RESUME (blk29_w2InnerResume cfg)
  b30 : CodeSlice (bkzImage cfg) IDX_W2_INNER_TOUR_END (blk30_w2InnerTourEnd cfg)
  b31 : CodeSlice (bkzImage cfg) IDX_W2_TRIM_CHECK (blk31_w2TrimCheck cfg)
  b32 : CodeSlice (bkzImage cfg) IDX_W2_STAGE2_LAUNCH (blk32_w2Stage2Launch cfg)
  b33 : CodeSlice (bkzImage cfg) IDX_W2_AFTER_INSERT (blk33_w2AfterInsert cfg)
  b34 : CodeSlice (bkzImage cfg) IDX_W2_AFTER_NOIMP (blk34_w2AfterNoImp cfg)
  b35 : CodeSlice (bkzImage cfg) IDX_W2_OUTER_TOUR_END (blk35_w2OuterTourEnd cfg)

theorem bkzBlockSlices (cfg : BkzConfig) : BkzBlockSlices cfg := by
  have h0 := bkzInstrs_slice cfg
  unfold bkzInstrs bkzBlocks at h0
  rw [List.flatten_append] at h0
  have h := h0.left
  unfold bkzBaseBlocks at h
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
  have ⟨s22, h⟩ := slice_step IDX_LEAF_INPUT_WORD h (by rw [len_blk22]; rfl)
  have ⟨s23, h⟩ := slice_step IDX_W2_ENTRY h (by rw [len_blk23]; rfl)
  have ⟨s24, h⟩ := slice_step IDX_W2_ENTRY_FIRST h (by rw [len_blk24]; rfl)
  have ⟨s25, h⟩ := slice_step IDX_W2_OUTER_LOOP h (by rw [len_blk25]; rfl)
  have ⟨s26, h⟩ := slice_step IDX_W2_STAGEB_SETUP h (by rw [len_blk26]; rfl)
  have ⟨s27, h⟩ := slice_step IDX_W2_INNER_LOOP h (by rw [len_blk27]; rfl)
  have ⟨s28, h⟩ := slice_step IDX_W2_INNER_RESUME h (by rw [len_blk28]; rfl)
  have ⟨s29, h⟩ := slice_step IDX_W2_INNER_TOUR_END h (by rw [len_blk29]; rfl)
  have ⟨s30, h⟩ := slice_step IDX_W2_TRIM_CHECK h (by rw [len_blk30]; rfl)
  have ⟨s31, h⟩ := slice_step IDX_W2_STAGE2_LAUNCH h (by rw [len_blk31]; rfl)
  have ⟨s32, h⟩ := slice_step IDX_W2_AFTER_INSERT h (by rw [len_blk32]; rfl)
  have ⟨s33, h⟩ := slice_step IDX_W2_AFTER_NOIMP h (by rw [len_blk33]; rfl)
  have ⟨s34, h⟩ := slice_step IDX_W2_OUTER_TOUR_END h (by rw [len_blk34]; rfl)
  have ⟨s35, _⟩ := slice_step TOTAL_CODE_LEN h (by rw [len_blk35]; rfl)
  exact ⟨s00, s01, s02, s03, s04, s05, s06, s07, s08, s09, s10, s11,
         s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23,
         s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35⟩

/-- All 9 Wave-3 extension block slices (`6004..8527`) bundled once when `cfg.w3Mode = true`. -/
structure W3BlockSlices (cfg : BkzConfig) : Prop where
  b36 : CodeSlice (bkzImage cfg) IDX_W3_DUAL_PREP (blk36_dualBackSub cfg)
  b37 : CodeSlice (bkzImage cfg) LEAF_DUAL_TOGGLE (blk37_leafDualToggle cfg)
  b38 : CodeSlice (bkzImage cfg) IDX_W3_DUAL_INSERT (blk38_dualInsert cfg)
  b39 : CodeSlice (bkzImage cfg) IDX_W3_ENUM_DONE (blk39_w3EnumDone cfg)
  b40 : CodeSlice (bkzImage cfg) IDX_W3_ENTRY (blk40_w3Entry cfg)
  b41 : CodeSlice (bkzImage cfg) IDX_W3_OUTER_LOOP (blk41_w3OuterLoop cfg)
  b42 : CodeSlice (bkzImage cfg) IDX_W3_LAUNCH_SUB (blk42_w3LaunchSub cfg)
  b43 : CodeSlice (bkzImage cfg) IDX_W3_FRAME_START (blk43_w3FrameStart cfg)
  b44 : CodeSlice (bkzImage cfg) IDX_W3_AFTER_INSERT (blk44_w3FrameStep cfg)

theorem w3BlockSlices (cfg : BkzConfig) (hw3 : cfg.w3Mode = true) : W3BlockSlices cfg := by
  have h0 := bkzInstrs_slice cfg
  unfold bkzInstrs bkzBlocks at h0
  rw [List.flatten_append] at h0
  simp only [hw3, ↓reduceIte] at h0
  have h := h0.right.of_eq (by rw [bkzBaseBlocks_flatten_length]; rfl : BASE_CODE_LEN + (bkzBaseBlocks cfg).flatten.length = IDX_W3_DUAL_PREP)
  unfold w3Blocks at h
  have ⟨s36, h⟩ := slice_step LEAF_DUAL_TOGGLE h (by rw [len_blk36_dualBackSub]; rfl)
  have ⟨s37, h⟩ := slice_step IDX_W3_DUAL_INSERT h (by rw [len_blk37_leafDualToggle]; rfl)
  have ⟨s38, h⟩ := slice_step IDX_W3_ENUM_DONE h (by rw [len_blk38_dualInsert]; rfl)
  have ⟨s39, h⟩ := slice_step IDX_W3_ENTRY h (by rw [len_blk39_w3EnumDone]; rfl)
  have ⟨s40, h⟩ := slice_step IDX_W3_OUTER_LOOP h (by rw [len_blk40_w3Entry]; rfl)
  have ⟨s41, h⟩ := slice_step IDX_W3_LAUNCH_SUB h (by rw [len_blk41_w3OuterLoop]; rfl)
  have ⟨s42, h⟩ := slice_step IDX_W3_FRAME_START h (by rw [len_blk42_w3LaunchSub]; rfl)
  have ⟨s43, h⟩ := slice_step IDX_W3_AFTER_INSERT h (by rw [len_blk43_w3FrameStart]; rfl)
  have ⟨s44, _⟩ := slice_step W3_TOTAL_CODE_LEN h (by rw [len_blk44_w3FrameStep]; rfl)
  exact ⟨s36, s37, s38, s39, s40, s41, s42, s43, s44⟩

theorem w3_hook_enumDone (cfg : BkzConfig) (hw3 : cfg.w3Mode = true) :
    ((bkzImage cfg).code[IDX_ENUM_DONE]?).bind decodeInstruction =
      some (.base (.JAL .x0 (jalOff 4879 IDX_W3_ENUM_DONE))) := by
  have hb := (bkzBlockSlices cfg).b15
  unfold blk15_enumDone at hb; simp only [hw3, ↓reduceIte] at hb
  exact hb 0 (by decide)

theorem w3_hook_entry (cfg : BkzConfig) (hw3 : cfg.w3Mode = true) :
    ((bkzImage cfg).code[IDX_W2_ENTRY]?).bind decodeInstruction =
      some (.base (.JAL .x0 (jalOff 5398 IDX_W3_ENTRY))) := by
  have hb := (bkzBlockSlices cfg).b24
  unfold blk24_w2Entry at hb; simp only [hw3, ↓reduceIte] at hb
  exact hb 0 (by decide)

theorem w3_hook_afterInsert (cfg : BkzConfig) (hw3 : cfg.w3Mode = true) :
    ((bkzImage cfg).code[IDX_W2_AFTER_INSERT]?).bind decodeInstruction =
      some (.base (.JAL .x0 (jalOff 5874 IDX_W3_AFTER_INSERT))) := by
  have hb := (bkzBlockSlices cfg).b33
  unfold blk33_w2AfterInsert at hb; simp only [hw3, ↓reduceIte] at hb
  exact hb 0 (by decide)

theorem w3_hook_afterNoImp (cfg : BkzConfig) (hw3 : cfg.w3Mode = true) :
    ((bkzImage cfg).code[IDX_W2_AFTER_NOIMP]?).bind decodeInstruction =
      some (.base (.JAL .x0 (jalOff 5951 IDX_W3_AFTER_NOIMP))) := by
  have hb := (bkzBlockSlices cfg).b34
  unfold blk34_w2AfterNoImp at hb; simp only [hw3, ↓reduceIte] at hb
  exact hb 0 (by decide)

/-! ## Transported Base Leaf Subroutines & Embedded 64-bit `Digit32InputWord` Leaf -/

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

/-- Embedded 14-instruction 64-bit `Digit32InputWord` body at `LEAF_INPUT_WORD = 5383`. -/
theorem leaf_input_slice (cfg : BkzConfig) :
    CodeSlice (bkzImage cfg) LEAF_INPUT_WORD inputWord64Body := by
  have hb := (bkzBlockSlices cfg).b23
  unfold blk23_leafInputWord64 at hb
  exact (hb.seq_cons).1

theorem leaf_input_return (cfg : BkzConfig) :
    ((bkzImage cfg).code[LEAF_INPUT_WORD + 14]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)) :=
  (bkzBlockSlices cfg).b23 14 (by rw [len_blk23]; omega)

end HermiteSVP.Bkz.Program

#print axioms HermiteSVP.Bkz.Program.bkzImage_patched
#print axioms HermiteSVP.Bkz.Program.bkzImage_appended_at
#print axioms HermiteSVP.Bkz.Program.pcAt_add_jalOff
#print axioms HermiteSVP.Bkz.Program.leaf_input_slice
#print axioms HermiteSVP.Bkz.Program.leaf_input_return
