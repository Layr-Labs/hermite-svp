import Submission.W4.W4Encode
import Submission.W4.W4Layout
import Submission.W4.W4Transport
import Submission.Bkz.BkzProgram

/-!
# Parameterized Wave-4 RV64IM Program & Image (`Submission/W4/W4Program.lean`)

Appends 11 config-invariant blocks (4904 instructions, `W4_TOTAL_CODE_LEN = 13449`)
immediately after `bkzImage w4.bkzCfg` (`W3_TOTAL_CODE_LEN = 8545`), patching ONLY
`W4_PATCH_IDX = 5382` (`IDX_EXIT`) to jump to `IDX_W4_ENTRY = 8545`.
Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace HermiteSVP.W4.Program

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll CellLayout64
open HermiteSVP.Bkz.Encode HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program
open HermiteSVP.W4.Encode HermiteSVP.W4.Layout HermiteSVP.W4.Transport

/-- Escape & prefix-bypass parameters for Wave-4. -/
structure W4EscParams where
  mDetMin   : Nat  -- If `m* < mDetMin`, deterministic `HasW4SlideCleanD` already beats target
  escA      : Nat  -- Escape linear intercept in `1/2^16`-bit log2 units
  escB      : Nat  -- Escape linear slope in `1/2^16`-bit log2 units
  escT2Log2 : Nat  -- `floor(2 * log2(T) * 2^16)`
  tailFuel  : Nat  -- Max tail `D_Q` steps before escape
  escTours1 : Nat  -- Escape progressive stage-1 (`betaLvl1`) tour count
  escTours  : Nat  -- Escape total tour count (`escTours1 + stage2`)
  deriving DecidableEq, Repr

/-- Always 11 instructions: loads any `0 ≤ v < 2^64` via six 11-bit positive chunks. -/
def loadConst11 (rd : Reg) (v : Nat) : List Instr :=
  [ .ADDI rd .x0 (BitVec.ofNat 12 (v / 36028797018963968)),
    .SLLI rd rd 11#6,
    .ADDI rd rd (BitVec.ofNat 12 ((v / 17592186044416) % 2048)),
    .SLLI rd rd 11#6,
    .ADDI rd rd (BitVec.ofNat 12 ((v / 8589934592) % 2048)),
    .SLLI rd rd 11#6,
    .ADDI rd rd (BitVec.ofNat 12 ((v / 4194304) % 2048)),
    .SLLI rd rd 11#6,
    .ADDI rd rd (BitVec.ofNat 12 ((v / 2048) % 2048)),
    .SLLI rd rd 11#6,
    .ADDI rd rd (BitVec.ofNat 12 (v % 2048)) ]

@[simp] theorem len_loadConst11 (rd : Reg) (v : Nat) : (loadConst11 rd v).length = 11 := rfl

/-- Always 9 instructions: `x31 := x29 + off; rd := MEM[x31]`. -/
def w4LdConst (rd : Reg) (off : Nat) : List Instr :=
  loadConst7 .x31 off ++ [.ADD .x31 .x29 .x31, .LD rd .x31 0]
@[simp] theorem len_w4LdConst (rd : Reg) (off : Nat) : (w4LdConst rd off).length = 9 := by
  unfold w4LdConst; simp [loadConst7]

/-- Always 9 instructions: `x31 := x29 + off; MEM[x31] := rs`. -/
def w4SdConst (rs : Reg) (off : Nat) : List Instr :=
  loadConst7 .x31 off ++ [.ADD .x31 .x29 .x31, .SD .x31 rs 0]
@[simp] theorem len_w4SdConst (rs : Reg) (off : Nat) : (w4SdConst rs off).length = 9 := by
  unfold w4SdConst; simp [loadConst7]

/-- Always 11 instructions: `x31 := x29 + base + (idxReg << 3); rd := MEM[x31]`. Clobbers `x16, x31`. -/
def w4LdArr (rd idxReg : Reg) (base : Nat) : List Instr :=
  loadConst7 .x31 base ++ [.ADD .x31 .x29 .x31, .SLLI .x16 idxReg 3#6, .ADD .x31 .x31 .x16, .LD rd .x31 0]
@[simp] theorem len_w4LdArr (rd idxReg : Reg) (base : Nat) : (w4LdArr rd idxReg base).length = 11 := by
  unfold w4LdArr; simp [loadConst7]

/-- Always 11 instructions: `x31 := x29 + base + (idxReg << 3); MEM[x31] := rs`. Clobbers `x16, x31`. -/
def w4SdArr (rs idxReg : Reg) (base : Nat) : List Instr :=
  loadConst7 .x31 base ++ [.ADD .x31 .x29 .x31, .SLLI .x16 idxReg 3#6, .ADD .x31 .x31 .x16, .SD .x31 rs 0]
@[simp] theorem len_w4SdArr (rs idxReg : Reg) (base : Nat) : (w4SdArr rs idxReg base).length = 11 := by
  unfold w4SdArr; simp [loadConst7]

/-- Always 10 instructions: `rd := x29 + base + (idxReg << 7)`. Clobbers `x31`. -/
def w4LoadTblPtr (rd idxReg : Reg) (base : Nat) : List Instr :=
  loadConst7 rd base ++ [.ADD rd .x29 rd, .SLLI .x31 idxReg 7#6, .ADD rd rd .x31]
@[simp] theorem len_w4LoadTblPtr (rd idxReg : Reg) (base : Nat) : (w4LoadTblPtr rd idxReg base).length = 10 := by
  unfold w4LoadTblPtr; simp [loadConst7]

/-- Bitmask for 64-bit seed word `w ∈ 0..5` given total seed entropy `eBits`. -/
def seedWordMask (eBits w : Nat) : Nat :=
  let rem := eBits - 64 * w
  if rem == 0 then 0 else if 64 ≤ rem then 2 ^ 64 - 1 else 2 ^ rem - 1

/-- Local list flattener (identical to `BkzProgram.seq`). -/
def w4Seq : List (List Instr) → List Instr
  | [] => []
  | xs :: xss => xs ++ w4Seq xss

@[simp] theorem w4Seq_nil : w4Seq [] = [] := rfl
@[simp] theorem w4Seq_cons (xs : List Instr) (xss : List (List Instr)) :
    w4Seq (xs :: xss) = xs ++ w4Seq xss := rfl

/-! ## Config-Invariant Wave-4 Instruction Indices -/

def W4_EXT_CODE_LEN : Nat := 4906
def W4_TOTAL_CODE_LEN : Nat := 13451
def IDX_W4_DONE_TRAMPOLINE : Nat := 13449

def IDX_W4_ENTRY : Nat := 8545
def IDX_W4_DONE_EXIT : Nat := 8582
def IDX_W4_SLIDE_INIT : Nat := 8583
def IDX_W4_SLIDE_SNAP_P_LOOP : Nat := 8664
def IDX_W4_SLIDE_SNAP_D_INIT : Nat := 8742
def IDX_W4_SLIDE_SNAP_D_LOOP : Nat := 8751
def IDX_W4_SLIDE_DISPATCH : Nat := 8830
def IDX_W4_SLIDE_FIND_P : Nat := 8843
def IDX_W4_SLIDE_GOT_P : Nat := 8849
def IDX_W4_SLIDE_P_NO_PREV : Nat := 8883
def IDX_W4_SLIDE_P_NO_CUR : Nat := 8887
def IDX_W4_SLIDE_P_STOP_OK : Nat := 8907
def IDX_W4_SLIDE_CHK_D : Nat := 8909
def IDX_W4_SLIDE_FIND_D : Nat := 8922
def IDX_W4_SLIDE_GOT_D : Nat := 8928
def IDX_W4_SLIDE_CHK_TAIL : Nat := 8949
def IDX_W4_TAIL_DISPATCH : Nat := 8997
def IDX_W4_SLIDE_CALL : Nat := 9015
def IDX_W4_SLIDE_AFTER_CALL : Nat := 9059
def IDX_W4_SLIDE_SCAN_P : Nat := 9068
def IDX_W4_SLIDE_SP_NO_PREV : Nat := 9183
def IDX_W4_SLIDE_SP_NO_CUR : Nat := 9187
def IDX_W4_SLIDE_SCAN_P_NEXT : Nat := 9219
def IDX_W4_SLIDE_SCAN_D_INIT : Nat := 9239
def IDX_W4_SLIDE_SCAN_D : Nat := 9248
def IDX_W4_SLIDE_SD_NO_NEXT : Nat := 9346
def IDX_W4_SLIDE_SCAN_D_NEXT : Nat := 9398
def IDX_W4_TAIL_AFTER_CALL : Nat := 9418
def IDX_W4_TAIL_CHK_P : Nat := 9427
def IDX_W4_TAIL_CHK_D_INIT : Nat := 9507
def IDX_W4_TAIL_CHK_D : Nat := 9516
def IDX_W4_TAIL_BACK_TO_MAIN : Nat := 9597
def IDX_W4_TAIL_BND_OK : Nat := 9608
def IDX_W4_CELL_EQ_SUB : Nat := 9641
def IDX_W4_CELL_EQ_LOOP : Nat := 9650
def IDX_W4_CELL_EQ_YES : Nat := 9661
def IDX_W4_CELL_EQ_NO : Nat := 9663
def IDX_W4_LOG2_SUB : Nat := 9665
def IDX_W4_LOG2_NO_LO : Nat := 9676
def IDX_W4_LOG2_NORM : Nat := 9680
def IDX_W4_LOG2_NORM_DONE : Nat := 9685
def IDX_W4_LOG2_NO_MERGE : Nat := 9691
def IDX_W4_LOG2_SQ_LOOP : Nat := 9698
def IDX_W4_LOG2_SQ_BIT0 : Nat := 9708
def IDX_W4_LOG2_SQ_DONE : Nat := 9710
def IDX_W4_DRAW_SEED_SUB : Nat := 9713
def IDX_W4_ESCAPE : Nat := 9852
def IDX_W4_ESC_LOG_LOOP : Nat := 9853
def IDX_W4_ESC_LOG_DONE : Nat := 9885
def IDX_W4_ESC_SCAN : Nat := 9897
def IDX_W4_ESC_FOUND : Nat := 9945
def IDX_W4_ESC_DISPATCH : Nat := 9985
def IDX_W4_ESC_LAUNCH : Nat := 10043
def IDX_W4_ESC_USE_BETA : Nat := 10056
def IDX_W4_ESC_SET_BOUNDS : Nat := 10061
def IDX_W4_ESC_STOP_OK : Nat := 10067
def IDX_W4_PREP : Nat := 10079
def IDX_W4_PREP_LOG_LOOP : Nat := 10080
def IDX_W4_PREP_LOG_DONE : Nat := 10112
def IDX_W4_PREP_ARGMIN_LOOP : Nat := 10125
def IDX_W4_PREP_ARGMIN_NEXT : Nat := 10144
def IDX_W4_PREP_ARGMIN_DONE : Nat := 10146
def IDX_W4_PREP_DIFF_LOOP : Nat := 10175
def IDX_W4_PREP_DIFF_DONE : Nat := 10237
def IDX_W4_PREP_GP_OUTER : Nat := 10242
def IDX_W4_PREP_GP_INNER : Nat := 10270
def IDX_W4_PREP_GP_NEXT : Nat := 10300
def IDX_W4_PREP_GP_UPD : Nat := 10302
def IDX_W4_PREP_GP_DONE : Nat := 10327
def IDX_W4_PREP_GE_OUTER : Nat := 10332
def IDX_W4_PREP_GE_INNER : Nat := 10361
def IDX_W4_PREP_GE_NEXT : Nat := 10392
def IDX_W4_PREP_GE_UPD : Nat := 10394
def IDX_W4_PREP_GE_DONE : Nat := 10419
def IDX_W4_PREP_HALF_LOOP : Nat := 10446
def IDX_W4_PREP_HALF_TOP : Nat := 10453
def IDX_W4_PREP_MU_J_LOOP : Nat := 10468
def IDX_W4_PREP_MU_I_LOOP : Nat := 10497
def IDX_W4_PREP_MU_NZ : Nat := 10553
def IDX_W4_PREP_MU_ZERO : Nat := 10563
def IDX_W4_PREP_MU_CPY_INIT : Nat := 10570
def IDX_W4_PREP_MU_CPY : Nat := 10571
def IDX_W4_PREP_MU_DIV : Nat := 10582
def IDX_W4_PREP_MU_J_NEXT : Nat := 10687
def IDX_W4_BABAI_SUB : Nat := 10707
def IDX_W4_BABAI_I_LOOP : Nat := 10807
def IDX_W4_BABAI_UNPACK_NZ : Nat := 10847
def IDX_W4_BABAI_ZERO_W0 : Nat := 10851
def IDX_W4_BABAI_BITS_INIT : Nat := 10858
def IDX_W4_BABAI_BITS_LOOP : Nat := 10868
def IDX_W4_BABAI_BITS_NEXT : Nat := 10901
def IDX_W4_BABAI_BITS_TRIM : Nat := 10903
def IDX_W4_BABAI_TRIM_LOOP : Nat := 10914
def IDX_W4_BABAI_TRIM_DONE : Nat := 10924
def IDX_W4_BABAI_ACC_INIT : Nat := 10925
def IDX_W4_BABAI_J_LOOP : Nat := 10944
def IDX_W4_BABAI_J_U2 : Nat := 10991
def IDX_W4_BABAI_J_MU : Nat := 11006
def IDX_W4_BABAI_ROUND : Nat := 11108
def IDX_W4_BABAI_SHR_CPY : Nat := 11162
def IDX_W4_BABAI_SHR_ZERO : Nat := 11173
def IDX_W4_BABAI_SHR_ADJ : Nat := 11177
def IDX_W4_BABAI_LOW_LIM_OK : Nat := 11184
def IDX_W4_BABAI_LOW_CHK : Nat := 11185
def IDX_W4_BABAI_DEC_ONE : Nat := 11194
def IDX_W4_BABAI_STORE_U : Nat := 11236
def IDX_W4_BABAI_ST_U2 : Nat := 11280
def IDX_W4_BABAI_ST_DO : Nat := 11295
def IDX_W4_BABAI_SHL_NZ : Nat := 11323
def IDX_W4_BABAI_SHL_Z : Nat := 11333
def IDX_W4_BABAI_SHL_C_INIT : Nat := 11340
def IDX_W4_BABAI_SHL_C : Nat := 11341
def IDX_W4_BABAI_REM_SUB : Nat := 11352
def IDX_W4_BABAI_PACK_LOOP : Nat := 11424
def IDX_W4_BABAI_PACK_NEXT : Nat := 11469
def IDX_W4_BABAI_PACK_DONE : Nat := 11471
def IDX_W4_BABAI_I_NEXT : Nat := 11481
def IDX_W4_BABAI_RET : Nat := 11503
def IDX_W4_TABLE_FILL : Nat := 11513
def IDX_W4_TF_LOOP : Nat := 11522
def IDX_W4_BITONIC : Nat := 11687
def IDX_W4_BIT_K_LOOP : Nat := 11699
def IDX_W4_BIT_J_LOOP : Nat := 11703
def IDX_W4_BIT_I_LOOP : Nat := 11706
def IDX_W4_BIT_CMP_NEXT_4 : Nat := 11741
def IDX_W4_BIT_CMP_NEXT_3 : Nat := 11750
def IDX_W4_BIT_CMP_NEXT_2 : Nat := 11759
def IDX_W4_BIT_CMP_NEXT_1 : Nat := 11768
def IDX_W4_BIT_CMP_NEXT_0 : Nat := 11777
def IDX_W4_BIT_CMP_LT : Nat := 11778
def IDX_W4_BIT_CMP_DONE : Nat := 11779
def IDX_W4_BIT_DESC : Nat := 11788
def IDX_W4_BIT_DO_SWAP : Nat := 11791
def IDX_W4_BIT_I_NEXT : Nat := 11835
def IDX_W4_BIT_J_NEXT : Nat := 11837
def IDX_W4_BIT_K_NEXT : Nat := 11839
def IDX_W4_ADJ_SCAN : Nat := 11841
def IDX_W4_ADJ_LOOP : Nat := 11852
def IDX_W4_ADJ_NEXT : Nat := 12053
def IDX_W4_QUERY_INIT : Nat := 12055
def IDX_W4_QUERY_LOOP : Nat := 12135
def IDX_W4_QDEC_2 : Nat := 12187
def IDX_W4_QDEC_1 : Nat := 12189
def IDX_W4_QDEC_0 : Nat := 12191
def IDX_W4_QDEC_STORE : Nat := 12192
def IDX_W4_BSEARCH_LOOP : Nat := 12254
def IDX_W4_BSEARCH_ADV : Nat := 12347
def IDX_W4_BSEARCH_NOADV : Nat := 12348
def IDX_W4_BSEARCH_CHK : Nat := 12350
def IDX_W4_RECONSTRUCT : Nat := 12674
def IDX_W4_REC_DU_LOOP : Nat := 12914
def IDX_W4_REC_VEC_INIT : Nat := 13026
def IDX_W4_REC_C_LOOP : Nat := 13045
def IDX_W4_REC_CJ_LOOP : Nat := 13082
def IDX_W4_REC_NORM_ACC : Nat := 13246
def IDX_W4_REC_CMP : Nat := 13342
def IDX_W4_REC_STORE_LOOP : Nat := 13387

/-! ## Label-Aligned Wave-4 Basic-Block Segments -/

def segW4_ENTRY (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4Persist.base w4 + 0),
    [.ADDI .x6 .x0 1],
    [.BNE .x5 .x6 8, .JAL .x0 (jalOff 8556 IDX_W4_SLIDE_AFTER_CALL)],
    [.ADDI .x6 .x0 2],
    [.BNE .x5 .x6 8, .JAL .x0 (jalOff 8559 IDX_W4_TAIL_AFTER_CALL)],
    [.ADDI .x6 .x0 3],
    [.BNE .x5 .x6 8, .JAL .x0 (jalOff 8562 IDX_W4_ESC_DISPATCH)],
    loadConst5 .x8 (w4.w4MinDim),
    [.SLTU .x31 .x30 .x8, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 8570 IDX_W4_DONE_EXIT)],
    [.ADDI .x6 .x0 1],
    w4SdConst .x6 (W4Region.w4Persist.base w4 + 0),
    [.JAL .x0 (jalOff 8581 IDX_W4_SLIDE_INIT)]
  ]
@[simp] theorem len_segW4_ENTRY (w4 : W4Config) (esc : W4EscParams) :
    (segW4_ENTRY w4 esc).length = 37 := by
  unfold segW4_ENTRY; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_DONE_EXIT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.JAL .x0 (jalOff 8582 IDX_W4_DONE_TRAMPOLINE)]
  ]
@[simp] theorem len_segW4_DONE_EXIT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_DONE_EXIT w4 esc).length = 1 := by
  unfold segW4_DONE_EXIT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def blkW4_ENTRY (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [segW4_ENTRY w4 esc, segW4_DONE_EXIT w4 esc]
@[simp] theorem len_blkW4_ENTRY (w4 : W4Config) (esc : W4EscParams) :
    (blkW4_ENTRY w4 esc).length = 38 := by
  unfold blkW4_ENTRY; simp

def segW4_SLIDE_INIT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    loadConst5 .x8 (w4.w4SlideBeta),
    [.ADDI .x9 .x30 (-2)],
    [.DIVU .x9 .x9 .x8],
    [.ADDI .x9 .x9 1],
    w4SdConst .x9 (W4Region.w4Persist.base w4 + 120),
    [.ADDI .x10 .x0 1],
    [.SLL .x10 .x10 .x9],
    [.ADDI .x10 .x10 (-1)],
    w4SdConst .x10 (W4Region.w4Persist.base w4 + 104),
    [.ADDI .x9 .x30 (-1)],
    [.DIVU .x9 .x9 .x8],
    w4SdConst .x9 (W4Region.w4Persist.base w4 + 232),
    [.ADDI .x10 .x0 1],
    [.SLL .x10 .x10 .x9],
    [.ADDI .x10 .x10 (-1)],
    w4SdConst .x10 (W4Region.w4Persist.base w4 + 112),
    loadConst11 .x10 (w4.w4SlideFuel),
    w4SdConst .x10 (W4Region.w4Persist.base w4 + 32),
    w4SdConst .x0 (W4Region.w4ZRaw.base w4 + 0)
  ]
@[simp] theorem len_segW4_SLIDE_INIT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_INIT w4 esc).length = 81 := by
  unfold segW4_SLIDE_INIT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_SNAP_P_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 120),
    [.BLTU .x5 .x6 8, .JAL .x0 (jalOff 8683 IDX_W4_SLIDE_SNAP_D_INIT)],
    loadConst5 .x7 (w4.w4SlideBeta),
    [.MUL .x7 .x5 .x7],
    [.ADDI .x7 .x7 1],
    loadCellPtrReg .x18 .x7 (Kind.determinant.base) (Kind.determinant.stride),
    loadCellPtrReg .x20 .x5 (W4Region.w4SavedDet.base w4) (W4Region.w4SavedDet.stride w4),
    [.JAL .x1 (jalOff 8721 LEAF_COPY)],
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.ADDI .x5 .x5 1],
    w4SdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.JAL .x0 (jalOff 8741 IDX_W4_SLIDE_SNAP_P_LOOP)]
  ]
@[simp] theorem len_segW4_SLIDE_SNAP_P_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_SNAP_P_LOOP w4 esc).length = 78 := by
  unfold segW4_SLIDE_SNAP_P_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_SNAP_D_INIT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4SdConst .x0 (W4Region.w4ZRaw.base w4 + 0)
  ]
@[simp] theorem len_segW4_SLIDE_SNAP_D_INIT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_SNAP_D_INIT w4 esc).length = 9 := by
  unfold segW4_SLIDE_SNAP_D_INIT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_SNAP_D_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 232),
    [.BLTU .x5 .x6 8, .JAL .x0 (jalOff 8770 IDX_W4_SLIDE_DISPATCH)],
    loadConst5 .x7 (w4.w4SlideBeta),
    [.ADDI .x8 .x5 1],
    [.MUL .x7 .x8 .x7],
    loadCellPtrReg .x18 .x7 (Kind.determinant.base) (Kind.determinant.stride),
    [.ADDI .x8 .x5 16],
    loadCellPtrReg .x20 .x8 (W4Region.w4SavedDet.base w4) (W4Region.w4SavedDet.stride w4),
    [.JAL .x1 (jalOff 8809 LEAF_COPY)],
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.ADDI .x5 .x5 1],
    w4SdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.JAL .x0 (jalOff 8829 IDX_W4_SLIDE_SNAP_D_LOOP)]
  ]
@[simp] theorem len_segW4_SLIDE_SNAP_D_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_SNAP_D_LOOP w4 esc).length = 79 := by
  unfold segW4_SLIDE_SNAP_D_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def blkW4_SLIDE_INIT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [segW4_SLIDE_INIT w4 esc, segW4_SLIDE_SNAP_P_LOOP w4 esc, segW4_SLIDE_SNAP_D_INIT w4 esc, segW4_SLIDE_SNAP_D_LOOP w4 esc]
@[simp] theorem len_blkW4_SLIDE_INIT (w4 : W4Config) (esc : W4EscParams) :
    (blkW4_SLIDE_INIT w4 esc).length = 247 := by
  unfold blkW4_SLIDE_INIT; simp

def segW4_SLIDE_DISPATCH (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4Persist.base w4 + 104),
    [.BNE .x5 .x0 8, .JAL .x0 (jalOff 8840 IDX_W4_SLIDE_CHK_D)],
    [.ADDI .x6 .x0 0],
    [.ADDI .x7 .x0 1]
  ]
@[simp] theorem len_segW4_SLIDE_DISPATCH (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_DISPATCH w4 esc).length = 13 := by
  unfold segW4_SLIDE_DISPATCH; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_FIND_P (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.SRL .x8 .x5 .x6],
    [.AND .x8 .x8 .x7],
    [.BEQ .x8 .x0 8, .JAL .x0 (jalOff 8846 IDX_W4_SLIDE_GOT_P)],
    [.ADDI .x6 .x6 1],
    [.JAL .x0 (jalOff 8848 IDX_W4_SLIDE_FIND_P)]
  ]
@[simp] theorem len_segW4_SLIDE_FIND_P (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_FIND_P w4 esc).length = 6 := by
  unfold segW4_SLIDE_FIND_P; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_GOT_P (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.SLL .x8 .x7 .x6],
    [.XOR .x5 .x5 .x8],
    w4SdConst .x5 (W4Region.w4Persist.base w4 + 104),
    w4LdConst .x9 (W4Region.w4Persist.base w4 + 112),
    w4LdConst .x10 (W4Region.w4Persist.base w4 + 232),
    [.BNE .x6 .x0 8, .JAL .x0 (jalOff 8879 IDX_W4_SLIDE_P_NO_PREV)],
    [.ADDI .x11 .x6 (-1)],
    [.SLL .x11 .x7 .x11],
    [.OR .x9 .x9 .x11]
  ]
@[simp] theorem len_segW4_SLIDE_GOT_P (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_GOT_P w4 esc).length = 34 := by
  unfold segW4_SLIDE_GOT_P; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_P_NO_PREV (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x6 .x10 8, .JAL .x0 (jalOff 8884 IDX_W4_SLIDE_P_NO_CUR)],
    [.SLL .x11 .x7 .x6],
    [.OR .x9 .x9 .x11]
  ]
@[simp] theorem len_segW4_SLIDE_P_NO_PREV (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_P_NO_PREV w4 esc).length = 4 := by
  unfold segW4_SLIDE_P_NO_PREV; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_P_NO_CUR (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4SdConst .x9 (W4Region.w4Persist.base w4 + 112),
    loadConst5 .x8 (w4.w4SlideBeta),
    [.MUL .x21 .x6 .x8],
    [.ADD .x22 .x21 .x8],
    [.SLTU .x31 .x22 .x30, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 8905 IDX_W4_SLIDE_P_STOP_OK)],
    [.ADD .x22 .x30 .x0]
  ]
@[simp] theorem len_segW4_SLIDE_P_NO_CUR (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_P_NO_CUR w4 esc).length = 20 := by
  unfold segW4_SLIDE_P_NO_CUR; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_P_STOP_OK (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x23 .x0 0],
    [.JAL .x0 (jalOff 8908 IDX_W4_SLIDE_CALL)]
  ]
@[simp] theorem len_segW4_SLIDE_P_STOP_OK (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_P_STOP_OK w4 esc).length = 2 := by
  unfold segW4_SLIDE_P_STOP_OK; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_CHK_D (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4Persist.base w4 + 112),
    [.BNE .x5 .x0 8, .JAL .x0 (jalOff 8919 IDX_W4_SLIDE_CHK_TAIL)],
    [.ADDI .x6 .x0 0],
    [.ADDI .x7 .x0 1]
  ]
@[simp] theorem len_segW4_SLIDE_CHK_D (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_CHK_D w4 esc).length = 13 := by
  unfold segW4_SLIDE_CHK_D; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_FIND_D (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.SRL .x8 .x5 .x6],
    [.AND .x8 .x8 .x7],
    [.BEQ .x8 .x0 8, .JAL .x0 (jalOff 8925 IDX_W4_SLIDE_GOT_D)],
    [.ADDI .x6 .x6 1],
    [.JAL .x0 (jalOff 8927 IDX_W4_SLIDE_FIND_D)]
  ]
@[simp] theorem len_segW4_SLIDE_FIND_D (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_FIND_D w4 esc).length = 6 := by
  unfold segW4_SLIDE_FIND_D; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_GOT_D (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.SLL .x8 .x7 .x6],
    [.XOR .x5 .x5 .x8],
    w4SdConst .x5 (W4Region.w4Persist.base w4 + 112),
    loadConst5 .x8 (w4.w4SlideBeta),
    [.MUL .x21 .x6 .x8],
    [.ADDI .x21 .x21 1],
    [.ADD .x22 .x21 .x8],
    [.ADDI .x23 .x0 1],
    [.JAL .x0 (jalOff 8948 IDX_W4_SLIDE_CALL)]
  ]
@[simp] theorem len_segW4_SLIDE_GOT_D (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_GOT_D w4 esc).length = 21 := by
  unfold segW4_SLIDE_GOT_D; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_CHK_TAIL (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  [.JAL .x0 (jalOff 8949 IDX_W4_PREP)] ++ List.replicate 47 (.ADDI .x0 .x0 0)
@[simp] theorem len_segW4_SLIDE_CHK_TAIL (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_CHK_TAIL w4 esc).length = 48 := by
  unfold segW4_SLIDE_CHK_TAIL; simp

def segW4_TAIL_DISPATCH (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 232),
    loadConst5 .x8 (w4.w4SlideBeta),
    [.MUL .x21 .x6 .x8],
    [.ADDI .x21 .x21 1],
    [.ADD .x22 .x30 .x0],
    [.ADDI .x23 .x0 1]
  ]
@[simp] theorem len_segW4_TAIL_DISPATCH (w4 : W4Config) (esc : W4EscParams) :
    (segW4_TAIL_DISPATCH w4 esc).length = 18 := by
  unfold segW4_TAIL_DISPATCH; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_CALL (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x5 .x30 (-1)],
    w4SdConst .x5 (W3Region.w3Persist.base w4.bkzCfg + 16),
    loadConst5 .x5 (w4.bkzCfg.tours),
    w4SdConst .x5 (W3Region.w3Persist.base w4.bkzCfg + 8),
    w4SdConst .x0 (W3Region.w3Persist.base w4.bkzCfg + 24),
    w4SdConst .x0 (W3Region.w3Persist.base w4.bkzCfg + 32),
    [.ADDI .x24 .x0 0],
    [.JAL .x0 (jalOff 9058 IDX_W3_LAUNCH_SUB)]
  ]
@[simp] theorem len_segW4_SLIDE_CALL (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_CALL w4 esc).length = 44 := by
  unfold segW4_SLIDE_CALL; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_AFTER_CALL (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4SdConst .x0 (W4Region.w4ZRaw.base w4 + 0)
  ]
@[simp] theorem len_segW4_SLIDE_AFTER_CALL (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_AFTER_CALL w4 esc).length = 9 := by
  unfold segW4_SLIDE_AFTER_CALL; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_SCAN_P (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 120),
    [.BLTU .x5 .x6 8, .JAL .x0 (jalOff 9087 IDX_W4_SLIDE_SCAN_D_INIT)],
    loadConst5 .x7 (w4.w4SlideBeta),
    [.MUL .x7 .x5 .x7],
    [.ADDI .x7 .x7 1],
    loadCellPtrReg .x18 .x7 (Kind.determinant.base) (Kind.determinant.stride),
    loadCellPtrReg .x19 .x5 (W4Region.w4SavedDet.base w4) (W4Region.w4SavedDet.stride w4),
    [.JAL .x1 (jalOff 9125 IDX_W4_CELL_EQ_SUB)],
    [.BEQ .x10 .x0 8, .JAL .x0 (jalOff 9127 IDX_W4_SLIDE_SCAN_P_NEXT)],
    [.ADD .x20 .x19 .x0],
    [.JAL .x1 (jalOff 9129 LEAF_COPY)],
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.ADDI .x7 .x0 1],
    w4LdConst .x8 (W4Region.w4Persist.base w4 + 104),
    [.SLL .x9 .x7 .x5],
    [.OR .x8 .x8 .x9],
    w4SdConst .x8 (W4Region.w4Persist.base w4 + 104),
    w4LdConst .x8 (W4Region.w4Persist.base w4 + 112),
    w4LdConst .x10 (W4Region.w4Persist.base w4 + 232),
    [.BNE .x5 .x0 8, .JAL .x0 (jalOff 9179 IDX_W4_SLIDE_SP_NO_PREV)],
    [.ADDI .x9 .x5 (-1)],
    [.SLL .x9 .x7 .x9],
    [.OR .x8 .x8 .x9]
  ]
@[simp] theorem len_segW4_SLIDE_SCAN_P (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_SCAN_P w4 esc).length = 115 := by
  unfold segW4_SLIDE_SCAN_P; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_SP_NO_PREV (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x5 .x10 8, .JAL .x0 (jalOff 9184 IDX_W4_SLIDE_SP_NO_CUR)],
    [.SLL .x9 .x7 .x5],
    [.OR .x8 .x8 .x9]
  ]
@[simp] theorem len_segW4_SLIDE_SP_NO_PREV (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_SP_NO_PREV w4 esc).length = 4 := by
  unfold segW4_SLIDE_SP_NO_PREV; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_SP_NO_CUR (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4SdConst .x8 (W4Region.w4Persist.base w4 + 112),
    w4LdConst .x8 (W4Region.w4Persist.base w4 + 32),
    [.ADDI .x9 .x0 5],
    [.SLTU .x31 .x8 .x9, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 9208 IDX_W4_ESCAPE)],
    [.SUB .x8 .x8 .x9],
    w4SdConst .x8 (W4Region.w4Persist.base w4 + 32)
  ]
@[simp] theorem len_segW4_SLIDE_SP_NO_CUR (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_SP_NO_CUR w4 esc).length = 32 := by
  unfold segW4_SLIDE_SP_NO_CUR; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_SCAN_P_NEXT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.ADDI .x5 .x5 1],
    w4SdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.JAL .x0 (jalOff 9238 IDX_W4_SLIDE_SCAN_P)]
  ]
@[simp] theorem len_segW4_SLIDE_SCAN_P_NEXT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_SCAN_P_NEXT w4 esc).length = 20 := by
  unfold segW4_SLIDE_SCAN_P_NEXT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_SCAN_D_INIT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4SdConst .x0 (W4Region.w4ZRaw.base w4 + 0)
  ]
@[simp] theorem len_segW4_SLIDE_SCAN_D_INIT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_SCAN_D_INIT w4 esc).length = 9 := by
  unfold segW4_SLIDE_SCAN_D_INIT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_SCAN_D (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 232),
    [.BLTU .x5 .x6 8, .JAL .x0 (jalOff 9267 IDX_W4_SLIDE_DISPATCH)],
    loadConst5 .x7 (w4.w4SlideBeta),
    [.ADDI .x8 .x5 1],
    [.MUL .x7 .x8 .x7],
    loadCellPtrReg .x18 .x7 (Kind.determinant.base) (Kind.determinant.stride),
    [.ADDI .x8 .x5 16],
    loadCellPtrReg .x19 .x8 (W4Region.w4SavedDet.base w4) (W4Region.w4SavedDet.stride w4),
    [.JAL .x1 (jalOff 9306 IDX_W4_CELL_EQ_SUB)],
    [.BEQ .x10 .x0 8, .JAL .x0 (jalOff 9308 IDX_W4_SLIDE_SCAN_D_NEXT)],
    [.ADD .x20 .x19 .x0],
    [.JAL .x1 (jalOff 9310 LEAF_COPY)],
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.ADDI .x7 .x0 1],
    w4LdConst .x8 (W4Region.w4Persist.base w4 + 104),
    [.SLL .x9 .x7 .x5],
    [.OR .x8 .x8 .x9],
    [.ADDI .x9 .x5 1],
    w4LdConst .x10 (W4Region.w4Persist.base w4 + 120),
    [.BLTU .x9 .x10 8, .JAL .x0 (jalOff 9343 IDX_W4_SLIDE_SD_NO_NEXT)],
    [.SLL .x9 .x7 .x9],
    [.OR .x8 .x8 .x9]
  ]
@[simp] theorem len_segW4_SLIDE_SCAN_D (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_SCAN_D w4 esc).length = 98 := by
  unfold segW4_SLIDE_SCAN_D; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_SD_NO_NEXT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4SdConst .x8 (W4Region.w4Persist.base w4 + 104),
    w4LdConst .x8 (W4Region.w4Persist.base w4 + 112),
    [.SLL .x9 .x7 .x5],
    [.OR .x8 .x8 .x9],
    w4SdConst .x8 (W4Region.w4Persist.base w4 + 112),
    w4LdConst .x8 (W4Region.w4Persist.base w4 + 32),
    [.ADDI .x9 .x0 7],
    [.SLTU .x31 .x8 .x9, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 9387 IDX_W4_ESCAPE)],
    [.SUB .x8 .x8 .x9],
    w4SdConst .x8 (W4Region.w4Persist.base w4 + 32)
  ]
@[simp] theorem len_segW4_SLIDE_SD_NO_NEXT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_SD_NO_NEXT w4 esc).length = 52 := by
  unfold segW4_SLIDE_SD_NO_NEXT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_SLIDE_SCAN_D_NEXT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.ADDI .x5 .x5 1],
    w4SdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.JAL .x0 (jalOff 9417 IDX_W4_SLIDE_SCAN_D)]
  ]
@[simp] theorem len_segW4_SLIDE_SCAN_D_NEXT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_SLIDE_SCAN_D_NEXT w4 esc).length = 20 := by
  unfold segW4_SLIDE_SCAN_D_NEXT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_TAIL_AFTER_CALL (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4SdConst .x0 (W4Region.w4ZRaw.base w4 + 0)
  ]
@[simp] theorem len_segW4_TAIL_AFTER_CALL (w4 : W4Config) (esc : W4EscParams) :
    (segW4_TAIL_AFTER_CALL w4 esc).length = 9 := by
  unfold segW4_TAIL_AFTER_CALL; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_TAIL_CHK_P (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 120),
    [.BLTU .x5 .x6 8, .JAL .x0 (jalOff 9446 IDX_W4_TAIL_CHK_D_INIT)],
    loadConst5 .x7 (w4.w4SlideBeta),
    [.MUL .x7 .x5 .x7],
    [.ADDI .x7 .x7 1],
    loadCellPtrReg .x18 .x7 (Kind.determinant.base) (Kind.determinant.stride),
    loadCellPtrReg .x19 .x5 (W4Region.w4SavedDet.base w4) (W4Region.w4SavedDet.stride w4),
    [.JAL .x1 (jalOff 9484 IDX_W4_CELL_EQ_SUB)],
    [.BNE .x10 .x0 8, .JAL .x0 (jalOff 9486 IDX_W4_TAIL_BACK_TO_MAIN)],
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.ADDI .x5 .x5 1],
    w4SdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.JAL .x0 (jalOff 9506 IDX_W4_TAIL_CHK_P)]
  ]
@[simp] theorem len_segW4_TAIL_CHK_P (w4 : W4Config) (esc : W4EscParams) :
    (segW4_TAIL_CHK_P w4 esc).length = 80 := by
  unfold segW4_TAIL_CHK_P; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_TAIL_CHK_D_INIT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4SdConst .x0 (W4Region.w4ZRaw.base w4 + 0)
  ]
@[simp] theorem len_segW4_TAIL_CHK_D_INIT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_TAIL_CHK_D_INIT w4 esc).length = 9 := by
  unfold segW4_TAIL_CHK_D_INIT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_TAIL_CHK_D (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 232),
    [.BLTU .x5 .x6 8, .JAL .x0 (jalOff 9535 IDX_W4_TAIL_BND_OK)],
    loadConst5 .x7 (w4.w4SlideBeta),
    [.ADDI .x8 .x5 1],
    [.MUL .x7 .x8 .x7],
    loadCellPtrReg .x18 .x7 (Kind.determinant.base) (Kind.determinant.stride),
    [.ADDI .x8 .x5 16],
    loadCellPtrReg .x19 .x8 (W4Region.w4SavedDet.base w4) (W4Region.w4SavedDet.stride w4),
    [.JAL .x1 (jalOff 9574 IDX_W4_CELL_EQ_SUB)],
    [.BNE .x10 .x0 8, .JAL .x0 (jalOff 9576 IDX_W4_TAIL_BACK_TO_MAIN)],
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.ADDI .x5 .x5 1],
    w4SdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.JAL .x0 (jalOff 9596 IDX_W4_TAIL_CHK_D)]
  ]
@[simp] theorem len_segW4_TAIL_CHK_D (w4 : W4Config) (esc : W4EscParams) :
    (segW4_TAIL_CHK_D w4 esc).length = 81 := by
  unfold segW4_TAIL_CHK_D; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_TAIL_BACK_TO_MAIN (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x5 .x0 1],
    w4SdConst .x5 (W4Region.w4Persist.base w4 + 0),
    [.JAL .x0 (jalOff 9607 IDX_W4_SLIDE_AFTER_CALL)]
  ]
@[simp] theorem len_segW4_TAIL_BACK_TO_MAIN (w4 : W4Config) (esc : W4EscParams) :
    (segW4_TAIL_BACK_TO_MAIN w4 esc).length = 11 := by
  unfold segW4_TAIL_BACK_TO_MAIN; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_TAIL_BND_OK (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W3Region.w3Persist.base w4.bkzCfg + 72),
    [.BNE .x5 .x0 8, .JAL .x0 (jalOff 9618 IDX_W4_PREP)],
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 240),
    [.BNE .x6 .x0 8, .JAL .x0 (jalOff 9629 IDX_W4_ESCAPE)],
    [.ADDI .x6 .x6 (-1)],
    w4SdConst .x6 (W4Region.w4Persist.base w4 + 240),
    [.JAL .x0 (jalOff 9640 IDX_W4_TAIL_DISPATCH)]
  ]
@[simp] theorem len_segW4_TAIL_BND_OK (w4 : W4Config) (esc : W4EscParams) :
    (segW4_TAIL_BND_OK w4 esc).length = 33 := by
  unfold segW4_TAIL_BND_OK; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def blkW4_SLIDE_DISPATCH (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [segW4_SLIDE_DISPATCH w4 esc, segW4_SLIDE_FIND_P w4 esc, segW4_SLIDE_GOT_P w4 esc, segW4_SLIDE_P_NO_PREV w4 esc, segW4_SLIDE_P_NO_CUR w4 esc, segW4_SLIDE_P_STOP_OK w4 esc, segW4_SLIDE_CHK_D w4 esc, segW4_SLIDE_FIND_D w4 esc, segW4_SLIDE_GOT_D w4 esc, segW4_SLIDE_CHK_TAIL w4 esc, segW4_TAIL_DISPATCH w4 esc, segW4_SLIDE_CALL w4 esc, segW4_SLIDE_AFTER_CALL w4 esc, segW4_SLIDE_SCAN_P w4 esc, segW4_SLIDE_SP_NO_PREV w4 esc, segW4_SLIDE_SP_NO_CUR w4 esc, segW4_SLIDE_SCAN_P_NEXT w4 esc, segW4_SLIDE_SCAN_D_INIT w4 esc, segW4_SLIDE_SCAN_D w4 esc, segW4_SLIDE_SD_NO_NEXT w4 esc, segW4_SLIDE_SCAN_D_NEXT w4 esc, segW4_TAIL_AFTER_CALL w4 esc, segW4_TAIL_CHK_P w4 esc, segW4_TAIL_CHK_D_INIT w4 esc, segW4_TAIL_CHK_D w4 esc, segW4_TAIL_BACK_TO_MAIN w4 esc, segW4_TAIL_BND_OK w4 esc]
@[simp] theorem len_blkW4_SLIDE_DISPATCH (w4 : W4Config) (esc : W4EscParams) :
    (blkW4_SLIDE_DISPATCH w4 esc).length = 811 := by
  unfold blkW4_SLIDE_DISPATCH; simp

def segW4_CELL_EQ_SUB (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.LD .x11 .x18 (-16)],
    [.LD .x12 .x19 (-16)],
    [.BEQ .x11 .x12 8, .JAL .x0 (jalOff 9644 IDX_W4_CELL_EQ_NO)],
    [.LD .x13 .x18 (-8)],
    [.LD .x14 .x19 (-8)],
    [.BEQ .x13 .x14 8, .JAL .x0 (jalOff 9648 IDX_W4_CELL_EQ_NO)],
    [.ADDI .x12 .x0 0]
  ]
@[simp] theorem len_segW4_CELL_EQ_SUB (w4 : W4Config) (esc : W4EscParams) :
    (segW4_CELL_EQ_SUB w4 esc).length = 9 := by
  unfold segW4_CELL_EQ_SUB; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_CELL_EQ_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x12 .x11 8, .JAL .x0 (jalOff 9651 IDX_W4_CELL_EQ_YES)],
    [.SLLI .x13 .x12 3#6],
    [.ADD .x14 .x18 .x13],
    [.LD .x10 .x14 0],
    [.ADD .x14 .x19 .x13],
    [.LD .x13 .x14 0],
    [.BEQ .x10 .x13 8, .JAL .x0 (jalOff 9658 IDX_W4_CELL_EQ_NO)],
    [.ADDI .x12 .x12 1],
    [.JAL .x0 (jalOff 9660 IDX_W4_CELL_EQ_LOOP)]
  ]
@[simp] theorem len_segW4_CELL_EQ_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_CELL_EQ_LOOP w4 esc).length = 11 := by
  unfold segW4_CELL_EQ_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_CELL_EQ_YES (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x10 .x0 1],
    [.JALR .x0 .x1 0]
  ]
@[simp] theorem len_segW4_CELL_EQ_YES (w4 : W4Config) (esc : W4EscParams) :
    (segW4_CELL_EQ_YES w4 esc).length = 2 := by
  unfold segW4_CELL_EQ_YES; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_CELL_EQ_NO (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x10 .x0 0],
    [.JALR .x0 .x1 0]
  ]
@[simp] theorem len_segW4_CELL_EQ_NO (w4 : W4Config) (esc : W4EscParams) :
    (segW4_CELL_EQ_NO w4 esc).length = 2 := by
  unfold segW4_CELL_EQ_NO; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_LOG2_SUB (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.LD .x11 .x10 (-16)],
    [.ADDI .x12 .x11 (-1)],
    [.SLLI .x12 .x12 3#6],
    [.ADD .x12 .x10 .x12],
    [.LD .x13 .x12 0],
    [.ADDI .x14 .x0 0],
    [.ADDI .x15 .x0 2],
    [.SLTU .x31 .x11 .x15, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 9674 IDX_W4_LOG2_NO_LO)],
    [.LD .x14 .x12 (-8)]
  ]
@[simp] theorem len_segW4_LOG2_SUB (w4 : W4Config) (esc : W4EscParams) :
    (segW4_LOG2_SUB w4 esc).length = 11 := by
  unfold segW4_LOG2_SUB; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_LOG2_NO_LO (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x15 .x0 0],
    [.ADDI .x16 .x0 1],
    [.SLLI .x16 .x16 31#6],
    [.ADD .x12 .x13 .x0]
  ]
@[simp] theorem len_segW4_LOG2_NO_LO (w4 : W4Config) (esc : W4EscParams) :
    (segW4_LOG2_NO_LO w4 esc).length = 4 := by
  unfold segW4_LOG2_NO_LO; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_LOG2_NORM (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x12 .x16 8, .JAL .x0 (jalOff 9681 IDX_W4_LOG2_NORM_DONE)],
    [.SLLI .x12 .x12 1#6],
    [.ADDI .x15 .x15 1],
    [.JAL .x0 (jalOff 9684 IDX_W4_LOG2_NORM)]
  ]
@[simp] theorem len_segW4_LOG2_NORM (w4 : W4Config) (esc : W4EscParams) :
    (segW4_LOG2_NORM w4 esc).length = 5 := by
  unfold segW4_LOG2_NORM; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_LOG2_NORM_DONE (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BNE .x15 .x0 8, .JAL .x0 (jalOff 9686 IDX_W4_LOG2_NO_MERGE)],
    [.ADDI .x31 .x0 32],
    [.SUB .x31 .x31 .x15],
    [.SRL .x14 .x14 .x31],
    [.OR .x12 .x12 .x14]
  ]
@[simp] theorem len_segW4_LOG2_NORM_DONE (w4 : W4Config) (esc : W4EscParams) :
    (segW4_LOG2_NORM_DONE w4 esc).length = 6 := by
  unfold segW4_LOG2_NORM_DONE; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_LOG2_NO_MERGE (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.SLLI .x11 .x11 5#6],
    [.SUB .x11 .x11 .x15],
    [.ADDI .x11 .x11 (-1)],
    [.ADDI .x14 .x0 0],
    [.ADDI .x15 .x0 16],
    [.ADDI .x16 .x0 1],
    [.SLLI .x16 .x16 32#6]
  ]
@[simp] theorem len_segW4_LOG2_NO_MERGE (w4 : W4Config) (esc : W4EscParams) :
    (segW4_LOG2_NO_MERGE w4 esc).length = 7 := by
  unfold segW4_LOG2_NO_MERGE; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_LOG2_SQ_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BNE .x15 .x0 8, .JAL .x0 (jalOff 9699 IDX_W4_LOG2_SQ_DONE)],
    [.MUL .x12 .x12 .x12],
    [.SRLI .x12 .x12 31#6],
    [.SLLI .x14 .x14 1#6],
    [.SLTU .x31 .x12 .x16, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 9705 IDX_W4_LOG2_SQ_BIT0)],
    [.ADDI .x14 .x14 1],
    [.SRLI .x12 .x12 1#6]
  ]
@[simp] theorem len_segW4_LOG2_SQ_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_LOG2_SQ_LOOP w4 esc).length = 10 := by
  unfold segW4_LOG2_SQ_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_LOG2_SQ_BIT0 (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x15 .x15 (-1)],
    [.JAL .x0 (jalOff 9709 IDX_W4_LOG2_SQ_LOOP)]
  ]
@[simp] theorem len_segW4_LOG2_SQ_BIT0 (w4 : W4Config) (esc : W4EscParams) :
    (segW4_LOG2_SQ_BIT0 w4 esc).length = 2 := by
  unfold segW4_LOG2_SQ_BIT0; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_LOG2_SQ_DONE (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.SLLI .x11 .x11 16#6],
    [.OR .x10 .x11 .x14],
    [.JALR .x0 .x1 0]
  ]
@[simp] theorem len_segW4_LOG2_SQ_DONE (w4 : W4Config) (esc : W4EscParams) :
    (segW4_LOG2_SQ_DONE w4 esc).length = 3 := by
  unfold segW4_LOG2_SQ_DONE; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_DRAW_SEED_SUB (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x5 .x0 2],
    [.ECALL],
    loadConst11 .x11 (seedWordMask w4.eBits 0),
    [.AND .x10 .x10 .x11],
    w4SdConst .x10 (W4Region.w4QueryBuf.base w4 + 40),
    [.ADDI .x5 .x0 2],
    [.ECALL],
    loadConst11 .x11 (seedWordMask w4.eBits 1),
    [.AND .x10 .x10 .x11],
    w4SdConst .x10 (W4Region.w4QueryBuf.base w4 + 48),
    [.ADDI .x5 .x0 2],
    [.ECALL],
    loadConst11 .x11 (seedWordMask w4.eBits 2),
    [.AND .x10 .x10 .x11],
    w4SdConst .x10 (W4Region.w4QueryBuf.base w4 + 56),
    [.ADDI .x5 .x0 2],
    [.ECALL],
    loadConst11 .x11 (seedWordMask w4.eBits 3),
    [.AND .x10 .x10 .x11],
    w4SdConst .x10 (W4Region.w4QueryBuf.base w4 + 64),
    [.ADDI .x5 .x0 2],
    [.ECALL],
    loadConst11 .x11 (seedWordMask w4.eBits 4),
    [.AND .x10 .x10 .x11],
    w4SdConst .x10 (W4Region.w4QueryBuf.base w4 + 72),
    [.ADDI .x5 .x0 2],
    [.ECALL],
    loadConst11 .x11 (seedWordMask w4.eBits 5),
    [.AND .x10 .x10 .x11],
    w4SdConst .x10 (W4Region.w4QueryBuf.base w4 + 80),
    [.JALR .x0 .x1 0]
  ]
@[simp] theorem len_segW4_DRAW_SEED_SUB (w4 : W4Config) (esc : W4EscParams) :
    (segW4_DRAW_SEED_SUB w4 esc).length = 139 := by
  unfold segW4_DRAW_SEED_SUB; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def blkW4_CELL_EQ_SUB (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [segW4_CELL_EQ_SUB w4 esc, segW4_CELL_EQ_LOOP w4 esc, segW4_CELL_EQ_YES w4 esc, segW4_CELL_EQ_NO w4 esc, segW4_LOG2_SUB w4 esc, segW4_LOG2_NO_LO w4 esc, segW4_LOG2_NORM w4 esc, segW4_LOG2_NORM_DONE w4 esc, segW4_LOG2_NO_MERGE w4 esc, segW4_LOG2_SQ_LOOP w4 esc, segW4_LOG2_SQ_BIT0 w4 esc, segW4_LOG2_SQ_DONE w4 esc, segW4_DRAW_SEED_SUB w4 esc]
@[simp] theorem len_blkW4_CELL_EQ_SUB (w4 : W4Config) (esc : W4EscParams) :
    (blkW4_CELL_EQ_SUB w4 esc).length = 211 := by
  unfold blkW4_CELL_EQ_SUB; simp

def segW4_ESCAPE (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x5 .x0 0]
  ]
@[simp] theorem len_segW4_ESCAPE (w4 : W4Config) (esc : W4EscParams) :
    (segW4_ESCAPE w4 esc).length = 1 := by
  unfold segW4_ESCAPE; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_ESC_LOG_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.SLTU .x31 .x30 .x5, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 9855 IDX_W4_ESC_LOG_DONE)],
    loadCellPtrReg .x10 .x5 (Kind.determinant.base) (Kind.determinant.stride),
    [.JAL .x1 (jalOff 9871 IDX_W4_LOG2_SUB)],
    w4SdArr .x10 .x5 (W4Region.w4LogW.base w4),
    [.ADDI .x5 .x5 1],
    [.JAL .x0 (jalOff 9884 IDX_W4_ESC_LOG_LOOP)]
  ]
@[simp] theorem len_segW4_ESC_LOG_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_ESC_LOG_LOOP w4 esc).length = 32 := by
  unfold segW4_ESC_LOG_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_ESC_LOG_DONE (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdArr .x7 .x30 (W4Region.w4LogW.base w4),
    [.ADDI .x5 .x0 1]
  ]
@[simp] theorem len_segW4_ESC_LOG_DONE (w4 : W4Config) (esc : W4EscParams) :
    (segW4_ESC_LOG_DONE w4 esc).length = 12 := by
  unfold segW4_ESC_LOG_DONE; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_ESC_SCAN (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x5 .x30 8, .JAL .x0 (jalOff 9898 IDX_W4_DONE_EXIT)],
    w4LdArr .x8 .x5 (W4Region.w4LogW.base w4),
    [.MUL .x9 .x8 .x30],
    loadConst7 .x10 (esc.escA),
    loadConst7 .x11 (esc.escB),
    [.MUL .x11 .x11 .x5],
    [.ADD .x10 .x10 .x11],
    [.MUL .x12 .x5 .x30],
    [.MUL .x10 .x10 .x12],
    [.ADD .x9 .x9 .x10],
    [.MUL .x13 .x7 .x5],
    loadConst7 .x14 (esc.escT2Log2),
    [.MUL .x14 .x14 .x12],
    [.ADD .x13 .x13 .x14],
    [.SLTU .x31 .x9 .x13, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 9942 IDX_W4_ESC_FOUND)],
    [.ADDI .x5 .x5 1],
    [.JAL .x0 (jalOff 9944 IDX_W4_ESC_SCAN)]
  ]
@[simp] theorem len_segW4_ESC_SCAN (w4 : W4Config) (esc : W4EscParams) :
    (segW4_ESC_SCAN w4 esc).length = 48 := by
  unfold segW4_ESC_SCAN; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_ESC_FOUND (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x8 .x0 1],
    [.BNE .x5 .x8 8, .JAL .x0 (jalOff 9947 IDX_W4_DONE_EXIT)],
    w4SdConst .x5 (W4Region.w4Persist.base w4 + 8),
    w4SdConst .x0 (W4Region.w4Persist.base w4 + 16),
    w4SdConst .x0 (W4Region.w4Persist.base w4 + 24),
    [.ADDI .x8 .x0 3],
    w4SdConst .x8 (W4Region.w4Persist.base w4 + 0)
  ]
@[simp] theorem len_segW4_ESC_FOUND (w4 : W4Config) (esc : W4EscParams) :
    (segW4_ESC_FOUND w4 esc).length = 40 := by
  unfold segW4_ESC_FOUND; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_ESC_DISPATCH (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4Persist.base w4 + 16),
    loadConst5 .x6 (esc.escTours),
    [.BLTU .x5 .x6 8, .JAL .x0 (jalOff 10000 IDX_W4_DONE_EXIT)],
    w4LdConst .x7 (W4Region.w4Persist.base w4 + 24),
    w4LdConst .x8 (W4Region.w4Persist.base w4 + 8),
    [.ADDI .x9 .x8 (-1)],
    [.SLTU .x31 .x7 .x9, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 10022 IDX_W4_ESC_LAUNCH)],
    [.ADDI .x5 .x5 1],
    w4SdConst .x5 (W4Region.w4Persist.base w4 + 16),
    w4SdConst .x0 (W4Region.w4Persist.base w4 + 24),
    [.JAL .x0 (jalOff 10042 IDX_W4_ESC_DISPATCH)]
  ]
@[simp] theorem len_segW4_ESC_DISPATCH (w4 : W4Config) (esc : W4EscParams) :
    (segW4_ESC_DISPATCH w4 esc).length = 58 := by
  unfold segW4_ESC_DISPATCH; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_ESC_LAUNCH (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    loadConst5 .x6 (esc.escTours1),
    [.BLTU .x5 .x6 8, .JAL .x0 (jalOff 10049 IDX_W4_ESC_USE_BETA)],
    loadConst5 .x9 (w4.bkzCfg.betaLvl1),
    [.JAL .x0 (jalOff 10055 IDX_W4_ESC_SET_BOUNDS)]
  ]
@[simp] theorem len_segW4_ESC_LAUNCH (w4 : W4Config) (esc : W4EscParams) :
    (segW4_ESC_LAUNCH w4 esc).length = 13 := by
  unfold segW4_ESC_LAUNCH; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_ESC_USE_BETA (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    loadConst5 .x9 (w4.bkzCfg.beta)
  ]
@[simp] theorem len_segW4_ESC_USE_BETA (w4 : W4Config) (esc : W4EscParams) :
    (segW4_ESC_USE_BETA w4 esc).length = 5 := by
  unfold segW4_ESC_USE_BETA; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_ESC_SET_BOUNDS (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADD .x21 .x7 .x0],
    [.ADD .x22 .x7 .x9],
    [.SLTU .x31 .x22 .x8, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 10065 IDX_W4_ESC_STOP_OK)],
    [.ADD .x22 .x8 .x0]
  ]
@[simp] theorem len_segW4_ESC_SET_BOUNDS (w4 : W4Config) (esc : W4EscParams) :
    (segW4_ESC_SET_BOUNDS w4 esc).length = 6 := by
  unfold segW4_ESC_SET_BOUNDS; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_ESC_STOP_OK (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x23 .x0 0],
    [.ADDI .x7 .x7 1],
    w4SdConst .x7 (W4Region.w4Persist.base w4 + 24),
    [.JAL .x0 (jalOff 10078 IDX_W4_SLIDE_CALL)]
  ]
@[simp] theorem len_segW4_ESC_STOP_OK (w4 : W4Config) (esc : W4EscParams) :
    (segW4_ESC_STOP_OK w4 esc).length = 12 := by
  unfold segW4_ESC_STOP_OK; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def blkW4_ESCAPE (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [segW4_ESCAPE w4 esc, segW4_ESC_LOG_LOOP w4 esc, segW4_ESC_LOG_DONE w4 esc, segW4_ESC_SCAN w4 esc, segW4_ESC_FOUND w4 esc, segW4_ESC_DISPATCH w4 esc, segW4_ESC_LAUNCH w4 esc, segW4_ESC_USE_BETA w4 esc, segW4_ESC_SET_BOUNDS w4 esc, segW4_ESC_STOP_OK w4 esc]
@[simp] theorem len_blkW4_ESCAPE (w4 : W4Config) (esc : W4EscParams) :
    (blkW4_ESCAPE w4 esc).length = 227 := by
  unfold blkW4_ESCAPE; simp

def segW4_PREP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x5 .x0 0]
  ]
@[simp] theorem len_segW4_PREP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP w4 esc).length = 1 := by
  unfold segW4_PREP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_LOG_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.SLTU .x31 .x30 .x5, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 10082 IDX_W4_PREP_LOG_DONE)],
    loadCellPtrReg .x10 .x5 (Kind.determinant.base) (Kind.determinant.stride),
    [.JAL .x1 (jalOff 10098 IDX_W4_LOG2_SUB)],
    w4SdArr .x10 .x5 (W4Region.w4LogW.base w4),
    [.ADDI .x5 .x5 1],
    [.JAL .x0 (jalOff 10111 IDX_W4_PREP_LOG_LOOP)]
  ]
@[simp] theorem len_segW4_PREP_LOG_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_LOG_LOOP w4 esc).length = 32 := by
  unfold segW4_PREP_LOG_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_LOG_DONE (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADD .x7 .x30 .x0],
    w4LdArr .x8 .x30 (W4Region.w4LogW.base w4),
    [.ADDI .x5 .x0 1]
  ]
@[simp] theorem len_segW4_PREP_LOG_DONE (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_LOG_DONE w4 esc).length = 13 := by
  unfold segW4_PREP_LOG_DONE; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_ARGMIN_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x5 .x30 8, .JAL .x0 (jalOff 10126 IDX_W4_PREP_ARGMIN_DONE)],
    w4LdArr .x9 .x5 (W4Region.w4LogW.base w4),
    [.MUL .x10 .x9 .x7],
    [.MUL .x11 .x8 .x5],
    [.BLTU .x10 .x11 8, .JAL .x0 (jalOff 10141 IDX_W4_PREP_ARGMIN_NEXT)],
    [.ADD .x7 .x5 .x0],
    [.ADD .x8 .x9 .x0]
  ]
@[simp] theorem len_segW4_PREP_ARGMIN_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_ARGMIN_LOOP w4 esc).length = 19 := by
  unfold segW4_PREP_ARGMIN_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_ARGMIN_NEXT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x5 .x5 1],
    [.JAL .x0 (jalOff 10145 IDX_W4_PREP_ARGMIN_LOOP)]
  ]
@[simp] theorem len_segW4_PREP_ARGMIN_NEXT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_ARGMIN_NEXT w4 esc).length = 2 := by
  unfold segW4_PREP_ARGMIN_NEXT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_ARGMIN_DONE (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4SdConst .x7 (W4Region.w4Persist.base w4 + 40),
    w4SdConst .x7 (W4Region.w4ZRaw.base w4 + 56),
    loadConst5 .x8 (esc.mDetMin),
    [.SLTU .x31 .x7 .x8, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 10171 IDX_W4_DONE_EXIT)],
    [.ADDI .x8 .x0 1],
    [.SLLI .x8 .x8 40#6],
    [.ADDI .x5 .x0 0]
  ]
@[simp] theorem len_segW4_PREP_ARGMIN_DONE (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_ARGMIN_DONE w4 esc).length = 29 := by
  unfold segW4_PREP_ARGMIN_DONE; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_DIFF_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x5 .x7 8, .JAL .x0 (jalOff 10176 IDX_W4_PREP_DIFF_DONE)],
    w4LdArr .x9 .x5 (W4Region.w4LogW.base w4),
    [.ADDI .x10 .x5 1],
    w4LdArr .x11 .x10 (W4Region.w4LogW.base w4),
    [.SUB .x11 .x11 .x9],
    [.ADD .x11 .x11 .x8],
    w4SdArr .x11 .x5 (W4Region.w4LogW.base w4),
    w4SdArr .x0 .x5 (W4Region.w4P.base w4),
    w4SdArr .x0 .x5 (W4Region.w4E.base w4),
    [.ADDI .x5 .x5 1],
    [.JAL .x0 (jalOff 10236 IDX_W4_PREP_DIFF_LOOP)]
  ]
@[simp] theorem len_segW4_PREP_DIFF_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_DIFF_LOOP w4 esc).length = 62 := by
  unfold segW4_PREP_DIFF_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_DIFF_DONE (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    loadConst5 .x6 (w4.bBits)
  ]
@[simp] theorem len_segW4_PREP_DIFF_DONE (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_DIFF_DONE w4 esc).length = 5 := by
  unfold segW4_PREP_DIFF_DONE; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_GP_OUTER (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BNE .x6 .x0 8, .JAL .x0 (jalOff 10243 IDX_W4_PREP_GP_DONE)],
    [.ADDI .x8 .x0 0],
    w4LdArr .x9 .x8 (W4Region.w4LogW.base w4),
    w4LdArr .x10 .x8 (W4Region.w4P.base w4),
    [.SLLI .x10 .x10 17#6],
    [.SUB .x9 .x9 .x10],
    [.ADDI .x5 .x0 1]
  ]
@[simp] theorem len_segW4_PREP_GP_OUTER (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_GP_OUTER w4 esc).length = 28 := by
  unfold segW4_PREP_GP_OUTER; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_GP_INNER (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x5 .x7 8, .JAL .x0 (jalOff 10271 IDX_W4_PREP_GP_UPD)],
    w4LdArr .x11 .x5 (W4Region.w4LogW.base w4),
    w4LdArr .x12 .x5 (W4Region.w4P.base w4),
    [.SLLI .x12 .x12 17#6],
    [.SUB .x11 .x11 .x12],
    [.BLTU .x9 .x11 8, .JAL .x0 (jalOff 10297 IDX_W4_PREP_GP_NEXT)],
    [.ADD .x9 .x11 .x0],
    [.ADD .x8 .x5 .x0]
  ]
@[simp] theorem len_segW4_PREP_GP_INNER (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_GP_INNER w4 esc).length = 30 := by
  unfold segW4_PREP_GP_INNER; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_GP_NEXT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x5 .x5 1],
    [.JAL .x0 (jalOff 10301 IDX_W4_PREP_GP_INNER)]
  ]
@[simp] theorem len_segW4_PREP_GP_NEXT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_GP_NEXT w4 esc).length = 2 := by
  unfold segW4_PREP_GP_NEXT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_GP_UPD (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdArr .x10 .x8 (W4Region.w4P.base w4),
    [.ADDI .x10 .x10 1],
    w4SdArr .x10 .x8 (W4Region.w4P.base w4),
    [.ADDI .x6 .x6 (-1)],
    [.JAL .x0 (jalOff 10326 IDX_W4_PREP_GP_OUTER)]
  ]
@[simp] theorem len_segW4_PREP_GP_UPD (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_GP_UPD w4 esc).length = 25 := by
  unfold segW4_PREP_GP_UPD; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_GP_DONE (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    loadConst5 .x6 (w4.eBits)
  ]
@[simp] theorem len_segW4_PREP_GP_DONE (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_GP_DONE w4 esc).length = 5 := by
  unfold segW4_PREP_GP_DONE; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_GE_OUTER (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BNE .x6 .x0 8, .JAL .x0 (jalOff 10333 IDX_W4_PREP_GE_DONE)],
    [.ADDI .x8 .x0 0],
    w4LdArr .x9 .x8 (W4Region.w4LogW.base w4),
    w4LdArr .x10 .x8 (W4Region.w4E.base w4),
    [.ADDI .x10 .x10 1],
    [.SLLI .x10 .x10 17#6],
    [.ADD .x9 .x9 .x10],
    [.ADDI .x5 .x0 1]
  ]
@[simp] theorem len_segW4_PREP_GE_OUTER (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_GE_OUTER w4 esc).length = 29 := by
  unfold segW4_PREP_GE_OUTER; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_GE_INNER (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x5 .x7 8, .JAL .x0 (jalOff 10362 IDX_W4_PREP_GE_UPD)],
    w4LdArr .x11 .x5 (W4Region.w4LogW.base w4),
    w4LdArr .x12 .x5 (W4Region.w4E.base w4),
    [.ADDI .x12 .x12 1],
    [.SLLI .x12 .x12 17#6],
    [.ADD .x11 .x11 .x12],
    [.BLTU .x11 .x9 8, .JAL .x0 (jalOff 10389 IDX_W4_PREP_GE_NEXT)],
    [.ADD .x9 .x11 .x0],
    [.ADD .x8 .x5 .x0]
  ]
@[simp] theorem len_segW4_PREP_GE_INNER (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_GE_INNER w4 esc).length = 31 := by
  unfold segW4_PREP_GE_INNER; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_GE_NEXT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x5 .x5 1],
    [.JAL .x0 (jalOff 10393 IDX_W4_PREP_GE_INNER)]
  ]
@[simp] theorem len_segW4_PREP_GE_NEXT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_GE_NEXT w4 esc).length = 2 := by
  unfold segW4_PREP_GE_NEXT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_GE_UPD (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdArr .x10 .x8 (W4Region.w4E.base w4),
    [.ADDI .x10 .x10 1],
    w4SdArr .x10 .x8 (W4Region.w4E.base w4),
    [.ADDI .x6 .x6 (-1)],
    [.JAL .x0 (jalOff 10418 IDX_W4_PREP_GE_OUTER)]
  ]
@[simp] theorem len_segW4_PREP_GE_UPD (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_GE_UPD w4 esc).length = 25 := by
  unfold segW4_PREP_GE_UPD; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_GE_DONE (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    loadCellPtrConst .x20 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 14,
    [.ADDI .x10 .x0 1],
    [.JAL .x1 (jalOff 10428 LEAF_SET_SMALL)],
    loadCellPtrConst .x20 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 15,
    loadConst5 .x5 (w4.wMuDigits),
    [.SD .x20 .x5 (-16)],
    [.SD .x20 .x0 (-8)],
    [.ADDI .x6 .x0 0],
    [.ADDI .x7 .x5 (-1)]
  ]
@[simp] theorem len_segW4_PREP_GE_DONE (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_GE_DONE w4 esc).length = 27 := by
  unfold segW4_PREP_GE_DONE; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_HALF_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x6 .x7 8, .JAL .x0 (jalOff 10447 IDX_W4_PREP_HALF_TOP)],
    [.SLLI .x8 .x6 3#6],
    [.ADD .x8 .x20 .x8],
    [.SD .x8 .x0 0],
    [.ADDI .x6 .x6 1],
    [.JAL .x0 (jalOff 10452 IDX_W4_PREP_HALF_LOOP)]
  ]
@[simp] theorem len_segW4_PREP_HALF_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_HALF_LOOP w4 esc).length = 7 := by
  unfold segW4_PREP_HALF_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_HALF_TOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.SLLI .x8 .x7 3#6],
    [.ADD .x8 .x20 .x8],
    [.ADDI .x9 .x0 1],
    [.SLLI .x9 .x9 31#6],
    [.SD .x8 .x9 0],
    [.ADDI .x5 .x0 1],
    w4SdConst .x5 (W4Region.w4ZRaw.base w4 + 8)
  ]
@[simp] theorem len_segW4_PREP_HALF_TOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_HALF_TOP w4 esc).length = 15 := by
  unfold segW4_PREP_HALF_TOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_MU_J_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 8),
    w4LdConst .x6 (W4Region.w4ZRaw.base w4 + 56),
    [.BLTU .x5 .x6 8, .JAL .x0 (jalOff 10487 IDX_W4_TABLE_FILL)],
    w4SdConst .x0 (W4Region.w4ZRaw.base w4 + 0)
  ]
@[simp] theorem len_segW4_PREP_MU_J_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_MU_J_LOOP w4 esc).length = 29 := by
  unfold segW4_PREP_MU_J_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_MU_I_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    w4LdConst .x6 (W4Region.w4ZRaw.base w4 + 8),
    [.BLTU .x5 .x6 8, .JAL .x0 (jalOff 10516 IDX_W4_PREP_MU_J_NEXT)],
    [.SLLI .x7 .x6 10#6],
    [.ADD .x7 .x7 .x5],
    loadCellPtrReg .x18 .x7 (Kind.nu.base) (Kind.nu.stride),
    loadCellPtrConst .x20 (Kind.wide.base) (Kind.wide.stride) 0,
    [.LD .x8 .x18 (-16)],
    [.ADDI .x9 .x0 1],
    [.BEQ .x8 .x9 8, .JAL .x0 (jalOff 10545 IDX_W4_PREP_MU_NZ)],
    [.LD .x10 .x18 0],
    [.BEQ .x10 .x0 8, .JAL .x0 (jalOff 10548 IDX_W4_PREP_MU_NZ)],
    [.SD .x20 .x9 (-16)],
    [.SD .x20 .x0 (-8)],
    [.SD .x20 .x0 0],
    [.JAL .x0 (jalOff 10552 IDX_W4_PREP_MU_DIV)]
  ]
@[simp] theorem len_segW4_PREP_MU_I_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_MU_I_LOOP w4 esc).length = 56 := by
  unfold segW4_PREP_MU_I_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_MU_NZ (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    loadConst5 .x9 (w4.wMuDigits),
    [.ADD .x10 .x8 .x9],
    [.SD .x20 .x10 (-16)],
    [.LD .x10 .x18 (-8)],
    [.SD .x20 .x10 (-8)],
    [.ADDI .x11 .x0 0]
  ]
@[simp] theorem len_segW4_PREP_MU_NZ (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_MU_NZ w4 esc).length = 10 := by
  unfold segW4_PREP_MU_NZ; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_MU_ZERO (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x11 .x9 8, .JAL .x0 (jalOff 10564 IDX_W4_PREP_MU_CPY_INIT)],
    [.SLLI .x12 .x11 3#6],
    [.ADD .x12 .x20 .x12],
    [.SD .x12 .x0 0],
    [.ADDI .x11 .x11 1],
    [.JAL .x0 (jalOff 10569 IDX_W4_PREP_MU_ZERO)]
  ]
@[simp] theorem len_segW4_PREP_MU_ZERO (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_MU_ZERO w4 esc).length = 7 := by
  unfold segW4_PREP_MU_ZERO; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_MU_CPY_INIT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x11 .x0 0]
  ]
@[simp] theorem len_segW4_PREP_MU_CPY_INIT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_MU_CPY_INIT w4 esc).length = 1 := by
  unfold segW4_PREP_MU_CPY_INIT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_MU_CPY (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x11 .x8 8, .JAL .x0 (jalOff 10572 IDX_W4_PREP_MU_DIV)],
    [.SLLI .x12 .x11 3#6],
    [.ADD .x13 .x18 .x12],
    [.LD .x14 .x13 0],
    [.ADD .x13 .x11 .x9],
    [.SLLI .x13 .x13 3#6],
    [.ADD .x13 .x20 .x13],
    [.SD .x13 .x14 0],
    [.ADDI .x11 .x11 1],
    [.JAL .x0 (jalOff 10581 IDX_W4_PREP_MU_CPY)]
  ]
@[simp] theorem len_segW4_PREP_MU_CPY (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_MU_CPY w4 esc).length = 11 := by
  unfold segW4_PREP_MU_CPY; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_MU_DIV (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADD .x18 .x20 .x0],
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.ADDI .x5 .x5 1],
    loadCellPtrReg .x19 .x5 (Kind.determinant.base) (Kind.determinant.stride),
    loadCellPtrConst .x20 (Kind.wide.base) (Kind.wide.stride) 2,
    [.ADDI .x17 .x29 512],
    [.JAL .x1 (jalOff 10617 LEAF_FLOOR)],
    loadCellPtrConst .x18 (Kind.wide.base) (Kind.wide.stride) 2,
    w4LdConst .x6 (W4Region.w4ZRaw.base w4 + 8),
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    loadConst5 .x7 (w4.bkzCfg.maxDim),
    [.MUL .x7 .x6 .x7],
    [.ADD .x7 .x7 .x5],
    loadCellPtrReg .x20 .x7 (W4Region.w4MuTilde.base w4) (W4Region.w4MuTilde.stride w4),
    [.JAL .x1 (jalOff 10666 LEAF_COPY)],
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.ADDI .x5 .x5 1],
    w4SdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.JAL .x0 (jalOff 10686 IDX_W4_PREP_MU_I_LOOP)]
  ]
@[simp] theorem len_segW4_PREP_MU_DIV (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_MU_DIV w4 esc).length = 105 := by
  unfold segW4_PREP_MU_DIV; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_PREP_MU_J_NEXT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x6 (W4Region.w4ZRaw.base w4 + 8),
    [.ADDI .x6 .x6 1],
    w4SdConst .x6 (W4Region.w4ZRaw.base w4 + 8),
    [.JAL .x0 (jalOff 10706 IDX_W4_PREP_MU_J_LOOP)]
  ]
@[simp] theorem len_segW4_PREP_MU_J_NEXT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_PREP_MU_J_NEXT w4 esc).length = 20 := by
  unfold segW4_PREP_MU_J_NEXT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def blkW4_PREP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [segW4_PREP w4 esc, segW4_PREP_LOG_LOOP w4 esc, segW4_PREP_LOG_DONE w4 esc, segW4_PREP_ARGMIN_LOOP w4 esc, segW4_PREP_ARGMIN_NEXT w4 esc, segW4_PREP_ARGMIN_DONE w4 esc, segW4_PREP_DIFF_LOOP w4 esc, segW4_PREP_DIFF_DONE w4 esc, segW4_PREP_GP_OUTER w4 esc, segW4_PREP_GP_INNER w4 esc, segW4_PREP_GP_NEXT w4 esc, segW4_PREP_GP_UPD w4 esc, segW4_PREP_GP_DONE w4 esc, segW4_PREP_GE_OUTER w4 esc, segW4_PREP_GE_INNER w4 esc, segW4_PREP_GE_NEXT w4 esc, segW4_PREP_GE_UPD w4 esc, segW4_PREP_GE_DONE w4 esc, segW4_PREP_HALF_LOOP w4 esc, segW4_PREP_HALF_TOP w4 esc, segW4_PREP_MU_J_LOOP w4 esc, segW4_PREP_MU_I_LOOP w4 esc, segW4_PREP_MU_NZ w4 esc, segW4_PREP_MU_ZERO w4 esc, segW4_PREP_MU_CPY_INIT w4 esc, segW4_PREP_MU_CPY w4 esc, segW4_PREP_MU_DIV w4 esc, segW4_PREP_MU_J_NEXT w4 esc]
@[simp] theorem len_blkW4_PREP (w4 : W4Config) (esc : W4EscParams) :
    (blkW4_PREP w4 esc).length = 628 := by
  unfold blkW4_PREP; simp

def segW4_BABAI_SUB (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4SdConst .x1 (W4Region.w4Persist.base w4 + 224),
    w4SdConst .x20 (W4Region.w4ZRaw.base w4 + 32),
    w4SdConst .x0 (W4Region.w4QueryBuf.base w4 + 0),
    w4SdConst .x0 (W4Region.w4QueryBuf.base w4 + 8),
    w4SdConst .x0 (W4Region.w4QueryBuf.base w4 + 16),
    w4SdConst .x0 (W4Region.w4QueryBuf.base w4 + 24),
    w4SdConst .x0 (W4Region.w4QueryBuf.base w4 + 32),
    w4SdConst .x0 (W4Region.w4ZRaw.base w4 + 16),
    w4SdConst .x0 (W4Region.w4ZRaw.base w4 + 24),
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 56),
    [.ADDI .x5 .x5 (-1)],
    w4SdConst .x5 (W4Region.w4ZRaw.base w4 + 0)
  ]
@[simp] theorem len_segW4_BABAI_SUB (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_SUB w4 esc).length = 100 := by
  unfold segW4_BABAI_SUB; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_I_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    w4LdArr .x6 .x5 (W4Region.w4E.base w4),
    loadCellPtrConst .x20 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 0,
    loadConst5 .x7 (w4.wMuDigits),
    [.SD .x20 .x0 (-8)],
    [.BEQ .x6 .x0 8, .JAL .x0 (jalOff 10842 IDX_W4_BABAI_UNPACK_NZ)],
    [.ADDI .x8 .x0 1],
    [.SD .x20 .x8 (-16)],
    [.SD .x20 .x0 0],
    [.JAL .x0 (jalOff 10846 IDX_W4_BABAI_ACC_INIT)]
  ]
@[simp] theorem len_segW4_BABAI_I_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_I_LOOP w4 esc).length = 40 := by
  unfold segW4_BABAI_I_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_UNPACK_NZ (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x8 .x6 31],
    [.SRLI .x8 .x8 5#6],
    [.ADD .x8 .x8 .x7],
    [.ADDI .x9 .x0 0]
  ]
@[simp] theorem len_segW4_BABAI_UNPACK_NZ (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_UNPACK_NZ w4 esc).length = 4 := by
  unfold segW4_BABAI_UNPACK_NZ; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_ZERO_W0 (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x9 .x8 8, .JAL .x0 (jalOff 10852 IDX_W4_BABAI_BITS_INIT)],
    [.SLLI .x10 .x9 3#6],
    [.ADD .x10 .x20 .x10],
    [.SD .x10 .x0 0],
    [.ADDI .x9 .x9 1],
    [.JAL .x0 (jalOff 10857 IDX_W4_BABAI_ZERO_W0)]
  ]
@[simp] theorem len_segW4_BABAI_ZERO_W0 (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_ZERO_W0 w4 esc).length = 7 := by
  unfold segW4_BABAI_ZERO_W0; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_BITS_INIT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x9 (W4Region.w4ZRaw.base w4 + 24),
    [.ADDI .x10 .x0 0]
  ]
@[simp] theorem len_segW4_BABAI_BITS_INIT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_BITS_INIT w4 esc).length = 10 := by
  unfold segW4_BABAI_BITS_INIT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_BITS_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x10 .x6 8, .JAL .x0 (jalOff 10869 IDX_W4_BABAI_BITS_TRIM)],
    [.ADD .x11 .x9 .x10],
    [.SRLI .x12 .x11 6#6],
    [.ADDI .x12 .x12 5],
    w4LdArr .x13 .x12 (W4Region.w4QueryBuf.base w4),
    [.ADDI .x14 .x0 63],
    [.AND .x14 .x11 .x14],
    [.SRL .x13 .x13 .x14],
    [.ADDI .x14 .x0 1],
    [.AND .x13 .x13 .x14],
    [.BNE .x13 .x0 8, .JAL .x0 (jalOff 10890 IDX_W4_BABAI_BITS_NEXT)],
    [.SRLI .x14 .x10 5#6],
    [.ADD .x14 .x14 .x7],
    [.SLLI .x14 .x14 3#6],
    [.ADD .x14 .x20 .x14],
    [.LD .x15 .x14 0],
    [.ADDI .x12 .x0 31],
    [.AND .x12 .x10 .x12],
    [.SLL .x13 .x13 .x12],
    [.OR .x15 .x15 .x13],
    [.SD .x14 .x15 0]
  ]
@[simp] theorem len_segW4_BABAI_BITS_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_BITS_LOOP w4 esc).length = 33 := by
  unfold segW4_BABAI_BITS_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_BITS_NEXT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x10 .x10 1],
    [.JAL .x0 (jalOff 10902 IDX_W4_BABAI_BITS_LOOP)]
  ]
@[simp] theorem len_segW4_BABAI_BITS_NEXT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_BITS_NEXT w4 esc).length = 2 := by
  unfold segW4_BABAI_BITS_NEXT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_BITS_TRIM (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADD .x9 .x9 .x6],
    w4SdConst .x9 (W4Region.w4ZRaw.base w4 + 24),
    [.ADDI .x12 .x0 1]
  ]
@[simp] theorem len_segW4_BABAI_BITS_TRIM (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_BITS_TRIM w4 esc).length = 11 := by
  unfold segW4_BABAI_BITS_TRIM; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_TRIM_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x12 .x8 8, .JAL .x0 (jalOff 10915 IDX_W4_BABAI_TRIM_DONE)],
    [.ADDI .x10 .x8 (-1)],
    [.SLLI .x10 .x10 3#6],
    [.ADD .x10 .x20 .x10],
    [.LD .x11 .x10 0],
    [.BEQ .x11 .x0 8, .JAL .x0 (jalOff 10921 IDX_W4_BABAI_TRIM_DONE)],
    [.ADDI .x8 .x8 (-1)],
    [.JAL .x0 (jalOff 10923 IDX_W4_BABAI_TRIM_LOOP)]
  ]
@[simp] theorem len_segW4_BABAI_TRIM_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_TRIM_LOOP w4 esc).length = 10 := by
  unfold segW4_BABAI_TRIM_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_TRIM_DONE (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.SD .x20 .x8 (-16)]
  ]
@[simp] theorem len_segW4_BABAI_TRIM_DONE (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_TRIM_DONE w4 esc).length = 1 := by
  unfold segW4_BABAI_TRIM_DONE; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_ACC_INIT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.ADDI .x5 .x5 1],
    w4SdConst .x5 (W4Region.w4ZRaw.base w4 + 8)
  ]
@[simp] theorem len_segW4_BABAI_ACC_INIT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_ACC_INIT w4 esc).length = 19 := by
  unfold segW4_BABAI_ACC_INIT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_J_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 8),
    w4LdConst .x6 (W4Region.w4ZRaw.base w4 + 56),
    [.BLTU .x5 .x6 8, .JAL .x0 (jalOff 10963 IDX_W4_BABAI_ROUND)],
    w4LdConst .x7 (W4Region.w4ZRaw.base w4 + 32),
    [.BEQ .x7 .x0 8, .JAL .x0 (jalOff 10974 IDX_W4_BABAI_J_U2)],
    loadCellPtrReg .x18 .x5 (W4Region.w4U1.base w4) (W4Region.w4U1.stride w4),
    [.JAL .x0 (jalOff 10990 IDX_W4_BABAI_J_MU)]
  ]
@[simp] theorem len_segW4_BABAI_J_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_J_LOOP w4 esc).length = 47 := by
  unfold segW4_BABAI_J_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_J_U2 (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    loadCellPtrReg .x18 .x5 (W4Region.w4U2.base w4) (W4Region.w4U2.stride w4)
  ]
@[simp] theorem len_segW4_BABAI_J_U2 (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_J_U2 w4 esc).length = 15 := by
  unfold segW4_BABAI_J_U2; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_J_MU (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x6 (W4Region.w4ZRaw.base w4 + 0),
    loadConst5 .x7 (w4.bkzCfg.maxDim),
    [.MUL .x7 .x5 .x7],
    [.ADD .x7 .x7 .x6],
    loadCellPtrReg .x19 .x7 (W4Region.w4MuTilde.base w4) (W4Region.w4MuTilde.stride w4),
    loadCellPtrConst .x20 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 1,
    [.JAL .x1 (jalOff 11045 LEAF_MUL)],
    loadCellPtrConst .x18 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 0,
    loadCellPtrConst .x19 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 1,
    loadCellPtrConst .x20 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 2,
    [.JAL .x1 (jalOff 11070 LEAF_SUB)],
    loadCellPtrConst .x18 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 2,
    loadCellPtrConst .x20 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 0,
    [.JAL .x1 (jalOff 11087 LEAF_COPY)],
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 8),
    [.ADDI .x5 .x5 1],
    w4SdConst .x5 (W4Region.w4ZRaw.base w4 + 8),
    [.JAL .x0 (jalOff 11107 IDX_W4_BABAI_J_LOOP)]
  ]
@[simp] theorem len_segW4_BABAI_J_MU (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_J_MU w4 esc).length = 102 := by
  unfold segW4_BABAI_J_MU; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_ROUND (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    loadCellPtrConst .x18 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 0,
    loadCellPtrConst .x19 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 15,
    loadCellPtrConst .x20 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 1,
    [.JAL .x1 (jalOff 11132 LEAF_ADD)],
    loadCellPtrConst .x18 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 1,
    loadCellPtrConst .x20 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 2,
    [.LD .x5 .x18 (-16)],
    [.LD .x6 .x18 (-8)],
    loadConst5 .x7 (w4.wMuDigits),
    [.BLTU .x7 .x5 8, .JAL .x0 (jalOff 11157 IDX_W4_BABAI_SHR_ZERO)],
    [.SUB .x8 .x5 .x7],
    [.SD .x20 .x8 (-16)],
    [.SD .x20 .x6 (-8)],
    [.ADDI .x9 .x0 0]
  ]
@[simp] theorem len_segW4_BABAI_ROUND (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_ROUND w4 esc).length = 54 := by
  unfold segW4_BABAI_ROUND; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_SHR_CPY (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x9 .x8 8, .JAL .x0 (jalOff 11163 IDX_W4_BABAI_SHR_ADJ)],
    [.ADD .x10 .x9 .x7],
    [.SLLI .x10 .x10 3#6],
    [.ADD .x10 .x18 .x10],
    [.LD .x11 .x10 0],
    [.SLLI .x10 .x9 3#6],
    [.ADD .x10 .x20 .x10],
    [.SD .x10 .x11 0],
    [.ADDI .x9 .x9 1],
    [.JAL .x0 (jalOff 11172 IDX_W4_BABAI_SHR_CPY)]
  ]
@[simp] theorem len_segW4_BABAI_SHR_CPY (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_SHR_CPY w4 esc).length = 11 := by
  unfold segW4_BABAI_SHR_CPY; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_SHR_ZERO (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x8 .x0 1],
    [.SD .x20 .x8 (-16)],
    [.SD .x20 .x0 (-8)],
    [.SD .x20 .x0 0]
  ]
@[simp] theorem len_segW4_BABAI_SHR_ZERO (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_SHR_ZERO w4 esc).length = 4 := by
  unfold segW4_BABAI_SHR_ZERO; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_SHR_ADJ (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BNE .x6 .x0 8, .JAL .x0 (jalOff 11178 IDX_W4_BABAI_STORE_U)],
    [.ADD .x8 .x7 .x0],
    [.SLTU .x31 .x8 .x5, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 11182 IDX_W4_BABAI_LOW_LIM_OK)],
    [.ADD .x8 .x5 .x0]
  ]
@[simp] theorem len_segW4_BABAI_SHR_ADJ (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_SHR_ADJ w4 esc).length = 7 := by
  unfold segW4_BABAI_SHR_ADJ; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_LOW_LIM_OK (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x9 .x0 0]
  ]
@[simp] theorem len_segW4_BABAI_LOW_LIM_OK (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_LOW_LIM_OK w4 esc).length = 1 := by
  unfold segW4_BABAI_LOW_LIM_OK; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_LOW_CHK (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x9 .x8 8, .JAL .x0 (jalOff 11186 IDX_W4_BABAI_STORE_U)],
    [.SLLI .x10 .x9 3#6],
    [.ADD .x10 .x18 .x10],
    [.LD .x11 .x10 0],
    [.BEQ .x11 .x0 8, .JAL .x0 (jalOff 11191 IDX_W4_BABAI_DEC_ONE)],
    [.ADDI .x9 .x9 1],
    [.JAL .x0 (jalOff 11193 IDX_W4_BABAI_LOW_CHK)]
  ]
@[simp] theorem len_segW4_BABAI_LOW_CHK (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_LOW_CHK w4 esc).length = 9 := by
  unfold segW4_BABAI_LOW_CHK; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_DEC_ONE (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    loadCellPtrConst .x18 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 2,
    loadCellPtrConst .x19 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 14,
    loadCellPtrConst .x20 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 3,
    [.JAL .x1 (jalOff 11218 LEAF_SUB)],
    loadCellPtrConst .x18 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 3,
    loadCellPtrConst .x20 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 2,
    [.JAL .x1 (jalOff 11235 LEAF_COPY)]
  ]
@[simp] theorem len_segW4_BABAI_DEC_ONE (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_DEC_ONE w4 esc).length = 42 := by
  unfold segW4_BABAI_DEC_ONE; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_STORE_U (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    loadCellPtrConst .x18 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 2,
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    w4LdConst .x7 (W4Region.w4ZRaw.base w4 + 32),
    [.BEQ .x7 .x0 8, .JAL .x0 (jalOff 11263 IDX_W4_BABAI_ST_U2)],
    loadCellPtrReg .x20 .x5 (W4Region.w4U1.base w4) (W4Region.w4U1.stride w4),
    [.JAL .x0 (jalOff 11279 IDX_W4_BABAI_ST_DO)]
  ]
@[simp] theorem len_segW4_BABAI_STORE_U (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_STORE_U w4 esc).length = 44 := by
  unfold segW4_BABAI_STORE_U; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_ST_U2 (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    loadCellPtrReg .x20 .x5 (W4Region.w4U2.base w4) (W4Region.w4U2.stride w4)
  ]
@[simp] theorem len_segW4_BABAI_ST_U2 (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_ST_U2 w4 esc).length = 15 := by
  unfold segW4_BABAI_ST_U2; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_ST_DO (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.JAL .x1 (jalOff 11295 LEAF_COPY)],
    loadCellPtrConst .x18 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 2,
    loadCellPtrConst .x20 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 3,
    [.LD .x5 .x18 (-16)],
    [.ADDI .x6 .x0 1],
    [.BEQ .x5 .x6 8, .JAL .x0 (jalOff 11315 IDX_W4_BABAI_SHL_NZ)],
    [.LD .x8 .x18 0],
    [.BEQ .x8 .x0 8, .JAL .x0 (jalOff 11318 IDX_W4_BABAI_SHL_NZ)],
    [.SD .x20 .x6 (-16)],
    [.SD .x20 .x0 (-8)],
    [.SD .x20 .x0 0],
    [.JAL .x0 (jalOff 11322 IDX_W4_BABAI_REM_SUB)]
  ]
@[simp] theorem len_segW4_BABAI_ST_DO (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_ST_DO w4 esc).length = 28 := by
  unfold segW4_BABAI_ST_DO; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_SHL_NZ (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    loadConst5 .x7 (w4.wMuDigits),
    [.ADD .x8 .x5 .x7],
    [.SD .x20 .x8 (-16)],
    [.LD .x8 .x18 (-8)],
    [.SD .x20 .x8 (-8)],
    [.ADDI .x9 .x0 0]
  ]
@[simp] theorem len_segW4_BABAI_SHL_NZ (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_SHL_NZ w4 esc).length = 10 := by
  unfold segW4_BABAI_SHL_NZ; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_SHL_Z (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x9 .x7 8, .JAL .x0 (jalOff 11334 IDX_W4_BABAI_SHL_C_INIT)],
    [.SLLI .x10 .x9 3#6],
    [.ADD .x10 .x20 .x10],
    [.SD .x10 .x0 0],
    [.ADDI .x9 .x9 1],
    [.JAL .x0 (jalOff 11339 IDX_W4_BABAI_SHL_Z)]
  ]
@[simp] theorem len_segW4_BABAI_SHL_Z (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_SHL_Z w4 esc).length = 7 := by
  unfold segW4_BABAI_SHL_Z; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_SHL_C_INIT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x9 .x0 0]
  ]
@[simp] theorem len_segW4_BABAI_SHL_C_INIT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_SHL_C_INIT w4 esc).length = 1 := by
  unfold segW4_BABAI_SHL_C_INIT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_SHL_C (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x9 .x5 8, .JAL .x0 (jalOff 11342 IDX_W4_BABAI_REM_SUB)],
    [.SLLI .x10 .x9 3#6],
    [.ADD .x11 .x18 .x10],
    [.LD .x12 .x11 0],
    [.ADD .x11 .x9 .x7],
    [.SLLI .x11 .x11 3#6],
    [.ADD .x11 .x20 .x11],
    [.SD .x11 .x12 0],
    [.ADDI .x9 .x9 1],
    [.JAL .x0 (jalOff 11351 IDX_W4_BABAI_SHL_C)]
  ]
@[simp] theorem len_segW4_BABAI_SHL_C (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_SHL_C w4 esc).length = 11 := by
  unfold segW4_BABAI_SHL_C; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_REM_SUB (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    loadCellPtrConst .x18 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 1,
    loadCellPtrConst .x19 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 3,
    loadCellPtrConst .x20 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 4,
    [.JAL .x1 (jalOff 11376 LEAF_SUB)],
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    w4LdArr .x6 .x5 (W4Region.w4P.base w4),
    [.BNE .x6 .x0 8, .JAL .x0 (jalOff 11398 IDX_W4_BABAI_I_NEXT)],
    loadCellPtrConst .x18 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 4,
    [.LD .x7 .x18 (-16)],
    loadConst5 .x8 (w4.wMuDigits),
    [.SLLI .x8 .x8 5#6],
    w4LdConst .x9 (W4Region.w4ZRaw.base w4 + 16),
    [.ADDI .x10 .x0 0]
  ]
@[simp] theorem len_segW4_BABAI_REM_SUB (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_REM_SUB w4 esc).length = 72 := by
  unfold segW4_BABAI_REM_SUB; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_PACK_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x10 .x6 8, .JAL .x0 (jalOff 11425 IDX_W4_BABAI_PACK_DONE)],
    [.SUB .x11 .x8 .x10],
    [.ADDI .x11 .x11 (-1)],
    [.SRLI .x12 .x11 5#6],
    [.BLTU .x12 .x7 8, .JAL .x0 (jalOff 11430 IDX_W4_BABAI_PACK_NEXT)],
    [.SLLI .x13 .x12 3#6],
    [.ADD .x13 .x18 .x13],
    [.LD .x14 .x13 0],
    [.ADDI .x13 .x0 31],
    [.AND .x13 .x11 .x13],
    [.SRL .x14 .x14 .x13],
    [.ADDI .x13 .x0 1],
    [.AND .x14 .x14 .x13],
    [.BNE .x14 .x0 8, .JAL .x0 (jalOff 11440 IDX_W4_BABAI_PACK_NEXT)],
    [.ADD .x11 .x9 .x10],
    [.SRLI .x12 .x11 6#6],
    w4LdArr .x15 .x12 (W4Region.w4QueryBuf.base w4),
    [.ADDI .x13 .x0 63],
    [.AND .x13 .x11 .x13],
    [.SLL .x14 .x14 .x13],
    [.OR .x15 .x15 .x14],
    w4SdArr .x15 .x12 (W4Region.w4QueryBuf.base w4)
  ]
@[simp] theorem len_segW4_BABAI_PACK_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_PACK_LOOP w4 esc).length = 45 := by
  unfold segW4_BABAI_PACK_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_PACK_NEXT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x10 .x10 1],
    [.JAL .x0 (jalOff 11470 IDX_W4_BABAI_PACK_LOOP)]
  ]
@[simp] theorem len_segW4_BABAI_PACK_NEXT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_PACK_NEXT w4 esc).length = 2 := by
  unfold segW4_BABAI_PACK_NEXT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_PACK_DONE (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADD .x9 .x9 .x6],
    w4SdConst .x9 (W4Region.w4ZRaw.base w4 + 16)
  ]
@[simp] theorem len_segW4_BABAI_PACK_DONE (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_PACK_DONE w4 esc).length = 10 := by
  unfold segW4_BABAI_PACK_DONE; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_I_NEXT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.BNE .x5 .x0 8, .JAL .x0 (jalOff 11491 IDX_W4_BABAI_RET)],
    [.ADDI .x5 .x5 (-1)],
    w4SdConst .x5 (W4Region.w4ZRaw.base w4 + 0),
    [.JAL .x0 (jalOff 11502 IDX_W4_BABAI_I_LOOP)]
  ]
@[simp] theorem len_segW4_BABAI_I_NEXT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_I_NEXT w4 esc).length = 22 := by
  unfold segW4_BABAI_I_NEXT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BABAI_RET (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x1 (W4Region.w4Persist.base w4 + 224),
    [.JALR .x0 .x1 0]
  ]
@[simp] theorem len_segW4_BABAI_RET (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BABAI_RET w4 esc).length = 10 := by
  unfold segW4_BABAI_RET; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def blkW4_BABAI_SUB (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [segW4_BABAI_SUB w4 esc, segW4_BABAI_I_LOOP w4 esc, segW4_BABAI_UNPACK_NZ w4 esc, segW4_BABAI_ZERO_W0 w4 esc, segW4_BABAI_BITS_INIT w4 esc, segW4_BABAI_BITS_LOOP w4 esc, segW4_BABAI_BITS_NEXT w4 esc, segW4_BABAI_BITS_TRIM w4 esc, segW4_BABAI_TRIM_LOOP w4 esc, segW4_BABAI_TRIM_DONE w4 esc, segW4_BABAI_ACC_INIT w4 esc, segW4_BABAI_J_LOOP w4 esc, segW4_BABAI_J_U2 w4 esc, segW4_BABAI_J_MU w4 esc, segW4_BABAI_ROUND w4 esc, segW4_BABAI_SHR_CPY w4 esc, segW4_BABAI_SHR_ZERO w4 esc, segW4_BABAI_SHR_ADJ w4 esc, segW4_BABAI_LOW_LIM_OK w4 esc, segW4_BABAI_LOW_CHK w4 esc, segW4_BABAI_DEC_ONE w4 esc, segW4_BABAI_STORE_U w4 esc, segW4_BABAI_ST_U2 w4 esc, segW4_BABAI_ST_DO w4 esc, segW4_BABAI_SHL_NZ w4 esc, segW4_BABAI_SHL_Z w4 esc, segW4_BABAI_SHL_C_INIT w4 esc, segW4_BABAI_SHL_C w4 esc, segW4_BABAI_REM_SUB w4 esc, segW4_BABAI_PACK_LOOP w4 esc, segW4_BABAI_PACK_NEXT w4 esc, segW4_BABAI_PACK_DONE w4 esc, segW4_BABAI_I_NEXT w4 esc, segW4_BABAI_RET w4 esc]
@[simp] theorem len_blkW4_BABAI_SUB (w4 : W4Config) (esc : W4EscParams) :
    (blkW4_BABAI_SUB w4 esc).length = 806 := by
  unfold blkW4_BABAI_SUB; simp

def segW4_TABLE_FILL (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4SdConst .x0 (W4Region.w4ZRaw.base w4 + 48)
  ]
@[simp] theorem len_segW4_TABLE_FILL (w4 : W4Config) (esc : W4EscParams) :
    (segW4_TABLE_FILL w4 esc).length = 9 := by
  unfold segW4_TABLE_FILL; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_TF_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 48),
    loadConst11 .x6 (2 ^ w4.mLog2),
    [.BLTU .x5 .x6 8, .JAL .x0 (jalOff 11543 IDX_W4_BITONIC)],
    [.JAL .x1 (jalOff 11544 IDX_W4_DRAW_SEED_SUB)],
    [.ADDI .x20 .x0 0],
    [.JAL .x1 (jalOff 11546 IDX_W4_BABAI_SUB)],
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 48),
    w4LoadTblPtr .x7 .x5 (W4Region.w4Table.base w4),
    w4LdConst .x8 (W4Region.w4QueryBuf.base w4 + 0),
    [.SD .x7 .x8 0],
    w4LdConst .x8 (W4Region.w4QueryBuf.base w4 + 8),
    [.SD .x7 .x8 8],
    w4LdConst .x8 (W4Region.w4QueryBuf.base w4 + 16),
    [.SD .x7 .x8 16],
    w4LdConst .x8 (W4Region.w4QueryBuf.base w4 + 24),
    [.SD .x7 .x8 24],
    w4LdConst .x8 (W4Region.w4QueryBuf.base w4 + 32),
    [.SD .x7 .x8 32],
    w4LdConst .x8 (W4Region.w4QueryBuf.base w4 + 40),
    [.SD .x7 .x8 40],
    w4LdConst .x8 (W4Region.w4QueryBuf.base w4 + 48),
    [.SD .x7 .x8 48],
    w4LdConst .x8 (W4Region.w4QueryBuf.base w4 + 56),
    [.SD .x7 .x8 56],
    w4LdConst .x8 (W4Region.w4QueryBuf.base w4 + 64),
    [.SD .x7 .x8 64],
    w4LdConst .x8 (W4Region.w4QueryBuf.base w4 + 72),
    [.SD .x7 .x8 72],
    w4LdConst .x8 (W4Region.w4QueryBuf.base w4 + 80),
    [.SD .x7 .x8 80],
    [.ADDI .x5 .x5 1],
    w4SdConst .x5 (W4Region.w4ZRaw.base w4 + 48),
    [.JAL .x0 (jalOff 11686 IDX_W4_TF_LOOP)]
  ]
@[simp] theorem len_segW4_TF_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_TF_LOOP w4 esc).length = 165 := by
  unfold segW4_TF_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def blkW4_TABLE_FILL (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [segW4_TABLE_FILL w4 esc, segW4_TF_LOOP w4 esc]
@[simp] theorem len_blkW4_TABLE_FILL (w4 : W4Config) (esc : W4EscParams) :
    (blkW4_TABLE_FILL w4 esc).length = 174 := by
  unfold blkW4_TABLE_FILL; simp

def segW4_BITONIC (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    loadConst11 .x5 (2 ^ w4.mLog2),
    [.ADDI .x6 .x0 2]
  ]
@[simp] theorem len_segW4_BITONIC (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BITONIC w4 esc).length = 12 := by
  unfold segW4_BITONIC; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BIT_K_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.SLTU .x31 .x5 .x6, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 11701 IDX_W4_ADJ_SCAN)],
    [.SRLI .x7 .x6 1#6]
  ]
@[simp] theorem len_segW4_BIT_K_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BIT_K_LOOP w4 esc).length = 4 := by
  unfold segW4_BIT_K_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BIT_J_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BNE .x7 .x0 8, .JAL .x0 (jalOff 11704 IDX_W4_BIT_K_NEXT)],
    [.ADDI .x8 .x0 0]
  ]
@[simp] theorem len_segW4_BIT_J_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BIT_J_LOOP w4 esc).length = 3 := by
  unfold segW4_BIT_J_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BIT_I_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x8 .x5 8, .JAL .x0 (jalOff 11707 IDX_W4_BIT_J_NEXT)],
    [.XOR .x9 .x8 .x7],
    [.BLTU .x8 .x9 8, .JAL .x0 (jalOff 11710 IDX_W4_BIT_I_NEXT)],
    w4LoadTblPtr .x10 .x8 (W4Region.w4Table.base w4),
    w4LoadTblPtr .x11 .x9 (W4Region.w4Table.base w4),
    [.ADDI .x12 .x0 0],
    [.LD .x13 .x10 32],
    [.LD .x14 .x11 32],
    [.BNE .x13 .x14 8, .JAL .x0 (jalOff 11735 IDX_W4_BIT_CMP_NEXT_4)],
    [.SLTU .x31 .x13 .x14, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 11738 IDX_W4_BIT_CMP_LT)],
    [.ADDI .x12 .x0 2],
    [.JAL .x0 (jalOff 11740 IDX_W4_BIT_CMP_DONE)]
  ]
@[simp] theorem len_segW4_BIT_I_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BIT_I_LOOP w4 esc).length = 35 := by
  unfold segW4_BIT_I_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BIT_CMP_NEXT_4 (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.LD .x13 .x10 24],
    [.LD .x14 .x11 24],
    [.BNE .x13 .x14 8, .JAL .x0 (jalOff 11744 IDX_W4_BIT_CMP_NEXT_3)],
    [.SLTU .x31 .x13 .x14, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 11747 IDX_W4_BIT_CMP_LT)],
    [.ADDI .x12 .x0 2],
    [.JAL .x0 (jalOff 11749 IDX_W4_BIT_CMP_DONE)]
  ]
@[simp] theorem len_segW4_BIT_CMP_NEXT_4 (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BIT_CMP_NEXT_4 w4 esc).length = 9 := by
  unfold segW4_BIT_CMP_NEXT_4; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BIT_CMP_NEXT_3 (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.LD .x13 .x10 16],
    [.LD .x14 .x11 16],
    [.BNE .x13 .x14 8, .JAL .x0 (jalOff 11753 IDX_W4_BIT_CMP_NEXT_2)],
    [.SLTU .x31 .x13 .x14, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 11756 IDX_W4_BIT_CMP_LT)],
    [.ADDI .x12 .x0 2],
    [.JAL .x0 (jalOff 11758 IDX_W4_BIT_CMP_DONE)]
  ]
@[simp] theorem len_segW4_BIT_CMP_NEXT_3 (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BIT_CMP_NEXT_3 w4 esc).length = 9 := by
  unfold segW4_BIT_CMP_NEXT_3; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BIT_CMP_NEXT_2 (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.LD .x13 .x10 8],
    [.LD .x14 .x11 8],
    [.BNE .x13 .x14 8, .JAL .x0 (jalOff 11762 IDX_W4_BIT_CMP_NEXT_1)],
    [.SLTU .x31 .x13 .x14, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 11765 IDX_W4_BIT_CMP_LT)],
    [.ADDI .x12 .x0 2],
    [.JAL .x0 (jalOff 11767 IDX_W4_BIT_CMP_DONE)]
  ]
@[simp] theorem len_segW4_BIT_CMP_NEXT_2 (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BIT_CMP_NEXT_2 w4 esc).length = 9 := by
  unfold segW4_BIT_CMP_NEXT_2; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BIT_CMP_NEXT_1 (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.LD .x13 .x10 0],
    [.LD .x14 .x11 0],
    [.BNE .x13 .x14 8, .JAL .x0 (jalOff 11771 IDX_W4_BIT_CMP_NEXT_0)],
    [.SLTU .x31 .x13 .x14, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 11774 IDX_W4_BIT_CMP_LT)],
    [.ADDI .x12 .x0 2],
    [.JAL .x0 (jalOff 11776 IDX_W4_BIT_CMP_DONE)]
  ]
@[simp] theorem len_segW4_BIT_CMP_NEXT_1 (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BIT_CMP_NEXT_1 w4 esc).length = 9 := by
  unfold segW4_BIT_CMP_NEXT_1; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BIT_CMP_NEXT_0 (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.JAL .x0 (jalOff 11777 IDX_W4_BIT_CMP_DONE)]
  ]
@[simp] theorem len_segW4_BIT_CMP_NEXT_0 (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BIT_CMP_NEXT_0 w4 esc).length = 1 := by
  unfold segW4_BIT_CMP_NEXT_0; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BIT_CMP_LT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x12 .x0 1]
  ]
@[simp] theorem len_segW4_BIT_CMP_LT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BIT_CMP_LT w4 esc).length = 1 := by
  unfold segW4_BIT_CMP_LT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BIT_CMP_DONE (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BNE .x12 .x0 8, .JAL .x0 (jalOff 11780 IDX_W4_BIT_I_NEXT)],
    [.AND .x13 .x8 .x6],
    [.BEQ .x13 .x0 8, .JAL .x0 (jalOff 11783 IDX_W4_BIT_DESC)],
    [.ADDI .x14 .x0 2],
    [.BEQ .x12 .x14 8, .JAL .x0 (jalOff 11786 IDX_W4_BIT_I_NEXT)],
    [.JAL .x0 (jalOff 11787 IDX_W4_BIT_DO_SWAP)]
  ]
@[simp] theorem len_segW4_BIT_CMP_DONE (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BIT_CMP_DONE w4 esc).length = 9 := by
  unfold segW4_BIT_CMP_DONE; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BIT_DESC (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x14 .x0 1],
    [.BEQ .x12 .x14 8, .JAL .x0 (jalOff 11790 IDX_W4_BIT_I_NEXT)]
  ]
@[simp] theorem len_segW4_BIT_DESC (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BIT_DESC w4 esc).length = 3 := by
  unfold segW4_BIT_DESC; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BIT_DO_SWAP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.LD .x13 .x10 0],
    [.LD .x14 .x11 0],
    [.SD .x10 .x14 0],
    [.SD .x11 .x13 0],
    [.LD .x13 .x10 8],
    [.LD .x14 .x11 8],
    [.SD .x10 .x14 8],
    [.SD .x11 .x13 8],
    [.LD .x13 .x10 16],
    [.LD .x14 .x11 16],
    [.SD .x10 .x14 16],
    [.SD .x11 .x13 16],
    [.LD .x13 .x10 24],
    [.LD .x14 .x11 24],
    [.SD .x10 .x14 24],
    [.SD .x11 .x13 24],
    [.LD .x13 .x10 32],
    [.LD .x14 .x11 32],
    [.SD .x10 .x14 32],
    [.SD .x11 .x13 32],
    [.LD .x13 .x10 40],
    [.LD .x14 .x11 40],
    [.SD .x10 .x14 40],
    [.SD .x11 .x13 40],
    [.LD .x13 .x10 48],
    [.LD .x14 .x11 48],
    [.SD .x10 .x14 48],
    [.SD .x11 .x13 48],
    [.LD .x13 .x10 56],
    [.LD .x14 .x11 56],
    [.SD .x10 .x14 56],
    [.SD .x11 .x13 56],
    [.LD .x13 .x10 64],
    [.LD .x14 .x11 64],
    [.SD .x10 .x14 64],
    [.SD .x11 .x13 64],
    [.LD .x13 .x10 72],
    [.LD .x14 .x11 72],
    [.SD .x10 .x14 72],
    [.SD .x11 .x13 72],
    [.LD .x13 .x10 80],
    [.LD .x14 .x11 80],
    [.SD .x10 .x14 80],
    [.SD .x11 .x13 80]
  ]
@[simp] theorem len_segW4_BIT_DO_SWAP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BIT_DO_SWAP w4 esc).length = 44 := by
  unfold segW4_BIT_DO_SWAP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BIT_I_NEXT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x8 .x8 1],
    [.JAL .x0 (jalOff 11836 IDX_W4_BIT_I_LOOP)]
  ]
@[simp] theorem len_segW4_BIT_I_NEXT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BIT_I_NEXT w4 esc).length = 2 := by
  unfold segW4_BIT_I_NEXT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BIT_J_NEXT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.SRLI .x7 .x7 1#6],
    [.JAL .x0 (jalOff 11838 IDX_W4_BIT_J_LOOP)]
  ]
@[simp] theorem len_segW4_BIT_J_NEXT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BIT_J_NEXT w4 esc).length = 2 := by
  unfold segW4_BIT_J_NEXT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BIT_K_NEXT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.SLLI .x6 .x6 1#6],
    [.JAL .x0 (jalOff 11840 IDX_W4_BIT_K_LOOP)]
  ]
@[simp] theorem len_segW4_BIT_K_NEXT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BIT_K_NEXT w4 esc).length = 2 := by
  unfold segW4_BIT_K_NEXT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_ADJ_SCAN (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4SdConst .x0 (W4Region.w4Persist.base w4 + 48),
    [.ADDI .x6 .x5 (-1)],
    [.ADDI .x7 .x0 0]
  ]
@[simp] theorem len_segW4_ADJ_SCAN (w4 : W4Config) (esc : W4EscParams) :
    (segW4_ADJ_SCAN w4 esc).length = 11 := by
  unfold segW4_ADJ_SCAN; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_ADJ_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BLTU .x7 .x6 8, .JAL .x0 (jalOff 11853 IDX_W4_QUERY_INIT)],
    w4LoadTblPtr .x10 .x7 (W4Region.w4Table.base w4),
    [.ADDI .x8 .x7 1],
    w4LoadTblPtr .x11 .x8 (W4Region.w4Table.base w4),
    [.LD .x12 .x10 0],
    [.LD .x13 .x11 0],
    [.BEQ .x12 .x13 8, .JAL .x0 (jalOff 11878 IDX_W4_ADJ_NEXT)],
    [.LD .x12 .x10 8],
    [.LD .x13 .x11 8],
    [.BEQ .x12 .x13 8, .JAL .x0 (jalOff 11882 IDX_W4_ADJ_NEXT)],
    [.LD .x12 .x10 16],
    [.LD .x13 .x11 16],
    [.BEQ .x12 .x13 8, .JAL .x0 (jalOff 11886 IDX_W4_ADJ_NEXT)],
    [.LD .x12 .x10 24],
    [.LD .x13 .x11 24],
    [.BEQ .x12 .x13 8, .JAL .x0 (jalOff 11890 IDX_W4_ADJ_NEXT)],
    [.LD .x12 .x10 32],
    [.LD .x13 .x11 32],
    [.BEQ .x12 .x13 8, .JAL .x0 (jalOff 11894 IDX_W4_ADJ_NEXT)],
    [.ADDI .x14 .x0 0],
    [.LD .x12 .x10 40],
    [.LD .x13 .x11 40],
    [.XOR .x12 .x12 .x13],
    [.OR .x14 .x14 .x12],
    [.LD .x12 .x10 48],
    [.LD .x13 .x11 48],
    [.XOR .x12 .x12 .x13],
    [.OR .x14 .x14 .x12],
    [.LD .x12 .x10 56],
    [.LD .x13 .x11 56],
    [.XOR .x12 .x12 .x13],
    [.OR .x14 .x14 .x12],
    [.LD .x12 .x10 64],
    [.LD .x13 .x11 64],
    [.XOR .x12 .x12 .x13],
    [.OR .x14 .x14 .x12],
    [.LD .x12 .x10 72],
    [.LD .x13 .x11 72],
    [.XOR .x12 .x12 .x13],
    [.OR .x14 .x14 .x12],
    [.LD .x12 .x10 80],
    [.LD .x13 .x11 80],
    [.XOR .x12 .x12 .x13],
    [.OR .x14 .x14 .x12],
    [.BNE .x14 .x0 8, .JAL .x0 (jalOff 11921 IDX_W4_ADJ_NEXT)],
    [.ADDI .x15 .x0 1],
    w4SdConst .x15 (W4Region.w4Persist.base w4 + 48),
    [.LD .x12 .x10 40],
    w4SdConst .x12 (W4Region.w4Persist.base w4 + 128),
    [.LD .x13 .x11 40],
    w4SdConst .x13 (W4Region.w4Persist.base w4 + 176),
    [.LD .x12 .x10 48],
    w4SdConst .x12 (W4Region.w4Persist.base w4 + 136),
    [.LD .x13 .x11 48],
    w4SdConst .x13 (W4Region.w4Persist.base w4 + 184),
    [.LD .x12 .x10 56],
    w4SdConst .x12 (W4Region.w4Persist.base w4 + 144),
    [.LD .x13 .x11 56],
    w4SdConst .x13 (W4Region.w4Persist.base w4 + 192),
    [.LD .x12 .x10 64],
    w4SdConst .x12 (W4Region.w4Persist.base w4 + 152),
    [.LD .x13 .x11 64],
    w4SdConst .x13 (W4Region.w4Persist.base w4 + 200),
    [.LD .x12 .x10 72],
    w4SdConst .x12 (W4Region.w4Persist.base w4 + 160),
    [.LD .x13 .x11 72],
    w4SdConst .x13 (W4Region.w4Persist.base w4 + 208),
    [.LD .x12 .x10 80],
    w4SdConst .x12 (W4Region.w4Persist.base w4 + 168),
    [.LD .x13 .x11 80],
    w4SdConst .x13 (W4Region.w4Persist.base w4 + 216),
    [.JAL .x0 (jalOff 12052 IDX_W4_QUERY_INIT)]
  ]
@[simp] theorem len_segW4_ADJ_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_ADJ_LOOP w4 esc).length = 201 := by
  unfold segW4_ADJ_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_ADJ_NEXT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x7 .x7 1],
    [.JAL .x0 (jalOff 12054 IDX_W4_ADJ_LOOP)]
  ]
@[simp] theorem len_segW4_ADJ_NEXT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_ADJ_NEXT w4 esc).length = 2 := by
  unfold segW4_ADJ_NEXT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def blkW4_BITONIC (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [segW4_BITONIC w4 esc, segW4_BIT_K_LOOP w4 esc, segW4_BIT_J_LOOP w4 esc, segW4_BIT_I_LOOP w4 esc, segW4_BIT_CMP_NEXT_4 w4 esc, segW4_BIT_CMP_NEXT_3 w4 esc, segW4_BIT_CMP_NEXT_2 w4 esc, segW4_BIT_CMP_NEXT_1 w4 esc, segW4_BIT_CMP_NEXT_0 w4 esc, segW4_BIT_CMP_LT w4 esc, segW4_BIT_CMP_DONE w4 esc, segW4_BIT_DESC w4 esc, segW4_BIT_DO_SWAP w4 esc, segW4_BIT_I_NEXT w4 esc, segW4_BIT_J_NEXT w4 esc, segW4_BIT_K_NEXT w4 esc, segW4_ADJ_SCAN w4 esc, segW4_ADJ_LOOP w4 esc, segW4_ADJ_NEXT w4 esc]
@[simp] theorem len_blkW4_BITONIC (w4 : W4Config) (esc : W4EscParams) :
    (blkW4_BITONIC w4 esc).length = 368 := by
  unfold blkW4_BITONIC; simp

def segW4_QUERY_INIT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    loadConst11 .x5 ((w4.tQueries / (2 ^ 0)) % (2 ^ 64)),
    w4SdConst .x5 (W4Region.w4Persist.base w4 + 56),
    loadConst11 .x5 ((w4.tQueries / (2 ^ 64)) % (2 ^ 64)),
    w4SdConst .x5 (W4Region.w4Persist.base w4 + 64),
    loadConst11 .x5 ((w4.tQueries / (2 ^ 128)) % (2 ^ 64)),
    w4SdConst .x5 (W4Region.w4Persist.base w4 + 72),
    loadConst11 .x5 ((w4.tQueries / (2 ^ 192)) % (2 ^ 64)),
    w4SdConst .x5 (W4Region.w4Persist.base w4 + 80)
  ]
@[simp] theorem len_segW4_QUERY_INIT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_QUERY_INIT w4 esc).length = 80 := by
  unfold segW4_QUERY_INIT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_QUERY_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4Persist.base w4 + 56),
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 64),
    w4LdConst .x7 (W4Region.w4Persist.base w4 + 72),
    w4LdConst .x8 (W4Region.w4Persist.base w4 + 80),
    [.OR .x9 .x5 .x6],
    [.OR .x9 .x9 .x7],
    [.OR .x9 .x9 .x8],
    [.BNE .x9 .x0 8, .JAL .x0 (jalOff 12175 IDX_W4_RECONSTRUCT)],
    [.BEQ .x5 .x0 8, .JAL .x0 (jalOff 12177 IDX_W4_QDEC_0)],
    [.ADDI .x5 .x5 (-1)],
    [.BEQ .x6 .x0 8, .JAL .x0 (jalOff 12180 IDX_W4_QDEC_1)],
    [.ADDI .x6 .x6 (-1)],
    [.BEQ .x7 .x0 8, .JAL .x0 (jalOff 12183 IDX_W4_QDEC_2)],
    [.ADDI .x7 .x7 (-1)],
    [.ADDI .x8 .x8 (-1)],
    [.JAL .x0 (jalOff 12186 IDX_W4_QDEC_STORE)]
  ]
@[simp] theorem len_segW4_QUERY_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_QUERY_LOOP w4 esc).length = 52 := by
  unfold segW4_QUERY_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_QDEC_2 (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x7 .x7 (-1)],
    [.JAL .x0 (jalOff 12188 IDX_W4_QDEC_STORE)]
  ]
@[simp] theorem len_segW4_QDEC_2 (w4 : W4Config) (esc : W4EscParams) :
    (segW4_QDEC_2 w4 esc).length = 2 := by
  unfold segW4_QDEC_2; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_QDEC_1 (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x6 .x6 (-1)],
    [.JAL .x0 (jalOff 12190 IDX_W4_QDEC_STORE)]
  ]
@[simp] theorem len_segW4_QDEC_1 (w4 : W4Config) (esc : W4EscParams) :
    (segW4_QDEC_1 w4 esc).length = 2 := by
  unfold segW4_QDEC_1; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_QDEC_0 (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADDI .x5 .x5 (-1)]
  ]
@[simp] theorem len_segW4_QDEC_0 (w4 : W4Config) (esc : W4EscParams) :
    (segW4_QDEC_0 w4 esc).length = 1 := by
  unfold segW4_QDEC_0; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_QDEC_STORE (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4SdConst .x5 (W4Region.w4Persist.base w4 + 56),
    w4SdConst .x6 (W4Region.w4Persist.base w4 + 64),
    w4SdConst .x7 (W4Region.w4Persist.base w4 + 72),
    w4SdConst .x8 (W4Region.w4Persist.base w4 + 80),
    [.JAL .x1 (jalOff 12228 IDX_W4_DRAW_SEED_SUB)],
    w4LdConst .x5 (W4Region.w4Persist.base w4 + 48),
    [.BEQ .x5 .x0 8, .JAL .x0 (jalOff 12239 IDX_W4_QUERY_LOOP)],
    [.ADDI .x20 .x0 0],
    [.JAL .x1 (jalOff 12241 IDX_W4_BABAI_SUB)],
    [.ADDI .x5 .x0 0],
    loadConst11 .x6 (2 ^ (w4.mLog2 - 1))
  ]
@[simp] theorem len_segW4_QDEC_STORE (w4 : W4Config) (esc : W4EscParams) :
    (segW4_QDEC_STORE w4 esc).length = 62 := by
  unfold segW4_QDEC_STORE; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BSEARCH_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.BNE .x6 .x0 8, .JAL .x0 (jalOff 12255 IDX_W4_BSEARCH_CHK)],
    [.ADD .x7 .x5 .x6],
    w4LoadTblPtr .x10 .x7 (W4Region.w4Table.base w4),
    [.LD .x11 .x10 32],
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 32),
    [.SLTU .x31 .x11 .x12, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12279 IDX_W4_BSEARCH_ADV)],
    [.SLTU .x31 .x12 .x11, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12282 IDX_W4_BSEARCH_NOADV)],
    [.LD .x11 .x10 24],
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 24),
    [.SLTU .x31 .x11 .x12, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12295 IDX_W4_BSEARCH_ADV)],
    [.SLTU .x31 .x12 .x11, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12298 IDX_W4_BSEARCH_NOADV)],
    [.LD .x11 .x10 16],
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 16),
    [.SLTU .x31 .x11 .x12, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12311 IDX_W4_BSEARCH_ADV)],
    [.SLTU .x31 .x12 .x11, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12314 IDX_W4_BSEARCH_NOADV)],
    [.LD .x11 .x10 8],
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 8),
    [.SLTU .x31 .x11 .x12, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12327 IDX_W4_BSEARCH_ADV)],
    [.SLTU .x31 .x12 .x11, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12330 IDX_W4_BSEARCH_NOADV)],
    [.LD .x11 .x10 0],
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 0),
    [.SLTU .x31 .x11 .x12, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12343 IDX_W4_BSEARCH_ADV)],
    [.SLTU .x31 .x12 .x11, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12346 IDX_W4_BSEARCH_NOADV)]
  ]
@[simp] theorem len_segW4_BSEARCH_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BSEARCH_LOOP w4 esc).length = 93 := by
  unfold segW4_BSEARCH_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BSEARCH_ADV (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.ADD .x5 .x7 .x0]
  ]
@[simp] theorem len_segW4_BSEARCH_ADV (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BSEARCH_ADV w4 esc).length = 1 := by
  unfold segW4_BSEARCH_ADV; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BSEARCH_NOADV (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    [.SRLI .x6 .x6 1#6],
    [.JAL .x0 (jalOff 12349 IDX_W4_BSEARCH_LOOP)]
  ]
@[simp] theorem len_segW4_BSEARCH_NOADV (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BSEARCH_NOADV w4 esc).length = 2 := by
  unfold segW4_BSEARCH_NOADV; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_BSEARCH_CHK (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LoadTblPtr .x10 .x5 (W4Region.w4Table.base w4),
    [.LD .x11 .x10 0],
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 0),
    [.BEQ .x11 .x12 8, .JAL .x0 (jalOff 12371 IDX_W4_QUERY_LOOP)],
    [.LD .x11 .x10 8],
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 8),
    [.BEQ .x11 .x12 8, .JAL .x0 (jalOff 12383 IDX_W4_QUERY_LOOP)],
    [.LD .x11 .x10 16],
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 16),
    [.BEQ .x11 .x12 8, .JAL .x0 (jalOff 12395 IDX_W4_QUERY_LOOP)],
    [.LD .x11 .x10 24],
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 24),
    [.BEQ .x11 .x12 8, .JAL .x0 (jalOff 12407 IDX_W4_QUERY_LOOP)],
    [.LD .x11 .x10 32],
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 32),
    [.BEQ .x11 .x12 8, .JAL .x0 (jalOff 12419 IDX_W4_QUERY_LOOP)],
    [.ADDI .x14 .x0 0],
    [.LD .x11 .x10 40],
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 40),
    [.XOR .x11 .x11 .x12],
    [.OR .x14 .x14 .x11],
    [.LD .x11 .x10 48],
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 48),
    [.XOR .x11 .x11 .x12],
    [.OR .x14 .x14 .x11],
    [.LD .x11 .x10 56],
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 56),
    [.XOR .x11 .x11 .x12],
    [.OR .x14 .x14 .x11],
    [.LD .x11 .x10 64],
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 64),
    [.XOR .x11 .x11 .x12],
    [.OR .x14 .x14 .x11],
    [.LD .x11 .x10 72],
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 72),
    [.XOR .x11 .x11 .x12],
    [.OR .x14 .x14 .x11],
    [.LD .x11 .x10 80],
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 80),
    [.XOR .x11 .x11 .x12],
    [.OR .x14 .x14 .x11],
    [.BNE .x14 .x0 8, .JAL .x0 (jalOff 12494 IDX_W4_QUERY_LOOP)],
    [.ADDI .x15 .x0 1],
    w4SdConst .x15 (W4Region.w4Persist.base w4 + 48),
    [.LD .x11 .x10 40],
    w4SdConst .x11 (W4Region.w4Persist.base w4 + 128),
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 40),
    w4SdConst .x12 (W4Region.w4Persist.base w4 + 176),
    [.LD .x11 .x10 48],
    w4SdConst .x11 (W4Region.w4Persist.base w4 + 136),
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 48),
    w4SdConst .x12 (W4Region.w4Persist.base w4 + 184),
    [.LD .x11 .x10 56],
    w4SdConst .x11 (W4Region.w4Persist.base w4 + 144),
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 56),
    w4SdConst .x12 (W4Region.w4Persist.base w4 + 192),
    [.LD .x11 .x10 64],
    w4SdConst .x11 (W4Region.w4Persist.base w4 + 152),
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 64),
    w4SdConst .x12 (W4Region.w4Persist.base w4 + 200),
    [.LD .x11 .x10 72],
    w4SdConst .x11 (W4Region.w4Persist.base w4 + 160),
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 72),
    w4SdConst .x12 (W4Region.w4Persist.base w4 + 208),
    [.LD .x11 .x10 80],
    w4SdConst .x11 (W4Region.w4Persist.base w4 + 168),
    w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 80),
    w4SdConst .x12 (W4Region.w4Persist.base w4 + 216),
    [.JAL .x0 (jalOff 12673 IDX_W4_QUERY_LOOP)]
  ]
@[simp] theorem len_segW4_BSEARCH_CHK (w4 : W4Config) (esc : W4EscParams) :
    (segW4_BSEARCH_CHK w4 esc).length = 324 := by
  unfold segW4_BSEARCH_CHK; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def blkW4_QUERY_INIT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [segW4_QUERY_INIT w4 esc, segW4_QUERY_LOOP w4 esc, segW4_QDEC_2 w4 esc, segW4_QDEC_1 w4 esc, segW4_QDEC_0 w4 esc, segW4_QDEC_STORE w4 esc, segW4_BSEARCH_LOOP w4 esc, segW4_BSEARCH_ADV w4 esc, segW4_BSEARCH_NOADV w4 esc, segW4_BSEARCH_CHK w4 esc]
@[simp] theorem len_blkW4_QUERY_INIT (w4 : W4Config) (esc : W4EscParams) :
    (blkW4_QUERY_INIT w4 esc).length = 619 := by
  unfold blkW4_QUERY_INIT; simp

def segW4_RECONSTRUCT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4Persist.base w4 + 48),
    [.BNE .x5 .x0 8, .JAL .x0 (jalOff 12684 IDX_W4_DONE_EXIT)],
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 128),
    w4SdConst .x6 (W4Region.w4QueryBuf.base w4 + 40),
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 136),
    w4SdConst .x6 (W4Region.w4QueryBuf.base w4 + 48),
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 144),
    w4SdConst .x6 (W4Region.w4QueryBuf.base w4 + 56),
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 152),
    w4SdConst .x6 (W4Region.w4QueryBuf.base w4 + 64),
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 160),
    w4SdConst .x6 (W4Region.w4QueryBuf.base w4 + 72),
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 168),
    w4SdConst .x6 (W4Region.w4QueryBuf.base w4 + 80),
    [.ADDI .x20 .x0 0],
    [.JAL .x1 (jalOff 12794 IDX_W4_BABAI_SUB)],
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 176),
    w4SdConst .x6 (W4Region.w4QueryBuf.base w4 + 40),
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 184),
    w4SdConst .x6 (W4Region.w4QueryBuf.base w4 + 48),
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 192),
    w4SdConst .x6 (W4Region.w4QueryBuf.base w4 + 56),
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 200),
    w4SdConst .x6 (W4Region.w4QueryBuf.base w4 + 64),
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 208),
    w4SdConst .x6 (W4Region.w4QueryBuf.base w4 + 72),
    w4LdConst .x6 (W4Region.w4Persist.base w4 + 216),
    w4SdConst .x6 (W4Region.w4QueryBuf.base w4 + 80),
    [.ADDI .x20 .x0 1],
    [.JAL .x1 (jalOff 12904 IDX_W4_BABAI_SUB)],
    w4SdConst .x0 (W4Region.w4ZRaw.base w4 + 8)
  ]
@[simp] theorem len_segW4_RECONSTRUCT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_RECONSTRUCT w4 esc).length = 240 := by
  unfold segW4_RECONSTRUCT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_REC_DU_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 8),
    w4LdConst .x6 (W4Region.w4ZRaw.base w4 + 56),
    [.BLTU .x5 .x6 8, .JAL .x0 (jalOff 12933 IDX_W4_REC_VEC_INIT)],
    loadCellPtrReg .x18 .x5 (W4Region.w4U1.base w4) (W4Region.w4U1.stride w4),
    loadCellPtrReg .x19 .x5 (W4Region.w4U2.base w4) (W4Region.w4U2.stride w4),
    loadCellPtrConst .x20 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 0,
    [.JAL .x1 (jalOff 12972 LEAF_SUB)],
    loadCellPtrConst .x18 (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 0,
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 8),
    loadCellPtrReg .x20 .x5 (W4Region.w4U1.base w4) (W4Region.w4U1.stride w4),
    [.JAL .x1 (jalOff 13005 LEAF_COPY)],
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 8),
    [.ADDI .x5 .x5 1],
    w4SdConst .x5 (W4Region.w4ZRaw.base w4 + 8),
    [.JAL .x0 (jalOff 13025 IDX_W4_REC_DU_LOOP)]
  ]
@[simp] theorem len_segW4_REC_DU_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_REC_DU_LOOP w4 esc).length = 112 := by
  unfold segW4_REC_DU_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_REC_VEC_INIT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    loadCellPtrConst .x20 (Kind.wide.base) (Kind.wide.stride) 0,
    [.ADDI .x10 .x0 0],
    [.JAL .x1 (jalOff 13035 LEAF_SET_SMALL)],
    w4SdConst .x0 (W4Region.w4ZRaw.base w4 + 40)
  ]
@[simp] theorem len_segW4_REC_VEC_INIT (w4 : W4Config) (esc : W4EscParams) :
    (segW4_REC_VEC_INIT w4 esc).length = 19 := by
  unfold segW4_REC_VEC_INIT; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_REC_C_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 40),
    [.BLTU .x5 .x30 8, .JAL .x0 (jalOff 13055 IDX_W4_REC_CMP)],
    loadCellPtrReg .x20 .x5 (Kind.activeBasis.base) (Kind.activeBasis.stride),
    [.ADDI .x10 .x0 0],
    [.JAL .x1 (jalOff 13072 LEAF_SET_SMALL)],
    w4SdConst .x0 (W4Region.w4ZRaw.base w4 + 8)
  ]
@[simp] theorem len_segW4_REC_C_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_REC_C_LOOP w4 esc).length = 37 := by
  unfold segW4_REC_C_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_REC_CJ_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 8),
    w4LdConst .x6 (W4Region.w4ZRaw.base w4 + 56),
    [.BLTU .x5 .x6 8, .JAL .x0 (jalOff 13101 IDX_W4_REC_NORM_ACC)],
    loadCellPtrReg .x18 .x5 (W4Region.w4U1.base w4) (W4Region.w4U1.stride w4),
    w4LdConst .x7 (W4Region.w4ZRaw.base w4 + 40),
    [.SLLI .x8 .x5 10#6],
    [.ADD .x8 .x8 .x7],
    loadCellPtrReg .x19 .x8 (Kind.basis.base) (Kind.basis.stride),
    loadCellPtrConst .x20 (Kind.wide.base) (Kind.wide.stride) 1,
    [.JAL .x1 (jalOff 13151 LEAF_MUL)],
    w4LdConst .x7 (W4Region.w4ZRaw.base w4 + 40),
    loadCellPtrReg .x18 .x7 (Kind.activeBasis.base) (Kind.activeBasis.stride),
    loadCellPtrConst .x19 (Kind.wide.base) (Kind.wide.stride) 1,
    loadCellPtrConst .x20 (Kind.wide.base) (Kind.wide.stride) 2,
    [.JAL .x1 (jalOff 13192 LEAF_ADD)],
    loadCellPtrConst .x18 (Kind.wide.base) (Kind.wide.stride) 2,
    w4LdConst .x7 (W4Region.w4ZRaw.base w4 + 40),
    loadCellPtrReg .x20 .x7 (Kind.activeBasis.base) (Kind.activeBasis.stride),
    [.JAL .x1 (jalOff 13225 LEAF_COPY)],
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 8),
    [.ADDI .x5 .x5 1],
    w4SdConst .x5 (W4Region.w4ZRaw.base w4 + 8),
    [.JAL .x0 (jalOff 13245 IDX_W4_REC_CJ_LOOP)]
  ]
@[simp] theorem len_segW4_REC_CJ_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_REC_CJ_LOOP w4 esc).length = 164 := by
  unfold segW4_REC_CJ_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_REC_NORM_ACC (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x7 (W4Region.w4ZRaw.base w4 + 40),
    loadCellPtrReg .x18 .x7 (Kind.activeBasis.base) (Kind.activeBasis.stride),
    [.ADD .x19 .x18 .x0],
    loadCellPtrConst .x20 (Kind.wide.base) (Kind.wide.stride) 1,
    [.JAL .x1 (jalOff 13279 LEAF_MUL)],
    loadCellPtrConst .x18 (Kind.wide.base) (Kind.wide.stride) 0,
    loadCellPtrConst .x19 (Kind.wide.base) (Kind.wide.stride) 1,
    loadCellPtrConst .x20 (Kind.wide.base) (Kind.wide.stride) 2,
    [.JAL .x1 (jalOff 13304 LEAF_ADD)],
    loadCellPtrConst .x18 (Kind.wide.base) (Kind.wide.stride) 2,
    loadCellPtrConst .x20 (Kind.wide.base) (Kind.wide.stride) 0,
    [.JAL .x1 (jalOff 13321 LEAF_COPY)],
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 40),
    [.ADDI .x5 .x5 1],
    w4SdConst .x5 (W4Region.w4ZRaw.base w4 + 40),
    [.JAL .x0 (jalOff 13341 IDX_W4_REC_C_LOOP)]
  ]
@[simp] theorem len_segW4_REC_NORM_ACC (w4 : W4Config) (esc : W4EscParams) :
    (segW4_REC_NORM_ACC w4 esc).length = 96 := by
  unfold segW4_REC_NORM_ACC; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_REC_CMP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    loadCellPtrConst .x18 (Kind.wide.base) (Kind.wide.stride) 0,
    loadCellPtrConst .x19 (Kind.determinant.base) (Kind.determinant.stride) 1,
    loadCellPtrConst .x20 (Kind.wide.base) (Kind.wide.stride) 2,
    [.JAL .x1 (jalOff 13366 LEAF_SUB)],
    loadCellPtrConst .x18 (Kind.wide.base) (Kind.wide.stride) 2,
    [.LD .x5 .x18 (-8)],
    [.BNE .x5 .x0 8, .JAL .x0 (jalOff 13377 IDX_W4_DONE_EXIT)],
    w4SdConst .x0 (W4Region.w4ZRaw.base w4 + 40)
  ]
@[simp] theorem len_segW4_REC_CMP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_REC_CMP w4 esc).length = 45 := by
  unfold segW4_REC_CMP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def segW4_REC_STORE_LOOP (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 40),
    [.BLTU .x5 .x30 8, .JAL .x0 (jalOff 13397 IDX_W4_DONE_EXIT)],
    loadCellPtrReg .x18 .x5 (Kind.activeBasis.base) (Kind.activeBasis.stride),
    loadCellPtrReg .x20 .x5 (Kind.basis.base) (Kind.basis.stride),
    [.JAL .x1 (jalOff 13428 LEAF_COPY)],
    w4LdConst .x5 (W4Region.w4ZRaw.base w4 + 40),
    [.ADDI .x5 .x5 1],
    w4SdConst .x5 (W4Region.w4ZRaw.base w4 + 40),
    [.JAL .x0 (jalOff 13448 IDX_W4_REC_STORE_LOOP)]
  ]
@[simp] theorem len_segW4_REC_STORE_LOOP (w4 : W4Config) (esc : W4EscParams) :
    (segW4_REC_STORE_LOOP w4 esc).length = 62 := by
  unfold segW4_REC_STORE_LOOP; simp [loadConst5, loadConst7, loadConst11, loadCellPtrReg, loadCellPtrConst]

def blkW4_RECONSTRUCT (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [segW4_RECONSTRUCT w4 esc, segW4_REC_DU_LOOP w4 esc, segW4_REC_VEC_INIT w4 esc, segW4_REC_C_LOOP w4 esc, segW4_REC_CJ_LOOP w4 esc, segW4_REC_NORM_ACC w4 esc, segW4_REC_CMP w4 esc, segW4_REC_STORE_LOOP w4 esc]
@[simp] theorem len_blkW4_RECONSTRUCT (w4 : W4Config) (esc : W4EscParams) :
    (blkW4_RECONSTRUCT w4 esc).length = 775 := by
  unfold blkW4_RECONSTRUCT; simp

def blkW4_DONE_TRAMPOLINE (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [[.ADDI .x21 .x0 0], [.JAL .x0 (jalOff 13450 RESUME_OUTPUT_IDX)]]
@[simp] theorem len_blkW4_DONE_TRAMPOLINE (w4 : W4Config) (esc : W4EscParams) :
    (blkW4_DONE_TRAMPOLINE w4 esc).length = 2 := by
  unfold blkW4_DONE_TRAMPOLINE; simp

def w4ExtInstrs (w4 : W4Config) (esc : W4EscParams) : List Instr :=
  w4Seq [
    blkW4_ENTRY w4 esc,
    blkW4_SLIDE_INIT w4 esc,
    blkW4_SLIDE_DISPATCH w4 esc,
    blkW4_CELL_EQ_SUB w4 esc,
    blkW4_ESCAPE w4 esc,
    blkW4_PREP w4 esc,
    blkW4_BABAI_SUB w4 esc,
    blkW4_TABLE_FILL w4 esc,
    blkW4_BITONIC w4 esc,
    blkW4_QUERY_INIT w4 esc,
    blkW4_RECONSTRUCT w4 esc,
    blkW4_DONE_TRAMPOLINE w4 esc
  ]

@[simp] theorem w4ExtInstrs_length (w4 : W4Config) (esc : W4EscParams) :
    (w4ExtInstrs w4 esc).length = W4_EXT_CODE_LEN := by
  unfold w4ExtInstrs W4_EXT_CODE_LEN; simp

/-! ## W4Encodable Proofs -/

private theorem enc_loadConst5 (rd : Reg) (v : Nat) : ∀ i ∈ loadConst5 rd v, W4Encodable i := by
  intro i hi; unfold loadConst5 at hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> trivial

private theorem enc_loadConst7 (rd : Reg) (v : Nat) : ∀ i ∈ loadConst7 rd v, W4Encodable i := by
  intro i hi; unfold loadConst7 at hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

private theorem enc_loadConst11 (rd : Reg) (v : Nat) : ∀ i ∈ loadConst11 rd v, W4Encodable i := by
  intro i hi; unfold loadConst11 at hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

private theorem enc_w4LdConst (rd : Reg) (off : Nat) : ∀ i ∈ w4LdConst rd off, W4Encodable i := by
  intro i hi; unfold w4LdConst at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h1 | rfl | rfl
  · exact enc_loadConst7 _ _ i h1
  · trivial
  · trivial

private theorem enc_w4SdConst (rs : Reg) (off : Nat) : ∀ i ∈ w4SdConst rs off, W4Encodable i := by
  intro i hi; unfold w4SdConst at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h1 | rfl | rfl
  · exact enc_loadConst7 _ _ i h1
  · trivial
  · trivial

private theorem enc_w4LdArr (rd idxReg : Reg) (base : Nat) : ∀ i ∈ w4LdArr rd idxReg base, W4Encodable i := by
  intro i hi; unfold w4LdArr at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h1 | rfl | rfl | rfl | rfl
  · exact enc_loadConst7 _ _ i h1
  · trivial
  · trivial
  · trivial
  · trivial

private theorem enc_w4SdArr (rs idxReg : Reg) (base : Nat) : ∀ i ∈ w4SdArr rs idxReg base, W4Encodable i := by
  intro i hi; unfold w4SdArr at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h1 | rfl | rfl | rfl | rfl
  · exact enc_loadConst7 _ _ i h1
  · trivial
  · trivial
  · trivial
  · trivial

private theorem enc_w4LoadTblPtr (rd idxReg : Reg) (base : Nat) : ∀ i ∈ w4LoadTblPtr rd idxReg base, W4Encodable i := by
  intro i hi; unfold w4LoadTblPtr at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h1 | rfl | rfl | rfl
  · exact enc_loadConst7 _ _ i h1
  · trivial
  · trivial
  · trivial

private theorem enc_loadCellPtrReg (rd idxReg : Reg) (base stride : Nat) :
    ∀ i ∈ loadCellPtrReg rd idxReg base stride, W4Encodable i := by
  intro i hi; unfold loadCellPtrReg at hi
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (h1 | h2) | h3
  · exact enc_loadConst7 _ _ i h1
  · exact enc_loadConst5 _ _ i h2
  · rcases h3 with rfl | rfl | rfl <;> trivial

private theorem enc_loadCellPtrConst (rd : Reg) (base stride idx : Nat) :
    ∀ i ∈ loadCellPtrConst rd base stride idx, W4Encodable i := by
  intro i hi; unfold loadCellPtrConst at hi
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h1 | rfl
  · exact enc_loadConst7 _ _ i h1
  · trivial

private theorem enc_w4Seq {xss : List (List Instr)}
    (h : ∀ xs ∈ xss, ∀ i ∈ xs, W4Encodable i) : ∀ i ∈ w4Seq xss, W4Encodable i := by
  induction xss with
  | nil => intro i hi; cases hi
  | cons xs rest ih =>
    intro i hi; simp only [w4Seq_cons, List.mem_append] at hi
    rcases hi with h1 | h2
    · exact h xs List.mem_cons_self i h1
    · exact ih (fun ys hy => h ys (List.mem_cons_of_mem _ hy)) i h2

private theorem enc_single_or_pair {i : Instr} (h : W4Encodable i) : ∀ x ∈ [i], W4Encodable x := by
  intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact h

private theorem enc_jal (rd : Reg) (cur tgt : Nat) : W4Encodable (.JAL rd (jalOff cur tgt)) := by
  simp only [W4Encodable, HermiteSVP.Bkz.Encode.Encodable]; exact jalOff_even cur tgt

private theorem enc_branch_pair_bne (r1 r2 : Reg) (cur tgt : Nat) :
    ∀ x ∈ [.BNE r1 r2 8, .JAL .x0 (jalOff cur tgt)], W4Encodable x := by
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · simp only [W4Encodable, HermiteSVP.Bkz.Encode.Encodable]; decide
  · exact enc_jal .x0 cur tgt

private theorem enc_branch_pair_beq (r1 r2 : Reg) (cur tgt : Nat) :
    ∀ x ∈ [.BEQ r1 r2 8, .JAL .x0 (jalOff cur tgt)], W4Encodable x := by
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · simp only [W4Encodable, HermiteSVP.Bkz.Encode.Encodable]; decide
  · exact enc_jal .x0 cur tgt

private theorem enc_branch_pair_bltu (r1 r2 : Reg) (cur tgt : Nat) :
    ∀ x ∈ [.BLTU r1 r2 8, .JAL .x0 (jalOff cur tgt)], W4Encodable x := by
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · simp only [W4Encodable, HermiteSVP.Bkz.Encode.Encodable]; decide
  · exact enc_jal .x0 cur tgt

private theorem enc_branch_triple_bltu (r1 r2 : Reg) (cur tgt : Nat) :
    ∀ x ∈ [.SLTU .x31 r1 r2, .BEQ .x31 .x0 8, .JAL .x0 (jalOff cur tgt)], W4Encodable x := by
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · trivial
  · simp only [W4Encodable, HermiteSVP.Bkz.Encode.Encodable]; decide
  · exact enc_jal .x0 cur tgt

private theorem enc_segW4_ENTRY (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_ENTRY w4 esc, W4Encodable i := by
  unfold segW4_ENTRY; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_loadConst5 _ _
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_DONE_EXIT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_DONE_EXIT w4 esc, W4Encodable i := by
  unfold segW4_DONE_EXIT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_blkW4_ENTRY (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ blkW4_ENTRY w4 esc, W4Encodable i := by
  unfold blkW4_ENTRY; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_segW4_ENTRY w4 esc
  · exact enc_segW4_DONE_EXIT w4 esc

private theorem enc_segW4_SLIDE_INIT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_INIT w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_INIT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_loadConst5 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_loadConst11 _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4SdConst _ _

private theorem enc_segW4_SLIDE_SNAP_P_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_SNAP_P_LOOP w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_SNAP_P_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_loadConst5 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_SLIDE_SNAP_D_INIT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_SNAP_D_INIT w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_SNAP_D_INIT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_w4SdConst _ _

private theorem enc_segW4_SLIDE_SNAP_D_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_SNAP_D_LOOP w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_SNAP_D_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_loadConst5 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_blkW4_SLIDE_INIT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ blkW4_SLIDE_INIT w4 esc, W4Encodable i := by
  unfold blkW4_SLIDE_INIT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl
  · exact enc_segW4_SLIDE_INIT w4 esc
  · exact enc_segW4_SLIDE_SNAP_P_LOOP w4 esc
  · exact enc_segW4_SLIDE_SNAP_D_INIT w4 esc
  · exact enc_segW4_SLIDE_SNAP_D_LOOP w4 esc

private theorem enc_segW4_SLIDE_DISPATCH (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_DISPATCH w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_DISPATCH; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_SLIDE_FIND_P (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_FIND_P w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_FIND_P; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_SLIDE_GOT_P (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_GOT_P w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_GOT_P; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_SLIDE_P_NO_PREV (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_P_NO_PREV w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_P_NO_PREV; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_SLIDE_P_NO_CUR (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_P_NO_CUR w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_P_NO_CUR; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4SdConst _ _
  · exact enc_loadConst5 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_SLIDE_P_STOP_OK (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_P_STOP_OK w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_P_STOP_OK; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_SLIDE_CHK_D (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_CHK_D w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_CHK_D; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_SLIDE_FIND_D (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_FIND_D w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_FIND_D; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_SLIDE_GOT_D (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_GOT_D w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_GOT_D; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_loadConst5 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_SLIDE_CHK_TAIL (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_CHK_TAIL w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_CHK_TAIL
  intro i hi
  simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hi
  rcases hi with rfl | ⟨_, rfl⟩
  · exact enc_jal _ _ _
  · trivial

private theorem enc_segW4_TAIL_DISPATCH (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_TAIL_DISPATCH w4 esc, W4Encodable i := by
  unfold segW4_TAIL_DISPATCH; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_loadConst5 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_SLIDE_CALL (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_CALL w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_CALL; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_loadConst5 _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_SLIDE_AFTER_CALL (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_AFTER_CALL w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_AFTER_CALL; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_w4SdConst _ _

private theorem enc_segW4_SLIDE_SCAN_P (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_SCAN_P w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_SCAN_P; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_loadConst5 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_SLIDE_SP_NO_PREV (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_SP_NO_PREV w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_SP_NO_PREV; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_SLIDE_SP_NO_CUR (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_SP_NO_CUR w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_SP_NO_CUR; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _

private theorem enc_segW4_SLIDE_SCAN_P_NEXT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_SCAN_P_NEXT w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_SCAN_P_NEXT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_SLIDE_SCAN_D_INIT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_SCAN_D_INIT w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_SCAN_D_INIT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_w4SdConst _ _

private theorem enc_segW4_SLIDE_SCAN_D (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_SCAN_D w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_SCAN_D; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_loadConst5 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_SLIDE_SD_NO_NEXT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_SD_NO_NEXT w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_SD_NO_NEXT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _

private theorem enc_segW4_SLIDE_SCAN_D_NEXT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_SLIDE_SCAN_D_NEXT w4 esc, W4Encodable i := by
  unfold segW4_SLIDE_SCAN_D_NEXT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_TAIL_AFTER_CALL (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_TAIL_AFTER_CALL w4 esc, W4Encodable i := by
  unfold segW4_TAIL_AFTER_CALL; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_w4SdConst _ _

private theorem enc_segW4_TAIL_CHK_P (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_TAIL_CHK_P w4 esc, W4Encodable i := by
  unfold segW4_TAIL_CHK_P; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_loadConst5 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_TAIL_CHK_D_INIT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_TAIL_CHK_D_INIT w4 esc, W4Encodable i := by
  unfold segW4_TAIL_CHK_D_INIT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_w4SdConst _ _

private theorem enc_segW4_TAIL_CHK_D (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_TAIL_CHK_D w4 esc, W4Encodable i := by
  unfold segW4_TAIL_CHK_D; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_loadConst5 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_TAIL_BACK_TO_MAIN (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_TAIL_BACK_TO_MAIN w4 esc, W4Encodable i := by
  unfold segW4_TAIL_BACK_TO_MAIN; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_TAIL_BND_OK (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_TAIL_BND_OK w4 esc, W4Encodable i := by
  unfold segW4_TAIL_BND_OK; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_blkW4_SLIDE_DISPATCH (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ blkW4_SLIDE_DISPATCH w4 esc, W4Encodable i := by
  unfold blkW4_SLIDE_DISPATCH; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_segW4_SLIDE_DISPATCH w4 esc
  · exact enc_segW4_SLIDE_FIND_P w4 esc
  · exact enc_segW4_SLIDE_GOT_P w4 esc
  · exact enc_segW4_SLIDE_P_NO_PREV w4 esc
  · exact enc_segW4_SLIDE_P_NO_CUR w4 esc
  · exact enc_segW4_SLIDE_P_STOP_OK w4 esc
  · exact enc_segW4_SLIDE_CHK_D w4 esc
  · exact enc_segW4_SLIDE_FIND_D w4 esc
  · exact enc_segW4_SLIDE_GOT_D w4 esc
  · exact enc_segW4_SLIDE_CHK_TAIL w4 esc
  · exact enc_segW4_TAIL_DISPATCH w4 esc
  · exact enc_segW4_SLIDE_CALL w4 esc
  · exact enc_segW4_SLIDE_AFTER_CALL w4 esc
  · exact enc_segW4_SLIDE_SCAN_P w4 esc
  · exact enc_segW4_SLIDE_SP_NO_PREV w4 esc
  · exact enc_segW4_SLIDE_SP_NO_CUR w4 esc
  · exact enc_segW4_SLIDE_SCAN_P_NEXT w4 esc
  · exact enc_segW4_SLIDE_SCAN_D_INIT w4 esc
  · exact enc_segW4_SLIDE_SCAN_D w4 esc
  · exact enc_segW4_SLIDE_SD_NO_NEXT w4 esc
  · exact enc_segW4_SLIDE_SCAN_D_NEXT w4 esc
  · exact enc_segW4_TAIL_AFTER_CALL w4 esc
  · exact enc_segW4_TAIL_CHK_P w4 esc
  · exact enc_segW4_TAIL_CHK_D_INIT w4 esc
  · exact enc_segW4_TAIL_CHK_D w4 esc
  · exact enc_segW4_TAIL_BACK_TO_MAIN w4 esc
  · exact enc_segW4_TAIL_BND_OK w4 esc

private theorem enc_segW4_CELL_EQ_SUB (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_CELL_EQ_SUB w4 esc, W4Encodable i := by
  unfold segW4_CELL_EQ_SUB; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_CELL_EQ_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_CELL_EQ_LOOP w4 esc, W4Encodable i := by
  unfold segW4_CELL_EQ_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_CELL_EQ_YES (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_CELL_EQ_YES w4 esc, W4Encodable i := by
  unfold segW4_CELL_EQ_YES; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_CELL_EQ_NO (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_CELL_EQ_NO w4 esc, W4Encodable i := by
  unfold segW4_CELL_EQ_NO; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_LOG2_SUB (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_LOG2_SUB w4 esc, W4Encodable i := by
  unfold segW4_LOG2_SUB; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_LOG2_NO_LO (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_LOG2_NO_LO w4 esc, W4Encodable i := by
  unfold segW4_LOG2_NO_LO; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_LOG2_NORM (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_LOG2_NORM w4 esc, W4Encodable i := by
  unfold segW4_LOG2_NORM; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_LOG2_NORM_DONE (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_LOG2_NORM_DONE w4 esc, W4Encodable i := by
  unfold segW4_LOG2_NORM_DONE; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_LOG2_NO_MERGE (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_LOG2_NO_MERGE w4 esc, W4Encodable i := by
  unfold segW4_LOG2_NO_MERGE; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_LOG2_SQ_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_LOG2_SQ_LOOP w4 esc, W4Encodable i := by
  unfold segW4_LOG2_SQ_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_LOG2_SQ_BIT0 (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_LOG2_SQ_BIT0 w4 esc, W4Encodable i := by
  unfold segW4_LOG2_SQ_BIT0; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_LOG2_SQ_DONE (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_LOG2_SQ_DONE w4 esc, W4Encodable i := by
  unfold segW4_LOG2_SQ_DONE; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_DRAW_SEED_SUB (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_DRAW_SEED_SUB w4 esc, W4Encodable i := by
  unfold segW4_DRAW_SEED_SUB; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadConst11 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadConst11 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadConst11 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadConst11 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadConst11 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadConst11 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)

private theorem enc_blkW4_CELL_EQ_SUB (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ blkW4_CELL_EQ_SUB w4 esc, W4Encodable i := by
  unfold blkW4_CELL_EQ_SUB; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_segW4_CELL_EQ_SUB w4 esc
  · exact enc_segW4_CELL_EQ_LOOP w4 esc
  · exact enc_segW4_CELL_EQ_YES w4 esc
  · exact enc_segW4_CELL_EQ_NO w4 esc
  · exact enc_segW4_LOG2_SUB w4 esc
  · exact enc_segW4_LOG2_NO_LO w4 esc
  · exact enc_segW4_LOG2_NORM w4 esc
  · exact enc_segW4_LOG2_NORM_DONE w4 esc
  · exact enc_segW4_LOG2_NO_MERGE w4 esc
  · exact enc_segW4_LOG2_SQ_LOOP w4 esc
  · exact enc_segW4_LOG2_SQ_BIT0 w4 esc
  · exact enc_segW4_LOG2_SQ_DONE w4 esc
  · exact enc_segW4_DRAW_SEED_SUB w4 esc

private theorem enc_segW4_ESCAPE (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_ESCAPE w4 esc, W4Encodable i := by
  unfold segW4_ESCAPE; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_single_or_pair (by trivial)

private theorem enc_segW4_ESC_LOG_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_ESC_LOG_LOOP w4 esc, W4Encodable i := by
  unfold segW4_ESC_LOG_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4SdArr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_ESC_LOG_DONE (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_ESC_LOG_DONE w4 esc, W4Encodable i := by
  unfold segW4_ESC_LOG_DONE; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_w4LdArr _ _ _
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_ESC_SCAN (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_ESC_SCAN w4 esc, W4Encodable i := by
  unfold segW4_ESC_SCAN; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_w4LdArr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadConst7 _ _
  · exact enc_loadConst7 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadConst7 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_ESC_FOUND (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_ESC_FOUND w4 esc, W4Encodable i := by
  unfold segW4_ESC_FOUND; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _

private theorem enc_segW4_ESC_DISPATCH (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_ESC_DISPATCH w4 esc, W4Encodable i := by
  unfold segW4_ESC_DISPATCH; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_loadConst5 _ _
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_ESC_LAUNCH (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_ESC_LAUNCH w4 esc, W4Encodable i := by
  unfold segW4_ESC_LAUNCH; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl
  · exact enc_loadConst5 _ _
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_loadConst5 _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_ESC_USE_BETA (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_ESC_USE_BETA w4 esc, W4Encodable i := by
  unfold segW4_ESC_USE_BETA; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_loadConst5 _ _

private theorem enc_segW4_ESC_SET_BOUNDS (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_ESC_SET_BOUNDS w4 esc, W4Encodable i := by
  unfold segW4_ESC_SET_BOUNDS; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_ESC_STOP_OK (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_ESC_STOP_OK w4 esc, W4Encodable i := by
  unfold segW4_ESC_STOP_OK; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_blkW4_ESCAPE (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ blkW4_ESCAPE w4 esc, W4Encodable i := by
  unfold blkW4_ESCAPE; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_segW4_ESCAPE w4 esc
  · exact enc_segW4_ESC_LOG_LOOP w4 esc
  · exact enc_segW4_ESC_LOG_DONE w4 esc
  · exact enc_segW4_ESC_SCAN w4 esc
  · exact enc_segW4_ESC_FOUND w4 esc
  · exact enc_segW4_ESC_DISPATCH w4 esc
  · exact enc_segW4_ESC_LAUNCH w4 esc
  · exact enc_segW4_ESC_USE_BETA w4 esc
  · exact enc_segW4_ESC_SET_BOUNDS w4 esc
  · exact enc_segW4_ESC_STOP_OK w4 esc

private theorem enc_segW4_PREP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP w4 esc, W4Encodable i := by
  unfold segW4_PREP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_single_or_pair (by trivial)

private theorem enc_segW4_PREP_LOG_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_LOG_LOOP w4 esc, W4Encodable i := by
  unfold segW4_PREP_LOG_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4SdArr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_PREP_LOG_DONE (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_LOG_DONE w4 esc, W4Encodable i := by
  unfold segW4_PREP_LOG_DONE; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdArr _ _ _
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_PREP_ARGMIN_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_ARGMIN_LOOP w4 esc, W4Encodable i := by
  unfold segW4_PREP_ARGMIN_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_w4LdArr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_PREP_ARGMIN_NEXT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_ARGMIN_NEXT w4 esc, W4Encodable i := by
  unfold segW4_PREP_ARGMIN_NEXT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_PREP_ARGMIN_DONE (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_ARGMIN_DONE w4 esc, W4Encodable i := by
  unfold segW4_PREP_ARGMIN_DONE; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4SdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_loadConst5 _ _
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_PREP_DIFF_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_DIFF_LOOP w4 esc, W4Encodable i := by
  unfold segW4_PREP_DIFF_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_w4LdArr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdArr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdArr _ _ _
  · exact enc_w4SdArr _ _ _
  · exact enc_w4SdArr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_PREP_DIFF_DONE (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_DIFF_DONE w4 esc, W4Encodable i := by
  unfold segW4_PREP_DIFF_DONE; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_loadConst5 _ _

private theorem enc_segW4_PREP_GP_OUTER (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_GP_OUTER w4 esc, W4Encodable i := by
  unfold segW4_PREP_GP_OUTER; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdArr _ _ _
  · exact enc_w4LdArr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_PREP_GP_INNER (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_GP_INNER w4 esc, W4Encodable i := by
  unfold segW4_PREP_GP_INNER; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_w4LdArr _ _ _
  · exact enc_w4LdArr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_PREP_GP_NEXT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_GP_NEXT w4 esc, W4Encodable i := by
  unfold segW4_PREP_GP_NEXT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_PREP_GP_UPD (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_GP_UPD w4 esc, W4Encodable i := by
  unfold segW4_PREP_GP_UPD; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdArr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdArr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_PREP_GP_DONE (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_GP_DONE w4 esc, W4Encodable i := by
  unfold segW4_PREP_GP_DONE; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_loadConst5 _ _

private theorem enc_segW4_PREP_GE_OUTER (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_GE_OUTER w4 esc, W4Encodable i := by
  unfold segW4_PREP_GE_OUTER; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdArr _ _ _
  · exact enc_w4LdArr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_PREP_GE_INNER (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_GE_INNER w4 esc, W4Encodable i := by
  unfold segW4_PREP_GE_INNER; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_w4LdArr _ _ _
  · exact enc_w4LdArr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_PREP_GE_NEXT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_GE_NEXT w4 esc, W4Encodable i := by
  unfold segW4_PREP_GE_NEXT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_PREP_GE_UPD (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_GE_UPD w4 esc, W4Encodable i := by
  unfold segW4_PREP_GE_UPD; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdArr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdArr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_PREP_GE_DONE (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_GE_DONE w4 esc, W4Encodable i := by
  unfold segW4_PREP_GE_DONE; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadConst5 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_PREP_HALF_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_HALF_LOOP w4 esc, W4Encodable i := by
  unfold segW4_PREP_HALF_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_PREP_HALF_TOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_HALF_TOP w4 esc, W4Encodable i := by
  unfold segW4_PREP_HALF_TOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _

private theorem enc_segW4_PREP_MU_J_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_MU_J_LOOP w4 esc, W4Encodable i := by
  unfold segW4_PREP_MU_J_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_w4SdConst _ _

private theorem enc_segW4_PREP_MU_I_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_MU_I_LOOP w4 esc, W4Encodable i := by
  unfold segW4_PREP_MU_I_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_PREP_MU_NZ (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_MU_NZ w4 esc, W4Encodable i := by
  unfold segW4_PREP_MU_NZ; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_loadConst5 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_PREP_MU_ZERO (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_MU_ZERO w4 esc, W4Encodable i := by
  unfold segW4_PREP_MU_ZERO; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_PREP_MU_CPY_INIT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_MU_CPY_INIT w4 esc, W4Encodable i := by
  unfold segW4_PREP_MU_CPY_INIT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_single_or_pair (by trivial)

private theorem enc_segW4_PREP_MU_CPY (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_MU_CPY w4 esc, W4Encodable i := by
  unfold segW4_PREP_MU_CPY; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_PREP_MU_DIV (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_MU_DIV w4 esc, W4Encodable i := by
  unfold segW4_PREP_MU_DIV; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_loadConst5 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_PREP_MU_J_NEXT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_PREP_MU_J_NEXT w4 esc, W4Encodable i := by
  unfold segW4_PREP_MU_J_NEXT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_blkW4_PREP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ blkW4_PREP w4 esc, W4Encodable i := by
  unfold blkW4_PREP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_segW4_PREP w4 esc
  · exact enc_segW4_PREP_LOG_LOOP w4 esc
  · exact enc_segW4_PREP_LOG_DONE w4 esc
  · exact enc_segW4_PREP_ARGMIN_LOOP w4 esc
  · exact enc_segW4_PREP_ARGMIN_NEXT w4 esc
  · exact enc_segW4_PREP_ARGMIN_DONE w4 esc
  · exact enc_segW4_PREP_DIFF_LOOP w4 esc
  · exact enc_segW4_PREP_DIFF_DONE w4 esc
  · exact enc_segW4_PREP_GP_OUTER w4 esc
  · exact enc_segW4_PREP_GP_INNER w4 esc
  · exact enc_segW4_PREP_GP_NEXT w4 esc
  · exact enc_segW4_PREP_GP_UPD w4 esc
  · exact enc_segW4_PREP_GP_DONE w4 esc
  · exact enc_segW4_PREP_GE_OUTER w4 esc
  · exact enc_segW4_PREP_GE_INNER w4 esc
  · exact enc_segW4_PREP_GE_NEXT w4 esc
  · exact enc_segW4_PREP_GE_UPD w4 esc
  · exact enc_segW4_PREP_GE_DONE w4 esc
  · exact enc_segW4_PREP_HALF_LOOP w4 esc
  · exact enc_segW4_PREP_HALF_TOP w4 esc
  · exact enc_segW4_PREP_MU_J_LOOP w4 esc
  · exact enc_segW4_PREP_MU_I_LOOP w4 esc
  · exact enc_segW4_PREP_MU_NZ w4 esc
  · exact enc_segW4_PREP_MU_ZERO w4 esc
  · exact enc_segW4_PREP_MU_CPY_INIT w4 esc
  · exact enc_segW4_PREP_MU_CPY w4 esc
  · exact enc_segW4_PREP_MU_DIV w4 esc
  · exact enc_segW4_PREP_MU_J_NEXT w4 esc

private theorem enc_segW4_BABAI_SUB (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_SUB w4 esc, W4Encodable i := by
  unfold segW4_BABAI_SUB; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4SdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _

private theorem enc_segW4_BABAI_I_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_I_LOOP w4 esc, W4Encodable i := by
  unfold segW4_BABAI_I_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_w4LdArr _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadConst5 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BABAI_UNPACK_NZ (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_UNPACK_NZ w4 esc, W4Encodable i := by
  unfold segW4_BABAI_UNPACK_NZ; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_BABAI_ZERO_W0 (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_ZERO_W0 w4 esc, W4Encodable i := by
  unfold segW4_BABAI_ZERO_W0; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BABAI_BITS_INIT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_BITS_INIT w4 esc, W4Encodable i := by
  unfold segW4_BABAI_BITS_INIT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_BABAI_BITS_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_BITS_LOOP w4 esc, W4Encodable i := by
  unfold segW4_BABAI_BITS_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdArr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_BABAI_BITS_NEXT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_BITS_NEXT w4 esc, W4Encodable i := by
  unfold segW4_BABAI_BITS_NEXT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BABAI_BITS_TRIM (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_BITS_TRIM w4 esc, W4Encodable i := by
  unfold segW4_BABAI_BITS_TRIM; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_BABAI_TRIM_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_TRIM_LOOP w4 esc, W4Encodable i := by
  unfold segW4_BABAI_TRIM_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BABAI_TRIM_DONE (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_TRIM_DONE w4 esc, W4Encodable i := by
  unfold segW4_BABAI_TRIM_DONE; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_single_or_pair (by trivial)

private theorem enc_segW4_BABAI_ACC_INIT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_ACC_INIT w4 esc, W4Encodable i := by
  unfold segW4_BABAI_ACC_INIT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _

private theorem enc_segW4_BABAI_J_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_J_LOOP w4 esc, W4Encodable i := by
  unfold segW4_BABAI_J_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BABAI_J_U2 (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_J_U2 w4 esc, W4Encodable i := by
  unfold segW4_BABAI_J_U2; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_loadCellPtrReg _ _ _ _

private theorem enc_segW4_BABAI_J_MU (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_J_MU w4 esc, W4Encodable i := by
  unfold segW4_BABAI_J_MU; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_loadConst5 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BABAI_ROUND (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_ROUND w4 esc, W4Encodable i := by
  unfold segW4_BABAI_ROUND; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadConst5 _ _
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_BABAI_SHR_CPY (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_SHR_CPY w4 esc, W4Encodable i := by
  unfold segW4_BABAI_SHR_CPY; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BABAI_SHR_ZERO (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_SHR_ZERO w4 esc, W4Encodable i := by
  unfold segW4_BABAI_SHR_ZERO; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_BABAI_SHR_ADJ (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_SHR_ADJ w4 esc, W4Encodable i := by
  unfold segW4_BABAI_SHR_ADJ; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_BABAI_LOW_LIM_OK (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_LOW_LIM_OK w4 esc, W4Encodable i := by
  unfold segW4_BABAI_LOW_LIM_OK; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_single_or_pair (by trivial)

private theorem enc_segW4_BABAI_LOW_CHK (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_LOW_CHK w4 esc, W4Encodable i := by
  unfold segW4_BABAI_LOW_CHK; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BABAI_DEC_ONE (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_DEC_ONE w4 esc, W4Encodable i := by
  unfold segW4_BABAI_DEC_ONE; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BABAI_STORE_U (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_STORE_U w4 esc, W4Encodable i := by
  unfold segW4_BABAI_STORE_U; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BABAI_ST_U2 (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_ST_U2 w4 esc, W4Encodable i := by
  unfold segW4_BABAI_ST_U2; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_loadCellPtrReg _ _ _ _

private theorem enc_segW4_BABAI_ST_DO (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_ST_DO w4 esc, W4Encodable i := by
  unfold segW4_BABAI_ST_DO; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BABAI_SHL_NZ (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_SHL_NZ w4 esc, W4Encodable i := by
  unfold segW4_BABAI_SHL_NZ; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_loadConst5 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_BABAI_SHL_Z (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_SHL_Z w4 esc, W4Encodable i := by
  unfold segW4_BABAI_SHL_Z; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BABAI_SHL_C_INIT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_SHL_C_INIT w4 esc, W4Encodable i := by
  unfold segW4_BABAI_SHL_C_INIT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_single_or_pair (by trivial)

private theorem enc_segW4_BABAI_SHL_C (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_SHL_C w4 esc, W4Encodable i := by
  unfold segW4_BABAI_SHL_C; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BABAI_REM_SUB (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_REM_SUB w4 esc, W4Encodable i := by
  unfold segW4_BABAI_REM_SUB; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4LdConst _ _
  · exact enc_w4LdArr _ _ _
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadConst5 _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_BABAI_PACK_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_PACK_LOOP w4 esc, W4Encodable i := by
  unfold segW4_BABAI_PACK_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdArr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdArr _ _ _

private theorem enc_segW4_BABAI_PACK_NEXT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_PACK_NEXT w4 esc, W4Encodable i := by
  unfold segW4_BABAI_PACK_NEXT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BABAI_PACK_DONE (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_PACK_DONE w4 esc, W4Encodable i := by
  unfold segW4_BABAI_PACK_DONE; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _

private theorem enc_segW4_BABAI_I_NEXT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_I_NEXT w4 esc, W4Encodable i := by
  unfold segW4_BABAI_I_NEXT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BABAI_RET (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BABAI_RET w4 esc, W4Encodable i := by
  unfold segW4_BABAI_RET; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)

private theorem enc_blkW4_BABAI_SUB (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ blkW4_BABAI_SUB w4 esc, W4Encodable i := by
  unfold blkW4_BABAI_SUB; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_segW4_BABAI_SUB w4 esc
  · exact enc_segW4_BABAI_I_LOOP w4 esc
  · exact enc_segW4_BABAI_UNPACK_NZ w4 esc
  · exact enc_segW4_BABAI_ZERO_W0 w4 esc
  · exact enc_segW4_BABAI_BITS_INIT w4 esc
  · exact enc_segW4_BABAI_BITS_LOOP w4 esc
  · exact enc_segW4_BABAI_BITS_NEXT w4 esc
  · exact enc_segW4_BABAI_BITS_TRIM w4 esc
  · exact enc_segW4_BABAI_TRIM_LOOP w4 esc
  · exact enc_segW4_BABAI_TRIM_DONE w4 esc
  · exact enc_segW4_BABAI_ACC_INIT w4 esc
  · exact enc_segW4_BABAI_J_LOOP w4 esc
  · exact enc_segW4_BABAI_J_U2 w4 esc
  · exact enc_segW4_BABAI_J_MU w4 esc
  · exact enc_segW4_BABAI_ROUND w4 esc
  · exact enc_segW4_BABAI_SHR_CPY w4 esc
  · exact enc_segW4_BABAI_SHR_ZERO w4 esc
  · exact enc_segW4_BABAI_SHR_ADJ w4 esc
  · exact enc_segW4_BABAI_LOW_LIM_OK w4 esc
  · exact enc_segW4_BABAI_LOW_CHK w4 esc
  · exact enc_segW4_BABAI_DEC_ONE w4 esc
  · exact enc_segW4_BABAI_STORE_U w4 esc
  · exact enc_segW4_BABAI_ST_U2 w4 esc
  · exact enc_segW4_BABAI_ST_DO w4 esc
  · exact enc_segW4_BABAI_SHL_NZ w4 esc
  · exact enc_segW4_BABAI_SHL_Z w4 esc
  · exact enc_segW4_BABAI_SHL_C_INIT w4 esc
  · exact enc_segW4_BABAI_SHL_C w4 esc
  · exact enc_segW4_BABAI_REM_SUB w4 esc
  · exact enc_segW4_BABAI_PACK_LOOP w4 esc
  · exact enc_segW4_BABAI_PACK_NEXT w4 esc
  · exact enc_segW4_BABAI_PACK_DONE w4 esc
  · exact enc_segW4_BABAI_I_NEXT w4 esc
  · exact enc_segW4_BABAI_RET w4 esc

private theorem enc_segW4_TABLE_FILL (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_TABLE_FILL w4 esc, W4Encodable i := by
  unfold segW4_TABLE_FILL; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_w4SdConst _ _

private theorem enc_segW4_TF_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_TF_LOOP w4 esc, W4Encodable i := by
  unfold segW4_TF_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_loadConst11 _ _
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4LdConst _ _
  · exact enc_w4LoadTblPtr _ _ _
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_blkW4_TABLE_FILL (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ blkW4_TABLE_FILL w4 esc, W4Encodable i := by
  unfold blkW4_TABLE_FILL; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_segW4_TABLE_FILL w4 esc
  · exact enc_segW4_TF_LOOP w4 esc

private theorem enc_segW4_BITONIC (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BITONIC w4 esc, W4Encodable i := by
  unfold segW4_BITONIC; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_loadConst11 _ _
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_BIT_K_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BIT_K_LOOP w4 esc, W4Encodable i := by
  unfold segW4_BIT_K_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_BIT_J_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BIT_J_LOOP w4 esc, W4Encodable i := by
  unfold segW4_BIT_J_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_BIT_I_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BIT_I_LOOP w4 esc, W4Encodable i := by
  unfold segW4_BIT_I_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_w4LoadTblPtr _ _ _
  · exact enc_w4LoadTblPtr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BIT_CMP_NEXT_4 (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BIT_CMP_NEXT_4 w4 esc, W4Encodable i := by
  unfold segW4_BIT_CMP_NEXT_4; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BIT_CMP_NEXT_3 (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BIT_CMP_NEXT_3 w4 esc, W4Encodable i := by
  unfold segW4_BIT_CMP_NEXT_3; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BIT_CMP_NEXT_2 (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BIT_CMP_NEXT_2 w4 esc, W4Encodable i := by
  unfold segW4_BIT_CMP_NEXT_2; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BIT_CMP_NEXT_1 (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BIT_CMP_NEXT_1 w4 esc, W4Encodable i := by
  unfold segW4_BIT_CMP_NEXT_1; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BIT_CMP_NEXT_0 (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BIT_CMP_NEXT_0 w4 esc, W4Encodable i := by
  unfold segW4_BIT_CMP_NEXT_0; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BIT_CMP_LT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BIT_CMP_LT w4 esc, W4Encodable i := by
  unfold segW4_BIT_CMP_LT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_single_or_pair (by trivial)

private theorem enc_segW4_BIT_CMP_DONE (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BIT_CMP_DONE w4 esc, W4Encodable i := by
  unfold segW4_BIT_CMP_DONE; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BIT_DESC (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BIT_DESC w4 esc, W4Encodable i := by
  unfold segW4_BIT_DESC; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _

private theorem enc_segW4_BIT_DO_SWAP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BIT_DO_SWAP w4 esc, W4Encodable i := by
  unfold segW4_BIT_DO_SWAP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_BIT_I_NEXT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BIT_I_NEXT w4 esc, W4Encodable i := by
  unfold segW4_BIT_I_NEXT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BIT_J_NEXT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BIT_J_NEXT w4 esc, W4Encodable i := by
  unfold segW4_BIT_J_NEXT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BIT_K_NEXT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BIT_K_NEXT w4 esc, W4Encodable i := by
  unfold segW4_BIT_K_NEXT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_ADJ_SCAN (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_ADJ_SCAN w4 esc, W4Encodable i := by
  unfold segW4_ADJ_SCAN; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)

private theorem enc_segW4_ADJ_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_ADJ_LOOP w4 esc, W4Encodable i := by
  unfold segW4_ADJ_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_w4LoadTblPtr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LoadTblPtr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_ADJ_NEXT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_ADJ_NEXT w4 esc, W4Encodable i := by
  unfold segW4_ADJ_NEXT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_blkW4_BITONIC (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ blkW4_BITONIC w4 esc, W4Encodable i := by
  unfold blkW4_BITONIC; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_segW4_BITONIC w4 esc
  · exact enc_segW4_BIT_K_LOOP w4 esc
  · exact enc_segW4_BIT_J_LOOP w4 esc
  · exact enc_segW4_BIT_I_LOOP w4 esc
  · exact enc_segW4_BIT_CMP_NEXT_4 w4 esc
  · exact enc_segW4_BIT_CMP_NEXT_3 w4 esc
  · exact enc_segW4_BIT_CMP_NEXT_2 w4 esc
  · exact enc_segW4_BIT_CMP_NEXT_1 w4 esc
  · exact enc_segW4_BIT_CMP_NEXT_0 w4 esc
  · exact enc_segW4_BIT_CMP_LT w4 esc
  · exact enc_segW4_BIT_CMP_DONE w4 esc
  · exact enc_segW4_BIT_DESC w4 esc
  · exact enc_segW4_BIT_DO_SWAP w4 esc
  · exact enc_segW4_BIT_I_NEXT w4 esc
  · exact enc_segW4_BIT_J_NEXT w4 esc
  · exact enc_segW4_BIT_K_NEXT w4 esc
  · exact enc_segW4_ADJ_SCAN w4 esc
  · exact enc_segW4_ADJ_LOOP w4 esc
  · exact enc_segW4_ADJ_NEXT w4 esc

private theorem enc_segW4_QUERY_INIT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_QUERY_INIT w4 esc, W4Encodable i := by
  unfold segW4_QUERY_INIT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_loadConst11 _ _
  · exact enc_w4SdConst _ _
  · exact enc_loadConst11 _ _
  · exact enc_w4SdConst _ _
  · exact enc_loadConst11 _ _
  · exact enc_w4SdConst _ _
  · exact enc_loadConst11 _ _
  · exact enc_w4SdConst _ _

private theorem enc_segW4_QUERY_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_QUERY_LOOP w4 esc, W4Encodable i := by
  unfold segW4_QUERY_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_QDEC_2 (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_QDEC_2 w4 esc, W4Encodable i := by
  unfold segW4_QDEC_2; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_QDEC_1 (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_QDEC_1 w4 esc, W4Encodable i := by
  unfold segW4_QDEC_1; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_QDEC_0 (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_QDEC_0 w4 esc, W4Encodable i := by
  unfold segW4_QDEC_0; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_single_or_pair (by trivial)

private theorem enc_segW4_QDEC_STORE (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_QDEC_STORE w4 esc, W4Encodable i := by
  unfold segW4_QDEC_STORE; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4SdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadConst11 _ _

private theorem enc_segW4_BSEARCH_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BSEARCH_LOOP w4 esc, W4Encodable i := by
  unfold segW4_BSEARCH_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LoadTblPtr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_branch_triple_bltu _ _ _ _
  · exact enc_branch_triple_bltu _ _ _ _

private theorem enc_segW4_BSEARCH_ADV (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BSEARCH_ADV w4 esc, W4Encodable i := by
  unfold segW4_BSEARCH_ADV; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs; subst hxs
  exact enc_single_or_pair (by trivial)

private theorem enc_segW4_BSEARCH_NOADV (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BSEARCH_NOADV w4 esc, W4Encodable i := by
  unfold segW4_BSEARCH_NOADV; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_BSEARCH_CHK (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_BSEARCH_CHK w4 esc, W4Encodable i := by
  unfold segW4_BSEARCH_CHK; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LoadTblPtr _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_beq _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_blkW4_QUERY_INIT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ blkW4_QUERY_INIT w4 esc, W4Encodable i := by
  unfold blkW4_QUERY_INIT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_segW4_QUERY_INIT w4 esc
  · exact enc_segW4_QUERY_LOOP w4 esc
  · exact enc_segW4_QDEC_2 w4 esc
  · exact enc_segW4_QDEC_1 w4 esc
  · exact enc_segW4_QDEC_0 w4 esc
  · exact enc_segW4_QDEC_STORE w4 esc
  · exact enc_segW4_BSEARCH_LOOP w4 esc
  · exact enc_segW4_BSEARCH_ADV w4 esc
  · exact enc_segW4_BSEARCH_NOADV w4 esc
  · exact enc_segW4_BSEARCH_CHK w4 esc

private theorem enc_segW4_RECONSTRUCT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_RECONSTRUCT w4 esc, W4Encodable i := by
  unfold segW4_RECONSTRUCT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4LdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4SdConst _ _

private theorem enc_segW4_REC_DU_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_REC_DU_LOOP w4 esc, W4Encodable i := by
  unfold segW4_REC_DU_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_w4LdConst _ _
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_REC_VEC_INIT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_REC_VEC_INIT w4 esc, W4Encodable i := by
  unfold segW4_REC_VEC_INIT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4SdConst _ _

private theorem enc_segW4_REC_C_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_REC_C_LOOP w4 esc, W4Encodable i := by
  unfold segW4_REC_C_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4SdConst _ _

private theorem enc_segW4_REC_CJ_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_REC_CJ_LOOP w4 esc, W4Encodable i := by
  unfold segW4_REC_CJ_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4LdConst _ _
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_w4LdConst _ _
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_REC_NORM_ACC (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_REC_NORM_ACC w4 esc, W4Encodable i := by
  unfold segW4_REC_NORM_ACC; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_segW4_REC_CMP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_REC_CMP w4 esc, W4Encodable i := by
  unfold segW4_REC_CMP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_loadCellPtrConst _ _ _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_branch_pair_bne _ _ _ _
  · exact enc_w4SdConst _ _

private theorem enc_segW4_REC_STORE_LOOP (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ segW4_REC_STORE_LOOP w4 esc, W4Encodable i := by
  unfold segW4_REC_STORE_LOOP; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_w4LdConst _ _
  · exact enc_branch_pair_bltu _ _ _ _
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_loadCellPtrReg _ _ _ _
  · exact enc_single_or_pair (enc_jal _ _ _)
  · exact enc_w4LdConst _ _
  · exact enc_single_or_pair (by trivial)
  · exact enc_w4SdConst _ _
  · exact enc_single_or_pair (enc_jal _ _ _)

private theorem enc_blkW4_RECONSTRUCT (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ blkW4_RECONSTRUCT w4 esc, W4Encodable i := by
  unfold blkW4_RECONSTRUCT; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_segW4_RECONSTRUCT w4 esc
  · exact enc_segW4_REC_DU_LOOP w4 esc
  · exact enc_segW4_REC_VEC_INIT w4 esc
  · exact enc_segW4_REC_C_LOOP w4 esc
  · exact enc_segW4_REC_CJ_LOOP w4 esc
  · exact enc_segW4_REC_NORM_ACC w4 esc
  · exact enc_segW4_REC_CMP w4 esc
  · exact enc_segW4_REC_STORE_LOOP w4 esc

private theorem enc_blkW4_DONE_TRAMPOLINE (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ blkW4_DONE_TRAMPOLINE w4 esc, W4Encodable i := by
  unfold blkW4_DONE_TRAMPOLINE; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl
  · exact enc_single_or_pair (by trivial)
  · exact enc_single_or_pair (enc_jal _ _ _)

theorem w4ExtInstrs_encodable (w4 : W4Config) (esc : W4EscParams) :
    ∀ i ∈ w4ExtInstrs w4 esc, W4Encodable i := by
  unfold w4ExtInstrs; apply enc_w4Seq; intro xs hxs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enc_blkW4_ENTRY w4 esc
  · exact enc_blkW4_SLIDE_INIT w4 esc
  · exact enc_blkW4_SLIDE_DISPATCH w4 esc
  · exact enc_blkW4_CELL_EQ_SUB w4 esc
  · exact enc_blkW4_ESCAPE w4 esc
  · exact enc_blkW4_PREP w4 esc
  · exact enc_blkW4_BABAI_SUB w4 esc
  · exact enc_blkW4_TABLE_FILL w4 esc
  · exact enc_blkW4_BITONIC w4 esc
  · exact enc_blkW4_QUERY_INIT w4 esc
  · exact enc_blkW4_RECONSTRUCT w4 esc
  · exact enc_blkW4_DONE_TRAMPOLINE w4 esc

/-! ## Patched Wave-4 Image & Per-Block Label-Aligned `CodeSlice`s -/

def w4PatchWord : BitVec 32 :=
  w4EncodeInstr (.JAL .x0 (jalOff W4_PATCH_IDX IDX_W4_ENTRY))

def w4Image (w4 : W4Config) (esc : W4EscParams) : Image :=
  { code := (bkzImage w4.bkzCfg).code.take W4_PATCH_IDX ++ [w4PatchWord] ++
            (bkzImage w4.bkzCfg).code.drop (W4_PATCH_IDX + 1) ++
            (w4ExtInstrs w4 esc).map w4EncodeInstr
    data := [] }

theorem w4Image_length (w4 : W4Config) (esc : W4EscParams) (hw3 : w4.bkzCfg.w3Mode = true) :
    (w4Image w4 esc).code.length = W4_TOTAL_CODE_LEN := by
  have hb := bkzImage_length_eq w4.bkzCfg
  simp only [hw3, ↓reduceIte] at hb
  simp only [w4Image, List.length_append, List.length_take, List.length_drop, List.length_map,
    List.length_cons, List.length_nil, hb, w4ExtInstrs_length,
    W4_PATCH_IDX, IDX_EXIT, W3_TOTAL_CODE_LEN, W4_EXT_CODE_LEN, W4_TOTAL_CODE_LEN]
  omega

theorem w4Image_byteSize (w4 : W4Config) (esc : W4EscParams) (hw3 : w4.bkzCfg.w3Mode = true) :
    (w4Image w4 esc).byteSize = 53804 := by
  rw [Image.byteSize, w4Image_length w4 esc hw3]; rfl

theorem w4Image_patched (w4 : W4Config) (esc : W4EscParams) (hw3 : w4.bkzCfg.w3Mode = true) :
    W4PatchedImage w4.bkzCfg (w4Image w4 esc) := by
  have hb := bkzImage_length_eq w4.bkzCfg
  simp only [hw3, ↓reduceIte] at hb
  have htake : ((bkzImage w4.bkzCfg).code.take W4_PATCH_IDX).length = W4_PATCH_IDX := by
    rw [List.length_take, hb]; unfold W4_PATCH_IDX IDX_EXIT W3_TOTAL_CODE_LEN; omega
  have hdrop : ((bkzImage w4.bkzCfg).code.drop (W4_PATCH_IDX + 1)).length = W3_TOTAL_CODE_LEN - (W4_PATCH_IDX + 1) := by
    rw [List.length_drop, hb]
  have hpre : ((bkzImage w4.bkzCfg).code.take W4_PATCH_IDX ++ [w4PatchWord] ++
      (bkzImage w4.bkzCfg).code.drop (W4_PATCH_IDX + 1)).length = W3_TOTAL_CODE_LEN := by
    simp only [List.length_append, List.length_cons, List.length_nil, htake, hdrop]
    unfold W4_PATCH_IDX IDX_EXIT W3_TOTAL_CODE_LEN; omega
  refine ⟨hw3, rfl, fun i hi hne => ?_⟩
  unfold w4Image; dsimp only
  rw [List.getElem?_append_left (by omega)]
  by_cases hlt : i < W4_PATCH_IDX
  · rw [List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, htake]; omega),
      List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
  · have hge : W4_PATCH_IDX + 1 ≤ i := by omega
    rw [List.getElem?_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, htake]; omega),
      List.length_append, List.length_cons, List.length_nil, htake, List.getElem?_drop]
    have hidx : W4_PATCH_IDX + 1 + (i - (W4_PATCH_IDX + 1)) = i := by omega
    rw [hidx]

theorem w4Image_patch_5382 (w4 : W4Config) (esc : W4EscParams) (hw3 : w4.bkzCfg.w3Mode = true) :
    ((w4Image w4 esc).code[W4_PATCH_IDX]?).bind decodeInstruction =
      some (.base (.JAL .x0 (jalOff W4_PATCH_IDX IDX_W4_ENTRY))) := by
  have hb := bkzImage_length_eq w4.bkzCfg
  simp only [hw3, ↓reduceIte] at hb
  have htake : ((bkzImage w4.bkzCfg).code.take W4_PATCH_IDX).length = W4_PATCH_IDX := by
    rw [List.length_take, hb]; unfold W4_PATCH_IDX IDX_EXIT W3_TOTAL_CODE_LEN; omega
  have hdrop : ((bkzImage w4.bkzCfg).code.drop (W4_PATCH_IDX + 1)).length = W3_TOTAL_CODE_LEN - (W4_PATCH_IDX + 1) := by
    rw [List.length_drop, hb]
  have hpre : ((bkzImage w4.bkzCfg).code.take W4_PATCH_IDX ++ [w4PatchWord] ++
      (bkzImage w4.bkzCfg).code.drop (W4_PATCH_IDX + 1)).length = W3_TOTAL_CODE_LEN := by
    simp only [List.length_append, List.length_cons, List.length_nil, htake, hdrop]
    unfold W4_PATCH_IDX IDX_EXIT W3_TOTAL_CODE_LEN; omega
  have hget : (w4Image w4 esc).code[W4_PATCH_IDX]? = some w4PatchWord := by
    unfold w4Image; dsimp only
    rw [List.getElem?_append_left (by unfold W4_PATCH_IDX IDX_EXIT W3_TOTAL_CODE_LEN at *; omega),
      List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, htake]; omega),
      List.getElem?_append_right (by omega), htake, Nat.sub_self]
    rfl
  rw [hget]; exact decode_w4EncodeInstr (enc_jal .x0 W4_PATCH_IDX IDX_W4_ENTRY)

theorem w4Image_ext_slice (w4 : W4Config) (esc : W4EscParams) (hw3 : w4.bkzCfg.w3Mode = true) :
    CodeSlice (w4Image w4 esc) W3_TOTAL_CODE_LEN (w4ExtInstrs w4 esc) := by
  have hb := bkzImage_length_eq w4.bkzCfg
  simp only [hw3, ↓reduceIte] at hb
  have htake : ((bkzImage w4.bkzCfg).code.take W4_PATCH_IDX).length = W4_PATCH_IDX := by
    rw [List.length_take, hb]; unfold W4_PATCH_IDX IDX_EXIT W3_TOTAL_CODE_LEN; omega
  have hdrop : ((bkzImage w4.bkzCfg).code.drop (W4_PATCH_IDX + 1)).length = W3_TOTAL_CODE_LEN - (W4_PATCH_IDX + 1) := by
    rw [List.length_drop, hb]
  have hpre : ((bkzImage w4.bkzCfg).code.take W4_PATCH_IDX ++ [w4PatchWord] ++
      (bkzImage w4.bkzCfg).code.drop (W4_PATCH_IDX + 1)).length = W3_TOTAL_CODE_LEN := by
    simp only [List.length_append, List.length_cons, List.length_nil, htake, hdrop]
    unfold W4_PATCH_IDX IDX_EXIT W3_TOTAL_CODE_LEN; omega
  intro j hj
  have hget : (w4Image w4 esc).code[W3_TOTAL_CODE_LEN + j]? =
      some (w4EncodeInstr (w4ExtInstrs w4 esc)[j]) := by
    unfold w4Image; dsimp only
    rw [List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_eq_getElem hj]
    rfl
  rw [hget]
  exact decode_w4EncodeInstr (w4ExtInstrs_encodable w4 esc _ (List.getElem_mem hj))

theorem codeSlice_w4Seq_cons {img : Image} {start : Nat} {xs : List Instr} {xss : List (List Instr)}
    (h : CodeSlice img start (w4Seq (xs :: xss))) :
    CodeSlice img start xs ∧ CodeSlice img (start + xs.length) (w4Seq xss) := by
  rw [w4Seq_cons] at h
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have h1 := h j (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hj] at h1
  · have h1 := h (xs.length + j) (by rw [List.length_append]; omega)
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
    rwa [← Nat.add_assoc] at h1

structure W4BlockSlices (w4 : W4Config) (esc : W4EscParams) : Prop where
  blk_ENTRY : CodeSlice (w4Image w4 esc) IDX_W4_ENTRY (blkW4_ENTRY w4 esc)
  blk_SLIDE_INIT : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_INIT (blkW4_SLIDE_INIT w4 esc)
  blk_SLIDE_DISPATCH : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_DISPATCH (blkW4_SLIDE_DISPATCH w4 esc)
  blk_CELL_EQ_SUB : CodeSlice (w4Image w4 esc) IDX_W4_CELL_EQ_SUB (blkW4_CELL_EQ_SUB w4 esc)
  blk_ESCAPE : CodeSlice (w4Image w4 esc) IDX_W4_ESCAPE (blkW4_ESCAPE w4 esc)
  blk_PREP : CodeSlice (w4Image w4 esc) IDX_W4_PREP (blkW4_PREP w4 esc)
  blk_BABAI_SUB : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_SUB (blkW4_BABAI_SUB w4 esc)
  blk_TABLE_FILL : CodeSlice (w4Image w4 esc) IDX_W4_TABLE_FILL (blkW4_TABLE_FILL w4 esc)
  blk_BITONIC : CodeSlice (w4Image w4 esc) IDX_W4_BITONIC (blkW4_BITONIC w4 esc)
  blk_QUERY_INIT : CodeSlice (w4Image w4 esc) IDX_W4_QUERY_INIT (blkW4_QUERY_INIT w4 esc)
  blk_RECONSTRUCT : CodeSlice (w4Image w4 esc) IDX_W4_RECONSTRUCT (blkW4_RECONSTRUCT w4 esc)
  blk_DONE_TRAMPOLINE : CodeSlice (w4Image w4 esc) IDX_W4_DONE_TRAMPOLINE (blkW4_DONE_TRAMPOLINE w4 esc)

theorem w4BlockSlices (w4 : W4Config) (esc : W4EscParams) (hw3 : w4.bkzCfg.w3Mode = true) :
    W4BlockSlices w4 esc := by
  have h0 := w4Image_ext_slice w4 esc hw3
  unfold w4ExtInstrs at h0
  obtain ⟨hb0, h1⟩ := codeSlice_w4Seq_cons h0
  rw [len_blkW4_ENTRY] at h1
  obtain ⟨hb1, h2⟩ := codeSlice_w4Seq_cons h1
  rw [len_blkW4_SLIDE_INIT] at h2
  obtain ⟨hb2, h3⟩ := codeSlice_w4Seq_cons h2
  rw [len_blkW4_SLIDE_DISPATCH] at h3
  obtain ⟨hb3, h4⟩ := codeSlice_w4Seq_cons h3
  rw [len_blkW4_CELL_EQ_SUB] at h4
  obtain ⟨hb4, h5⟩ := codeSlice_w4Seq_cons h4
  rw [len_blkW4_ESCAPE] at h5
  obtain ⟨hb5, h6⟩ := codeSlice_w4Seq_cons h5
  rw [len_blkW4_PREP] at h6
  obtain ⟨hb6, h7⟩ := codeSlice_w4Seq_cons h6
  rw [len_blkW4_BABAI_SUB] at h7
  obtain ⟨hb7, h8⟩ := codeSlice_w4Seq_cons h7
  rw [len_blkW4_TABLE_FILL] at h8
  obtain ⟨hb8, h9⟩ := codeSlice_w4Seq_cons h8
  rw [len_blkW4_BITONIC] at h9
  obtain ⟨hb9, h10⟩ := codeSlice_w4Seq_cons h9
  rw [len_blkW4_QUERY_INIT] at h10
  obtain ⟨hb10, h11⟩ := codeSlice_w4Seq_cons h10
  rw [len_blkW4_RECONSTRUCT] at h11
  obtain ⟨hb11, h12⟩ := codeSlice_w4Seq_cons h11
  rw [len_blkW4_DONE_TRAMPOLINE] at h12
  exact ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11⟩

structure W4Segs_ENTRY (w4 : W4Config) (esc : W4EscParams) : Prop where
  seg_ENTRY : CodeSlice (w4Image w4 esc) IDX_W4_ENTRY (segW4_ENTRY w4 esc)
  seg_DONE_EXIT : CodeSlice (w4Image w4 esc) IDX_W4_DONE_EXIT (segW4_DONE_EXIT w4 esc)
theorem w4Segs_ENTRY (w4 : W4Config) (esc : W4EscParams) (hw3 : w4.bkzCfg.w3Mode = true) :
    W4Segs_ENTRY w4 esc := by
  have h0 := (w4BlockSlices w4 esc hw3).blk_ENTRY
  unfold blkW4_ENTRY at h0
  obtain ⟨hs0, h1⟩ := codeSlice_w4Seq_cons h0
  rw [len_segW4_ENTRY] at h1
  obtain ⟨hs1, h2⟩ := codeSlice_w4Seq_cons h1
  rw [len_segW4_DONE_EXIT] at h2
  exact ⟨hs0, hs1⟩

structure W4Segs_SLIDE_INIT (w4 : W4Config) (esc : W4EscParams) : Prop where
  seg_SLIDE_INIT : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_INIT (segW4_SLIDE_INIT w4 esc)
  seg_SLIDE_SNAP_P_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_SNAP_P_LOOP (segW4_SLIDE_SNAP_P_LOOP w4 esc)
  seg_SLIDE_SNAP_D_INIT : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_SNAP_D_INIT (segW4_SLIDE_SNAP_D_INIT w4 esc)
  seg_SLIDE_SNAP_D_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_SNAP_D_LOOP (segW4_SLIDE_SNAP_D_LOOP w4 esc)
theorem w4Segs_SLIDE_INIT (w4 : W4Config) (esc : W4EscParams) (hw3 : w4.bkzCfg.w3Mode = true) :
    W4Segs_SLIDE_INIT w4 esc := by
  have h0 := (w4BlockSlices w4 esc hw3).blk_SLIDE_INIT
  unfold blkW4_SLIDE_INIT at h0
  obtain ⟨hs0, h1⟩ := codeSlice_w4Seq_cons h0
  rw [len_segW4_SLIDE_INIT] at h1
  obtain ⟨hs1, h2⟩ := codeSlice_w4Seq_cons h1
  rw [len_segW4_SLIDE_SNAP_P_LOOP] at h2
  obtain ⟨hs2, h3⟩ := codeSlice_w4Seq_cons h2
  rw [len_segW4_SLIDE_SNAP_D_INIT] at h3
  obtain ⟨hs3, h4⟩ := codeSlice_w4Seq_cons h3
  rw [len_segW4_SLIDE_SNAP_D_LOOP] at h4
  exact ⟨hs0, hs1, hs2, hs3⟩

structure W4Segs_SLIDE_DISPATCH (w4 : W4Config) (esc : W4EscParams) : Prop where
  seg_SLIDE_DISPATCH : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_DISPATCH (segW4_SLIDE_DISPATCH w4 esc)
  seg_SLIDE_FIND_P : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_FIND_P (segW4_SLIDE_FIND_P w4 esc)
  seg_SLIDE_GOT_P : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_GOT_P (segW4_SLIDE_GOT_P w4 esc)
  seg_SLIDE_P_NO_PREV : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_P_NO_PREV (segW4_SLIDE_P_NO_PREV w4 esc)
  seg_SLIDE_P_NO_CUR : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_P_NO_CUR (segW4_SLIDE_P_NO_CUR w4 esc)
  seg_SLIDE_P_STOP_OK : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_P_STOP_OK (segW4_SLIDE_P_STOP_OK w4 esc)
  seg_SLIDE_CHK_D : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_CHK_D (segW4_SLIDE_CHK_D w4 esc)
  seg_SLIDE_FIND_D : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_FIND_D (segW4_SLIDE_FIND_D w4 esc)
  seg_SLIDE_GOT_D : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_GOT_D (segW4_SLIDE_GOT_D w4 esc)
  seg_SLIDE_CHK_TAIL : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_CHK_TAIL (segW4_SLIDE_CHK_TAIL w4 esc)
  seg_TAIL_DISPATCH : CodeSlice (w4Image w4 esc) IDX_W4_TAIL_DISPATCH (segW4_TAIL_DISPATCH w4 esc)
  seg_SLIDE_CALL : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_CALL (segW4_SLIDE_CALL w4 esc)
  seg_SLIDE_AFTER_CALL : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_AFTER_CALL (segW4_SLIDE_AFTER_CALL w4 esc)
  seg_SLIDE_SCAN_P : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_SCAN_P (segW4_SLIDE_SCAN_P w4 esc)
  seg_SLIDE_SP_NO_PREV : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_SP_NO_PREV (segW4_SLIDE_SP_NO_PREV w4 esc)
  seg_SLIDE_SP_NO_CUR : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_SP_NO_CUR (segW4_SLIDE_SP_NO_CUR w4 esc)
  seg_SLIDE_SCAN_P_NEXT : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_SCAN_P_NEXT (segW4_SLIDE_SCAN_P_NEXT w4 esc)
  seg_SLIDE_SCAN_D_INIT : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_SCAN_D_INIT (segW4_SLIDE_SCAN_D_INIT w4 esc)
  seg_SLIDE_SCAN_D : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_SCAN_D (segW4_SLIDE_SCAN_D w4 esc)
  seg_SLIDE_SD_NO_NEXT : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_SD_NO_NEXT (segW4_SLIDE_SD_NO_NEXT w4 esc)
  seg_SLIDE_SCAN_D_NEXT : CodeSlice (w4Image w4 esc) IDX_W4_SLIDE_SCAN_D_NEXT (segW4_SLIDE_SCAN_D_NEXT w4 esc)
  seg_TAIL_AFTER_CALL : CodeSlice (w4Image w4 esc) IDX_W4_TAIL_AFTER_CALL (segW4_TAIL_AFTER_CALL w4 esc)
  seg_TAIL_CHK_P : CodeSlice (w4Image w4 esc) IDX_W4_TAIL_CHK_P (segW4_TAIL_CHK_P w4 esc)
  seg_TAIL_CHK_D_INIT : CodeSlice (w4Image w4 esc) IDX_W4_TAIL_CHK_D_INIT (segW4_TAIL_CHK_D_INIT w4 esc)
  seg_TAIL_CHK_D : CodeSlice (w4Image w4 esc) IDX_W4_TAIL_CHK_D (segW4_TAIL_CHK_D w4 esc)
  seg_TAIL_BACK_TO_MAIN : CodeSlice (w4Image w4 esc) IDX_W4_TAIL_BACK_TO_MAIN (segW4_TAIL_BACK_TO_MAIN w4 esc)
  seg_TAIL_BND_OK : CodeSlice (w4Image w4 esc) IDX_W4_TAIL_BND_OK (segW4_TAIL_BND_OK w4 esc)
theorem w4Segs_SLIDE_DISPATCH (w4 : W4Config) (esc : W4EscParams) (hw3 : w4.bkzCfg.w3Mode = true) :
    W4Segs_SLIDE_DISPATCH w4 esc := by
  have h0 := (w4BlockSlices w4 esc hw3).blk_SLIDE_DISPATCH
  unfold blkW4_SLIDE_DISPATCH at h0
  obtain ⟨hs0, h1⟩ := codeSlice_w4Seq_cons h0
  rw [len_segW4_SLIDE_DISPATCH] at h1
  obtain ⟨hs1, h2⟩ := codeSlice_w4Seq_cons h1
  rw [len_segW4_SLIDE_FIND_P] at h2
  obtain ⟨hs2, h3⟩ := codeSlice_w4Seq_cons h2
  rw [len_segW4_SLIDE_GOT_P] at h3
  obtain ⟨hs3, h4⟩ := codeSlice_w4Seq_cons h3
  rw [len_segW4_SLIDE_P_NO_PREV] at h4
  obtain ⟨hs4, h5⟩ := codeSlice_w4Seq_cons h4
  rw [len_segW4_SLIDE_P_NO_CUR] at h5
  obtain ⟨hs5, h6⟩ := codeSlice_w4Seq_cons h5
  rw [len_segW4_SLIDE_P_STOP_OK] at h6
  obtain ⟨hs6, h7⟩ := codeSlice_w4Seq_cons h6
  rw [len_segW4_SLIDE_CHK_D] at h7
  obtain ⟨hs7, h8⟩ := codeSlice_w4Seq_cons h7
  rw [len_segW4_SLIDE_FIND_D] at h8
  obtain ⟨hs8, h9⟩ := codeSlice_w4Seq_cons h8
  rw [len_segW4_SLIDE_GOT_D] at h9
  obtain ⟨hs9, h10⟩ := codeSlice_w4Seq_cons h9
  rw [len_segW4_SLIDE_CHK_TAIL] at h10
  obtain ⟨hs10, h11⟩ := codeSlice_w4Seq_cons h10
  rw [len_segW4_TAIL_DISPATCH] at h11
  obtain ⟨hs11, h12⟩ := codeSlice_w4Seq_cons h11
  rw [len_segW4_SLIDE_CALL] at h12
  obtain ⟨hs12, h13⟩ := codeSlice_w4Seq_cons h12
  rw [len_segW4_SLIDE_AFTER_CALL] at h13
  obtain ⟨hs13, h14⟩ := codeSlice_w4Seq_cons h13
  rw [len_segW4_SLIDE_SCAN_P] at h14
  obtain ⟨hs14, h15⟩ := codeSlice_w4Seq_cons h14
  rw [len_segW4_SLIDE_SP_NO_PREV] at h15
  obtain ⟨hs15, h16⟩ := codeSlice_w4Seq_cons h15
  rw [len_segW4_SLIDE_SP_NO_CUR] at h16
  obtain ⟨hs16, h17⟩ := codeSlice_w4Seq_cons h16
  rw [len_segW4_SLIDE_SCAN_P_NEXT] at h17
  obtain ⟨hs17, h18⟩ := codeSlice_w4Seq_cons h17
  rw [len_segW4_SLIDE_SCAN_D_INIT] at h18
  obtain ⟨hs18, h19⟩ := codeSlice_w4Seq_cons h18
  rw [len_segW4_SLIDE_SCAN_D] at h19
  obtain ⟨hs19, h20⟩ := codeSlice_w4Seq_cons h19
  rw [len_segW4_SLIDE_SD_NO_NEXT] at h20
  obtain ⟨hs20, h21⟩ := codeSlice_w4Seq_cons h20
  rw [len_segW4_SLIDE_SCAN_D_NEXT] at h21
  obtain ⟨hs21, h22⟩ := codeSlice_w4Seq_cons h21
  rw [len_segW4_TAIL_AFTER_CALL] at h22
  obtain ⟨hs22, h23⟩ := codeSlice_w4Seq_cons h22
  rw [len_segW4_TAIL_CHK_P] at h23
  obtain ⟨hs23, h24⟩ := codeSlice_w4Seq_cons h23
  rw [len_segW4_TAIL_CHK_D_INIT] at h24
  obtain ⟨hs24, h25⟩ := codeSlice_w4Seq_cons h24
  rw [len_segW4_TAIL_CHK_D] at h25
  obtain ⟨hs25, h26⟩ := codeSlice_w4Seq_cons h25
  rw [len_segW4_TAIL_BACK_TO_MAIN] at h26
  obtain ⟨hs26, h27⟩ := codeSlice_w4Seq_cons h26
  rw [len_segW4_TAIL_BND_OK] at h27
  exact ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26⟩

structure W4Segs_CELL_EQ_SUB (w4 : W4Config) (esc : W4EscParams) : Prop where
  seg_CELL_EQ_SUB : CodeSlice (w4Image w4 esc) IDX_W4_CELL_EQ_SUB (segW4_CELL_EQ_SUB w4 esc)
  seg_CELL_EQ_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_CELL_EQ_LOOP (segW4_CELL_EQ_LOOP w4 esc)
  seg_CELL_EQ_YES : CodeSlice (w4Image w4 esc) IDX_W4_CELL_EQ_YES (segW4_CELL_EQ_YES w4 esc)
  seg_CELL_EQ_NO : CodeSlice (w4Image w4 esc) IDX_W4_CELL_EQ_NO (segW4_CELL_EQ_NO w4 esc)
  seg_LOG2_SUB : CodeSlice (w4Image w4 esc) IDX_W4_LOG2_SUB (segW4_LOG2_SUB w4 esc)
  seg_LOG2_NO_LO : CodeSlice (w4Image w4 esc) IDX_W4_LOG2_NO_LO (segW4_LOG2_NO_LO w4 esc)
  seg_LOG2_NORM : CodeSlice (w4Image w4 esc) IDX_W4_LOG2_NORM (segW4_LOG2_NORM w4 esc)
  seg_LOG2_NORM_DONE : CodeSlice (w4Image w4 esc) IDX_W4_LOG2_NORM_DONE (segW4_LOG2_NORM_DONE w4 esc)
  seg_LOG2_NO_MERGE : CodeSlice (w4Image w4 esc) IDX_W4_LOG2_NO_MERGE (segW4_LOG2_NO_MERGE w4 esc)
  seg_LOG2_SQ_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_LOG2_SQ_LOOP (segW4_LOG2_SQ_LOOP w4 esc)
  seg_LOG2_SQ_BIT0 : CodeSlice (w4Image w4 esc) IDX_W4_LOG2_SQ_BIT0 (segW4_LOG2_SQ_BIT0 w4 esc)
  seg_LOG2_SQ_DONE : CodeSlice (w4Image w4 esc) IDX_W4_LOG2_SQ_DONE (segW4_LOG2_SQ_DONE w4 esc)
  seg_DRAW_SEED_SUB : CodeSlice (w4Image w4 esc) IDX_W4_DRAW_SEED_SUB (segW4_DRAW_SEED_SUB w4 esc)
theorem w4Segs_CELL_EQ_SUB (w4 : W4Config) (esc : W4EscParams) (hw3 : w4.bkzCfg.w3Mode = true) :
    W4Segs_CELL_EQ_SUB w4 esc := by
  have h0 := (w4BlockSlices w4 esc hw3).blk_CELL_EQ_SUB
  unfold blkW4_CELL_EQ_SUB at h0
  obtain ⟨hs0, h1⟩ := codeSlice_w4Seq_cons h0
  rw [len_segW4_CELL_EQ_SUB] at h1
  obtain ⟨hs1, h2⟩ := codeSlice_w4Seq_cons h1
  rw [len_segW4_CELL_EQ_LOOP] at h2
  obtain ⟨hs2, h3⟩ := codeSlice_w4Seq_cons h2
  rw [len_segW4_CELL_EQ_YES] at h3
  obtain ⟨hs3, h4⟩ := codeSlice_w4Seq_cons h3
  rw [len_segW4_CELL_EQ_NO] at h4
  obtain ⟨hs4, h5⟩ := codeSlice_w4Seq_cons h4
  rw [len_segW4_LOG2_SUB] at h5
  obtain ⟨hs5, h6⟩ := codeSlice_w4Seq_cons h5
  rw [len_segW4_LOG2_NO_LO] at h6
  obtain ⟨hs6, h7⟩ := codeSlice_w4Seq_cons h6
  rw [len_segW4_LOG2_NORM] at h7
  obtain ⟨hs7, h8⟩ := codeSlice_w4Seq_cons h7
  rw [len_segW4_LOG2_NORM_DONE] at h8
  obtain ⟨hs8, h9⟩ := codeSlice_w4Seq_cons h8
  rw [len_segW4_LOG2_NO_MERGE] at h9
  obtain ⟨hs9, h10⟩ := codeSlice_w4Seq_cons h9
  rw [len_segW4_LOG2_SQ_LOOP] at h10
  obtain ⟨hs10, h11⟩ := codeSlice_w4Seq_cons h10
  rw [len_segW4_LOG2_SQ_BIT0] at h11
  obtain ⟨hs11, h12⟩ := codeSlice_w4Seq_cons h11
  rw [len_segW4_LOG2_SQ_DONE] at h12
  obtain ⟨hs12, h13⟩ := codeSlice_w4Seq_cons h12
  rw [len_segW4_DRAW_SEED_SUB] at h13
  exact ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12⟩

structure W4Segs_ESCAPE (w4 : W4Config) (esc : W4EscParams) : Prop where
  seg_ESCAPE : CodeSlice (w4Image w4 esc) IDX_W4_ESCAPE (segW4_ESCAPE w4 esc)
  seg_ESC_LOG_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_ESC_LOG_LOOP (segW4_ESC_LOG_LOOP w4 esc)
  seg_ESC_LOG_DONE : CodeSlice (w4Image w4 esc) IDX_W4_ESC_LOG_DONE (segW4_ESC_LOG_DONE w4 esc)
  seg_ESC_SCAN : CodeSlice (w4Image w4 esc) IDX_W4_ESC_SCAN (segW4_ESC_SCAN w4 esc)
  seg_ESC_FOUND : CodeSlice (w4Image w4 esc) IDX_W4_ESC_FOUND (segW4_ESC_FOUND w4 esc)
  seg_ESC_DISPATCH : CodeSlice (w4Image w4 esc) IDX_W4_ESC_DISPATCH (segW4_ESC_DISPATCH w4 esc)
  seg_ESC_LAUNCH : CodeSlice (w4Image w4 esc) IDX_W4_ESC_LAUNCH (segW4_ESC_LAUNCH w4 esc)
  seg_ESC_USE_BETA : CodeSlice (w4Image w4 esc) IDX_W4_ESC_USE_BETA (segW4_ESC_USE_BETA w4 esc)
  seg_ESC_SET_BOUNDS : CodeSlice (w4Image w4 esc) IDX_W4_ESC_SET_BOUNDS (segW4_ESC_SET_BOUNDS w4 esc)
  seg_ESC_STOP_OK : CodeSlice (w4Image w4 esc) IDX_W4_ESC_STOP_OK (segW4_ESC_STOP_OK w4 esc)
theorem w4Segs_ESCAPE (w4 : W4Config) (esc : W4EscParams) (hw3 : w4.bkzCfg.w3Mode = true) :
    W4Segs_ESCAPE w4 esc := by
  have h0 := (w4BlockSlices w4 esc hw3).blk_ESCAPE
  unfold blkW4_ESCAPE at h0
  obtain ⟨hs0, h1⟩ := codeSlice_w4Seq_cons h0
  rw [len_segW4_ESCAPE] at h1
  obtain ⟨hs1, h2⟩ := codeSlice_w4Seq_cons h1
  rw [len_segW4_ESC_LOG_LOOP] at h2
  obtain ⟨hs2, h3⟩ := codeSlice_w4Seq_cons h2
  rw [len_segW4_ESC_LOG_DONE] at h3
  obtain ⟨hs3, h4⟩ := codeSlice_w4Seq_cons h3
  rw [len_segW4_ESC_SCAN] at h4
  obtain ⟨hs4, h5⟩ := codeSlice_w4Seq_cons h4
  rw [len_segW4_ESC_FOUND] at h5
  obtain ⟨hs5, h6⟩ := codeSlice_w4Seq_cons h5
  rw [len_segW4_ESC_DISPATCH] at h6
  obtain ⟨hs6, h7⟩ := codeSlice_w4Seq_cons h6
  rw [len_segW4_ESC_LAUNCH] at h7
  obtain ⟨hs7, h8⟩ := codeSlice_w4Seq_cons h7
  rw [len_segW4_ESC_USE_BETA] at h8
  obtain ⟨hs8, h9⟩ := codeSlice_w4Seq_cons h8
  rw [len_segW4_ESC_SET_BOUNDS] at h9
  obtain ⟨hs9, h10⟩ := codeSlice_w4Seq_cons h9
  rw [len_segW4_ESC_STOP_OK] at h10
  exact ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9⟩

structure W4Segs_PREP (w4 : W4Config) (esc : W4EscParams) : Prop where
  seg_PREP : CodeSlice (w4Image w4 esc) IDX_W4_PREP (segW4_PREP w4 esc)
  seg_PREP_LOG_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_PREP_LOG_LOOP (segW4_PREP_LOG_LOOP w4 esc)
  seg_PREP_LOG_DONE : CodeSlice (w4Image w4 esc) IDX_W4_PREP_LOG_DONE (segW4_PREP_LOG_DONE w4 esc)
  seg_PREP_ARGMIN_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_PREP_ARGMIN_LOOP (segW4_PREP_ARGMIN_LOOP w4 esc)
  seg_PREP_ARGMIN_NEXT : CodeSlice (w4Image w4 esc) IDX_W4_PREP_ARGMIN_NEXT (segW4_PREP_ARGMIN_NEXT w4 esc)
  seg_PREP_ARGMIN_DONE : CodeSlice (w4Image w4 esc) IDX_W4_PREP_ARGMIN_DONE (segW4_PREP_ARGMIN_DONE w4 esc)
  seg_PREP_DIFF_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_PREP_DIFF_LOOP (segW4_PREP_DIFF_LOOP w4 esc)
  seg_PREP_DIFF_DONE : CodeSlice (w4Image w4 esc) IDX_W4_PREP_DIFF_DONE (segW4_PREP_DIFF_DONE w4 esc)
  seg_PREP_GP_OUTER : CodeSlice (w4Image w4 esc) IDX_W4_PREP_GP_OUTER (segW4_PREP_GP_OUTER w4 esc)
  seg_PREP_GP_INNER : CodeSlice (w4Image w4 esc) IDX_W4_PREP_GP_INNER (segW4_PREP_GP_INNER w4 esc)
  seg_PREP_GP_NEXT : CodeSlice (w4Image w4 esc) IDX_W4_PREP_GP_NEXT (segW4_PREP_GP_NEXT w4 esc)
  seg_PREP_GP_UPD : CodeSlice (w4Image w4 esc) IDX_W4_PREP_GP_UPD (segW4_PREP_GP_UPD w4 esc)
  seg_PREP_GP_DONE : CodeSlice (w4Image w4 esc) IDX_W4_PREP_GP_DONE (segW4_PREP_GP_DONE w4 esc)
  seg_PREP_GE_OUTER : CodeSlice (w4Image w4 esc) IDX_W4_PREP_GE_OUTER (segW4_PREP_GE_OUTER w4 esc)
  seg_PREP_GE_INNER : CodeSlice (w4Image w4 esc) IDX_W4_PREP_GE_INNER (segW4_PREP_GE_INNER w4 esc)
  seg_PREP_GE_NEXT : CodeSlice (w4Image w4 esc) IDX_W4_PREP_GE_NEXT (segW4_PREP_GE_NEXT w4 esc)
  seg_PREP_GE_UPD : CodeSlice (w4Image w4 esc) IDX_W4_PREP_GE_UPD (segW4_PREP_GE_UPD w4 esc)
  seg_PREP_GE_DONE : CodeSlice (w4Image w4 esc) IDX_W4_PREP_GE_DONE (segW4_PREP_GE_DONE w4 esc)
  seg_PREP_HALF_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_PREP_HALF_LOOP (segW4_PREP_HALF_LOOP w4 esc)
  seg_PREP_HALF_TOP : CodeSlice (w4Image w4 esc) IDX_W4_PREP_HALF_TOP (segW4_PREP_HALF_TOP w4 esc)
  seg_PREP_MU_J_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_PREP_MU_J_LOOP (segW4_PREP_MU_J_LOOP w4 esc)
  seg_PREP_MU_I_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_PREP_MU_I_LOOP (segW4_PREP_MU_I_LOOP w4 esc)
  seg_PREP_MU_NZ : CodeSlice (w4Image w4 esc) IDX_W4_PREP_MU_NZ (segW4_PREP_MU_NZ w4 esc)
  seg_PREP_MU_ZERO : CodeSlice (w4Image w4 esc) IDX_W4_PREP_MU_ZERO (segW4_PREP_MU_ZERO w4 esc)
  seg_PREP_MU_CPY_INIT : CodeSlice (w4Image w4 esc) IDX_W4_PREP_MU_CPY_INIT (segW4_PREP_MU_CPY_INIT w4 esc)
  seg_PREP_MU_CPY : CodeSlice (w4Image w4 esc) IDX_W4_PREP_MU_CPY (segW4_PREP_MU_CPY w4 esc)
  seg_PREP_MU_DIV : CodeSlice (w4Image w4 esc) IDX_W4_PREP_MU_DIV (segW4_PREP_MU_DIV w4 esc)
  seg_PREP_MU_J_NEXT : CodeSlice (w4Image w4 esc) IDX_W4_PREP_MU_J_NEXT (segW4_PREP_MU_J_NEXT w4 esc)
theorem w4Segs_PREP (w4 : W4Config) (esc : W4EscParams) (hw3 : w4.bkzCfg.w3Mode = true) :
    W4Segs_PREP w4 esc := by
  have h0 := (w4BlockSlices w4 esc hw3).blk_PREP
  unfold blkW4_PREP at h0
  obtain ⟨hs0, h1⟩ := codeSlice_w4Seq_cons h0
  rw [len_segW4_PREP] at h1
  obtain ⟨hs1, h2⟩ := codeSlice_w4Seq_cons h1
  rw [len_segW4_PREP_LOG_LOOP] at h2
  obtain ⟨hs2, h3⟩ := codeSlice_w4Seq_cons h2
  rw [len_segW4_PREP_LOG_DONE] at h3
  obtain ⟨hs3, h4⟩ := codeSlice_w4Seq_cons h3
  rw [len_segW4_PREP_ARGMIN_LOOP] at h4
  obtain ⟨hs4, h5⟩ := codeSlice_w4Seq_cons h4
  rw [len_segW4_PREP_ARGMIN_NEXT] at h5
  obtain ⟨hs5, h6⟩ := codeSlice_w4Seq_cons h5
  rw [len_segW4_PREP_ARGMIN_DONE] at h6
  obtain ⟨hs6, h7⟩ := codeSlice_w4Seq_cons h6
  rw [len_segW4_PREP_DIFF_LOOP] at h7
  obtain ⟨hs7, h8⟩ := codeSlice_w4Seq_cons h7
  rw [len_segW4_PREP_DIFF_DONE] at h8
  obtain ⟨hs8, h9⟩ := codeSlice_w4Seq_cons h8
  rw [len_segW4_PREP_GP_OUTER] at h9
  obtain ⟨hs9, h10⟩ := codeSlice_w4Seq_cons h9
  rw [len_segW4_PREP_GP_INNER] at h10
  obtain ⟨hs10, h11⟩ := codeSlice_w4Seq_cons h10
  rw [len_segW4_PREP_GP_NEXT] at h11
  obtain ⟨hs11, h12⟩ := codeSlice_w4Seq_cons h11
  rw [len_segW4_PREP_GP_UPD] at h12
  obtain ⟨hs12, h13⟩ := codeSlice_w4Seq_cons h12
  rw [len_segW4_PREP_GP_DONE] at h13
  obtain ⟨hs13, h14⟩ := codeSlice_w4Seq_cons h13
  rw [len_segW4_PREP_GE_OUTER] at h14
  obtain ⟨hs14, h15⟩ := codeSlice_w4Seq_cons h14
  rw [len_segW4_PREP_GE_INNER] at h15
  obtain ⟨hs15, h16⟩ := codeSlice_w4Seq_cons h15
  rw [len_segW4_PREP_GE_NEXT] at h16
  obtain ⟨hs16, h17⟩ := codeSlice_w4Seq_cons h16
  rw [len_segW4_PREP_GE_UPD] at h17
  obtain ⟨hs17, h18⟩ := codeSlice_w4Seq_cons h17
  rw [len_segW4_PREP_GE_DONE] at h18
  obtain ⟨hs18, h19⟩ := codeSlice_w4Seq_cons h18
  rw [len_segW4_PREP_HALF_LOOP] at h19
  obtain ⟨hs19, h20⟩ := codeSlice_w4Seq_cons h19
  rw [len_segW4_PREP_HALF_TOP] at h20
  obtain ⟨hs20, h21⟩ := codeSlice_w4Seq_cons h20
  rw [len_segW4_PREP_MU_J_LOOP] at h21
  obtain ⟨hs21, h22⟩ := codeSlice_w4Seq_cons h21
  rw [len_segW4_PREP_MU_I_LOOP] at h22
  obtain ⟨hs22, h23⟩ := codeSlice_w4Seq_cons h22
  rw [len_segW4_PREP_MU_NZ] at h23
  obtain ⟨hs23, h24⟩ := codeSlice_w4Seq_cons h23
  rw [len_segW4_PREP_MU_ZERO] at h24
  obtain ⟨hs24, h25⟩ := codeSlice_w4Seq_cons h24
  rw [len_segW4_PREP_MU_CPY_INIT] at h25
  obtain ⟨hs25, h26⟩ := codeSlice_w4Seq_cons h25
  rw [len_segW4_PREP_MU_CPY] at h26
  obtain ⟨hs26, h27⟩ := codeSlice_w4Seq_cons h26
  rw [len_segW4_PREP_MU_DIV] at h27
  obtain ⟨hs27, h28⟩ := codeSlice_w4Seq_cons h27
  rw [len_segW4_PREP_MU_J_NEXT] at h28
  exact ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26, hs27⟩

structure W4Segs_BABAI_SUB (w4 : W4Config) (esc : W4EscParams) : Prop where
  seg_BABAI_SUB : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_SUB (segW4_BABAI_SUB w4 esc)
  seg_BABAI_I_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_I_LOOP (segW4_BABAI_I_LOOP w4 esc)
  seg_BABAI_UNPACK_NZ : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_UNPACK_NZ (segW4_BABAI_UNPACK_NZ w4 esc)
  seg_BABAI_ZERO_W0 : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_ZERO_W0 (segW4_BABAI_ZERO_W0 w4 esc)
  seg_BABAI_BITS_INIT : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_BITS_INIT (segW4_BABAI_BITS_INIT w4 esc)
  seg_BABAI_BITS_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_BITS_LOOP (segW4_BABAI_BITS_LOOP w4 esc)
  seg_BABAI_BITS_NEXT : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_BITS_NEXT (segW4_BABAI_BITS_NEXT w4 esc)
  seg_BABAI_BITS_TRIM : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_BITS_TRIM (segW4_BABAI_BITS_TRIM w4 esc)
  seg_BABAI_TRIM_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_TRIM_LOOP (segW4_BABAI_TRIM_LOOP w4 esc)
  seg_BABAI_TRIM_DONE : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_TRIM_DONE (segW4_BABAI_TRIM_DONE w4 esc)
  seg_BABAI_ACC_INIT : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_ACC_INIT (segW4_BABAI_ACC_INIT w4 esc)
  seg_BABAI_J_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_J_LOOP (segW4_BABAI_J_LOOP w4 esc)
  seg_BABAI_J_U2 : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_J_U2 (segW4_BABAI_J_U2 w4 esc)
  seg_BABAI_J_MU : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_J_MU (segW4_BABAI_J_MU w4 esc)
  seg_BABAI_ROUND : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_ROUND (segW4_BABAI_ROUND w4 esc)
  seg_BABAI_SHR_CPY : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_SHR_CPY (segW4_BABAI_SHR_CPY w4 esc)
  seg_BABAI_SHR_ZERO : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_SHR_ZERO (segW4_BABAI_SHR_ZERO w4 esc)
  seg_BABAI_SHR_ADJ : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_SHR_ADJ (segW4_BABAI_SHR_ADJ w4 esc)
  seg_BABAI_LOW_LIM_OK : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_LOW_LIM_OK (segW4_BABAI_LOW_LIM_OK w4 esc)
  seg_BABAI_LOW_CHK : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_LOW_CHK (segW4_BABAI_LOW_CHK w4 esc)
  seg_BABAI_DEC_ONE : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_DEC_ONE (segW4_BABAI_DEC_ONE w4 esc)
  seg_BABAI_STORE_U : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_STORE_U (segW4_BABAI_STORE_U w4 esc)
  seg_BABAI_ST_U2 : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_ST_U2 (segW4_BABAI_ST_U2 w4 esc)
  seg_BABAI_ST_DO : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_ST_DO (segW4_BABAI_ST_DO w4 esc)
  seg_BABAI_SHL_NZ : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_SHL_NZ (segW4_BABAI_SHL_NZ w4 esc)
  seg_BABAI_SHL_Z : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_SHL_Z (segW4_BABAI_SHL_Z w4 esc)
  seg_BABAI_SHL_C_INIT : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_SHL_C_INIT (segW4_BABAI_SHL_C_INIT w4 esc)
  seg_BABAI_SHL_C : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_SHL_C (segW4_BABAI_SHL_C w4 esc)
  seg_BABAI_REM_SUB : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_REM_SUB (segW4_BABAI_REM_SUB w4 esc)
  seg_BABAI_PACK_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_PACK_LOOP (segW4_BABAI_PACK_LOOP w4 esc)
  seg_BABAI_PACK_NEXT : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_PACK_NEXT (segW4_BABAI_PACK_NEXT w4 esc)
  seg_BABAI_PACK_DONE : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_PACK_DONE (segW4_BABAI_PACK_DONE w4 esc)
  seg_BABAI_I_NEXT : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_I_NEXT (segW4_BABAI_I_NEXT w4 esc)
  seg_BABAI_RET : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_RET (segW4_BABAI_RET w4 esc)
theorem w4Segs_BABAI_SUB (w4 : W4Config) (esc : W4EscParams) (hw3 : w4.bkzCfg.w3Mode = true) :
    W4Segs_BABAI_SUB w4 esc := by
  have h0 := (w4BlockSlices w4 esc hw3).blk_BABAI_SUB
  unfold blkW4_BABAI_SUB at h0
  obtain ⟨hs0, h1⟩ := codeSlice_w4Seq_cons h0
  rw [len_segW4_BABAI_SUB] at h1
  obtain ⟨hs1, h2⟩ := codeSlice_w4Seq_cons h1
  rw [len_segW4_BABAI_I_LOOP] at h2
  obtain ⟨hs2, h3⟩ := codeSlice_w4Seq_cons h2
  rw [len_segW4_BABAI_UNPACK_NZ] at h3
  obtain ⟨hs3, h4⟩ := codeSlice_w4Seq_cons h3
  rw [len_segW4_BABAI_ZERO_W0] at h4
  obtain ⟨hs4, h5⟩ := codeSlice_w4Seq_cons h4
  rw [len_segW4_BABAI_BITS_INIT] at h5
  obtain ⟨hs5, h6⟩ := codeSlice_w4Seq_cons h5
  rw [len_segW4_BABAI_BITS_LOOP] at h6
  obtain ⟨hs6, h7⟩ := codeSlice_w4Seq_cons h6
  rw [len_segW4_BABAI_BITS_NEXT] at h7
  obtain ⟨hs7, h8⟩ := codeSlice_w4Seq_cons h7
  rw [len_segW4_BABAI_BITS_TRIM] at h8
  obtain ⟨hs8, h9⟩ := codeSlice_w4Seq_cons h8
  rw [len_segW4_BABAI_TRIM_LOOP] at h9
  obtain ⟨hs9, h10⟩ := codeSlice_w4Seq_cons h9
  rw [len_segW4_BABAI_TRIM_DONE] at h10
  obtain ⟨hs10, h11⟩ := codeSlice_w4Seq_cons h10
  rw [len_segW4_BABAI_ACC_INIT] at h11
  obtain ⟨hs11, h12⟩ := codeSlice_w4Seq_cons h11
  rw [len_segW4_BABAI_J_LOOP] at h12
  obtain ⟨hs12, h13⟩ := codeSlice_w4Seq_cons h12
  rw [len_segW4_BABAI_J_U2] at h13
  obtain ⟨hs13, h14⟩ := codeSlice_w4Seq_cons h13
  rw [len_segW4_BABAI_J_MU] at h14
  obtain ⟨hs14, h15⟩ := codeSlice_w4Seq_cons h14
  rw [len_segW4_BABAI_ROUND] at h15
  obtain ⟨hs15, h16⟩ := codeSlice_w4Seq_cons h15
  rw [len_segW4_BABAI_SHR_CPY] at h16
  obtain ⟨hs16, h17⟩ := codeSlice_w4Seq_cons h16
  rw [len_segW4_BABAI_SHR_ZERO] at h17
  obtain ⟨hs17, h18⟩ := codeSlice_w4Seq_cons h17
  rw [len_segW4_BABAI_SHR_ADJ] at h18
  obtain ⟨hs18, h19⟩ := codeSlice_w4Seq_cons h18
  rw [len_segW4_BABAI_LOW_LIM_OK] at h19
  obtain ⟨hs19, h20⟩ := codeSlice_w4Seq_cons h19
  rw [len_segW4_BABAI_LOW_CHK] at h20
  obtain ⟨hs20, h21⟩ := codeSlice_w4Seq_cons h20
  rw [len_segW4_BABAI_DEC_ONE] at h21
  obtain ⟨hs21, h22⟩ := codeSlice_w4Seq_cons h21
  rw [len_segW4_BABAI_STORE_U] at h22
  obtain ⟨hs22, h23⟩ := codeSlice_w4Seq_cons h22
  rw [len_segW4_BABAI_ST_U2] at h23
  obtain ⟨hs23, h24⟩ := codeSlice_w4Seq_cons h23
  rw [len_segW4_BABAI_ST_DO] at h24
  obtain ⟨hs24, h25⟩ := codeSlice_w4Seq_cons h24
  rw [len_segW4_BABAI_SHL_NZ] at h25
  obtain ⟨hs25, h26⟩ := codeSlice_w4Seq_cons h25
  rw [len_segW4_BABAI_SHL_Z] at h26
  obtain ⟨hs26, h27⟩ := codeSlice_w4Seq_cons h26
  rw [len_segW4_BABAI_SHL_C_INIT] at h27
  obtain ⟨hs27, h28⟩ := codeSlice_w4Seq_cons h27
  rw [len_segW4_BABAI_SHL_C] at h28
  obtain ⟨hs28, h29⟩ := codeSlice_w4Seq_cons h28
  rw [len_segW4_BABAI_REM_SUB] at h29
  obtain ⟨hs29, h30⟩ := codeSlice_w4Seq_cons h29
  rw [len_segW4_BABAI_PACK_LOOP] at h30
  obtain ⟨hs30, h31⟩ := codeSlice_w4Seq_cons h30
  rw [len_segW4_BABAI_PACK_NEXT] at h31
  obtain ⟨hs31, h32⟩ := codeSlice_w4Seq_cons h31
  rw [len_segW4_BABAI_PACK_DONE] at h32
  obtain ⟨hs32, h33⟩ := codeSlice_w4Seq_cons h32
  rw [len_segW4_BABAI_I_NEXT] at h33
  obtain ⟨hs33, h34⟩ := codeSlice_w4Seq_cons h33
  rw [len_segW4_BABAI_RET] at h34
  exact ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26, hs27, hs28, hs29, hs30, hs31, hs32, hs33⟩

structure W4Segs_TABLE_FILL (w4 : W4Config) (esc : W4EscParams) : Prop where
  seg_TABLE_FILL : CodeSlice (w4Image w4 esc) IDX_W4_TABLE_FILL (segW4_TABLE_FILL w4 esc)
  seg_TF_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_TF_LOOP (segW4_TF_LOOP w4 esc)
theorem w4Segs_TABLE_FILL (w4 : W4Config) (esc : W4EscParams) (hw3 : w4.bkzCfg.w3Mode = true) :
    W4Segs_TABLE_FILL w4 esc := by
  have h0 := (w4BlockSlices w4 esc hw3).blk_TABLE_FILL
  unfold blkW4_TABLE_FILL at h0
  obtain ⟨hs0, h1⟩ := codeSlice_w4Seq_cons h0
  rw [len_segW4_TABLE_FILL] at h1
  obtain ⟨hs1, h2⟩ := codeSlice_w4Seq_cons h1
  rw [len_segW4_TF_LOOP] at h2
  exact ⟨hs0, hs1⟩

structure W4Segs_BITONIC (w4 : W4Config) (esc : W4EscParams) : Prop where
  seg_BITONIC : CodeSlice (w4Image w4 esc) IDX_W4_BITONIC (segW4_BITONIC w4 esc)
  seg_BIT_K_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_BIT_K_LOOP (segW4_BIT_K_LOOP w4 esc)
  seg_BIT_J_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_BIT_J_LOOP (segW4_BIT_J_LOOP w4 esc)
  seg_BIT_I_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_BIT_I_LOOP (segW4_BIT_I_LOOP w4 esc)
  seg_BIT_CMP_NEXT_4 : CodeSlice (w4Image w4 esc) IDX_W4_BIT_CMP_NEXT_4 (segW4_BIT_CMP_NEXT_4 w4 esc)
  seg_BIT_CMP_NEXT_3 : CodeSlice (w4Image w4 esc) IDX_W4_BIT_CMP_NEXT_3 (segW4_BIT_CMP_NEXT_3 w4 esc)
  seg_BIT_CMP_NEXT_2 : CodeSlice (w4Image w4 esc) IDX_W4_BIT_CMP_NEXT_2 (segW4_BIT_CMP_NEXT_2 w4 esc)
  seg_BIT_CMP_NEXT_1 : CodeSlice (w4Image w4 esc) IDX_W4_BIT_CMP_NEXT_1 (segW4_BIT_CMP_NEXT_1 w4 esc)
  seg_BIT_CMP_NEXT_0 : CodeSlice (w4Image w4 esc) IDX_W4_BIT_CMP_NEXT_0 (segW4_BIT_CMP_NEXT_0 w4 esc)
  seg_BIT_CMP_LT : CodeSlice (w4Image w4 esc) IDX_W4_BIT_CMP_LT (segW4_BIT_CMP_LT w4 esc)
  seg_BIT_CMP_DONE : CodeSlice (w4Image w4 esc) IDX_W4_BIT_CMP_DONE (segW4_BIT_CMP_DONE w4 esc)
  seg_BIT_DESC : CodeSlice (w4Image w4 esc) IDX_W4_BIT_DESC (segW4_BIT_DESC w4 esc)
  seg_BIT_DO_SWAP : CodeSlice (w4Image w4 esc) IDX_W4_BIT_DO_SWAP (segW4_BIT_DO_SWAP w4 esc)
  seg_BIT_I_NEXT : CodeSlice (w4Image w4 esc) IDX_W4_BIT_I_NEXT (segW4_BIT_I_NEXT w4 esc)
  seg_BIT_J_NEXT : CodeSlice (w4Image w4 esc) IDX_W4_BIT_J_NEXT (segW4_BIT_J_NEXT w4 esc)
  seg_BIT_K_NEXT : CodeSlice (w4Image w4 esc) IDX_W4_BIT_K_NEXT (segW4_BIT_K_NEXT w4 esc)
  seg_ADJ_SCAN : CodeSlice (w4Image w4 esc) IDX_W4_ADJ_SCAN (segW4_ADJ_SCAN w4 esc)
  seg_ADJ_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_ADJ_LOOP (segW4_ADJ_LOOP w4 esc)
  seg_ADJ_NEXT : CodeSlice (w4Image w4 esc) IDX_W4_ADJ_NEXT (segW4_ADJ_NEXT w4 esc)
theorem w4Segs_BITONIC (w4 : W4Config) (esc : W4EscParams) (hw3 : w4.bkzCfg.w3Mode = true) :
    W4Segs_BITONIC w4 esc := by
  have h0 := (w4BlockSlices w4 esc hw3).blk_BITONIC
  unfold blkW4_BITONIC at h0
  obtain ⟨hs0, h1⟩ := codeSlice_w4Seq_cons h0
  rw [len_segW4_BITONIC] at h1
  obtain ⟨hs1, h2⟩ := codeSlice_w4Seq_cons h1
  rw [len_segW4_BIT_K_LOOP] at h2
  obtain ⟨hs2, h3⟩ := codeSlice_w4Seq_cons h2
  rw [len_segW4_BIT_J_LOOP] at h3
  obtain ⟨hs3, h4⟩ := codeSlice_w4Seq_cons h3
  rw [len_segW4_BIT_I_LOOP] at h4
  obtain ⟨hs4, h5⟩ := codeSlice_w4Seq_cons h4
  rw [len_segW4_BIT_CMP_NEXT_4] at h5
  obtain ⟨hs5, h6⟩ := codeSlice_w4Seq_cons h5
  rw [len_segW4_BIT_CMP_NEXT_3] at h6
  obtain ⟨hs6, h7⟩ := codeSlice_w4Seq_cons h6
  rw [len_segW4_BIT_CMP_NEXT_2] at h7
  obtain ⟨hs7, h8⟩ := codeSlice_w4Seq_cons h7
  rw [len_segW4_BIT_CMP_NEXT_1] at h8
  obtain ⟨hs8, h9⟩ := codeSlice_w4Seq_cons h8
  rw [len_segW4_BIT_CMP_NEXT_0] at h9
  obtain ⟨hs9, h10⟩ := codeSlice_w4Seq_cons h9
  rw [len_segW4_BIT_CMP_LT] at h10
  obtain ⟨hs10, h11⟩ := codeSlice_w4Seq_cons h10
  rw [len_segW4_BIT_CMP_DONE] at h11
  obtain ⟨hs11, h12⟩ := codeSlice_w4Seq_cons h11
  rw [len_segW4_BIT_DESC] at h12
  obtain ⟨hs12, h13⟩ := codeSlice_w4Seq_cons h12
  rw [len_segW4_BIT_DO_SWAP] at h13
  obtain ⟨hs13, h14⟩ := codeSlice_w4Seq_cons h13
  rw [len_segW4_BIT_I_NEXT] at h14
  obtain ⟨hs14, h15⟩ := codeSlice_w4Seq_cons h14
  rw [len_segW4_BIT_J_NEXT] at h15
  obtain ⟨hs15, h16⟩ := codeSlice_w4Seq_cons h15
  rw [len_segW4_BIT_K_NEXT] at h16
  obtain ⟨hs16, h17⟩ := codeSlice_w4Seq_cons h16
  rw [len_segW4_ADJ_SCAN] at h17
  obtain ⟨hs17, h18⟩ := codeSlice_w4Seq_cons h17
  rw [len_segW4_ADJ_LOOP] at h18
  obtain ⟨hs18, h19⟩ := codeSlice_w4Seq_cons h18
  rw [len_segW4_ADJ_NEXT] at h19
  exact ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18⟩

structure W4Segs_QUERY_INIT (w4 : W4Config) (esc : W4EscParams) : Prop where
  seg_QUERY_INIT : CodeSlice (w4Image w4 esc) IDX_W4_QUERY_INIT (segW4_QUERY_INIT w4 esc)
  seg_QUERY_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_QUERY_LOOP (segW4_QUERY_LOOP w4 esc)
  seg_QDEC_2 : CodeSlice (w4Image w4 esc) IDX_W4_QDEC_2 (segW4_QDEC_2 w4 esc)
  seg_QDEC_1 : CodeSlice (w4Image w4 esc) IDX_W4_QDEC_1 (segW4_QDEC_1 w4 esc)
  seg_QDEC_0 : CodeSlice (w4Image w4 esc) IDX_W4_QDEC_0 (segW4_QDEC_0 w4 esc)
  seg_QDEC_STORE : CodeSlice (w4Image w4 esc) IDX_W4_QDEC_STORE (segW4_QDEC_STORE w4 esc)
  seg_BSEARCH_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_BSEARCH_LOOP (segW4_BSEARCH_LOOP w4 esc)
  seg_BSEARCH_ADV : CodeSlice (w4Image w4 esc) IDX_W4_BSEARCH_ADV (segW4_BSEARCH_ADV w4 esc)
  seg_BSEARCH_NOADV : CodeSlice (w4Image w4 esc) IDX_W4_BSEARCH_NOADV (segW4_BSEARCH_NOADV w4 esc)
  seg_BSEARCH_CHK : CodeSlice (w4Image w4 esc) IDX_W4_BSEARCH_CHK (segW4_BSEARCH_CHK w4 esc)
theorem w4Segs_QUERY_INIT (w4 : W4Config) (esc : W4EscParams) (hw3 : w4.bkzCfg.w3Mode = true) :
    W4Segs_QUERY_INIT w4 esc := by
  have h0 := (w4BlockSlices w4 esc hw3).blk_QUERY_INIT
  unfold blkW4_QUERY_INIT at h0
  obtain ⟨hs0, h1⟩ := codeSlice_w4Seq_cons h0
  rw [len_segW4_QUERY_INIT] at h1
  obtain ⟨hs1, h2⟩ := codeSlice_w4Seq_cons h1
  rw [len_segW4_QUERY_LOOP] at h2
  obtain ⟨hs2, h3⟩ := codeSlice_w4Seq_cons h2
  rw [len_segW4_QDEC_2] at h3
  obtain ⟨hs3, h4⟩ := codeSlice_w4Seq_cons h3
  rw [len_segW4_QDEC_1] at h4
  obtain ⟨hs4, h5⟩ := codeSlice_w4Seq_cons h4
  rw [len_segW4_QDEC_0] at h5
  obtain ⟨hs5, h6⟩ := codeSlice_w4Seq_cons h5
  rw [len_segW4_QDEC_STORE] at h6
  obtain ⟨hs6, h7⟩ := codeSlice_w4Seq_cons h6
  rw [len_segW4_BSEARCH_LOOP] at h7
  obtain ⟨hs7, h8⟩ := codeSlice_w4Seq_cons h7
  rw [len_segW4_BSEARCH_ADV] at h8
  obtain ⟨hs8, h9⟩ := codeSlice_w4Seq_cons h8
  rw [len_segW4_BSEARCH_NOADV] at h9
  obtain ⟨hs9, h10⟩ := codeSlice_w4Seq_cons h9
  rw [len_segW4_BSEARCH_CHK] at h10
  exact ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9⟩

structure W4Segs_RECONSTRUCT (w4 : W4Config) (esc : W4EscParams) : Prop where
  seg_RECONSTRUCT : CodeSlice (w4Image w4 esc) IDX_W4_RECONSTRUCT (segW4_RECONSTRUCT w4 esc)
  seg_REC_DU_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_REC_DU_LOOP (segW4_REC_DU_LOOP w4 esc)
  seg_REC_VEC_INIT : CodeSlice (w4Image w4 esc) IDX_W4_REC_VEC_INIT (segW4_REC_VEC_INIT w4 esc)
  seg_REC_C_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_REC_C_LOOP (segW4_REC_C_LOOP w4 esc)
  seg_REC_CJ_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_REC_CJ_LOOP (segW4_REC_CJ_LOOP w4 esc)
  seg_REC_NORM_ACC : CodeSlice (w4Image w4 esc) IDX_W4_REC_NORM_ACC (segW4_REC_NORM_ACC w4 esc)
  seg_REC_CMP : CodeSlice (w4Image w4 esc) IDX_W4_REC_CMP (segW4_REC_CMP w4 esc)
  seg_REC_STORE_LOOP : CodeSlice (w4Image w4 esc) IDX_W4_REC_STORE_LOOP (segW4_REC_STORE_LOOP w4 esc)
theorem w4Segs_RECONSTRUCT (w4 : W4Config) (esc : W4EscParams) (hw3 : w4.bkzCfg.w3Mode = true) :
    W4Segs_RECONSTRUCT w4 esc := by
  have h0 := (w4BlockSlices w4 esc hw3).blk_RECONSTRUCT
  unfold blkW4_RECONSTRUCT at h0
  obtain ⟨hs0, h1⟩ := codeSlice_w4Seq_cons h0
  rw [len_segW4_RECONSTRUCT] at h1
  obtain ⟨hs1, h2⟩ := codeSlice_w4Seq_cons h1
  rw [len_segW4_REC_DU_LOOP] at h2
  obtain ⟨hs2, h3⟩ := codeSlice_w4Seq_cons h2
  rw [len_segW4_REC_VEC_INIT] at h3
  obtain ⟨hs3, h4⟩ := codeSlice_w4Seq_cons h3
  rw [len_segW4_REC_C_LOOP] at h4
  obtain ⟨hs4, h5⟩ := codeSlice_w4Seq_cons h4
  rw [len_segW4_REC_CJ_LOOP] at h5
  obtain ⟨hs5, h6⟩ := codeSlice_w4Seq_cons h5
  rw [len_segW4_REC_NORM_ACC] at h6
  obtain ⟨hs6, h7⟩ := codeSlice_w4Seq_cons h6
  rw [len_segW4_REC_CMP] at h7
  obtain ⟨hs7, h8⟩ := codeSlice_w4Seq_cons h7
  rw [len_segW4_REC_STORE_LOOP] at h8
  exact ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩

end HermiteSVP.W4.Program

#print axioms HermiteSVP.W4.Program.w4Image_patched
#print axioms HermiteSVP.W4.Program.w4Image_patch_5382
#print axioms HermiteSVP.W4.Program.w4BlockSlices
#print axioms HermiteSVP.W4.Program.w4Segs_CELL_EQ_SUB
