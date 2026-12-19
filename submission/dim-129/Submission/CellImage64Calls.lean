import Submission.CellImage64Decoded
import Submission.CellMachineCall64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace HermiteSVP.Lll.CellImage64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellMachineCall64

def call_362 : Call := .small ⟨.wide,(.scalar (.literal (0)))⟩ 0
theorem call_362_steps : call_362.steps=13 := rfl
theorem call_362_site : call_362.Site image 349 := by
  constructor
  · decide
  · exact decoded_slice image 349 call_362.block (by rfl)
  · refine ⟨3025,BitVec.ofNat 21 10652,?_,cell_set_small_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact cell_set_small_return
    · decide

def call_411 : Call := .mul ⟨.wide,(.scalar (.literal (1)))⟩ ⟨.basis,(.matrix (.control ⟨6,by decide⟩ (0)) (.control ⟨7,by decide⟩ (0)))⟩ ⟨.basis,(.matrix (.control ⟨5,by decide⟩ (0)) (.control ⟨7,by decide⟩ (0)))⟩
theorem call_411_steps : call_411.steps=42 := rfl
theorem call_411_site : call_411.Site image 369 := by
  constructor
  · decide
  · exact decoded_slice image 369 call_411.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 10616,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_448 : Call := .add ⟨.wide,(.scalar (.literal (2)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.wide,(.scalar (.literal (1)))⟩
theorem call_448_steps : call_448.steps=36 := rfl
theorem call_448_site : call_448.Site image 412 := by
  constructor
  · decide
  · exact decoded_slice image 412 call_448.block (by rfl)
  · refine ⟨3119,BitVec.ofNat 21 10684,?_,digit32_add_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_add_return
    · decide

def call_473 : Call := .copy ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.wide,(.scalar (.literal (2)))⟩
theorem call_473_steps : call_473.steps=24 := rfl
theorem call_473_site : call_473.Site image 449 := by
  constructor
  · decide
  · exact decoded_slice image 449 call_473.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 10316,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_505 : Call := .copy ⟨.gram,(.matrix (.control ⟨6,by decide⟩ (0)) (.control ⟨5,by decide⟩ (0)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩
theorem call_505_steps : call_505.steps=27 := rfl
theorem call_505_site : call_505.Site image 478 := by
  constructor
  · decide
  · exact decoded_slice image 478 call_505.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 10188,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_542 : Call := .small ⟨.nu,(.matrix (.control ⟨6,by decide⟩ (0)) (.control ⟨5,by decide⟩ (0)))⟩ 0
theorem call_542_steps : call_542.steps=16 := rfl
theorem call_542_site : call_542.Site image 526 := by
  constructor
  · decide
  · exact decoded_slice image 526 call_542.block (by rfl)
  · refine ⟨3025,BitVec.ofNat 21 9932,?_,cell_set_small_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact cell_set_small_return
    · decide

def call_599 : Call := .copy ⟨.nu,(.matrix (.control ⟨6,by decide⟩ (0)) (.literal (0)))⟩ ⟨.gram,(.matrix (.control ⟨6,by decide⟩ (0)) (.literal (0)))⟩
theorem call_599_steps : call_599.steps=30 := rfl
theorem call_599_site : call_599.Site image 569 := by
  constructor
  · decide
  · exact decoded_slice image 569 call_599.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 9812,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_643 : Call := .mul ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.nu,(.matrix (.control ⟨6,by decide⟩ (0)) (.literal (0)))⟩ ⟨.nu,(.matrix (.control ⟨5,by decide⟩ (0)) (.literal (0)))⟩
theorem call_643_steps : call_643.steps=42 := rfl
theorem call_643_site : call_643.Site image 601 := by
  constructor
  · decide
  · exact decoded_slice image 601 call_643.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 9688,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_689 : Call := .mul ⟨.wide,(.scalar (.literal (1)))⟩ ⟨.nu,(.matrix (.control ⟨8,by decide⟩ (0)) (.control ⟨8,by decide⟩ (0)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩
theorem call_689_steps : call_689.steps=39 := rfl
theorem call_689_site : call_689.Site image 650 := by
  constructor
  · decide
  · exact decoded_slice image 650 call_689.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 9504,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_732 : Call := .mul ⟨.wide,(.scalar (.literal (2)))⟩ ⟨.nu,(.matrix (.control ⟨6,by decide⟩ (0)) (.control ⟨8,by decide⟩ (0)))⟩ ⟨.nu,(.matrix (.control ⟨5,by decide⟩ (0)) (.control ⟨8,by decide⟩ (0)))⟩
theorem call_732_steps : call_732.steps=42 := rfl
theorem call_732_site : call_732.Site image 690 := by
  constructor
  · decide
  · exact decoded_slice image 690 call_732.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 9332,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_769 : Call := .add ⟨.wide,(.scalar (.literal (3)))⟩ ⟨.wide,(.scalar (.literal (1)))⟩ ⟨.wide,(.scalar (.literal (2)))⟩
theorem call_769_steps : call_769.steps=36 := rfl
theorem call_769_site : call_769.Site image 733 := by
  constructor
  · decide
  · exact decoded_slice image 733 call_769.block (by rfl)
  · refine ⟨3119,BitVec.ofNat 21 9400,?_,digit32_add_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_add_return
    · decide

def call_812 : Call := .floor ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.wide,(.scalar (.literal (3)))⟩ ⟨.nu,(.matrix (.control ⟨8,by decide⟩ (-1)) (.control ⟨8,by decide⟩ (-1)))⟩
theorem call_812_steps : call_812.steps=42 := rfl
theorem call_812_site : call_812.Site image 770 := by
  constructor
  · decide
  · exact decoded_slice image 770 call_812.block (by rfl)
  · refine ⟨3241,BitVec.ofNat 21 9716,?_,digit32_floor_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_floor_return
    · decide

def call_861 : Call := .mul ⟨.wide,(.scalar (.literal (1)))⟩ ⟨.nu,(.matrix (.control ⟨5,by decide⟩ (-1)) (.control ⟨5,by decide⟩ (-1)))⟩ ⟨.gram,(.matrix (.control ⟨6,by decide⟩ (0)) (.control ⟨5,by decide⟩ (0)))⟩
theorem call_861_steps : call_861.steps=44 := rfl
theorem call_861_site : call_861.Site image 817 := by
  constructor
  · decide
  · exact decoded_slice image 817 call_861.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 8816,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_898 : Call := .sub ⟨.wide,(.scalar (.literal (2)))⟩ ⟨.wide,(.scalar (.literal (1)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩
theorem call_898_steps : call_898.steps=36 := rfl
theorem call_898_site : call_898.Site image 862 := by
  constructor
  · decide
  · exact decoded_slice image 862 call_898.block (by rfl)
  · refine ⟨3119,BitVec.ofNat 21 8892,?_,digit32_add_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_add_return
    · decide

def call_926 : Call := .copy ⟨.nu,(.matrix (.control ⟨6,by decide⟩ (0)) (.control ⟨5,by decide⟩ (0)))⟩ ⟨.wide,(.scalar (.literal (2)))⟩
theorem call_926_steps : call_926.steps=27 := rfl
theorem call_926_site : call_926.Site image 899 := by
  constructor
  · decide
  · exact decoded_slice image 899 call_926.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 8504,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_948 : Call := .small ⟨.determinant,(.scalar (.literal (0)))⟩ 1
theorem call_948_steps : call_948.steps=13 := rfl
theorem call_948_site : call_948.Site image 935 := by
  constructor
  · decide
  · exact decoded_slice image 935 call_948.block (by rfl)
  · refine ⟨3025,BitVec.ofNat 21 8308,?_,cell_set_small_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact cell_set_small_return
    · decide

def call_983 : Call := .copy ⟨.determinant,(.scalar (.control ⟨6,by decide⟩ (1)))⟩ ⟨.nu,(.matrix (.control ⟨6,by decide⟩ (0)) (.control ⟨6,by decide⟩ (0)))⟩
theorem call_983_steps : call_983.steps=28 := rfl
theorem call_983_site : call_983.Site image 955 := by
  constructor
  · decide
  · exact decoded_slice image 955 call_983.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 8276,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_1045 : Call := .copy ⟨.activeBasis,(.scalar (.control ⟨7,by decide⟩ (0)))⟩ ⟨.basis,(.matrix (.control ⟨3,by decide⟩ (0)) (.control ⟨7,by decide⟩ (0)))⟩
theorem call_1045_steps : call_1045.steps=27 := rfl
theorem call_1045_site : call_1045.Site image 1018 := by
  constructor
  · decide
  · exact decoded_slice image 1018 call_1045.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 8028,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_1073 : Call := .copy ⟨.activeNu,(.scalar (.control ⟨7,by decide⟩ (0)))⟩ ⟨.nu,(.matrix (.control ⟨3,by decide⟩ (0)) (.control ⟨7,by decide⟩ (0)))⟩
theorem call_1073_steps : call_1073.steps=27 := rfl
theorem call_1073_site : call_1073.Site image 1046 := by
  constructor
  · decide
  · exact decoded_slice image 1046 call_1073.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 7916,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_1127 : Call := .add ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.activeNu,(.scalar (.control ⟨5,by decide⟩ (0)))⟩ ⟨.activeNu,(.scalar (.control ⟨5,by decide⟩ (0)))⟩
theorem call_1127_steps : call_1127.steps=36 := rfl
theorem call_1127_site : call_1127.Site image 1091 := by
  constructor
  · decide
  · exact decoded_slice image 1091 call_1127.block (by rfl)
  · refine ⟨3119,BitVec.ofNat 21 7968,?_,digit32_add_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_add_return
    · decide

def call_1152 : Call := .copy ⟨.wide,(.scalar (.literal (1)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩
theorem call_1152_steps : call_1152.steps=24 := rfl
theorem call_1152_site : call_1152.Site image 1128 := by
  constructor
  · decide
  · exact decoded_slice image 1128 call_1152.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 7600,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_1202 : Call := .sub ⟨.wide,(.scalar (.literal (2)))⟩ ⟨.determinant,(.scalar (.control ⟨12,by decide⟩ (0)))⟩ ⟨.wide,(.scalar (.literal (1)))⟩
theorem call_1202_steps : call_1202.steps=36 := rfl
theorem call_1202_site : call_1202.Site image 1166 := by
  constructor
  · decide
  · exact decoded_slice image 1166 call_1202.block (by rfl)
  · refine ⟨3119,BitVec.ofNat 21 7676,?_,digit32_add_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_add_return
    · decide

def call_1260 : Call := .add ⟨.wide,(.scalar (.literal (1)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.determinant,(.scalar (.control ⟨12,by decide⟩ (0)))⟩
theorem call_1260_steps : call_1260.steps=36 := rfl
theorem call_1260_site : call_1260.Site image 1224 := by
  constructor
  · decide
  · exact decoded_slice image 1224 call_1260.block (by rfl)
  · refine ⟨3119,BitVec.ofNat 21 7436,?_,digit32_add_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_add_return
    · decide

def call_1297 : Call := .add ⟨.wide,(.scalar (.literal (2)))⟩ ⟨.determinant,(.scalar (.control ⟨12,by decide⟩ (0)))⟩ ⟨.determinant,(.scalar (.control ⟨12,by decide⟩ (0)))⟩
theorem call_1297_steps : call_1297.steps=36 := rfl
theorem call_1297_site : call_1297.Site image 1261 := by
  constructor
  · decide
  · exact decoded_slice image 1261 call_1297.block (by rfl)
  · refine ⟨3119,BitVec.ofNat 21 7288,?_,digit32_add_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_add_return
    · decide

def call_1335 : Call := .floor ⟨.wide,(.scalar (.literal (3)))⟩ ⟨.wide,(.scalar (.literal (1)))⟩ ⟨.wide,(.scalar (.literal (2)))⟩
theorem call_1335_steps : call_1335.steps=37 := rfl
theorem call_1335_site : call_1335.Site image 1298 := by
  constructor
  · decide
  · exact decoded_slice image 1298 call_1335.block (by rfl)
  · refine ⟨3241,BitVec.ofNat 21 7624,?_,digit32_floor_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_floor_return
    · decide

def call_1360 : Call := .copy ⟨.quotient,(.scalar (.literal (0)))⟩ ⟨.wide,(.scalar (.literal (3)))⟩
theorem call_1360_steps : call_1360.steps=24 := rfl
theorem call_1360_site : call_1360.Site image 1336 := by
  constructor
  · decide
  · exact decoded_slice image 1336 call_1360.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 6768,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_1406 : Call := .mul ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.quotient,(.scalar (.literal (0)))⟩ ⟨.basis,(.matrix (.control ⟨5,by decide⟩ (0)) (.control ⟨7,by decide⟩ (0)))⟩
theorem call_1406_steps : call_1406.steps=39 := rfl
theorem call_1406_site : call_1406.Site image 1367 := by
  constructor
  · decide
  · exact decoded_slice image 1367 call_1406.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 6636,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_1443 : Call := .sub ⟨.wide,(.scalar (.literal (1)))⟩ ⟨.activeBasis,(.scalar (.control ⟨7,by decide⟩ (0)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩
theorem call_1443_steps : call_1443.steps=36 := rfl
theorem call_1443_site : call_1443.Site image 1407 := by
  constructor
  · decide
  · exact decoded_slice image 1407 call_1443.block (by rfl)
  · refine ⟨3119,BitVec.ofNat 21 6712,?_,digit32_add_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_add_return
    · decide

def call_1468 : Call := .copy ⟨.activeBasis,(.scalar (.control ⟨7,by decide⟩ (0)))⟩ ⟨.wide,(.scalar (.literal (1)))⟩
theorem call_1468_steps : call_1468.steps=24 := rfl
theorem call_1468_site : call_1468.Site image 1444 := by
  constructor
  · decide
  · exact decoded_slice image 1444 call_1468.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 6336,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_1518 : Call := .mul ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.quotient,(.scalar (.literal (0)))⟩ ⟨.nu,(.matrix (.control ⟨5,by decide⟩ (0)) (.control ⟨7,by decide⟩ (0)))⟩
theorem call_1518_steps : call_1518.steps=39 := rfl
theorem call_1518_site : call_1518.Site image 1479 := by
  constructor
  · decide
  · exact decoded_slice image 1479 call_1518.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 6188,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_1555 : Call := .sub ⟨.wide,(.scalar (.literal (1)))⟩ ⟨.activeNu,(.scalar (.control ⟨7,by decide⟩ (0)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩
theorem call_1555_steps : call_1555.steps=36 := rfl
theorem call_1555_site : call_1555.Site image 1519 := by
  constructor
  · decide
  · exact decoded_slice image 1519 call_1555.block (by rfl)
  · refine ⟨3119,BitVec.ofNat 21 6264,?_,digit32_add_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_add_return
    · decide

def call_1580 : Call := .copy ⟨.activeNu,(.scalar (.control ⟨7,by decide⟩ (0)))⟩ ⟨.wide,(.scalar (.literal (1)))⟩
theorem call_1580_steps : call_1580.steps=24 := rfl
theorem call_1580_site : call_1580.Site image 1556 := by
  constructor
  · decide
  · exact decoded_slice image 1556 call_1580.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 5888,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_1621 : Call := .mul ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.quotient,(.scalar (.literal (0)))⟩ ⟨.determinant,(.scalar (.control ⟨12,by decide⟩ (0)))⟩
theorem call_1621_steps : call_1621.steps=36 := rfl
theorem call_1621_site : call_1621.Site image 1585 := by
  constructor
  · decide
  · exact decoded_slice image 1585 call_1621.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 5776,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_1658 : Call := .sub ⟨.wide,(.scalar (.literal (1)))⟩ ⟨.activeNu,(.scalar (.control ⟨5,by decide⟩ (0)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩
theorem call_1658_steps : call_1658.steps=36 := rfl
theorem call_1658_site : call_1658.Site image 1622 := by
  constructor
  · decide
  · exact decoded_slice image 1622 call_1658.block (by rfl)
  · refine ⟨3119,BitVec.ofNat 21 5852,?_,digit32_add_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_add_return
    · decide

def call_1683 : Call := .copy ⟨.activeNu,(.scalar (.control ⟨5,by decide⟩ (0)))⟩ ⟨.wide,(.scalar (.literal (1)))⟩
theorem call_1683_steps : call_1683.steps=24 := rfl
theorem call_1683_site : call_1683.Site image 1659 := by
  constructor
  · decide
  · exact decoded_slice image 1659 call_1683.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 5476,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_1721 : Call := .copy ⟨.basis,(.matrix (.control ⟨3,by decide⟩ (0)) (.control ⟨7,by decide⟩ (0)))⟩ ⟨.activeBasis,(.scalar (.control ⟨7,by decide⟩ (0)))⟩
theorem call_1721_steps : call_1721.steps=27 := rfl
theorem call_1721_site : call_1721.Site image 1694 := by
  constructor
  · decide
  · exact decoded_slice image 1694 call_1721.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 5324,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_1749 : Call := .copy ⟨.nu,(.matrix (.control ⟨3,by decide⟩ (0)) (.control ⟨7,by decide⟩ (0)))⟩ ⟨.activeNu,(.scalar (.control ⟨7,by decide⟩ (0)))⟩
theorem call_1749_steps : call_1749.steps=27 := rfl
theorem call_1749_site : call_1749.Site image 1722 := by
  constructor
  · decide
  · exact decoded_slice image 1722 call_1749.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 5212,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_1790 : Call := .mul ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.determinant,(.scalar (.control ⟨10,by decide⟩ (0)))⟩ ⟨.determinant,(.scalar (.control ⟨11,by decide⟩ (0)))⟩
theorem call_1790_steps : call_1790.steps=36 := rfl
theorem call_1790_site : call_1790.Site image 1754 := by
  constructor
  · decide
  · exact decoded_slice image 1754 call_1790.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 5100,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_1833 : Call := .mul ⟨.wide,(.scalar (.literal (1)))⟩ ⟨.nu,(.matrix (.control ⟨3,by decide⟩ (0)) (.control ⟨11,by decide⟩ (0)))⟩ ⟨.nu,(.matrix (.control ⟨3,by decide⟩ (0)) (.control ⟨11,by decide⟩ (0)))⟩
theorem call_1833_steps : call_1833.steps=42 := rfl
theorem call_1833_site : call_1833.Site image 1791 := by
  constructor
  · decide
  · exact decoded_slice image 1791 call_1833.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 4928,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_1870 : Call := .add ⟨.wide,(.scalar (.literal (2)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.wide,(.scalar (.literal (1)))⟩
theorem call_1870_steps : call_1870.steps=36 := rfl
theorem call_1870_site : call_1870.Site image 1834 := by
  constructor
  · decide
  · exact decoded_slice image 1834 call_1870.block (by rfl)
  · refine ⟨3119,BitVec.ofNat 21 4996,?_,digit32_add_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_add_return
    · decide

def call_1907 : Call := .add ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.wide,(.scalar (.literal (2)))⟩ ⟨.wide,(.scalar (.literal (2)))⟩
theorem call_1907_steps : call_1907.steps=36 := rfl
theorem call_1907_site : call_1907.Site image 1871 := by
  constructor
  · decide
  · exact decoded_slice image 1871 call_1907.block (by rfl)
  · refine ⟨3119,BitVec.ofNat 21 4848,?_,digit32_add_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_add_return
    · decide

def call_1944 : Call := .mul ⟨.wide,(.scalar (.literal (1)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.constant,(.scalar (.literal (2)))⟩
theorem call_1944_steps : call_1944.steps=36 := rfl
theorem call_1944_site : call_1944.Site image 1908 := by
  constructor
  · decide
  · exact decoded_slice image 1908 call_1944.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 4484,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_1981 : Call := .mul ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.determinant,(.scalar (.control ⟨3,by decide⟩ (0)))⟩ ⟨.determinant,(.scalar (.control ⟨3,by decide⟩ (0)))⟩
theorem call_1981_steps : call_1981.steps=36 := rfl
theorem call_1981_site : call_1981.Site image 1945 := by
  constructor
  · decide
  · exact decoded_slice image 1945 call_1981.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 4336,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_2018 : Call := .mul ⟨.wide,(.scalar (.literal (2)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.constant,(.scalar (.literal (3)))⟩
theorem call_2018_steps : call_2018.steps=36 := rfl
theorem call_2018_site : call_2018.Site image 1982 := by
  constructor
  · decide
  · exact decoded_slice image 1982 call_2018.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 4188,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_2055 : Call := .sub ⟨.wide,(.scalar (.literal (3)))⟩ ⟨.wide,(.scalar (.literal (1)))⟩ ⟨.wide,(.scalar (.literal (2)))⟩
theorem call_2055_steps : call_2055.steps=36 := rfl
theorem call_2055_site : call_2055.Site image 2019 := by
  constructor
  · decide
  · exact decoded_slice image 2019 call_2055.block (by rfl)
  · refine ⟨3119,BitVec.ofNat 21 4264,?_,digit32_add_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_add_return
    · decide

def call_2105 : Call := .copy ⟨.saved,(.scalar (.literal (0)))⟩ ⟨.determinant,(.scalar (.control ⟨11,by decide⟩ (0)))⟩
theorem call_2105_steps : call_2105.steps=24 := rfl
theorem call_2105_site : call_2105.Site image 2081 := by
  constructor
  · decide
  · exact decoded_slice image 2081 call_2105.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 3788,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_2130 : Call := .copy ⟨.saved,(.scalar (.literal (1)))⟩ ⟨.determinant,(.scalar (.control ⟨3,by decide⟩ (0)))⟩
theorem call_2130_steps : call_2130.steps=24 := rfl
theorem call_2130_site : call_2130.Site image 2106 := by
  constructor
  · decide
  · exact decoded_slice image 2106 call_2130.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 3688,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_2155 : Call := .copy ⟨.saved,(.scalar (.literal (2)))⟩ ⟨.determinant,(.scalar (.control ⟨10,by decide⟩ (0)))⟩
theorem call_2155_steps : call_2155.steps=24 := rfl
theorem call_2155_site : call_2155.Site image 2131 := by
  constructor
  · decide
  · exact decoded_slice image 2131 call_2155.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 3588,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_2183 : Call := .copy ⟨.saved,(.scalar (.literal (3)))⟩ ⟨.nu,(.matrix (.control ⟨3,by decide⟩ (0)) (.control ⟨11,by decide⟩ (0)))⟩
theorem call_2183_steps : call_2183.steps=27 := rfl
theorem call_2183_site : call_2183.Site image 2156 := by
  constructor
  · decide
  · exact decoded_slice image 2156 call_2183.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 3476,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_2220 : Call := .mul ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.saved,(.scalar (.literal (2)))⟩ ⟨.saved,(.scalar (.literal (0)))⟩
theorem call_2220_steps : call_2220.steps=36 := rfl
theorem call_2220_site : call_2220.Site image 2184 := by
  constructor
  · decide
  · exact decoded_slice image 2184 call_2220.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 3380,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_2257 : Call := .mul ⟨.wide,(.scalar (.literal (1)))⟩ ⟨.saved,(.scalar (.literal (3)))⟩ ⟨.saved,(.scalar (.literal (3)))⟩
theorem call_2257_steps : call_2257.steps=36 := rfl
theorem call_2257_site : call_2257.Site image 2221 := by
  constructor
  · decide
  · exact decoded_slice image 2221 call_2257.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 3232,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_2294 : Call := .add ⟨.wide,(.scalar (.literal (2)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.wide,(.scalar (.literal (1)))⟩
theorem call_2294_steps : call_2294.steps=36 := rfl
theorem call_2294_site : call_2294.Site image 2258 := by
  constructor
  · decide
  · exact decoded_slice image 2258 call_2294.block (by rfl)
  · refine ⟨3119,BitVec.ofNat 21 3300,?_,digit32_add_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_add_return
    · decide

def call_2332 : Call := .floor ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.wide,(.scalar (.literal (2)))⟩ ⟨.saved,(.scalar (.literal (1)))⟩
theorem call_2332_steps : call_2332.steps=37 := rfl
theorem call_2332_site : call_2332.Site image 2295 := by
  constructor
  · decide
  · exact decoded_slice image 2295 call_2332.block (by rfl)
  · refine ⟨3241,BitVec.ofNat 21 3636,?_,digit32_floor_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_floor_return
    · decide

def call_2357 : Call := .copy ⟨.saved,(.scalar (.literal (4)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩
theorem call_2357_steps : call_2357.steps=24 := rfl
theorem call_2357_site : call_2357.Site image 2333 := by
  constructor
  · decide
  · exact decoded_slice image 2333 call_2357.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 2780,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_2391 : Call := .copy ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.basis,(.matrix (.control ⟨11,by decide⟩ (0)) (.control ⟨7,by decide⟩ (0)))⟩
theorem call_2391_steps : call_2391.steps=27 := rfl
theorem call_2391_site : call_2391.Site image 2364 := by
  constructor
  · decide
  · exact decoded_slice image 2364 call_2391.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 2644,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_2422 : Call := .copy ⟨.basis,(.matrix (.control ⟨11,by decide⟩ (0)) (.control ⟨7,by decide⟩ (0)))⟩ ⟨.basis,(.matrix (.control ⟨3,by decide⟩ (0)) (.control ⟨7,by decide⟩ (0)))⟩
theorem call_2422_steps : call_2422.steps=30 := rfl
theorem call_2422_site : call_2422.Site image 2392 := by
  constructor
  · decide
  · exact decoded_slice image 2392 call_2422.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 2520,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_2450 : Call := .copy ⟨.basis,(.matrix (.control ⟨3,by decide⟩ (0)) (.control ⟨7,by decide⟩ (0)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩
theorem call_2450_steps : call_2450.steps=27 := rfl
theorem call_2450_site : call_2450.Site image 2423 := by
  constructor
  · decide
  · exact decoded_slice image 2423 call_2450.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 2408,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_2488 : Call := .copy ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.nu,(.matrix (.control ⟨11,by decide⟩ (0)) (.control ⟨7,by decide⟩ (0)))⟩
theorem call_2488_steps : call_2488.steps=27 := rfl
theorem call_2488_site : call_2488.Site image 2461 := by
  constructor
  · decide
  · exact decoded_slice image 2461 call_2488.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 2256,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_2519 : Call := .copy ⟨.nu,(.matrix (.control ⟨11,by decide⟩ (0)) (.control ⟨7,by decide⟩ (0)))⟩ ⟨.nu,(.matrix (.control ⟨3,by decide⟩ (0)) (.control ⟨7,by decide⟩ (0)))⟩
theorem call_2519_steps : call_2519.steps=30 := rfl
theorem call_2519_site : call_2519.Site image 2489 := by
  constructor
  · decide
  · exact decoded_slice image 2489 call_2519.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 2132,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_2547 : Call := .copy ⟨.nu,(.matrix (.control ⟨3,by decide⟩ (0)) (.control ⟨7,by decide⟩ (0)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩
theorem call_2547_steps : call_2547.steps=27 := rfl
theorem call_2547_site : call_2547.Site image 2520 := by
  constructor
  · decide
  · exact decoded_slice image 2520 call_2547.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 2020,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_2597 : Call := .mul ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.saved,(.scalar (.literal (0)))⟩ ⟨.nu,(.matrix (.control ⟨6,by decide⟩ (0)) (.control ⟨3,by decide⟩ (0)))⟩
theorem call_2597_steps : call_2597.steps=39 := rfl
theorem call_2597_site : call_2597.Site image 2558 := by
  constructor
  · decide
  · exact decoded_slice image 2558 call_2597.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 1872,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_2637 : Call := .mul ⟨.wide,(.scalar (.literal (1)))⟩ ⟨.saved,(.scalar (.literal (3)))⟩ ⟨.nu,(.matrix (.control ⟨6,by decide⟩ (0)) (.control ⟨11,by decide⟩ (0)))⟩
theorem call_2637_steps : call_2637.steps=39 := rfl
theorem call_2637_site : call_2637.Site image 2598 := by
  constructor
  · decide
  · exact decoded_slice image 2598 call_2637.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 1712,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_2674 : Call := .add ⟨.wide,(.scalar (.literal (2)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.wide,(.scalar (.literal (1)))⟩
theorem call_2674_steps : call_2674.steps=36 := rfl
theorem call_2674_site : call_2674.Site image 2638 := by
  constructor
  · decide
  · exact decoded_slice image 2638 call_2674.block (by rfl)
  · refine ⟨3119,BitVec.ofNat 21 1780,?_,digit32_add_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_add_return
    · decide

def call_2712 : Call := .floor ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.wide,(.scalar (.literal (2)))⟩ ⟨.saved,(.scalar (.literal (1)))⟩
theorem call_2712_steps : call_2712.steps=37 := rfl
theorem call_2712_site : call_2712.Site image 2675 := by
  constructor
  · decide
  · exact decoded_slice image 2675 call_2712.block (by rfl)
  · refine ⟨3241,BitVec.ofNat 21 2116,?_,digit32_floor_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_floor_return
    · decide

def call_2737 : Call := .copy ⟨.saved,(.scalar (.literal (5)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩
theorem call_2737_steps : call_2737.steps=24 := rfl
theorem call_2737_site : call_2737.Site image 2713 := by
  constructor
  · decide
  · exact decoded_slice image 2713 call_2737.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 1260,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_2777 : Call := .mul ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.saved,(.scalar (.literal (2)))⟩ ⟨.nu,(.matrix (.control ⟨6,by decide⟩ (0)) (.control ⟨11,by decide⟩ (0)))⟩
theorem call_2777_steps : call_2777.steps=39 := rfl
theorem call_2777_site : call_2777.Site image 2738 := by
  constructor
  · decide
  · exact decoded_slice image 2738 call_2777.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 1152,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_2817 : Call := .mul ⟨.wide,(.scalar (.literal (1)))⟩ ⟨.saved,(.scalar (.literal (3)))⟩ ⟨.nu,(.matrix (.control ⟨6,by decide⟩ (0)) (.control ⟨3,by decide⟩ (0)))⟩
theorem call_2817_steps : call_2817.steps=39 := rfl
theorem call_2817_site : call_2817.Site image 2778 := by
  constructor
  · decide
  · exact decoded_slice image 2778 call_2817.block (by rfl)
  · refine ⟨3065,BitVec.ofNat 21 992,?_,digit32_mul_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_mul_return
    · decide

def call_2854 : Call := .sub ⟨.wide,(.scalar (.literal (2)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.wide,(.scalar (.literal (1)))⟩
theorem call_2854_steps : call_2854.steps=36 := rfl
theorem call_2854_site : call_2854.Site image 2818 := by
  constructor
  · decide
  · exact decoded_slice image 2818 call_2854.block (by rfl)
  · refine ⟨3119,BitVec.ofNat 21 1068,?_,digit32_add_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_add_return
    · decide

def call_2892 : Call := .floor ⟨.wide,(.scalar (.literal (0)))⟩ ⟨.wide,(.scalar (.literal (2)))⟩ ⟨.saved,(.scalar (.literal (1)))⟩
theorem call_2892_steps : call_2892.steps=37 := rfl
theorem call_2892_site : call_2892.Site image 2855 := by
  constructor
  · decide
  · exact decoded_slice image 2855 call_2892.block (by rfl)
  · refine ⟨3241,BitVec.ofNat 21 1396,?_,digit32_floor_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_floor_return
    · decide

def call_2920 : Call := .copy ⟨.nu,(.matrix (.control ⟨6,by decide⟩ (0)) (.control ⟨3,by decide⟩ (0)))⟩ ⟨.wide,(.scalar (.literal (0)))⟩
theorem call_2920_steps : call_2920.steps=27 := rfl
theorem call_2920_site : call_2920.Site image 2893 := by
  constructor
  · decide
  · exact decoded_slice image 2893 call_2920.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 528,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_2948 : Call := .copy ⟨.nu,(.matrix (.control ⟨6,by decide⟩ (0)) (.control ⟨11,by decide⟩ (0)))⟩ ⟨.saved,(.scalar (.literal (5)))⟩
theorem call_2948_steps : call_2948.steps=27 := rfl
theorem call_2948_site : call_2948.Site image 2921 := by
  constructor
  · decide
  · exact decoded_slice image 2921 call_2948.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 416,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

def call_2977 : Call := .copy ⟨.determinant,(.scalar (.control ⟨3,by decide⟩ (0)))⟩ ⟨.saved,(.scalar (.literal (4)))⟩
theorem call_2977_steps : call_2977.steps=24 := rfl
theorem call_2977_site : call_2977.Site image 2953 := by
  constructor
  · decide
  · exact decoded_slice image 2953 call_2977.block (by rfl)
  · refine ⟨3052,BitVec.ofNat 21 300,?_,digit32_copy_placed⟩
    constructor
    · decide
    · decide
    · rfl
    · exact digit32_copy_return
    · decide

end HermiteSVP.Lll.CellImage64
