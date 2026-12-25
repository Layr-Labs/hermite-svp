import Submission.CellImage64
import Submission.ControlLoop64Complete

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.CellImage64
open RiscvZkvm.Rv64 Riscv RiscvCandidate

theorem loop_input_coordinates : ControlLoop64.Code image 301 329 7 2
    (BitVec.ofNat 21 116) (BitVec.ofNat 21 2097028) := by
  constructor <;> first | rfl | decide

theorem loop_input_rows : ControlLoop64.Code image 295 333 6 2
    (BitVec.ofNat 21 156) (BitVec.ofNat 21 2096988) := by
  constructor <;> first | rfl | decide

theorem loop_gram_products : ControlLoop64.Code image 365 474 7 2
    (BitVec.ofNat 21 440) (BitVec.ofNat 21 2096704) := by
  constructor <;> first | rfl | decide

theorem loop_gram_columns : ControlLoop64.Code image 345 506 5 2
    (BitVec.ofNat 21 648) (BitVec.ofNat 21 2096496) := by
  constructor <;> first | rfl | decide

theorem loop_gram_rows : ControlLoop64.Code image 339 510 6 2
    (BitVec.ofNat 21 688) (BitVec.ofNat 21 2096456) := by
  constructor <;> first | rfl | decide

theorem loop_zero_nu_columns : ControlLoop64.Code image 522 543 5 2
    (BitVec.ofNat 21 88) (BitVec.ofNat 21 2097056) := by
  constructor <;> first | rfl | decide

theorem loop_zero_nu_rows : ControlLoop64.Code image 516 547 6 2
    (BitVec.ofNat 21 128) (BitVec.ofNat 21 2097016) := by
  constructor <;> first | rfl | decide

theorem loop_schur_sigma : ControlLoop64.Code image 646 813 8 5
    (BitVec.ofNat 21 672) (BitVec.ofNat 21 2096472) := by
  constructor <;> first | rfl | decide

theorem loop_schur_columns : ControlLoop64.Code image 562 927 5 9
    (BitVec.ofNat 21 1464) (BitVec.ofNat 21 2095680) := by
  constructor <;> first | rfl | decide

theorem loop_schur_rows : ControlLoop64.Code image 553 931 6 2
    (BitVec.ofNat 21 1516) (BitVec.ofNat 21 2095628) := by
  constructor <;> first | rfl | decide

theorem loop_copy_determinants : ControlLoop64.Code image 951 984 6 2
    (BitVec.ofNat 21 136) (BitVec.ofNat 21 2097008) := by
  constructor <;> first | rfl | decide

theorem loop_stage_active_row : ControlLoop64.Code image 1014 1074 7 2
    (BitVec.ofNat 21 244) (BitVec.ofNat 21 2096900) := by
  constructor <;> first | rfl | decide

theorem loop_size_basis_coordinates : ControlLoop64.Code image 1363 1469 7 2
    (BitVec.ofNat 21 428) (BitVec.ofNat 21 2096716) := by
  constructor <;> first | rfl | decide

theorem loop_size_nu_prefix : ControlLoop64.Code image 1475 1581 7 5
    (BitVec.ofNat 21 428) (BitVec.ofNat 21 2096716) := by
  constructor <;> first | rfl | decide

theorem loop_size_columns : ControlLoop64.Code image 1080 1684 4 3
    (BitVec.ofNat 21 2420) (BitVec.ofNat 21 2094724) := by
  constructor <;> first | rfl | decide

theorem loop_commit_active_row : ControlLoop64.Code image 1690 1750 7 2
    (BitVec.ofNat 21 244) (BitVec.ofNat 21 2096900) := by
  constructor <;> first | rfl | decide

theorem loop_swap_basis_coordinates : ControlLoop64.Code image 2360 2451 7 2
    (BitVec.ofNat 21 368) (BitVec.ofNat 21 2096776) := by
  constructor <;> first | rfl | decide

theorem loop_swap_nu_prefix : ControlLoop64.Code image 2457 2548 7 11
    (BitVec.ofNat 21 368) (BitVec.ofNat 21 2096776) := by
  constructor <;> first | rfl | decide

theorem loop_swap_nu_tail : ControlLoop64.Code image 2554 2949 6 2
    (BitVec.ofNat 21 1584) (BitVec.ofNat 21 2095560) := by
  constructor <;> first | rfl | decide

theorem loop_output_coordinates : ControlLoop64.Code image 2991 3015 7 2
    (BitVec.ofNat 21 100) (BitVec.ofNat 21 2097044) := by
  constructor <;> first | rfl | decide

end HermiteSVP.Lll.CellImage64
