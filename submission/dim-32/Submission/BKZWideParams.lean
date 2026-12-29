import Submission.FPEnumArith32
namespace HermiteSVP.Gen
open HermiteSVP.FP
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096

/-! The beta-19 coefficient bound 2^16 and the ordinary reduced-row norm
bound 2^30 permit an inserted row norm as large as 2^46. Verify that the
existing machine's signed 64-bit stored coordinates, 128-bit temporary
coordinates, and 448-bit fixed-point arithmetic have room for the enlarged
bound. The global reduced norm bound remains 2^53 for GSO squares. -/
def fpParamsBKZ : FPParams where
  S1_nat := 2^46
  hS1_pos := by decide
  hM_S1 := by norm_num [FP_N, fpParams32]
  hP_unred := by norm_num [FP_N, FP_P]
  hS1_fit_B := by decide
  hGram_fit_sum := by decide
  hGram_fit_shift := by decide
  hChol_R_fit := by norm_num [FP_N, FP_P, FP_L_W]
  hSR_q_fit := by norm_num [FP_N, FP_L_BTMP]
  hSR_Btmp_fit := by norm_num [FP_N, FP_L_BTMP]
  hSR_MU_fit := by norm_num [FP_N, FP_P, FP_L_W]
  hSR_prod_fit := by norm_num [FP_N, FP_P, FP_L_W]
  hLov_fit := by norm_num [FP_N, FP_P, FP_L_W, FP_DELTA_DEN]
  __ := fpParams32

#print axioms fpParamsBKZ
end HermiteSVP.Gen
