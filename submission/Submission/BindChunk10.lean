import Submission.Table
namespace HermiteSVP.PairBinding
open RiscvArtifact PairLayout
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def raw505 := (code_2985.drop 18) ++ code_join_0_1493 ++ code_join_1_747 ++ code_join_3_187 ++ code_join_3_188 ++ code_3024 ++ (code_3025.take 8)
theorem chunk505 : raw505.map (BitVec.ofNat 32) = PairLayout.block 505 := by rfl

def raw506 := (code_3025.drop 8) ++ code_join_0_1513 ++ code_join_1_757 ++ code_join_2_379 ++ code_join_3_190 ++ code_join_2_382 ++ code_3064 ++ (code_3065.take 1)
theorem chunk506 : raw506.map (BitVec.ofNat 32) = PairLayout.block 506 := by rfl

def raw507 := (code_3065.drop 1) ++ code_join_0_1533 ++ code_join_1_767 ++ code_join_4_96 ++ (code_3104.take 28)
theorem chunk507 : raw507.map (BitVec.ofNat 32) = PairLayout.block 507 := by rfl

def raw508 := (code_3104.drop 28) ++ code_3105 ++ code_join_0_1553 ++ code_join_1_777 ++ code_join_2_389 ++ code_join_3_195 ++ code_join_2_392 ++ (code_3144.take 26)
theorem chunk508 : raw508.map (BitVec.ofNat 32) = PairLayout.block 508 := by rfl

def raw509 := (code_3144.drop 26) ++ code_3145 ++ code_join_0_1573 ++ code_join_1_787 ++ code_join_3_197 ++ code_join_3_198 ++ (code_3184.take 26)
theorem chunk509 : raw509.map (BitVec.ofNat 32) = PairLayout.block 509 := by rfl

def raw510 := (code_3184.drop 26) ++ code_3185 ++ code_join_0_1593 ++ code_join_1_797 ++ code_join_2_399 ++ code_join_3_200 ++ code_join_2_402 ++ (code_3224.take 29)
theorem chunk510 : raw510.map (BitVec.ofNat 32) = PairLayout.block 510 := by rfl

def raw511 := (code_3224.drop 29) ++ code_3225 ++ code_join_0_1613 ++ code_join_1_807 ++ code_join_4_101 ++ code_join_0_1632
theorem chunk511 : raw511.map (BitVec.ofNat 32) = PairLayout.block 511 := by rfl

end HermiteSVP.PairBinding
