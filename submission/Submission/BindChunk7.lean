import Submission.Table
namespace HermiteSVP.PairBinding
open RiscvArtifact PairLayout
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def raw481 := (code_2056.drop 10) ++ code_2057 ++ code_join_0_1029 ++ code_join_1_515 ++ code_join_3_129 ++ code_join_2_260 ++ code_join_1_522 ++ code_join_0_1046 ++ (code_2094.take 4)
theorem chunk481 : raw481.map (BitVec.ofNat 32) = PairLayout.block 481 := by rfl

def raw482 := (code_2094.drop 4) ++ code_2095 ++ code_join_3_131 ++ code_join_3_132 ++ code_join_1_532 ++ (code_2132.take 1)
theorem chunk482 : raw482.map (BitVec.ofNat 32) = PairLayout.block 482 := by rfl

def raw483 := (code_2132.drop 1) ++ code_2133 ++ code_join_0_1067 ++ code_join_2_267 ++ code_join_3_134 ++ code_join_2_270 ++ code_join_0_1084
theorem chunk483 : raw483.map (BitVec.ofNat 32) = PairLayout.block 483 := by rfl

def raw484 := code_join_0_1085 ++ code_join_1_543 ++ code_join_4_68 ++ (code_2208.take 2)
theorem chunk484 : raw484.map (BitVec.ofNat 32) = PairLayout.block 484 := by rfl

def raw485 := (code_2208.drop 2) ++ code_2209 ++ code_join_0_1105 ++ code_join_1_553 ++ code_join_2_277 ++ code_join_3_139 ++ code_join_1_560 ++ code_join_0_1122 ++ (code_2246.take 6)
theorem chunk485 : raw485.map (BitVec.ofNat 32) = PairLayout.block 485 := by rfl

def raw486 := (code_2246.drop 6) ++ code_2247 ++ code_join_2_281 ++ code_join_3_141 ++ code_join_2_284 ++ code_join_1_570 ++ (code_2284.take 13)
theorem chunk486 : raw486.map (BitVec.ofNat 32) = PairLayout.block 486 := by rfl

def raw487 := (code_2284.drop 13) ++ code_2285 ++ code_join_0_1143 ++ code_join_3_143 ++ code_join_3_144 ++ code_join_0_1160 ++ (code_2322.take 22)
theorem chunk487 : raw487.map (BitVec.ofNat 32) = PairLayout.block 487 := by rfl

def raw488 := (code_2322.drop 22) ++ code_2323 ++ code_join_1_581 ++ code_join_2_291 ++ code_join_3_146 ++ code_join_2_294 ++ code_2360 ++ (code_2361.take 2)
theorem chunk488 : raw488.map (BitVec.ofNat 32) = PairLayout.block 488 := by rfl

end HermiteSVP.PairBinding
