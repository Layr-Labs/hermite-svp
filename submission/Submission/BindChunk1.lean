import Submission.Table
namespace HermiteSVP.PairBinding
open RiscvArtifact PairLayout
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def raw433 := (code_332.drop 26) ++ code_333 ++ code_join_0_167 ++ code_join_3_21 ++ code_join_2_44 ++ code_join_1_90 ++ code_join_0_182 ++ (code_366.take 28)
theorem chunk433 : raw433.map (BitVec.ofNat 32) = PairLayout.block 433 := by rfl

def raw434 := (code_366.drop 28) ++ code_367 ++ code_join_3_23 ++ code_join_3_24 ++ code_400 ++ (code_401.take 1)
theorem chunk434 : raw434.map (BitVec.ofNat 32) = PairLayout.block 434 := by rfl

def raw435 := (code_401.drop 1) ++ code_join_0_201 ++ code_join_1_101 ++ code_join_2_51 ++ code_join_3_26 ++ code_join_0_216 ++ code_434 ++ (code_435.take 8)
theorem chunk435 : raw435.map (BitVec.ofNat 32) = PairLayout.block 435 := by rfl

def raw436 := (code_435.drop 8) ++ code_join_1_109 ++ code_join_2_55 ++ code_join_3_28 ++ code_join_1_116 ++ code_468 ++ (code_469.take 18)
theorem chunk436 : raw436.map (BitVec.ofNat 32) = PairLayout.block 436 := by rfl

def raw437 := (code_469.drop 18) ++ code_join_0_235 ++ code_join_2_59 ++ code_join_3_30 ++ code_join_1_124 ++ code_join_0_250 ++ code_502 ++ (code_503.take 30)
theorem chunk437 : raw437.map (BitVec.ofNat 32) = PairLayout.block 437 := by rfl

def raw438 := (code_503.drop 30) ++ code_join_2_63 ++ code_join_3_32 ++ code_join_2_66 ++ code_join_0_268 ++ (code_538.take 13)
theorem chunk438 : raw438.map (BitVec.ofNat 32) = PairLayout.block 438 := by rfl

def raw439 := (code_538.drop 13) ++ code_539 ++ code_join_1_135 ++ code_join_3_34 ++ code_join_2_70 ++ code_join_1_142 ++ (code_572.take 30)
theorem chunk439 : raw439.map (BitVec.ofNat 32) = PairLayout.block 439 := by rfl

def raw440 := (code_572.drop 30) ++ code_573 ++ code_join_0_287 ++ code_join_3_36 ++ code_join_2_74 ++ code_join_1_150 ++ code_join_0_302 ++ code_606 ++ (code_607.take 18)
theorem chunk440 : raw440.map (BitVec.ofNat 32) = PairLayout.block 440 := by rfl

end HermiteSVP.PairBinding
