import Submission.Table
namespace HermiteSVP.PairBinding
open RiscvArtifact PairLayout
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def raw0 := code_join_5_0 ++ code_join_4_2 ++ (code_96.take 16)
theorem chunk0 : raw0.map (BitVec.ofNat 32) = FirstColumnCopy.header ++ FirstColumnCopy.table ++ [0x513,0x73] ++ PairLayout.header := by rfl

def raw426 := (code_96.drop 16) ++ code_97 ++ code_join_0_49 ++ code_join_1_25 ++ code_join_2_13 ++ code_join_3_7 ++ code_join_0_64 ++ (code_130.take 1)
theorem chunk426 : raw426.map (BitVec.ofNat 32) = PairLayout.block 426 := by rfl

def raw427 := (code_130.drop 1) ++ code_131 ++ code_join_1_33 ++ code_join_2_17 ++ code_join_3_9 ++ code_join_0_80 ++ code_162 ++ (code_163.take 20)
theorem chunk427 : raw427.map (BitVec.ofNat 32) = PairLayout.block 427 := by rfl

def raw428 := (code_163.drop 20) ++ code_join_1_41 ++ code_join_2_21 ++ code_join_3_11 ++ code_join_1_48 ++ code_196 ++ (code_197.take 10)
theorem chunk428 : raw428.map (BitVec.ofNat 32) = PairLayout.block 428 := by rfl

def raw429 := (code_197.drop 10) ++ code_join_0_99 ++ code_join_2_25 ++ code_join_3_13 ++ code_join_1_56 ++ code_join_0_114 ++ code_230 ++ (code_231.take 2)
theorem chunk429 : raw429.map (BitVec.ofNat 32) = PairLayout.block 429 := by rfl

def raw430 := (code_231.drop 2) ++ code_join_2_29 ++ code_join_3_15 ++ code_join_2_32 ++ (code_264.take 29)
theorem chunk430 : raw430.map (BitVec.ofNat 32) = PairLayout.block 430 := by rfl

def raw431 := (code_264.drop 29) ++ code_265 ++ code_join_0_133 ++ code_join_1_67 ++ code_join_3_17 ++ code_join_2_36 ++ code_join_0_148 ++ (code_298.take 26)
theorem chunk431 : raw431.map (BitVec.ofNat 32) = PairLayout.block 431 := by rfl

def raw432 := (code_298.drop 26) ++ code_299 ++ code_join_1_75 ++ code_join_3_19 ++ code_join_2_40 ++ code_join_1_82 ++ (code_332.take 26)
theorem chunk432 : raw432.map (BitVec.ofNat 32) = PairLayout.block 432 := by rfl

end HermiteSVP.PairBinding
