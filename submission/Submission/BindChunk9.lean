import Submission.Table
namespace HermiteSVP.PairBinding
open RiscvArtifact PairLayout
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def raw497 := (code_2670.drop 26) ++ code_2671 ++ code_join_3_167 ++ code_join_3_168 ++ code_join_1_676 ++ code_2708 ++ (code_2709.take 28)
theorem chunk497 : raw497.map (BitVec.ofNat 32) = PairLayout.block 497 := by rfl

def raw498 := (code_2709.drop 28) ++ code_join_0_1355 ++ code_join_2_339 ++ code_join_3_170 ++ code_join_2_342 ++ code_join_1_686 ++ code_2748 ++ (code_2749.take 1)
theorem chunk498 : raw498.map (BitVec.ofNat 32) = PairLayout.block 498 := by rfl

def raw499 := (code_2749.drop 1) ++ code_join_0_1375 ++ code_join_4_86 ++ code_join_1_696 ++ (code_2788.take 8)
theorem chunk499 : raw499.map (BitVec.ofNat 32) = PairLayout.block 499 := by rfl

def raw500 := (code_2788.drop 8) ++ code_2789 ++ code_join_0_1395 ++ code_join_2_349 ++ code_join_3_175 ++ code_join_2_352 ++ code_join_0_1412 ++ code_2826 ++ (code_2827.take 18)
theorem chunk500 : raw500.map (BitVec.ofNat 32) = PairLayout.block 500 := by rfl

def raw501 := (code_2827.drop 18) ++ code_join_1_707 ++ code_join_3_177 ++ code_join_3_178 ++ code_join_0_1432 ++ (code_2866.take 30)
theorem chunk501 : raw501.map (BitVec.ofNat 32) = PairLayout.block 501 := by rfl

def raw502 := (code_2866.drop 30) ++ code_2867 ++ code_join_1_717 ++ code_join_2_359 ++ code_join_3_180 ++ code_join_2_362 ++ code_join_0_1452 ++ (code_2906.take 13)
theorem chunk502 : raw502.map (BitVec.ofNat 32) = PairLayout.block 502 := by rfl

def raw503 := (code_2906.drop 13) ++ code_2907 ++ code_join_1_727 ++ code_join_4_91 ++ code_2944 ++ (code_2945.take 30)
theorem chunk503 : raw503.map (BitVec.ofNat 32) = PairLayout.block 503 := by rfl

def raw504 := (code_2945.drop 30) ++ code_join_0_1473 ++ code_join_1_737 ++ code_join_2_369 ++ code_join_3_185 ++ code_join_2_372 ++ code_2984 ++ (code_2985.take 18)
theorem chunk504 : raw504.map (BitVec.ofNat 32) = PairLayout.block 504 := by rfl

end HermiteSVP.PairBinding
