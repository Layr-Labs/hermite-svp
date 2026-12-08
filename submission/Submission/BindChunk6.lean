import Submission.Table
namespace HermiteSVP.PairBinding
open RiscvArtifact PairLayout
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def raw473 := (code_1756.drop 18) ++ code_1757 ++ code_join_0_879 ++ code_join_4_55 ++ code_1792 ++ (code_1793.take 24)
theorem chunk473 : raw473.map (BitVec.ofNat 32) = PairLayout.block 473 := by rfl

def raw474 := (code_1793.drop 24) ++ code_join_0_897 ++ code_join_1_449 ++ code_join_2_225 ++ code_join_3_113 ++ code_join_1_456 ++ code_join_0_914 ++ code_1830 ++ (code_1831.take 1)
theorem chunk474 : raw474.map (BitVec.ofNat 32) = PairLayout.block 474 := by rfl

def raw475 := (code_1831.drop 1) ++ code_join_2_229 ++ code_join_3_115 ++ code_join_2_232 ++ code_join_1_466 ++ (code_1868.take 12)
theorem chunk475 : raw475.map (BitVec.ofNat 32) = PairLayout.block 475 := by rfl

def raw476 := (code_1868.drop 12) ++ code_1869 ++ code_join_0_935 ++ code_join_3_117 ++ code_join_3_118 ++ code_1904 ++ (code_1905.take 26)
theorem chunk476 : raw476.map (BitVec.ofNat 32) = PairLayout.block 476 := by rfl

def raw477 := (code_1905.drop 26) ++ code_join_0_953 ++ code_join_1_477 ++ code_join_2_239 ++ code_join_3_120 ++ code_join_1_484 ++ code_join_0_970 ++ code_1942 ++ (code_1943.take 10)
theorem chunk477 : raw477.map (BitVec.ofNat 32) = PairLayout.block 477 := by rfl

def raw478 := (code_1943.drop 10) ++ code_join_2_243 ++ code_join_3_122 ++ code_join_2_246 ++ code_join_1_494 ++ (code_1980.take 29)
theorem chunk478 : raw478.map (BitVec.ofNat 32) = PairLayout.block 478 := by rfl

def raw479 := (code_1980.drop 29) ++ code_1981 ++ code_join_0_991 ++ code_join_4_62 ++ code_join_0_1008 ++ (code_2018.take 18)
theorem chunk479 : raw479.map (BitVec.ofNat 32) = PairLayout.block 479 := by rfl

def raw480 := (code_2018.drop 18) ++ code_2019 ++ code_join_1_505 ++ code_join_2_253 ++ code_join_3_127 ++ code_join_2_256 ++ (code_2056.take 10)
theorem chunk480 : raw480.map (BitVec.ofNat 32) = PairLayout.block 480 := by rfl

end HermiteSVP.PairBinding
