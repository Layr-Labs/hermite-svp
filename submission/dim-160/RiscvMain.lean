import RiscvArtifact
import Submission.Bkz.BkzTargets

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w4_dim160_b36_t1950
def n : Nat := 160
def cycleBound : Nat := 239980095785821139490486083025618712471211741703697009856637718232661
def spaceBound : Nat := 81429522944
def gammaNumerator : Nat := 2627
def gammaDenominator : Nat := 50

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w4_dim160_b36

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
