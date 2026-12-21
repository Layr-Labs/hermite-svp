import Submission.Bkz.BkzW2Targets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W2Targets.cfg_w3_dim72
def n : Nat := 72
def cycleBound : Nat := 1391159371193899952698019348434507449886321305761282303532658321965804228677
def spaceBound : Nat := 5980212424
def gammaNumerator : Nat := 310144
def gammaDenominator : Nat := 100000

/-- Wave-3 k0-Shifted-Threshold Balanced-LLL 2-stage preconditioned exact SVP
(BKZ-40 -> Balanced-LLL Trim -> Exact SVP-72, Airy-zero Cohn-Elkies SOS bound
gamma = 3.10144, 5.980 Gbit engine) prefix certificate through dim 72. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W2Targets.cert_w3_svp_dim72

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
