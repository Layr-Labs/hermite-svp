import RiscvArtifact
import Submission.Bkz.BkzTargets

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim512_b12_t46236
def n : Nat := 512
def cycleBound : Nat := 2445568660383662214780263622856573871
def spaceBound : Nat := 1199903891584
def gammaNumerator : Nat := 6100000000
def gammaDenominator : Nat := 1

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim512_b12_t46236

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
