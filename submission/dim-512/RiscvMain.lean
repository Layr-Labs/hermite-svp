import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim512_b37_t21852
def n : Nat := 512
def cycleBound : Nat :=
  556428926929334290721003574882770608487279401231562588781431561907067385267
def spaceBound : Nat := 2380415143680
def gammaNumerator : Nat := 259638
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-37 (`T = 21852`, Blichfeldt 1914 bound) prefix certificate through dimension 512. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim512_b37_t21852

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
