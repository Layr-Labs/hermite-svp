import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim1024_b36_t89880
def n : Nat := 1024
def cycleBound : Nat :=
  39507579710044387056243676922923931669865315550464919816857627253387065635
def spaceBound : Nat := 2383565682688
def gammaNumerator : Nat := 101667669017
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-36 (`T = 89880`, Blichfeldt 1914 bound) prefix certificate through dimension 1024. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim1024_b36_t89880

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
