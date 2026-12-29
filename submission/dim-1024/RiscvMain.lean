import Submission.W6.W6TargetDim1024
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim1024.cfg1024

def n : Nat := 1024
def cycleBound : Nat := 114690305132879539979498333252169818512840669165142912276753219595692156694606
def spaceBound : Nat := 2378474527464
def gammaNumerator : Nat := 95089910
def gammaDenominator : Nat := 10000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim1024.cycleBound1024 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim1024.spaceBound1024 = spaceBound :=
  Nat.eq_of_beq_eq_true (by decide)

/-- Wave-14 Option-2B M2-DFIN169 + M3 Zero-`heap2` In-Place Dual-Compressed `D+P` BKZ (`b_2 = 125`, `m ≤ 47`, `tInner = 25`, `T1 c = 70` `blkW8Stubs`, `K = 260` CE `167..169`; 4-bin `W14DPTop169` + `W6CertsBase v8`; pre-tours `52×20 → 96×25 → 125×200` at `W14_EPS_PRE = 1024`, main `D+P` tours `169×45`, 5-sweep shrinking causal cone `[(848,169),(679,169),(510,169),(341,169),(172,169)]`, closing `d = 169` at `W14_EPS_172 = 44000`; Mode B inversion-free dual-to-primal compression + Sorting-GCD `DualEuclid` + zero-`heap2` in-place nested solver + `W13PLZDualPrimal` + `W14OuterSched`, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 1024 (`gamma = 95089910/10000 = 9,508.9910`, `W ≈ 99.05%` of `2^256`, `S = 2378474527464` bits ≈ `276.89 GiB`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim1024.cert_w6_dim1024

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
