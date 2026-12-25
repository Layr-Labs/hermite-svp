import Submission.BkzMath.ThreePointData6Def

/-!
# Modular Kernel-Verified Three-Point Lattice-Packing SDP Proof for `d = 6`

Proves `threePtBound_6` (`γ_6² ≤ 1705341/1000000`, `γ_6 ≤ 1.305888`) via
`ThreePointCert.threePointCert_sound_modular` using 10 independent kernel `decide`
checks (strictly `[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ThreePointData6

open HermiteSVP.Bkz.ThreePointCert

private theorem hmeta_6 : checkThreePtMeta cert_6 1705341 1000000 = true := by decide
private theorem hP_6 : poly3Eq (buildRotLagPoly3 cert_6.d false cert_6.groups) P6 = true := by decide
private theorem hQ_6 : poly3Eq (buildRotLagPoly3 cert_6.d true cert_6.groups) Q6 = true := by decide
private theorem hdd1_6 : checkDiagDomFastI bmons6.length cert_6.Ms1 cert_6.Vs1 = true := by decide
private theorem hdd3_6 : checkDiagDomFastI bmons6.length cert_6.Ms3 cert_6.Vs3 = true := by decide
private theorem hdd8_6 : checkDiagDomFastI bmons6.length cert_6.Ms8 cert_6.Vs8 = true := by decide
private theorem hdd9_6 : checkDiagDomFastI bmons6.length cert_6.Ms9 cert_6.Vs9 = true := by decide
private theorem hpr_6 : checkThreePtPrimal cert_6 P6 = true := by decide
private theorem hdu_6 : checkThreePtDual cert_6 Q6 = true := by decide
private theorem h1d_6 : checkThreePt1D cert_6 P6 Q6 1705341 1000000 = true := by decide

theorem threePtBound_6
    (R : _root_.Matrix (Fin 6) (Fin 6) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 6, 0 < R i i) :
    ∃ v : Fin 6 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 6, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((1705341 : ℝ) / (1000000 : ℝ)) * (∏ i : Fin 6, R i i ^ 2) ^ ((1 : ℝ) / (6 : ℝ)) :=
  threePointCert_sound_modular cert_6 P6 Q6 1705341 1000000
    hmeta_6 hP_6 hQ_6 hdd1_6 hdd3_6 hdd8_6 hdd9_6 hpr_6 hdu_6 h1d_6 R hupper hdiag

#print axioms threePtBound_6

end HermiteSVP.Bkz.ThreePointData6
