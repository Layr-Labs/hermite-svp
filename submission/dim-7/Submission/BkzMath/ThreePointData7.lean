import Submission.BkzMath.ThreePointData7Def

/-!
# Modular Kernel-Verified Three-Point Lattice-Packing SDP Proof for `d = 7`

Proves `threePtBound_7` (`γ_7² ≤ 1856766/1000000`, `γ_7 ≤ 1.362633`) via
`ThreePointCert.threePointCert_sound_modular` using 10 independent kernel `decide`
checks (strictly `[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ThreePointData7

open HermiteSVP.Bkz.ThreePointCert

private theorem hmeta_7 : checkThreePtMeta cert_7 1856766 1000000 = true := by decide
private theorem hP_7 : poly3Eq (buildRotLagPoly3 cert_7.d false cert_7.groups) P7 = true := by decide
private theorem hQ_7 : poly3Eq (buildRotLagPoly3 cert_7.d true cert_7.groups) Q7 = true := by decide
private theorem hdd1_7 : checkDiagDomFastI bmons6.length cert_7.Ms1 cert_7.Vs1 = true := by decide
private theorem hdd3_7 : checkDiagDomFastI bmons6.length cert_7.Ms3 cert_7.Vs3 = true := by decide
private theorem hdd8_7 : checkDiagDomFastI bmons6.length cert_7.Ms8 cert_7.Vs8 = true := by decide
private theorem hdd9_7 : checkDiagDomFastI bmons6.length cert_7.Ms9 cert_7.Vs9 = true := by decide
private theorem hpr_7 : checkThreePtPrimal cert_7 P7 = true := by decide
private theorem hdu_7 : checkThreePtDual cert_7 Q7 = true := by decide
private theorem h1d_7 : checkThreePt1D cert_7 P7 Q7 1856766 1000000 = true := by decide

theorem threePtBound_7
    (R : _root_.Matrix (Fin 7) (Fin 7) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 7, 0 < R i i) :
    ∃ v : Fin 7 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 7, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((1856766 : ℝ) / (1000000 : ℝ)) * (∏ i : Fin 7, R i i ^ 2) ^ ((1 : ℝ) / (7 : ℝ)) :=
  threePointCert_sound_modular cert_7 P7 Q7 1856766 1000000
    hmeta_7 hP_7 hQ_7 hdd1_7 hdd3_7 hdd8_7 hdd9_7 hpr_7 hdu_7 h1d_7 R hupper hdiag

#print axioms threePtBound_7

end HermiteSVP.Bkz.ThreePointData7
