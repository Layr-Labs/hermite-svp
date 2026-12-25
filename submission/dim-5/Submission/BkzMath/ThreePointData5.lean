import Submission.BkzMath.ThreePointData5Def

/-!
# Modular Kernel-Verified Three-Point Lattice-Packing SDP Proof for `d = 5`

Proves `threePtBound_5` (`γ_5² ≤ 1560509/1000000`, `γ_5 ≤ 1.249204`) via
`ThreePointCert.threePointCert_sound_modular` using 10 independent kernel `decide`
checks (zero `native_decide`, zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ThreePointData5

open HermiteSVP.Bkz.ThreePointCert

private theorem hmeta_5 : checkThreePtMeta cert_5 1560509 1000000 = true := by decide
private theorem hP_5 : poly3Eq (buildRotLagPoly3 cert_5.d false cert_5.groups) P5 = true := by decide
private theorem hQ_5 : poly3Eq (buildRotLagPoly3 cert_5.d true cert_5.groups) Q5 = true := by decide
private theorem hdd1_5 : checkDiagDomFastI bmons6.length cert_5.Ms1 cert_5.Vs1 = true := by decide
private theorem hdd3_5 : checkDiagDomFastI bmons6.length cert_5.Ms3 cert_5.Vs3 = true := by decide
private theorem hdd8_5 : checkDiagDomFastI bmons6.length cert_5.Ms8 cert_5.Vs8 = true := by decide
private theorem hdd9_5 : checkDiagDomFastI bmons6.length cert_5.Ms9 cert_5.Vs9 = true := by decide
private theorem hpr_5 : checkThreePtPrimal cert_5 P5 = true := by decide
private theorem hdu_5 : checkThreePtDual cert_5 Q5 = true := by decide
private theorem h1d_5 : checkThreePt1D cert_5 P5 Q5 1560509 1000000 = true := by decide

theorem threePtBound_5
    (R : _root_.Matrix (Fin 5) (Fin 5) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 5, 0 < R i i) :
    ∃ v : Fin 5 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 5, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((1560509 : ℝ) / (1000000 : ℝ)) * (∏ i : Fin 5, R i i ^ 2) ^ ((1 : ℝ) / (5 : ℝ)) :=
  threePointCert_sound_modular cert_5 P5 Q5 1560509 1000000
    hmeta_5 hP_5 hQ_5 hdd1_5 hdd3_5 hdd8_5 hdd9_5 hpr_5 hdu_5 h1d_5 R hupper hdiag

#print axioms threePtBound_5

end HermiteSVP.Bkz.ThreePointData5
