import Submission.BkzMath.HybridData7Def

/-!
# Modular Kernel-Verified `HybridTrunc3Pt` (`d₃ = 6`) Proof for `d = 7`

Proves `hybridBound_7` (`γ_7² ≤ 1832798/1000000`, `γ_7 ≤ 1.353809`) via
`HybridTrunc3PtCert.hybridCert_sound_modular` using independent kernel `decide` checks
(zero `native_decide`, zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`),
plus `ceBound_6` (`γ_6² ≤ 1731930/1000000`) for prefix monotonicity.
-/

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 128000000

namespace HermiteSVP.Bkz.HybridData7

open HermiteSVP.Bkz.CohnElkiesCert
open HermiteSVP.Bkz.ThreePointCert
open HermiteSVP.Bkz.HybridTrunc3PtCert
open HermiteSVP.Bkz.HybridData7Def

private theorem hmeta_7 : checkHybridMeta cert_7 1832798 1000000 = true := by decide
private theorem hP3_7 : poly3Eq (buildHybridP3I cert_7.d cert_7.aVecs) P3_7 = true := by decide
private theorem hdd1_7 : checkDiagDomFastI (bmonsHyb cert_7.d3).length cert_7.Ms1 cert_7.Vs1 = true := by decide
private theorem hdd2_7 : (if cert_7.hasS2Gram then checkDiagDomFastI (bmonsHyb (cert_7.d3 - 1)).length cert_7.Ms2 cert_7.Vs2 else true) = true := by decide
private theorem hsos3_7 : checkHybridSos3 cert_7 P3_7 = true := by decide
private theorem hxmx_7 : checkHybridXmx cert_7 = true := by decide
private theorem h2pt_7 : checkHybrid2Pt cert_7 = true := by decide
private theorem hbins0_7 : checkHybridBinsRange cert_7 0 6 = true := by decide
private theorem hbins1_7 : checkHybridBinsRange cert_7 6 6 = true := by decide
private theorem hbins2_7 : checkHybridBinsRange cert_7 12 6 = true := by decide
private theorem hbins3_7 : checkHybridBinsRange cert_7 18 6 = true := by decide
private theorem hcePrev_7 : checkCeCertI ceCert_6 1731930 1000000 = true := by decide

private theorem hbins_all_7 : ∀ b : Nat, b < cert_7.gamNums.length →
    checkHybridBin cert_7 (buildLaguerreComb cert_7.d false cert_7.a)
      (polyScaleArgDenomI (buildP3X0I cert_7.aVecs) cert_7.tau0Num cert_7.tau0Den (2 * cert_7.d3 - 1))
      (polyScaleArgDenomI (buildP3DiagI cert_7.d false cert_7.aVecs) cert_7.tau0Num cert_7.tau0Den (2 * cert_7.d3 - 1))
      b = true := by
  intro b hb
  have hbM : b < 24 := hb
  by_cases h0 : b < 6
  · exact checkHybridBinsRange_sound cert_7 0 6 hbins0_7 b (by omega) h0
  by_cases h1 : b < 12
  · exact checkHybridBinsRange_sound cert_7 6 6 hbins1_7 b (by omega) h1
  by_cases h2 : b < 18
  · exact checkHybridBinsRange_sound cert_7 12 6 hbins2_7 b (by omega) h2
  · exact checkHybridBinsRange_sound cert_7 18 6 hbins3_7 b (by omega) (by omega)

theorem hybridBound_7
    (R : _root_.Matrix (Fin 7) (Fin 7) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 7, 0 < R i i) :
    ∃ v : Fin 7 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 7, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((1832798 : ℝ) / (1000000 : ℝ)) * (∏ i : Fin 7, R i i ^ 2) ^ ((1 : ℝ) / (7 : ℝ)) :=
  hybridCert_sound_modular cert_7 P3_7 1832798 1000000
    hmeta_7 hP3_7 hdd1_7 hdd2_7 hsos3_7 hxmx_7 h2pt_7 hbins_all_7 R hupper hdiag

theorem ceBound_6
    (R : _root_.Matrix (Fin 6) (Fin 6) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 6, 0 < R i i) :
    ∃ v : Fin 6 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 6, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((1731930 : ℝ) / (1000000 : ℝ)) * (∏ i : Fin 6, R i i ^ 2) ^ ((1 : ℝ) / (6 : ℝ)) :=
  checkCeCertI_sound ceCert_6 1731930 1000000 hcePrev_7 R hupper hdiag

#print axioms hybridBound_7
#print axioms ceBound_6

end HermiteSVP.Bkz.HybridData7
