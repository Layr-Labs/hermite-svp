import Submission.BkzMath.PackedInterval
import Submission.BkzMath.ZubrilinaJointCert

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Bkz.PackedJointInterval

open HermiteSVP.Bkz.PackedInterval
open HermiteSVP.Bkz.ZubrilinaJointCert
open HermiteSVP.Bkz.CohnElkiesFast

/-- The radix identity certifies the exact transformed polynomial before the
coefficientwise positivity and truncated exponential checks. -/
def packedJointBinCheck (c : ZubCertI) (P q : List Int) (b : Nat) : Bool :=
  let tDen := c.tau0Den * c.eDen
  let lo := c.tau0Num * c.eNums.getD b 0
  let hi := c.tau0Num * c.eNums.getD (b+1) 0
  let gamNum := c.gamNums.getD b 0
  let rNum := c.rNums.getD b 0
  let w := c.wBins.getD b ⟨0, [], [], []⟩
  let (eN, eD) := expSeriesNumDen lo (2*tDen*c.expSplit) c.expTerms
  packedCheck (binPolyI P lo tDen gamNum c.gamDen) q lo hi tDen &&
    checkSosSlimI q w &&
    decide (gamNum*c.rDen*eD^c.expSplit ≤ rNum*c.gamDen*eN^c.expSplit)

theorem packedJointBinCheck_sound (c : ZubCertI) (P q : List Int) (b : Nat)
    (h : packedJointBinCheck c P q b = true) : checkZubBinI c P b = true := by
  unfold packedJointBinCheck at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hp, hs⟩, he⟩
  have hq := packedCheck_sound _ _ _ _ _ hp
  unfold checkZubBinI
  simp only []
  rw [hq, hs, he]
  rfl

#print axioms packedJointBinCheck_sound
end HermiteSVP.Bkz.PackedJointInterval
