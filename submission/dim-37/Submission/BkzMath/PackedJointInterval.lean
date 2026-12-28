import Submission.BkzMath.PackedInterval
import Submission.BkzMath.ZubrilinaJointCert

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.Bkz.PackedJointInterval
open HermiteSVP.Bkz.ZubrilinaJointCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.PackedInterval

private theorem pair_eq (lo hi den : Nat) : ∀ p : List Int,
    ZubrilinaCert.polyMobiusIntervalPair lo hi den p = polyMobiusIntervalPair lo hi den p
  | [] => rfl
  | [c] => rfl
  | c :: c' :: rest => by
    simp only [ZubrilinaCert.polyMobiusIntervalPair, polyMobiusIntervalPair,
      pair_eq lo hi den (c' :: rest)]

/-- Verify the exact Möbius coefficient list using the radix identity, then check
its nonnegativity and the independent exponential inequality. -/
def packedJointBinCheck (c : ZubCertI) (P : List Int) (b : Nat) (q : List Int) : Bool :=
  let tDen := c.tau0Den * c.eDen
  let lo := c.tau0Num * c.eNums.getD b 0
  let hi := c.tau0Num * c.eNums.getD (b + 1) 0
  let gamNum := c.gamNums.getD b 0
  let rNum := c.rNums.getD b 0
  let w := c.wBins.getD b ⟨0, [], [], []⟩
  let (eN, eD) := expSeriesNumDen lo (2 * tDen * c.expSplit) c.expTerms
  packedCheck (binPolyI P lo tDen gamNum c.gamDen) q lo hi tDen &&
    checkSosSlimI q w &&
    decide (gamNum * c.rDen * eD ^ c.expSplit ≤ rNum * c.gamDen * eN ^ c.expSplit)

theorem packedJointBinCheck_sound (c : ZubCertI) (P : List Int) (b : Nat) (q : List Int)
    (h : packedJointBinCheck c P b q = true) : checkZubBinI c P b = true := by
  unfold packedJointBinCheck at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hp, hs⟩, he⟩
  have hq := packedCheck_sound _ _ _ _ _ hp
  unfold checkZubBinI
  simp only []
  unfold ZubrilinaCert.polyMobiusIntervalI at hq
  rw [pair_eq] at hq
  change polyMobiusIntervalI _ _ _ _ = q at hq
  rw [hq, hs, he]
  rfl

end HermiteSVP.Bkz.PackedJointInterval
