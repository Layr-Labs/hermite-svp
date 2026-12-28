import Submission.BkzMath.PackedInterval
import Submission.BkzMath.ZubrilinaJointCert

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.Bkz.PackedJointInterval
open CohnElkiesCert ZubrilinaJointCert PackedInterval

private theorem intervalPair_eq (lo hi den : Nat) : ∀ p : List Int,
    ZubrilinaCert.polyMobiusIntervalPair lo hi den p =
      ZubrilinaJointCert.polyMobiusIntervalPair lo hi den p
  | [] => rfl
  | [a] => rfl
  | a :: b :: p => by
    simp only [ZubrilinaCert.polyMobiusIntervalPair, ZubrilinaJointCert.polyMobiusIntervalPair,
      intervalPair_eq lo hi den (b :: p)]

private theorem interval_eq (p : List Int) (lo hi den : Nat) :
    ZubrilinaCert.polyMobiusIntervalI p lo hi den =
      ZubrilinaJointCert.polyMobiusIntervalI p lo hi den :=
  congrArg Prod.fst (intervalPair_eq lo hi den p)

def packedJointBinCheck (c : ZubCertI) (P : List Int) (b : Nat) : Bool :=
  let tDen := c.tau0Den * c.eDen
  let lo := c.tau0Num * c.eNums.getD b 0
  let hi := c.tau0Num * c.eNums.getD (b + 1) 0
  let gamNum := c.gamNums.getD b 0
  let rNum := c.rNums.getD b 0
  let w := c.wBins.getD b ⟨0, [], [], [], []⟩
  let q := polyOfNat w.R
  let (eN, eD) := expSeriesNumDen lo (2 * tDen * c.expSplit) c.expTerms
  packedCheck (binPolyI P lo tDen gamNum c.gamDen) q lo hi tDen &&
    checkSosI q w &&
    decide (gamNum * c.rDen * eD ^ c.expSplit ≤ rNum * c.gamDen * eN ^ c.expSplit)

theorem packedJointBinCheck_sound (c : ZubCertI) (P : List Int) (b : Nat)
    (h : packedJointBinCheck c P b = true) : checkZubBinI c P b = true := by
  unfold packedJointBinCheck at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hp, hs⟩, he⟩
  have hq := packedCheck_sound _ _ _ _ _ hp
  rw [interval_eq] at hq
  unfold checkZubBinI
  simp only []
  rw [hq, hs, he]
  rfl

#print axioms packedJointBinCheck_sound
end HermiteSVP.Bkz.PackedJointInterval
