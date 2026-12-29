import Submission.W6.W6AnalyticBox
import Submission.W6.W6SparseObj

/-!
# Analytic Box + Sparse Objective Batch Verifier (`W6AnBoxSparse`)

Combines `W6AnalyticBox.computeAnBoxBias32` (pure-`Nat` `O(s)` 6-stage analytic box, ZERO LP
dual box proofs) with `W6SparseObj.gsSplitUKCheck` and `W6SparseObj.checkSparseObjList`
(direct `O(|terms|)` sparse-term objective verification).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 8000000

namespace HermiteSVP.W6.AnBoxSparse

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.AnalyticBox HermiteSVP.W6.SparseObj

/-- Verify one bucket `(t0Q24, t1Opt)` by computing the analytic `BIAS32`-shifted box and
checking every `(jStart, SparseObjCert)` in `objs` directly against it. -/
def checkAnBoxSparse (s b_prev uVal : Nat) (t0Q24 : Int) (t1Opt : Option Int)
    (objs : List (Nat × SparseObjCert)) : Bool :=
  match computeAnBoxBias32 s b_prev t0Q24 t1Opt uVal with
  | (false, _, _) => false
  | (true, zLoB, zHiB) => checkSparseObjList s (Nat.sub s b_prev) uVal t0Q24 t1Opt zLoB zHiB objs

/-- Verify `gsSplitUKCheck` once for `(s, b_prev, k, uVal)`, then verify every bucket in `items`. -/
def checkAnBoxSparseBatch (s b_prev k uVal : Nat)
    (items : List (Int × Option Int × List (Nat × SparseObjCert))) : Bool :=
  gsSplitUKCheck s b_prev (Nat.sub s b_prev) k uVal &&
  items.all fun it => checkAnBoxSparse s b_prev uVal it.1 it.2.1 it.2.2

/-- Soundness-ready per-bucket predicate combining the `gsSplitUKCheck` upper bound on `uVal`
and the `checkAnBoxSparse` certificate check. -/
def AnBoxSparseOk (s b_prev k uVal : Nat) (t0Q24 : Int) (t1Opt : Option Int)
    (objs : List (Nat × SparseObjCert)) : Prop :=
  gsSplitUKCheck s b_prev (Nat.sub s b_prev) k uVal = true ∧
  checkAnBoxSparse s b_prev uVal t0Q24 t1Opt objs = true

theorem checkAnBoxSparseBatch_mem {s b_prev k uVal : Nat}
    {items : List (Int × Option Int × List (Nat × SparseObjCert))}
    {t0Q24 : Int} {t1Opt : Option Int} {objs : List (Nat × SparseObjCert)}
    (hbatch : checkAnBoxSparseBatch s b_prev k uVal items = true)
    (hmem : (t0Q24, t1Opt, objs) ∈ items) :
    AnBoxSparseOk s b_prev k uVal t0Q24 t1Opt objs := by
  unfold checkAnBoxSparseBatch at hbatch
  simp only [Bool.and_eq_true] at hbatch
  exact ⟨hbatch.1, List.all_eq_true.mp hbatch.2 (t0Q24, t1Opt, objs) hmem⟩

theorem checkAnBoxSparse_sound {s b_prev k uVal jStart : Nat}
    {t0Q24 : Int} {t1Opt : Option Int}
    {objs : List (Nat × SparseObjCert)} {obj : SparseObjCert}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hbne : b_prev ≠ 2) (hk : k ≤ 25)
    (hyp : W6BlockHyp s b_prev (s - b_prev) false t0Q24 t1Opt 25 z)
    (hok : AnBoxSparseOk s b_prev k uVal t0Q24 t1Opt objs)
    (hmem : (jStart, obj) ∈ objs)
    (hlgsLo : (obj.lgsRLoQ24 : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ (obj.lgsRHiQ24 : ℝ) / (D24 : ℝ)) :
    (obj.cInt : ℝ) +
      ∑ u ∈ Finset.Ico jStart s,
        Real.log (theta3 ((obj.cInt : ℝ) * Real.exp (-(lgsR - z u)))) ≤
      (obj.boundQ24 : ℝ) / (D24 : ℝ) := by
  have hu : (gsIterUQ24 s b_prev 25).getD (s - b_prev) 0 ≤ uVal :=
    gsSplitUKCheck_sound hk hok.1
  have hchk := hok.2
  unfold checkAnBoxSparse at hchk
  cases hbox : computeAnBoxBias32 s b_prev t0Q24 t1Opt uVal with
  | mk okBox rest =>
  rcases rest with ⟨zLoB, zHiB⟩
  rw [hbox] at hchk
  cases okBox with
  | false => simp at hchk
  | true =>
    dsimp only at hchk
    have hbox_all := computeAnBoxBias32_sound hyp hbne hu (by rw [hbox])
    rw [hbox] at hbox_all
    dsimp only at hbox_all
    exact checkSparseObjList_sound hbne hyp hu hbox_all.2.2 hchk hmem hlgsLo hlgsHi

#print axioms checkAnBoxSparse_sound

end HermiteSVP.W6.AnBoxSparse
