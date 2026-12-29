import Submission.BKZProjectedHermite
import Submission.BKZBlockQuality

/-! Composition of the projected Hermite bound with the actual fixed-point
oracle's 1.01 factor. This is the geometric inequality needed for a tour. -/
namespace HermiteSVP.Gen
open scoped BigOperators Classical
open HermiteSVP.FP
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem oracle_hermite {k l a q : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D x : Nat → Int} (hk : k ≤ 24) (hq : 2 ≤ q) (haq : a+q ≤ k) (hp : a+q ≤ l)
    (inv : FPCholeskyInv B MU D l FP_P fpParams32.alpha)
    (hgs : ∀ r (hr : r < k), gsSqQ B r hr ≤ fpParams32.M_sq_0)
    (htree : fpRho FP_P MU D a q x < fpRem0 (D a))
    (hmin : ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) → fpRho FP_P MU D a q y < fpRem0 (D a) →
       fpRho FP_P MU D a q x ≤ fpRho FP_P MU D a q y) :
    let accept := 1000*fpRho FP_P MU D a q x < 999*D a
    ((if accept then fpProjQForm B a q haq x else gsSqQ B a (by omega)) : ℝ) ≤
      (101/100 : ℝ) * ((gammaMilli q : ℝ)/1000) *
        (∏ i : Fin q, blockDiag B a q haq i) ^ ((1 : ℝ)/q) := by
  dsimp only
  obtain ⟨y,hyn,hy⟩ := projected_hermite inv.hdet a q (by omega) haq
  have h := (proj_threshold_sound (by omega : k ≤ 32) (by omega : 1 ≤ q) haq hp inv hgs htree hmin).2 y hyn
  have hR := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hR
  have hγ := block_blichfeldt_bound hq (by omega : q ≤ 24)
  have hp0 : 0 ≤ (∏ i : Fin q, blockDiag B a q haq i) := by
    refine Finset.prod_nonneg fun i _ => ?_
    unfold blockDiag
    exact Rat.cast_nonneg.mpr (bStar_props B inv.hdet (a+i.val) (by omega)).2.1.le
  have hY := hy.trans (mul_le_mul_of_nonneg_right hγ (Real.rpow_nonneg hp0 _))
  have hfin := hR.trans (mul_le_mul_of_nonneg_left hY (by norm_num : (0 : ℝ) ≤ 101/100))
  split_ifs at hfin ⊢ <;> simpa [mul_assoc] using hfin

#print axioms oracle_hermite
end HermiteSVP.Gen
