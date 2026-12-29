import Submission.BKZInitialEnvelope
import Submission.BKZDriverSchedule
namespace HermiteSVP.Gen
open HermiteSVP.FP
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

def bkzHalfLog (q : Nat) : Nat :=
  [0,2,47,67,84,100,115,128,140,151,162,172,181,190,199,207,214,222,229,236,242,248,255,260,266,271,277,282,287,292,297,301,306].getD q 0

theorem bkz_halfLog_spec {q : Nat} (hq : 2≤q) (h24 : q≤32) :
    Real.log ((101/100:ℝ)*((gammaMilli q:ℝ)/1000))*128/Real.log 2 ≤ bkzHalfLog q := by
  have hn : 0<101*gammaMilli q := by interval_cases q <;> decide
  have hp : (101*gammaMilli q)^256 ≤ 100000^256*2^(2*bkzHalfLog q) := by
    interval_cases q <;> decide
  have h := rankLog_const_bound (M := 100000) hn (by decide) hp
  push_cast at h
  have he : (101/100:ℝ)*((gammaMilli q:ℝ)/1000) = (101*(gammaMilli q:ℝ))/100000 := by ring
  rw [he]
  exact h

def bkInitial (l j : Nat) : Nat := bkzCdiv (55*j*(l-j)) 2

def bkTour (l beta : Nat) (R : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => if j+1<l then
      let q := min beta (l-j)
      bkzCdiv ((q-1)*bkTour l beta R j + R (j+q)) q + bkzHalfLog q
    else 0

def bkProfile (l beta : Nat) : Nat → Nat → Nat
  | 0 => bkInitial l
  | t+1 => fun j => min (bkInitial l j) (bkTour l beta (bkProfile l beta t) j)

def bkRankProfile (l : Nat) : Nat → Nat :=
  bkProfile l (bkBeta l) (if l<5 then 0 else bkTours l)

def bkAxisMilli (l : Nat) : Nat :=
  [0,1000,1164,1347,1568,1766,1984,2211,2464,2716,2938,3161,3392,
   3619,3873,4121,4363,4630,4888,5160,5673,6339,6875,7396,7979,8584,9235,9935,10689,11531,12439,13455,14593].getD l 0

theorem bk_axis_check {l : Nat} (hl : 1≤l) (h24 : l≤32) :
    1000^256 * 2^(bkRankProfile l 1+bkRankProfile l (l-1)) ≤ (bkAxisMilli l)^256 := by
  interval_cases l <;> decide

theorem bk_axis_bound {k l : Nat} {B : Fin k → Fin k → Int}
    (hl : 1≤l) (h24 : l≤32) (hlk : l≤k) (hd : (Matrix.of B).det ≠ 0)
    (hR : ∀ j≤l, rankLog B l j ≤ bkRankProfile l j) :
    Real.sqrt ((gsSqQ B 0 (by omega):ℝ)/(gsSqQ B (l-1) (by omega):ℝ)) ≤ (bkAxisMilli l:ℝ)/1000 := by
  apply rankLog_outward_axis (e := bkRankProfile l 1+bkRankProfile l (l-1))
  · exact div_pos (by exact_mod_cast (bStar_props B hd 0 (by omega)).2.1)
      (by exact_mod_cast (bStar_props B hd (l-1) (by omega)).2.1)
  · interval_cases l <;> decide
  · rw [rankLog_radius hl hlk hd,Nat.cast_add]
    exact add_le_add (hR 1 (by omega)) (hR (l-1) (by omega))
  · exact bk_axis_check hl h24

/-- The mathematical invariant for the actual left-to-right block schedule.
At start of block a, the old-tour bound is required only from its right
endpoint onward. The next endpoint is never smaller. -/
theorem bk_tour_block_envelope {k l a beta : Nat} {B E : Fin k → Fin k → Int}
    (R : Nat → Nat) (hl : l≤k) (ha : a+1<l) (hb : 2≤beta)
    (hd : (Matrix.of B).det ≠ 0) (he : (Matrix.of E).det ≠ 0)
    (hvol : volSq E l = volSq B l)
    (hleft : ∀ j≤a, volSq E j ≤ volSq B j)
    (hright : ∀ j, a+min beta (l-a)≤j → j≤l → volSq E j ≤ volSq B j)
    (hR : ∀ j, a+min beta (l-a)≤j → j≤l → rankLog B l j ≤ R j)
    (hV : ∀ j≤a, rankLog B l j ≤ bkTour l beta R j)
    (hstep : let q := min beta (l-a)
      volSq E (a+1) ≤ volSq B a*((101/100:ℝ)*((gammaMilli q:ℝ)/1000))*
        (volSq B (a+q)/volSq B a)^((1:ℝ)/q))
    (h24 : l≤32) :
    (∀ j≤a+1, rankLog E l j ≤ bkTour l beta R j) ∧
    (∀ j, a+1+min beta (l-(a+1))≤j → j≤l → rankLog E l j ≤ R j) := by
  let q := min beta (l-a)
  have hq : 2≤q := by dsimp [q]; omega
  have hql : a+q≤l := by dsimp [q]; omega
  have hq24 : q≤32 := by omega
  have hgamma : 0<gammaMilli q := by interval_cases q <;> decide
  have hc : (0:ℝ)<(101/100:ℝ)*((gammaMilli q:ℝ)/1000) := by positivity
  have hrec : bkTour l beta R (a+1) =
      bkzCdiv ((q-1)*bkTour l beta R a+R (a+q)) q+bkzHalfLog q := by
    simp [bkTour,ha,q]
  obtain ⟨hl',hr'⟩ := rankLog_tour_step (U := R) (V := bkTour l beta R)
    hl hq hql hd he hvol hleft hright hR hV hc hstep (bkz_halfLog_spec hq hq24) hrec
  exact ⟨hl',fun j hj hjl => hr' j (by dsimp [q]; omega) hjl⟩

#print axioms bk_tour_block_envelope
#print axioms bkz_halfLog_spec
#print axioms bk_axis_check
#print axioms bk_axis_bound
end HermiteSVP.Gen
