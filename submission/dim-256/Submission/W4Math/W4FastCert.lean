import Submission.W4Math.W4CleanD

/-!
# Fast `O(|terms|)` Kernel-Verified Wave-4 Certificate Engine (`Submission/W4Math/W4FastCert.lean`)

1000× faster Lean 4 kernel (`rfl`) verifier for Wave-4 Clean-`d` certificates (`dim-256..1024`),
eliminating ALL `Array` indexing, ALL `buildCleanDConstraints` list construction, and ALL `O(m²)` loops:
1. `W4FastTerm`: inline Clean-`d` constraint with `O(1)` `Nat`-arithmetic validity check (`valid`).
2. `Ev` + `insEv` + `checkZeroJump`: `O(|terms|)` jump-scan Farkas verifier for sparse/coordinate
   targets (`CoordBoundCert` & `FastShortPrefixCert`) — independent of `m`!
3. `checkWeightsScan`: `O(m)` lockstep `List` Farkas verifier for dense `w : List Int` (`FastDlCert`,
   `FastDxCert`) with ZERO `Nat.succ` unpacking and ZERO `Array.getD`.
4. `FastLStep` / `FastUStep`: sparse `L`/`U` anchors with `O(1)` LLL step propagation between anchors.
5. `W4FastShortCert` & `W4FastPrefixCert`: compact, `k`-independent (`m ≤ k`) certificate bundles.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

namespace HermiteSVP.W4.FastCert

open scoped BigOperators
open HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.W3MathBridge HermiteSVP.Bkz.W3Coroutine
open HermiteSVP.W4.BabaiSoundness HermiteSVP.W4.FarkasVerifier
open HermiteSVP.W4.PolyBridge HermiteSVP.W4.StrassenVerifier HermiteSVP.W4.StrassenCertCheck
open HermiteSVP.W4.CleanD

/-! ## Section 1: `O(1)` Inline Clean-`d` Terms & Soundness -/

/-- Inline Clean-`d` dual term `(constraint, multiplier)` — ZERO `Array W4Constraint` lookups! -/
inductive W4FastTerm where
  | lll    (j mult : Nat)
  | pref   (r mult : Nat)
  | primal (i L mult : Nat)
  | dual   (j L mult : Nat)
  | d0     (mult : Nat)
  deriving Repr

/-- `O(1)` Clean-`d` primal-block validity: either an outer primal block (`i % β = 0`), or an
interior primal subblock of a full dual block (`(q+1)*β + 1 ≤ m`, `base + b1 < stop`). -/
def isValidPrimal (m β b1 i L : Nat) : Bool :=
  Nat.ble 2 L && Nat.ble L β && Nat.ble L 96 && Nat.ble (i + L) m &&
  (Nat.beq (i % β) 0 ||
    (Nat.ble 1 i &&
      let q := (i - 1) / β
      let base := q * β + 1
      let stop := (q + 1) * β + 1
      let u := stop - 1 - i
      let hi := stop - (if Nat.ble u b1 then 1 else b1)
      Nat.ble stop m && Nat.ble (base + b1 + 1) stop &&
        Nat.ble 2 u && Nat.ble (u + 1) (stop - base) && Nat.ble (i + L) hi))

/-- `O(1)` Clean-`d` dual-block validity: either an outer dual block ending at `stop = (q+1)*β + 1`,
or the mid-dual block ending at `hiD = stop - b1 + 1`. -/
def isValidDual (m β b1 j L : Nat) : Bool :=
  Nat.ble 2 L && Nat.ble L β && Nat.ble L 96 && Nat.ble L (j + 1) && Nat.ble (j + 1) m &&
  ((Nat.beq (j % β) 0 && Nat.ble β j) ||
    (let q1 := (j + b1 - 1) / β
     let q := q1 - 1
     let base := q * β + 1
     let stop := (q + 1) * β + 1
     let d1 := 2 * b1 - 1
     let d2 := stop - base
     let lo := stop - (if Nat.ble d1 d2 then d1 else d2)
     let hiD := stop - b1 + 1
     Nat.ble 1 q1 && Nat.ble stop m && Nat.ble (base + b1 + 1) stop &&
       Nat.beq (j + 1) hiD && Nat.ble (lo + 2) hiD && Nat.ble (hiD - lo) 96 &&
       Nat.ble lo (hiD - L)))

def W4FastTerm.valid (m β b1 : Nat) (allowPref : Bool) : W4FastTerm → Bool
  | .lll j _      => Nat.ble (j + 2) m
  | .pref r _     => allowPref && Nat.ble 1 r && Nat.ble (r + 1) m
  | .primal i L _ => isValidPrimal m β b1 i L
  | .dual j L _   => isValidDual m β b1 j L
  | .d0 _         => allowPref

def W4FastTerm.toConstraint (prefixSlackRhs d0Rhs : Int) : W4FastTerm → W4Constraint
  | .lll j _      => .lllStep j W4_LLL_RHS
  | .pref r _     => .prefixLBSlack r prefixSlackRhs
  | .primal i L _ => .primalBlk i L (w4BlockRhs L)
  | .dual j L _   => .dualBlk j L (w4BlockRhs L)
  | .d0 _         => .d0Lower d0Rhs

def W4FastTerm.mult : W4FastTerm → Nat
  | .lll _ y      => y
  | .pref _ y     => y
  | .primal _ _ y => y
  | .dual _ _ y   => y
  | .d0 y         => y

/-- 2-level hierarchical 8-way `Nat.ble` BST for `w4BlockRhs L` (`2 ≤ L ≤ 96`, ~16 AST nodes/call!). -/
private def w4BlockRhsFastB0 (L : Nat) : Int := (if Nat.ble 4 L then (if Nat.ble 6 L then (if Nat.ble 7 L then (Int.ofNat 74515532) else (Int.ofNat 56236884)) else (if Nat.ble 5 L then (Int.ofNat 39864140) else (Int.ofNat 25645784))) else (if Nat.ble 2 L then (if Nat.ble 3 L then (Int.ofNat 13944783) else (Int.ofNat 5247318)) else (if Nat.ble 1 L then (Int.ofNat 0) else (Int.ofNat 0))))
private def w4BlockRhsFastB1 (L : Nat) : Int := (if Nat.ble 12 L then (if Nat.ble 14 L then (if Nat.ble 15 L then (Int.ofNat 270772650) else (Int.ofNat 242303712)) else (if Nat.ble 13 L then (Int.ofNat 214807333) else (Int.ofNat 188352060))) else (if Nat.ble 10 L then (if Nat.ble 11 L then (Int.ofNat 163003258) else (Int.ofNat 138888050)) else (if Nat.ble 9 L then (Int.ofNat 115987752) else (Int.ofNat 94485592))))
private def w4BlockRhsFastB2 (L : Nat) : Int := (if Nat.ble 20 L then (if Nat.ble 22 L then (if Nat.ble 23 L then (Int.ofNat 527667817) else (Int.ofNat 493014192)) else (if Nat.ble 21 L then (Int.ofNat 459013464) else (Int.ofNat 425715320))) else (if Nat.ble 18 L then (if Nat.ble 19 L then (Int.ofNat 393136277) else (Int.ofNat 361517058)) else (if Nat.ble 17 L then (Int.ofNat 330423475) else (Int.ofNat 300160288))))
private def w4BlockRhsFastB3 (L : Nat) : Int := (if Nat.ble 28 L then (if Nat.ble 30 L then (if Nat.ble 31 L then (Int.ofNat 825432350) else (Int.ofNat 786361560)) else (if Nat.ble 29 L then (Int.ofNat 747650537) else (Int.ofNat 710155572))) else (if Nat.ble 26 L then (if Nat.ble 27 L then (Int.ofNat 672499800) else (Int.ofNat 635404926)) else (if Nat.ble 25 L then (Int.ofNat 598891375) else (Int.ofNat 562974048))))
private def w4BlockRhsFastB4 (L : Nat) : Int := (if Nat.ble 36 L then (if Nat.ble 38 L then (if Nat.ble 39 L then (Int.ofNat 1155297936) else (Int.ofNat 1112588054)) else (if Nat.ble 37 L then (Int.ofNat 1070227257) else (Int.ofNat 1028434068))) else (if Nat.ble 34 L then (if Nat.ble 35 L then (Int.ofNat 986947570) else (Int.ofNat 945775382)) else (if Nat.ble 33 L then (Int.ofNat 905185611) else (Int.ofNat 865064448))))
private def w4BlockRhsFastB5 (L : Nat) : Int := (if Nat.ble 44 L then (if Nat.ble 46 L then (if Nat.ble 47 L then (Int.ofNat 1510435992) else (Int.ofNat 1465414548)) else (if Nat.ble 45 L then (Int.ofNat 1420176915) else (Int.ofNat 1374307792))) else (if Nat.ble 42 L then (if Nat.ble 43 L then (Int.ofNat 1330589291) else (Int.ofNat 1285356870)) else (if Nat.ble 41 L then (Int.ofNat 1242649812) else (Int.ofNat 1198004480))))
private def w4BlockRhsFastB6 (L : Nat) : Int := (if Nat.ble 52 L then (if Nat.ble 54 L then (if Nat.ble 55 L then (Int.ofNat 1887922520) else (Int.ofNat 1839365874)) else (if Nat.ble 53 L then (Int.ofNat 1792304816) else (Int.ofNat 1744359812))) else (if Nat.ble 50 L then (if Nat.ble 51 L then (Int.ofNat 1696728945) else (Int.ofNat 1649419300)) else (if Nat.ble 49 L then (Int.ofNat 1604117851) else (Int.ofNat 1558338288))))
private def w4BlockRhsFastB7 (L : Nat) : Int := (if Nat.ble 60 L then (if Nat.ble 62 L then (if Nat.ble 63 L then (Int.ofNat 2285497305) else (Int.ofNat 2234687452)) else (if Nat.ble 61 L then (Int.ofNat 2184145077) else (Int.ofNat 2133871860))) else (if Nat.ble 58 L then (if Nat.ble 59 L then (Int.ofNat 2083873451) else (Int.ofNat 2035364014)) else (if Nat.ble 57 L then (Int.ofNat 1985926113) else (Int.ofNat 1936776856))))
private def w4BlockRhsFastB8 (L : Nat) : Int := (if Nat.ble 68 L then (if Nat.ble 70 L then (if Nat.ble 71 L then (Int.ofNat 2693627607) else (Int.ofNat 2640837920)) else (if Nat.ble 69 L then (Int.ofNat 2589528255) else (Int.ofNat 2537213552))) else (if Nat.ble 66 L then (if Nat.ble 67 L then (Int.ofNat 2485143766) else (Int.ofNat 2434555398)) else (if Nat.ble 65 L then (Int.ofNat 2382980015) else (Int.ofNat 2335343872))))
private def w4BlockRhsFastB9 (L : Nat) : Int := (if Nat.ble 76 L then (if Nat.ble 78 L then (if Nat.ble 79 L then (Int.ofNat 3122831132) else (Int.ofNat 3068258934)) else (if Nat.ble 77 L then (Int.ofNat 3013900967) else (Int.ofNat 2959757528))) else (if Nat.ble 74 L then (if Nat.ble 75 L then (Int.ofNat 2905832625) else (Int.ofNat 2852130348)) else (if Nat.ble 73 L then (Int.ofNat 2799903247) else (Int.ofNat 2746649592))))
private def w4BlockRhsFastB10 (L : Nat) : Int := (if Nat.ble 84 L then (if Nat.ble 86 L then (if Nat.ble 87 L then (Int.ofNat 3556544166) else (Int.ofNat 3501649186)) else (if Nat.ble 85 L then (Int.ofNat 3445666845) else (Int.ofNat 3389879136))) else (if Nat.ble 82 L then (if Nat.ble 83 L then (Int.ofNat 3335565903) else (Int.ofNat 3280175808)) else (if Nat.ble 81 L then (Int.ofNat 3224989890) else (Int.ofNat 3177612560))))
private def w4BlockRhsFastB11 (L : Nat) : Int := (if Nat.ble 92 L then (if Nat.ble 94 L then (if Nat.ble 95 L then (Int.ofNat 4013962040) else (Int.ofNat 3955019544)) else (if Nat.ble 93 L then (Int.ofNat 3897547416) else (Int.ofNat 3840253236))) else (if Nat.ble 90 L then (if Nat.ble 91 L then (Int.ofNat 3785713659) else (Int.ofNat 3727498050)) else (if Nat.ble 89 L then (Int.ofNat 3670752490) else (Int.ofNat 3612911808))))
private def w4BlockRhsFastB12 (L : Nat) : Int := (Int.ofNat 4069203456)
def w4BlockRhsFast (L : Nat) : Int := (if Nat.ble 48 L then (if Nat.ble 72 L then (if Nat.ble 88 L then (if Nat.ble 96 L then w4BlockRhsFastB12 L else w4BlockRhsFastB11 L) else (if Nat.ble 80 L then w4BlockRhsFastB10 L else w4BlockRhsFastB9 L)) else (if Nat.ble 56 L then (if Nat.ble 64 L then w4BlockRhsFastB8 L else w4BlockRhsFastB7 L) else w4BlockRhsFastB6 L)) else (if Nat.ble 24 L then (if Nat.ble 32 L then (if Nat.ble 40 L then w4BlockRhsFastB5 L else w4BlockRhsFastB4 L) else w4BlockRhsFastB3 L) else (if Nat.ble 8 L then (if Nat.ble 16 L then w4BlockRhsFastB2 L else w4BlockRhsFastB1 L) else w4BlockRhsFastB0 L)))
private theorem w4BlockRhsFast_all_eq :
    (List.range 97).all (fun L => Nat.ble L 1 || (w4BlockRhsFast L == w4BlockRhs L)) = true := Eq.refl true

theorem w4BlockRhsFast_eq {L : Nat} (hL2 : 2 ≤ L) (hL96 : L ≤ 96) :
    w4BlockRhsFast L = w4BlockRhs L := by
  have h := List.all_eq_true.mp w4BlockRhsFast_all_eq L (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true] at h
  rcases h with h1 | heq
  · have := Nat.le_of_ble_eq_true h1; omega
  · exact beq_iff_eq.mp heq

def W4FastTerm.rhsInt (prefixSlackRhs d0Rhs : Int) : W4FastTerm → Int
  | .lll _ _      => W4_LLL_RHS
  | .pref _ _     => prefixSlackRhs
  | .primal _ L _ => w4BlockRhsFast L
  | .dual _ L _   => w4BlockRhsFast L
  | .d0 _         => -d0Rhs

theorem W4FastTerm.toConstraint_rhsInt_eq {m β b1 : Nat} {allowPref : Bool}
    {prefixSlackRhs d0Rhs : Int} {t : W4FastTerm} (hv : t.valid m β b1 allowPref = true) :
    (t.toConstraint prefixSlackRhs d0Rhs).rhsInt = t.rhsInt prefixSlackRhs d0Rhs := by
  cases t with
  | lll _ _ | pref _ _ | d0 _ => rfl
  | primal i L _ =>
    unfold W4FastTerm.valid isValidPrimal at hv
    simp only [Bool.and_eq_true] at hv
    exact (w4BlockRhsFast_eq (Nat.le_of_ble_eq_true hv.1.1.1.1) (Nat.le_of_ble_eq_true hv.1.1.2)).symm
  | dual j L _ =>
    unfold W4FastTerm.valid isValidDual at hv
    simp only [Bool.and_eq_true] at hv
    exact (w4BlockRhsFast_eq (Nat.le_of_ble_eq_true hv.1.1.1.1.1) (Nat.le_of_ble_eq_true hv.1.1.1.2)).symm

private theorem dualClean99_congr' {k : Nat} {B : Hex.Matrix Int k k}
    {a₁ a₂ b₁ b₂ : Nat} {hb₁ : b₁ ≤ k} {hb₂ : b₂ ≤ k}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h : DualClean99 B a₁ b₁ hb₁) :
    DualClean99 B a₂ b₂ hb₂ := by
  subst ha; subst hb; exact h

theorem W4FastTerm.valid_sound {k m β b1 : Nat} {B : Hex.Matrix Int k k}
    (hclean : HasW4SlideCleanD B β b1) (hm0 : 0 < m) (hm : m ≤ k)
    {allowPref : Bool} {prefixSlackRhs d0Rhs : Int}
    (hpref : allowPref = true → ∀ r : Nat, (hr : r ≤ m) →
      ((r : ℝ) / (m : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet B m hm : ℝ) -
        Real.log (Hex.GramSchmidt.Int.gramDet B r (by omega) : ℝ) ≤
      (prefixSlackRhs : ℝ) / (W4_SCALE : ℝ))
    (hd0 : allowPref = true → ∃ T : ℝ, 0 < T ∧
      (d0Rhs : ℝ) / (W4_SCALE : ℝ) ≤ 2 * Real.log T ∧
      T ^ 2 * (Hex.GramSchmidt.Int.gramDet B m hm : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ gsoNormR B 0)
    (t : W4FastTerm) (hv : t.valid m β b1 allowPref = true) :
    (t.toConstraint prefixSlackRhs d0Rhs).satisfied (S_NAT : ℝ) (dVec B m hm) := by
  have hscale : (W4_SCALE : ℝ) = (S_NAT : ℝ) := by unfold W4_SCALE S_NAT; norm_num
  rw [← hscale]
  cases t with
  | lll j y =>
    unfold W4FastTerm.valid at hv
    have hj : j + 1 < m := by have := Nat.le_of_ble_eq_true hv; omega
    exact w4_lllStep_satisfied B hclean.ind hclean.lll hm hj
  | pref r y =>
    unfold W4FastTerm.valid at hv
    simp only [Bool.and_eq_true] at hv
    have hr : r ≤ m := by have := Nat.le_of_ble_eq_true hv.2; omega
    exact w4_prefixLBSlack_satisfied B hclean.ind hm hr (hpref hv.1.1 r hr)
  | d0 y =>
    unfold W4FastTerm.valid at hv
    obtain ⟨T, hT, hd0R, hb0⟩ := hd0 hv
    exact w4_d0Lower_satisfied B hclean.ind hm0 hm hT hd0R hb0
  | primal i L y =>
    unfold W4FastTerm.valid isValidPrimal at hv
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hv
    have hL2 : 2 ≤ L := Nat.le_of_ble_eq_true hv.1.1.1.1
    have hLβ : L ≤ β := Nat.le_of_ble_eq_true hv.1.1.1.2
    have hL96 : L ≤ 96 := Nat.le_of_ble_eq_true hv.1.1.2
    have hiL : i + L ≤ m := Nat.le_of_ble_eq_true hv.1.2
    have hβ_pos : 0 < β := by have := hclean.hβ_ge; omega
    rcases hv.2 with hmod | hint
    · have hmod0 : i % β = 0 := Nat.eq_of_beq_eq_true hmod
      set q := i / β
      have hi_eq : q * β = i := by
        have hdm := Nat.div_add_mod i β
        rw [hmod0, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm
      have hq_k : q * β + 1 < k := by omega
      have hpb := hclean.primal_blocks q hq_k
      have hmul : q * β + β = (q + 1) * β := by ring
      have hpc : PrimalClean99 B i (i + L) := by
        rw [← hi_eq]
        exact primalClean99_subblock B (by omega) (by omega) (Nat.min_le_right _ _) hpb
      exact w4_primalBlk_satisfied B hclean.ind hm hL2 hL96 hiL hpc
    · have hi1 : 1 ≤ i := Nat.le_of_ble_eq_true hint.1
      set q := (i - 1) / β
      set base := q * β + 1
      set stop := (q + 1) * β + 1
      set u := stop - 1 - i
      set hi := stop - (if Nat.ble u b1 then 1 else b1)
      have hstop_m : stop ≤ m := Nat.le_of_ble_eq_true hint.2.1.1.1.1
      have hbb : base + b1 < stop := by have := Nat.le_of_ble_eq_true hint.2.1.1.1.2; omega
      have hu2 : 2 ≤ u := Nat.le_of_ble_eq_true hint.2.1.1.2
      have hu_lt : u < stop - base := by have := Nat.le_of_ble_eq_true hint.2.1.2; omega
      have hiL_hi : i + L ≤ hi := Nat.le_of_ble_eq_true hint.2.2
      have hstop_k : stop ≤ k := le_trans hstop_m hm
      have hmin : min ((q + 1) * β + 1) k = stop := Nat.min_eq_left hstop_k
      have hfc := hclean.dual_clean q hstop_k (by rw [hmin]; exact hbb)
      unfold W3FrameClean at hfc
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hmin] at hfc
      have hpu := hfc.2.2 u hu2 (by dsimp only [base] at hu_lt ⊢; exact hu_lt)
      have hdm := Nat.div_add_mod (i - 1) β
      have hmod_lt := Nat.mod_lt (i - 1) hβ_pos
      have hi_ge_base : base ≤ i := by
        dsimp only [base, q]; rw [Nat.mul_comm]; omega
      have hi_lt_stop : i < stop := by
        have hmul : (q + 1) * β = q * β + β := by ring
        dsimp only [stop]; rw [hmul]; dsimp only [q]; rw [Nat.mul_comm]; omega
      have ha_eq : stop - 1 - u = i := by dsimp only [u]; omega
      have hble_eq : (if u ≤ b1 then 1 else b1) = (if Nat.ble u b1 then 1 else b1) := by
        by_cases h : u ≤ b1
        · simp [h, Nat.ble_eq.mpr h]
        · have hf : Nat.ble u b1 = false := by
            cases hb : Nat.ble u b1
            · rfl
            · exact absurd (Nat.le_of_ble_eq_true hb) h
          simp [h, hf]
      rw [ha_eq, hble_eq] at hpu
      have hpc : PrimalClean99 B i (i + L) :=
        primalClean99_subblock B (by omega) hiL_hi (by dsimp only [hi]; omega) hpu
      exact w4_primalBlk_satisfied B hclean.ind hm hL2 hL96 hiL hpc
  | dual j L y =>
    unfold W4FastTerm.valid isValidDual at hv
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hv
    have hL2 : 2 ≤ L := Nat.le_of_ble_eq_true hv.1.1.1.1.1
    have hLβ : L ≤ β := Nat.le_of_ble_eq_true hv.1.1.1.1.2
    have hL96 : L ≤ 96 := Nat.le_of_ble_eq_true hv.1.1.1.2
    have hLj : L ≤ j + 1 := Nat.le_of_ble_eq_true hv.1.1.2
    have hj1 : j + 1 ≤ m := Nat.le_of_ble_eq_true hv.1.2
    have hβ_pos : 0 < β := by have := hclean.hβ_ge; omega
    rcases hv.2 with ⟨hmod, hβj⟩ | hmid
    · have hmod0 : j % β = 0 := Nat.eq_of_beq_eq_true hmod
      have hj_ge : β ≤ j := Nat.le_of_ble_eq_true hβj
      set q1 := j / β
      have hj_eq : q1 * β = j := by
        have hdm := Nat.div_add_mod j β
        rw [hmod0, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm
      have hq1_pos : 1 ≤ q1 := Nat.div_pos hj_ge hβ_pos
      set q := q1 - 1
      have hq_stop : (q + 1) * β + 1 = j + 1 := by
        have : q + 1 = q1 := by omega
        rw [this, hj_eq]
      have hq_k : (q + 1) * β + 1 ≤ k := by omega
      have hdb := hclean.dual_blocks q hq_k
      have hmin : min ((q + 1) * β + 1) k = j + 1 := by rw [hq_stop, Nat.min_eq_left (by omega)]
      have hdb' : DualClean99 B (q * β + 1) (j + 1) (by omega) :=
        dualClean99_congr' rfl hmin hdb
      have hmul : (q + 1) * β = q * β + β := by ring
      have hsub := dualClean99_subblock B hclean.ind (a := q * β + 1) (b := j + 1)
        (a' := j + 1 - L) (by omega) (by omega) (by omega) hdb'
      exact w4_dualBlk_satisfied B hclean.ind hm hL2 hL96 hLj hj1 hsub
    · set q1 := (j + b1 - 1) / β
      set q := q1 - 1
      set base := q * β + 1
      set stop := (q + 1) * β + 1
      set d1 := 2 * b1 - 1
      set d2 := stop - base
      have hmin_ble : (if Nat.ble d1 d2 then d1 else d2) = min d1 d2 := by
        by_cases h : d1 ≤ d2
        · simp [h, Nat.ble_eq.mpr h]
        · have hf : Nat.ble d1 d2 = false := by
            cases hb : Nat.ble d1 d2
            · rfl
            · exact absurd (Nat.le_of_ble_eq_true hb) h
          simp [h, hf, Nat.min_eq_right (le_of_not_ge h)]
      set lo := stop - (if Nat.ble d1 d2 then d1 else d2)
      set hiD := stop - b1 + 1
      have hstop_m : stop ≤ m := Nat.le_of_ble_eq_true hmid.1.1.1.1.1.2
      have hbb : base + b1 < stop := by have := Nat.le_of_ble_eq_true hmid.1.1.1.1.2; omega
      have hj_eq : j + 1 = hiD := Nat.eq_of_beq_eq_true hmid.1.1.1.2
      have hlo2 : lo + 2 ≤ hiD := Nat.le_of_ble_eq_true hmid.1.1.2
      have hlo_le : lo ≤ hiD - L := Nat.le_of_ble_eq_true hmid.2
      have hlo_min : lo = stop - min (2 * b1 - 1) (stop - base) := by dsimp only [lo]; rw [hmin_ble]
      have hstop_k : stop ≤ k := le_trans hstop_m hm
      have hmin : min ((q + 1) * β + 1) k = stop := Nat.min_eq_left hstop_k
      have hfc := hclean.dual_clean q hstop_k (by rw [hmin]; exact hbb)
      unfold W3FrameClean at hfc
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hmin] at hfc
      have hb1_1 := hclean.hb1_pos
      have hmd : DualClean99 B lo hiD (by dsimp only [hiD]; omega) :=
        dualClean99_congr' hlo_min.symm rfl (hfc.2.1 (by dsimp only [stop]; omega))
      have hsub := dualClean99_subblock B hclean.ind (a := lo) (b := hiD) (a' := hiD - L)
        hlo_le (by omega) (by dsimp only [hiD]; omega) hmd
      have hdc : DualClean99 B (j + 1 - L) (j + 1) (by omega) :=
        dualClean99_congr' (by omega) hj_eq.symm hsub
      exact w4_dualBlk_satisfied B hclean.ind hm hL2 hL96 hLj hj1 hdc

/-! ## Section 2: Flat `Ev` Sorted Accumulator & `O(|terms|)` / `O(m)` Jump/Scan Verifiers -/

/-- Single flat event at coordinate `idx`: point deltas `pp - pn` and suffix-diff deltas `dp - dn`. -/
structure Ev where
  idx : Nat
  pp  : Nat
  pn  : Nat
  dp  : Nat
  dn  : Nat

def insEv (idx pp pn dp dn : Nat) : List Ev → List Ev
  | [] => [⟨idx, pp, pn, dp, dn⟩]
  | e :: rest =>
      if Nat.beq idx e.idx then ⟨e.idx, e.pp + pp, e.pn + pn, e.dp + dp, e.dn + dn⟩ :: rest
      else if Nat.ble idx e.idx then ⟨idx, pp, pn, dp, dn⟩ :: e :: rest
      else e :: insEv idx pp pn dp dn rest

def evalEvs {m : Nat} (d : Fin m → ℝ) : List Ev → ℝ
  | [] => 0
  | e :: rest =>
      ((e.pp : ℝ) - (e.pn : ℝ)) * ptVal d e.idx +
      ((e.dp : ℝ) - (e.dn : ℝ)) * rangeSum d e.idx m +
      evalEvs d rest

theorem evalEvs_insEv {m : Nat} (d : Fin m → ℝ) (idx pp pn dp dn : Nat) (evs : List Ev) :
    evalEvs d (insEv idx pp pn dp dn evs) =
      evalEvs d evs + ((pp : ℝ) - (pn : ℝ)) * ptVal d idx + ((dp : ℝ) - (dn : ℝ)) * rangeSum d idx m := by
  induction evs with
  | nil => simp [insEv, evalEvs]
  | cons e rest ih =>
    unfold insEv
    by_cases heq : Nat.beq idx e.idx = true
    · rw [if_pos heq]
      have hidx : idx = e.idx := Nat.eq_of_beq_eq_true heq
      subst hidx
      simp only [evalEvs, Nat.cast_add]; ring
    · rw [if_neg heq]
      by_cases hle : Nat.ble idx e.idx = true
      · rw [if_pos hle]; simp only [evalEvs]; ring
      · rw [if_neg hle]; simp only [evalEvs, ih]; ring

/-- Sorted invariant for `List Ev`: strictly increasing `idx` and all `≥ lo`. -/
def evSortedFrom (lo : Nat) : List Ev → Prop
  | [] => True
  | e :: rest => lo ≤ e.idx ∧ evSortedFrom (e.idx + 1) rest

theorem evSortedFrom_mono {lo₁ lo₂ : Nat} (h : lo₁ ≤ lo₂) {evs : List Ev} (hs : evSortedFrom lo₂ evs) :
    evSortedFrom lo₁ evs := by
  cases evs with
  | nil => trivial
  | cons e rest => exact ⟨le_trans h hs.1, hs.2⟩

theorem evSortedFrom_insEv (idx pp pn dp dn : Nat) {evs : List Ev} (hs : evSortedFrom 0 evs) :
    evSortedFrom 0 (insEv idx pp pn dp dn evs) := by
  have hgen : ∀ (lo : Nat) (l : List Ev), evSortedFrom lo l → lo ≤ idx → evSortedFrom lo (insEv idx pp pn dp dn l) := by
    intro lo l
    induction l generalizing lo with
    | nil => intro _ hlo; exact ⟨hlo, trivial⟩
    | cons e rest ih =>
      intro hs' hlo
      unfold insEv
      by_cases heq : Nat.beq idx e.idx = true
      · rw [if_pos heq]; exact hs'
      · rw [if_neg heq]
        by_cases hle : Nat.ble idx e.idx = true
        · rw [if_pos hle]
          have hlt : idx < e.idx := by
            have h1 := Nat.le_of_ble_eq_true hle
            have h2 : idx ≠ e.idx := fun h => heq (by subst h; simp)
            omega
          exact ⟨hlo, hlt, hs'.2⟩
        · rw [if_neg hle]
          have hgt : e.idx + 1 ≤ idx := by
            have h1 : ¬ idx ≤ e.idx := fun h => hle (Nat.ble_eq.mpr h)
            omega
          exact ⟨hs'.1, ih (e.idx + 1) hs'.2 hgt⟩
  exact hgen 0 evs hs (Nat.zero_le _)

def addRangeEv (a b : Nat) (isPos : Bool) (y : Nat) (evs : List Ev) : List Ev :=
  if Nat.ble (a + 1) b then
    if isPos then insEv a 0 0 y 0 (insEv b 0 0 0 y evs)
    else insEv a 0 0 0 y (insEv b 0 0 y 0 evs)
  else evs

theorem evSortedFrom_addRangeEv (a b : Nat) (isPos : Bool) (y : Nat) {evs : List Ev}
    (hs : evSortedFrom 0 evs) : evSortedFrom 0 (addRangeEv a b isPos y evs) := by
  unfold addRangeEv
  split_ifs <;> first | exact evSortedFrom_insEv _ _ _ _ _ (evSortedFrom_insEv _ _ _ _ _ hs) | exact hs

private theorem rangeSum_split_at {m : Nat} (d : Fin m → ℝ) {a b : Nat} (hab : a ≤ b) (hb : b ≤ m) :
    rangeSum d a m = rangeSum d a b + rangeSum d b m := by
  unfold rangeSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  have hi := i.isLt
  by_cases ha : a ≤ i.val <;> by_cases hbi : i.val < b
  · have hnb : ¬ (b ≤ i.val) := by omega
    simp [ha, hbi, hnb, hi]
  · have hge : b ≤ i.val := by omega
    simp [ha, hbi, hge, hi]
  · have hnb : ¬ (b ≤ i.val) := by omega
    simp [ha, hbi, hnb, hi]
  · omega

private theorem rangeSum_min_eq' {m : Nat} (d : Fin m → ℝ) (a b : Nat) :
    rangeSum d (min a m) (min b m) = rangeSum d a b := by
  unfold rangeSum
  apply Finset.sum_congr rfl; intro i _
  have hi := i.isLt
  by_cases h1 : a ≤ i.val ∧ i.val < b
  · have h2 : min a m ≤ i.val ∧ i.val < min b m := by omega
    simp [h1, h2]
  · have h2 : ¬ (min a m ≤ i.val ∧ i.val < min b m) := by omega
    simp only [h1, h2, ↓reduceIte]

private theorem rangeSum_zero_of_ge {m : Nat} (d : Fin m → ℝ) {a : Nat} (ha : m ≤ a) :
    rangeSum d a m = 0 := by
  unfold rangeSum; apply Finset.sum_eq_zero; intro i _; rw [if_neg (by omega)]

private theorem ptVal_zero_of_ge {m : Nat} (d : Fin m → ℝ) {a : Nat} (ha : m ≤ a) :
    ptVal d a = 0 := by
  unfold ptVal; rw [dif_neg (by omega)]

theorem evalEvs_addRangeEv {m : Nat} (d : Fin m → ℝ) (a b : Nat) (ha : a ≤ m) (hb : b ≤ m)
    (isPos : Bool) (y : Nat) (evs : List Ev) :
    evalEvs d (addRangeEv a b isPos y evs) =
      evalEvs d evs + (if isPos then (y : ℝ) else -(y : ℝ)) * rangeSum d a b := by
  unfold addRangeEv
  by_cases hab : Nat.ble (a + 1) b = true
  · rw [if_pos hab]
    have hlt : a < b := by have := Nat.le_of_ble_eq_true hab; omega
    have hsp := rangeSum_split_at d (le_of_lt hlt) hb
    cases isPos <;> simp only [Bool.false_eq_true, ↓reduceIte, evalEvs_insEv, Nat.cast_zero, sub_zero, zero_sub, zero_mul, add_zero] <;> rw [hsp] <;> ring
  · rw [if_neg hab]
    have hge : b ≤ a := by
      have : ¬ a + 1 ≤ b := fun h => hab (Nat.ble_eq.mpr h)
      omega
    have hz : rangeSum d a b = 0 := by
      unfold rangeSum; apply Finset.sum_eq_zero; intro i _; rw [if_neg (by omega)]
    rw [hz, mul_zero, add_zero]

def addTermEv (_m : Nat) (t : W4FastTerm) (evs : List Ev) : List Ev :=
  match t with
  | .lll j y      => insEv j y 0 0 0 (insEv (j + 1) 0 y 0 0 evs)
  | .pref r y     => addRangeEv 0 r false y evs
  | .primal i L y => insEv i (y * L) 0 0 0 (addRangeEv i (i + L) false y evs)
  | .dual j L y   => insEv j 0 (y * L) 0 0 (addRangeEv (j + 1 - L) (j + 1) true y evs)
  | .d0 y         => insEv 0 0 y 0 0 evs

theorem evSortedFrom_addTermEv (m : Nat) (t : W4FastTerm) {evs : List Ev} (hs : evSortedFrom 0 evs) :
    evSortedFrom 0 (addTermEv m t evs) := by
  cases t with
  | lll j y      => exact evSortedFrom_insEv _ _ _ _ _ (evSortedFrom_insEv _ _ _ _ _ hs)
  | pref r y     => exact evSortedFrom_addRangeEv _ _ _ _ hs
  | primal i L y => exact evSortedFrom_insEv _ _ _ _ _ (evSortedFrom_addRangeEv _ _ _ _ hs)
  | dual j L y   => exact evSortedFrom_insEv _ _ _ _ _ (evSortedFrom_addRangeEv _ _ _ _ hs)
  | d0 y         => exact evSortedFrom_insEv _ _ _ _ _ hs

theorem evalEvs_addTermEv {m β b1 : Nat} {allowPref : Bool} (d : Fin m → ℝ)
    (prefixSlackRhs d0Rhs : Int) (t : W4FastTerm) (hv : t.valid m β b1 allowPref = true) (evs : List Ev) :
    evalEvs d (addTermEv m t evs) =
      evalEvs d evs + (t.mult : ℝ) * (t.toConstraint prefixSlackRhs d0Rhs).lhs d := by
  cases t with
  | lll j y =>
    simp only [addTermEv, W4FastTerm.mult, W4FastTerm.toConstraint, W4Constraint.lhs, evalEvs_insEv,
      Nat.cast_zero, sub_zero, zero_sub, zero_mul, add_zero]; ring
  | pref r y =>
    unfold W4FastTerm.valid at hv; simp only [Bool.and_eq_true] at hv
    have hr : r ≤ m := by have := Nat.le_of_ble_eq_true hv.2; omega
    simp only [addTermEv, W4FastTerm.mult, W4FastTerm.toConstraint, W4Constraint.lhs]
    rw [evalEvs_addRangeEv d 0 r (Nat.zero_le _) hr false y evs]
    simp only [Bool.false_eq_true, ↓reduceIte]; ring
  | primal i L y =>
    unfold W4FastTerm.valid isValidPrimal at hv; simp only [Bool.and_eq_true] at hv
    have hiL : i + L ≤ m := Nat.le_of_ble_eq_true hv.1.2
    simp only [addTermEv, W4FastTerm.mult, W4FastTerm.toConstraint, W4Constraint.lhs]
    rw [evalEvs_insEv, evalEvs_addRangeEv d i (i + L) (by omega) hiL false y evs]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, sub_zero, zero_mul, add_zero, Nat.cast_mul]; ring
  | dual j L y =>
    unfold W4FastTerm.valid isValidDual at hv; simp only [Bool.and_eq_true] at hv
    have hj1 : j + 1 ≤ m := Nat.le_of_ble_eq_true hv.1.2
    simp only [addTermEv, W4FastTerm.mult, W4FastTerm.toConstraint, W4Constraint.lhs]
    rw [evalEvs_insEv, evalEvs_addRangeEv d (j + 1 - L) (j + 1) (by omega) hj1 true y evs]
    simp only [↓reduceIte, Nat.cast_zero, zero_sub, zero_mul, add_zero, Nat.cast_mul]; ring
  | d0 y =>
    simp only [addTermEv, W4FastTerm.mult, W4FastTerm.toConstraint, W4Constraint.lhs, evalEvs_insEv,
      Nat.cast_zero, zero_sub, zero_mul, add_zero]; ring

def accumFastTerms (m β b1 : Nat) (allowPref : Bool) (prefixSlackRhs d0Rhs : Int) :
    List W4FastTerm → List Ev → Int → Option (List Ev × Int)
  | [], evs, rhsAcc => some (evs, rhsAcc)
  | t :: rest, evs, rhsAcc =>
      if t.valid m β b1 allowPref then
        accumFastTerms m β b1 allowPref prefixSlackRhs d0Rhs rest
          (addTermEv m t evs) (rhsAcc + (t.mult : Int) * t.rhsInt prefixSlackRhs d0Rhs)
      else none

theorem accumFastTerms_sound {m β b1 : Nat} {allowPref : Bool} {prefixSlackRhs d0Rhs : Int}
    (d : Fin m → ℝ)
    (hsat : ∀ t : W4FastTerm, t.valid m β b1 allowPref = true →
      (t.toConstraint prefixSlackRhs d0Rhs).satisfied (S_NAT : ℝ) d)
    (terms : List W4FastTerm) (evs0 : List Ev) (rhs0 : Int)
    (hs0 : evSortedFrom 0 evs0)
    {evsF : List Ev} {rhsF : Int}
    (hacc : accumFastTerms m β b1 allowPref prefixSlackRhs d0Rhs terms evs0 rhs0 = some (evsF, rhsF)) :
    evSortedFrom 0 evsF ∧
    evalEvs d evsF - evalEvs d evs0 ≤ ((rhsF - rhs0 : Int) : ℝ) / (S_NAT : ℝ) := by
  induction terms generalizing evs0 rhs0 with
  | nil =>
    unfold accumFastTerms at hacc; injection hacc with hpair
    injection hpair with h1 h2; subst h1; subst h2
    exact ⟨hs0, by simp⟩
  | cons t rest ih =>
    unfold accumFastTerms at hacc
    by_cases hv : t.valid m β b1 allowPref = true
    · rw [if_pos hv] at hacc
      obtain ⟨hsF, hle⟩ := ih (addTermEv m t evs0) (rhs0 + (t.mult : Int) * t.rhsInt prefixSlackRhs d0Rhs)
        (evSortedFrom_addTermEv m t hs0) hacc
      refine ⟨hsF, ?_⟩
      have hterm := hsat t hv
      unfold W4Constraint.satisfied at hterm
      have hrhs_eq := W4FastTerm.toConstraint_rhsInt_eq (prefixSlackRhs := prefixSlackRhs) (d0Rhs := d0Rhs) hv
      rw [hrhs_eq] at hterm
      have hmul : (t.mult : ℝ) * (t.toConstraint prefixSlackRhs d0Rhs).lhs d ≤
          (t.mult : ℝ) * ((t.rhsInt prefixSlackRhs d0Rhs : ℝ) / (S_NAT : ℝ)) :=
        mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg _)
      rw [evalEvs_addTermEv d prefixSlackRhs d0Rhs t hv evs0] at hle
      have hsub : ((rhsF - (rhs0 + (t.mult : Int) * t.rhsInt prefixSlackRhs d0Rhs) : Int) : ℝ) / (S_NAT : ℝ) +
          (t.mult : ℝ) * ((t.rhsInt prefixSlackRhs d0Rhs : ℝ) / (S_NAT : ℝ)) =
          ((rhsF - rhs0 : Int) : ℝ) / (S_NAT : ℝ) := by
        push_cast; ring
      linarith
    · rw [if_neg hv] at hacc; cases hacc

/-- `O(|evs|)` jump-scan verifier proving `evalEvs d evs + (lamP - lamN) * ∑ d = 0`! -/
def checkZeroJump (m lamP lamN : Nat) : Nat → Nat → Nat → List Ev → Bool
  | cur, prefP, prefN, [] =>
      Nat.ble m cur || Nat.beq (prefP + lamP) (prefN + lamN)
  | cur, prefP, prefN, e :: rest =>
      if Nat.ble m e.idx then
        Nat.ble m cur || Nat.beq (prefP + lamP) (prefN + lamN)
      else
        let gapOk := Nat.ble e.idx cur || Nat.beq (prefP + lamP) (prefN + lamN)
        let prefP' := prefP + e.dp
        let prefN' := prefN + e.dn
        gapOk && Nat.beq (e.pp + prefP' + lamP) (e.pn + prefN' + lamN) &&
          checkZeroJump m lamP lamN (e.idx + 1) prefP' prefN' rest

private theorem evalEvs_zero_of_ge {m : Nat} (d : Fin m → ℝ) {evs : List Ev} (hs : evSortedFrom m evs) :
    evalEvs d evs = 0 := by
  induction evs with
  | nil => rfl
  | cons e rest ih =>
    unfold evalEvs
    have hme : m ≤ e.idx := hs.1
    rw [ptVal_zero_of_ge d hme, rangeSum_zero_of_ge d hme,
      ih (evSortedFrom_mono (by omega) hs.2)]
    ring

private theorem rangeSum_cons_at {m : Nat} (d : Fin m → ℝ) {idx : Nat} (hidx : idx < m) :
    rangeSum d idx m = ptVal d idx + rangeSum d (idx + 1) m := by
  unfold rangeSum ptVal
  rw [dif_pos hidx]
  have hsplit : (∑ i : Fin m, if idx ≤ i.val ∧ i.val < m then d i else 0) =
      (∑ i : Fin m, ((if i.val = idx then d i else 0) +
        (if idx + 1 ≤ i.val ∧ i.val < m then d i else 0))) := by
    apply Finset.sum_congr rfl; intro i _
    have hi := i.isLt
    by_cases h1 : i.val = idx
    · have hlt : ¬ (idx + 1 ≤ idx) := by omega
      simp [h1, hidx, hlt]
    · by_cases h2 : idx ≤ i.val
      · have h3 : idx + 1 ≤ i.val := by omega
        simp [h1, h2, h3, hi]
      · have h3 : ¬ (idx + 1 ≤ i.val) := by omega
        simp [h1, h2, h3]
  rw [hsplit, Finset.sum_add_distrib]
  congr 1
  have : ∀ i : Fin m, (if i.val = idx then d i else 0) = if i = ⟨idx, hidx⟩ then d i else 0 := by
    intro i; by_cases h : i = ⟨idx, hidx⟩
    · subst h; simp
    · have : i.val ≠ idx := fun hv => h (Fin.ext hv)
      simp [h, this]
  simp_rw [this, Finset.sum_ite_eq']; simp

theorem checkZeroJump_sound {m lamP lamN : Nat} (d : Fin m → ℝ) :
    ∀ (evs : List Ev) (cur prefP prefN : Nat),
      evSortedFrom cur evs →
      checkZeroJump m lamP lamN cur prefP prefN evs = true →
      evalEvs d evs + (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * rangeSum d cur m = 0
  | [], cur, prefP, prefN, _, hchk => by
    unfold checkZeroJump at hchk
    simp only [Bool.or_eq_true] at hchk
    rcases hchk with hge | heq
    · rw [rangeSum_zero_of_ge d (Nat.le_of_ble_eq_true hge)]; simp [evalEvs]
    · have h := Nat.eq_of_beq_eq_true heq
      have hR : (prefP : ℝ) + (lamP : ℝ) = (prefN : ℝ) + (lamN : ℝ) := by exact_mod_cast h
      have h0 : ((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ)) = 0 := by linarith
      simp only [evalEvs]; rw [h0, zero_mul, add_zero]
  | e :: rest, cur, prefP, prefN, hs, hchk => by
    unfold checkZeroJump at hchk
    by_cases hme : Nat.ble m e.idx = true
    · rw [if_pos hme] at hchk
      have hge : m ≤ e.idx := Nat.le_of_ble_eq_true hme
      have hev0 : evalEvs d (e :: rest) = 0 := evalEvs_zero_of_ge d ⟨hge, evSortedFrom_mono (by omega) hs.2⟩
      rw [hev0, zero_add]
      simp only [Bool.or_eq_true] at hchk
      rcases hchk with hmc | heq
      · rw [rangeSum_zero_of_ge d (Nat.le_of_ble_eq_true hmc), mul_zero]
      · have h := Nat.eq_of_beq_eq_true heq
        have hR : (prefP : ℝ) + (lamP : ℝ) = (prefN : ℝ) + (lamN : ℝ) := by exact_mod_cast h
        have : ((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ)) = 0 := by linarith
        rw [this, zero_mul]
    · rw [if_neg hme] at hchk
      have hlt : e.idx < m := by
        have : ¬ m ≤ e.idx := fun h => hme (Nat.ble_eq.mpr h)
        omega
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
      rcases hchk with ⟨⟨hgap, hptEq⟩, hrest⟩
      have ih := checkZeroJump_sound d rest (e.idx + 1) (prefP + e.dp) (prefN + e.dn) hs.2 hrest
      have hptR : (e.pp : ℝ) + ((prefP : ℝ) + (e.dp : ℝ)) + (lamP : ℝ) =
          (e.pn : ℝ) + ((prefN : ℝ) + (e.dn : ℝ)) + (lamN : ℝ) := by
        have h := Nat.eq_of_beq_eq_true hptEq; exact_mod_cast h
      have hgap_term : (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * rangeSum d cur e.idx = 0 := by
        rcases hgap with hle | heq
        · have hce : e.idx ≤ cur := Nat.le_of_ble_eq_true hle
          have hz : rangeSum d cur e.idx = 0 := by
            unfold rangeSum; apply Finset.sum_eq_zero; intro i _; rw [if_neg (by omega)]
          rw [hz, mul_zero]
        · have h := Nat.eq_of_beq_eq_true heq
          have hR : (prefP : ℝ) + (lamP : ℝ) = (prefN : ℝ) + (lamN : ℝ) := by exact_mod_cast h
          have : ((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ)) = 0 := by linarith
          rw [this, zero_mul]
      have hsp1 := rangeSum_split_at d hs.1 (le_of_lt hlt)
      have hsp2 := rangeSum_cons_at d hlt
      have hcoef : ((e.pp : ℝ) - (e.pn : ℝ)) + ((e.dp : ℝ) - (e.dn : ℝ)) +
          (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) = 0 := by linarith
      unfold evalEvs
      rw [hsp1, hsp2]
      push_cast at ih
      calc ((e.pp : ℝ) - (e.pn : ℝ)) * ptVal d e.idx + ((e.dp : ℝ) - (e.dn : ℝ)) * (ptVal d e.idx + rangeSum d (e.idx + 1) m) +
            evalEvs d rest + (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * (rangeSum d cur e.idx + (ptVal d e.idx + rangeSum d (e.idx + 1) m))
          = (((e.pp : ℝ) - (e.pn : ℝ)) + ((e.dp : ℝ) - (e.dn : ℝ)) + (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ)))) * ptVal d e.idx +
            (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * rangeSum d cur e.idx +
            (evalEvs d rest + (((prefP : ℝ) + (e.dp : ℝ) - ((prefN : ℝ) + (e.dn : ℝ))) + ((lamP : ℝ) - (lamN : ℝ))) * rangeSum d (e.idx + 1) m) := by ring
        _ = 0 * ptVal d e.idx + 0 + 0 := by rw [hcoef, hgap_term, ih]
        _ = 0 := by ring

/-- `O(m)` lockstep list verifier for dense `w : List Int` (ZERO `Nat.succ` unpacking, ZERO `Array`!). -/
def checkWeightsScan (lamP lamN : Nat) : Nat → Nat → Nat → List Ev → List Int → Bool
  | _, _, _, _, [] => true
  | i, prefP, prefN, evs, w :: ws =>
      let (pp, pn, dp, dn, evs') := match evs with
        | e :: rest => if Nat.beq e.idx i then (e.pp, e.pn, e.dp, e.dn, rest) else (0, 0, 0, 0, evs)
        | [] => (0, 0, 0, 0, [])
      let prefP' := prefP + dp
      let prefN' := prefN + dn
      let lhsInt : Int := ((pp + prefP' + lamP : Nat) : Int) - ((pn + prefN' + lamN : Nat) : Int)
      if lhsInt == w then checkWeightsScan lamP lamN (i + 1) prefP' prefN' evs' ws else false

def sumWList {m : Nat} (d : Fin m → ℝ) : Nat → List Int → ℝ
  | _, [] => 0
  | i, w :: ws => (w : ℝ) * ptVal d i + sumWList d (i + 1) ws

private theorem sumWList_eq_fin_sum {m : Nat} (d : Fin m → ℝ) (ws : List Int) (hlen : ws.length = m) :
    sumWList d 0 ws = ∑ j : Fin m, (ws.getD j.val 0 : ℝ) * d j := by
  have hgen : ∀ (i : Nat) (l : List Int), i + l.length = m →
      sumWList d i l = ∑ j : Fin m, if i ≤ j.val then (l.getD (j.val - i) 0 : ℝ) * d j else 0 := by
    intro i l
    induction l generalizing i with
    | nil =>
      intro hi; simp only [List.length_nil, Nat.add_zero] at hi
      unfold sumWList; symm; apply Finset.sum_eq_zero; intro j _; rw [if_neg (by omega)]
    | cons w ws ih =>
      intro hi; simp only [List.length_cons] at hi
      have him : i < m := by omega
      unfold sumWList
      rw [ih (i + 1) (by omega)]
      have hsplit : (∑ j : Fin m, if i ≤ j.val then ((w :: ws).getD (j.val - i) 0 : ℝ) * d j else 0) =
          (∑ j : Fin m, ((if j = ⟨i, him⟩ then (w : ℝ) * d j else 0) +
            (if i + 1 ≤ j.val then (ws.getD (j.val - (i + 1)) 0 : ℝ) * d j else 0))) := by
        apply Finset.sum_congr rfl; intro j _
        by_cases hji : j = ⟨i, him⟩
        · subst hji; simp
        · have hne : j.val ≠ i := fun h => hji (Fin.ext h)
          by_cases hle : i ≤ j.val
          · have hgt : i + 1 ≤ j.val := by omega
            have hsub : j.val - i = (j.val - (i + 1)) + 1 := by omega
            simp [hji, hle, hgt, hsub]
          · have hngt : ¬ (i + 1 ≤ j.val) := by omega
            simp [hji, hle, hngt]
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [ptVal, him]
  have h0 := hgen 0 ws (by omega)
  rw [h0]
  apply Finset.sum_congr rfl; intro j _; simp

theorem checkWeightsScan_sound {m lamP lamN : Nat} (d : Fin m → ℝ) :
    ∀ (ws : List Int) (i prefP prefN : Nat) (evs : List Ev),
      i + ws.length = m →
      evSortedFrom i evs →
      checkWeightsScan lamP lamN i prefP prefN evs ws = true →
      evalEvs d evs + (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * rangeSum d i m =
        sumWList d i ws
  | [], i, prefP, prefN, evs, hi, hs, _ => by
    simp only [List.length_nil, Nat.add_zero] at hi; subst hi
    rw [evalEvs_zero_of_ge d hs, rangeSum_zero_of_ge d le_rfl]; simp [sumWList]
  | w :: ws, i, prefP, prefN, evs, hi, hs, hchk => by
    simp only [List.length_cons] at hi
    have him : i < m := by omega
    unfold checkWeightsScan at hchk
    cases evs with
    | nil =>
      dsimp only at hchk
      by_cases hweq : ((((prefP + lamP : Nat) : Int) - ((prefN + lamN : Nat) : Int)) == w) = true
      · simp only [Nat.add_zero, Nat.zero_add] at hchk; rw [if_pos hweq] at hchk
        have hweq' : (((prefP + lamP : Nat) : Int) - ((prefN + lamN : Nat) : Int)) = w := beq_iff_eq.mp hweq
        have hwR : ((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ)) = (w : ℝ) := by
          have h' : (((prefP + lamP : Nat) : Int) - ((prefN + lamN : Nat) : Int) : ℝ) = (w : ℝ) := by exact_mod_cast hweq'
          push_cast at h'; linarith
        have ih := checkWeightsScan_sound d ws (i + 1) prefP prefN [] (by omega) trivial hchk
        simp only [evalEvs] at ih ⊢
        rw [hwR] at ih
        rw [rangeSum_cons_at d him, sumWList, mul_add, hwR]
        linarith
      · simp only [Nat.add_zero, Nat.zero_add] at hchk; rw [if_neg hweq] at hchk; cases hchk
    | cons e rest =>
      dsimp only at hchk
      by_cases hei : Nat.beq e.idx i = true
      · rw [if_pos hei] at hchk; dsimp only at hchk
        have hidx : e.idx = i := Nat.eq_of_beq_eq_true hei
        by_cases hweq : ((((e.pp + (prefP + e.dp) + lamP : Nat) : Int) - ((e.pn + (prefN + e.dn) + lamN : Nat) : Int)) == w) = true
        · rw [if_pos hweq] at hchk
          have hweq' : (((e.pp + (prefP + e.dp) + lamP : Nat) : Int) - ((e.pn + (prefN + e.dn) + lamN : Nat) : Int)) = w :=
            beq_iff_eq.mp hweq
          have hwR : ((e.pp : ℝ) - (e.pn : ℝ)) + ((e.dp : ℝ) - (e.dn : ℝ)) +
              (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) = (w : ℝ) := by
            have h' : ((((e.pp + (prefP + e.dp) + lamP : Nat) : Int) - ((e.pn + (prefN + e.dn) + lamN : Nat) : Int)) : ℝ) = (w : ℝ) := by
              exact_mod_cast hweq'
            push_cast at h'; linarith
          have hs' : evSortedFrom (i + 1) rest := by rw [← hidx]; exact hs.2
          have ih := checkWeightsScan_sound d ws (i + 1) (prefP + e.dp) (prefN + e.dn) rest (by omega) hs' hchk
          unfold evalEvs sumWList
          rw [hidx, rangeSum_cons_at d him]
          push_cast at ih
          calc ((e.pp : ℝ) - (e.pn : ℝ)) * ptVal d i + ((e.dp : ℝ) - (e.dn : ℝ)) * (ptVal d i + rangeSum d (i + 1) m) +
                evalEvs d rest + (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * (ptVal d i + rangeSum d (i + 1) m)
              = (((e.pp : ℝ) - (e.pn : ℝ)) + ((e.dp : ℝ) - (e.dn : ℝ)) + (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ)))) * ptVal d i +
                (evalEvs d rest + (((prefP : ℝ) + (e.dp : ℝ) - ((prefN : ℝ) + (e.dn : ℝ))) + ((lamP : ℝ) - (lamN : ℝ))) * rangeSum d (i + 1) m) := by ring
            _ = (w : ℝ) * ptVal d i + sumWList d (i + 1) ws := by rw [hwR, ih]
        · rw [if_neg hweq] at hchk; cases hchk
      · rw [if_neg hei] at hchk; dsimp only at hchk
        have hgt : i + 1 ≤ e.idx := by
          have h1 := hs.1
          have h2 : e.idx ≠ i := fun h => hei (by subst h; simp)
          omega
        by_cases hweq : ((((prefP + lamP : Nat) : Int) - ((prefN + lamN : Nat) : Int)) == w) = true
        · simp only [Nat.add_zero, Nat.zero_add] at hchk; rw [if_pos hweq] at hchk
          have hweq' : (((prefP + lamP : Nat) : Int) - ((prefN + lamN : Nat) : Int)) = w := beq_iff_eq.mp hweq
          have hwR : ((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ)) = (w : ℝ) := by
            have h' : ((((prefP + lamP : Nat) : Int) - ((prefN + lamN : Nat) : Int)) : ℝ) = (w : ℝ) := by
              exact_mod_cast hweq'
            push_cast at h'; linarith
          have hs' : evSortedFrom (i + 1) (e :: rest) := ⟨hgt, hs.2⟩
          have ih := checkWeightsScan_sound d ws (i + 1) prefP prefN (e :: rest) (by omega) hs' hchk
          rw [hwR] at ih
          unfold sumWList
          rw [rangeSum_cons_at d him, mul_add, hwR]
          linarith
        · simp only [Nat.add_zero, Nat.zero_add] at hchk; rw [if_neg hweq] at hchk; cases hchk

/-! ## Section 2B: Structural `fpPowFast` (ZERO `WellFounded.fix`) & 4-Lane Packed `List Nat` Terms -/

/-- Pure structural binary exponentiation (`fuel = 16` covers all `n < 65536`, ZERO `WellFounded.fix`!). -/
def fpPowFast : Nat → Nat → Nat → Nat → Nat
  | 0, _, acc, _ => acc
  | f + 1, base, acc, n =>
      if Nat.beq n 0 then acc
      else
        let acc' := if Nat.beq (n % 2) 1 then fpMulUp acc base else acc
        fpPowFast f (fpMulUp base base) acc' (n / 2)

theorem fpPowFast_sound :
    ∀ (fuel base acc n : Nat) (x y : ℝ),
      n < 2 ^ fuel → 0 ≤ x → 0 ≤ y →
      x ≤ (base : ℝ) / (S_NAT : ℝ) → y ≤ (acc : ℝ) / (S_NAT : ℝ) →
      y * x ^ n ≤ (fpPowFast fuel base acc n : ℝ) / (S_NAT : ℝ)
  | 0, base, acc, n, x, y, hn, _, _, _, hy => by
      have hn0 : n = 0 := by omega
      subst hn0; simpa [fpPowFast] using hy
  | f + 1, base, acc, n, x, y, hn, hx0, hy0, hx, hy => by
      unfold fpPowFast
      by_cases hn0 : Nat.beq n 0 = true
      · rw [if_pos hn0]
        have : n = 0 := Nat.eq_of_beq_eq_true hn0
        subst this; simpa using hy
      · rw [if_neg hn0]
        have hhalf_lt : n / 2 < 2 ^ f := by
          have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        have hx2_nn : 0 ≤ x * x := mul_nonneg hx0 hx0
        have hx2_le : x * x ≤ (fpMulUp base base : ℝ) / (S_NAT : ℝ) :=
          (mul_le_mul hx hx hx0 (by positivity)).trans (fpMulUp_sound base base)
        have hdm : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
        by_cases hodd : Nat.beq (n % 2) 1 = true
        · rw [if_pos hodd]
          have hmod1 : n % 2 = 1 := Nat.eq_of_beq_eq_true hodd
          have hyx_nn : 0 ≤ y * x := mul_nonneg hy0 hx0
          have hyx_le : y * x ≤ (fpMulUp acc base : ℝ) / (S_NAT : ℝ) :=
            (mul_le_mul hy hx hx0 (by positivity)).trans (fpMulUp_sound acc base)
          have ih := fpPowFast_sound f (fpMulUp base base) (fpMulUp acc base) (n / 2) (x * x) (y * x)
            hhalf_lt hx2_nn hyx_nn hx2_le hyx_le
          have hpow : y * x ^ n = (y * x) * (x * x) ^ (n / 2) := by
            conv_lhs => rw [hdm, hmod1, pow_add, pow_one, pow_mul, sq]
            ring
          rwa [hpow]
        · rw [if_neg hodd]
          have hmod0 : n % 2 = 0 := by
            have : n % 2 < 2 := Nat.mod_lt n (by decide)
            have : n % 2 ≠ 1 := fun h => hodd (by rw [h]; rfl)
            omega
          have ih := fpPowFast_sound f (fpMulUp base base) acc (n / 2) (x * x) y
            hhalf_lt hx2_nn hy0 hx2_le hy
          have hpow : y * x ^ n = y * (x * x) ^ (n / 2) := by
            conv_lhs => rw [hdm, hmod0, Nat.add_zero, pow_mul, sq]
          rwa [hpow]

private theorem exp_neg_17_le_inv_S : Real.exp (-(17 : ℝ)) ≤ 1 / (S_NAT : ℝ) := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
  have hstep : (33 / 32 : ℝ) ≤ Real.exp (1 / 32) := by
    have := Real.add_one_le_exp (1 / 32 : ℝ); linarith
  have he1 : (267 / 100 : ℝ) ≤ Real.exp 1 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 33 / 32) hstep 32
    rw [← Real.exp_nat_mul] at hp
    have h1 : (267 / 100 : ℝ) ≤ (33 / 32 : ℝ) ^ 32 := by norm_num
    have h32 : ((32 : Nat) : ℝ) * (1 / 32 : ℝ) = 1 := by norm_num
    rw [h32] at hp
    exact h1.trans hp
  have h17 : (S_NAT : ℝ) ≤ Real.exp 17 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 267 / 100) he1 17
    rw [← Real.exp_nat_mul] at hp
    have hnum : (S_NAT : ℝ) ≤ (267 / 100 : ℝ) ^ 17 := by unfold S_NAT; norm_num
    have h17eq : ((17 : Nat) : ℝ) * 1 = 17 := by norm_num
    rw [h17eq] at hp
    exact hnum.trans hp
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le hS h17

/-- 2-level hierarchical 8-way `Nat.ble` BST for `fpPowFast 8 EM8_HI S_NAT q` (`q < 136`, ~16 AST nodes/call!). -/
private def em8PowFastB0 (q : Nat) : Nat := (if Nat.ble 4 q then (if Nat.ble 6 q then (if Nat.ble 7 q then 6993819 else 7925029) else (if Nat.ble 5 q then 8980228 else 10175924)) else (if Nat.ble 2 q then (if Nat.ble 3 q then 11530825 else 13066127) else (if Nat.ble 1 q then 14805851 else 16777216)))
private def em8PowFastB1 (q : Nat) : Nat := (if Nat.ble 12 q then (if Nat.ble 14 q then (if Nat.ble 15 q then 2572897 else 2915472) else (if Nat.ble 13 q then 3303660 else 3743534)) else (if Nat.ble 10 q then (if Nat.ble 11 q then 4241977 else 4806787) else (if Nat.ble 9 q then 5446799 else 6172027)))
private def em8PowFastB2 (q : Nat) : Nat := (if Nat.ble 20 q then (if Nat.ble 22 q then (if Nat.ble 23 q then 946522 else 1072549) else (if Nat.ble 21 q then 1215356 else 1377178)) else (if Nat.ble 18 q then (if Nat.ble 19 q then 1560546 else 1768329) else (if Nat.ble 17 q then 2003777 else 2270575)))
private def em8PowFastB3 (q : Nat) : Nat := (if Nat.ble 28 q then (if Nat.ble 30 q then (if Nat.ble 31 q then 348208 else 394571) else (if Nat.ble 29 q then 447107 else 506638)) else (if Nat.ble 26 q then (if Nat.ble 27 q then 574096 else 650536) else (if Nat.ble 25 q then 737153 else 835303)))
private def em8PowFastB4 (q : Nat) : Nat := (if Nat.ble 36 q then (if Nat.ble 38 q then (if Nat.ble 39 q then 128100 else 145156) else (if Nat.ble 37 q then 164483 else 186384)) else (if Nat.ble 34 q then (if Nat.ble 35 q then 211200 else 239321) else (if Nat.ble 33 q then 271186 else 307293)))
private def em8PowFastB5 (q : Nat) : Nat := (if Nat.ble 44 q then (if Nat.ble 46 q then (if Nat.ble 47 q then 47126 else 53401) else (if Nat.ble 45 q then 60511 else 68567)) else (if Nat.ble 42 q then (if Nat.ble 43 q then 77697 else 88042) else (if Nat.ble 41 q then 99765 else 113048)))
private def em8PowFastB6 (q : Nat) : Nat := (if Nat.ble 52 q then (if Nat.ble 54 q then (if Nat.ble 55 q then 17337 else 19645) else (if Nat.ble 53 q then 22261 else 25225)) else (if Nat.ble 50 q then (if Nat.ble 51 q then 28584 else 32389) else (if Nat.ble 49 q then 36702 else 41589)))
private def em8PowFastB7 (q : Nat) : Nat := (if Nat.ble 60 q then (if Nat.ble 62 q then (if Nat.ble 63 q then 6378 else 7227) else (if Nat.ble 61 q then 8190 else 9280)) else (if Nat.ble 58 q then (if Nat.ble 59 q then 10516 else 11916) else (if Nat.ble 57 q then 13502 else 15300)))
private def em8PowFastB8 (q : Nat) : Nat := (if Nat.ble 68 q then (if Nat.ble 70 q then (if Nat.ble 71 q then 2347 else 2659) else (if Nat.ble 69 q then 3013 else 3415)) else (if Nat.ble 66 q then (if Nat.ble 67 q then 3869 else 4384) else (if Nat.ble 65 q then 4968 else 5629)))
private def em8PowFastB9 (q : Nat) : Nat := (if Nat.ble 76 q then (if Nat.ble 78 q then (if Nat.ble 79 q then 864 else 979) else (if Nat.ble 77 q then 1109 else 1257)) else (if Nat.ble 74 q then (if Nat.ble 75 q then 1424 else 1613) else (if Nat.ble 73 q then 1828 else 2071)))
private def em8PowFastB10 (q : Nat) : Nat := (if Nat.ble 84 q then (if Nat.ble 86 q then (if Nat.ble 87 q then 318 else 360) else (if Nat.ble 85 q then 408 else 463)) else (if Nat.ble 82 q then (if Nat.ble 83 q then 524 else 594) else (if Nat.ble 81 q then 673 else 762)))
private def em8PowFastB11 (q : Nat) : Nat := (if Nat.ble 92 q then (if Nat.ble 94 q then (if Nat.ble 95 q then 117 else 133) else (if Nat.ble 93 q then 151 else 170)) else (if Nat.ble 90 q then (if Nat.ble 91 q then 193 else 219) else (if Nat.ble 89 q then 248 else 281)))
private def em8PowFastB12 (q : Nat) : Nat := (if Nat.ble 100 q then (if Nat.ble 102 q then (if Nat.ble 103 q then 43 else 49) else (if Nat.ble 101 q then 56 else 63)) else (if Nat.ble 98 q then (if Nat.ble 99 q then 71 else 81) else (if Nat.ble 97 q then 91 else 104)))
private def em8PowFastB13 (q : Nat) : Nat := (if Nat.ble 108 q then (if Nat.ble 110 q then (if Nat.ble 111 q then 16 else 18) else (if Nat.ble 109 q then 21 else 24)) else (if Nat.ble 106 q then (if Nat.ble 107 q then 27 else 30) else (if Nat.ble 105 q then 34 else 38)))
private def em8PowFastB14 (q : Nat) : Nat := (if Nat.ble 116 q then (if Nat.ble 118 q then (if Nat.ble 119 q then 6 else 7) else (if Nat.ble 117 q then 8 else 9)) else (if Nat.ble 114 q then (if Nat.ble 115 q then 10 else 11) else (if Nat.ble 113 q then 13 else 14)))
private def em8PowFastB15 (q : Nat) : Nat := (if Nat.ble 124 q then (if Nat.ble 126 q then (if Nat.ble 127 q then 3 else 3) else (if Nat.ble 125 q then 3 else 4)) else (if Nat.ble 122 q then (if Nat.ble 123 q then 4 else 4) else (if Nat.ble 121 q then 5 else 6)))
private def em8PowFastB16 (q : Nat) : Nat := (if Nat.ble 132 q then (if Nat.ble 134 q then (if Nat.ble 135 q then 1 else 1) else (if Nat.ble 133 q then 2 else 2)) else (if Nat.ble 130 q then (if Nat.ble 131 q then 2 else 2) else (if Nat.ble 129 q then 2 else 2)))
def em8PowFast (q : Nat) : Nat := (if Nat.ble 64 q then (if Nat.ble 96 q then (if Nat.ble 112 q then (if Nat.ble 120 q then (if Nat.ble 128 q then em8PowFastB16 q else em8PowFastB15 q) else em8PowFastB14 q) else (if Nat.ble 104 q then em8PowFastB13 q else em8PowFastB12 q)) else (if Nat.ble 80 q then (if Nat.ble 88 q then em8PowFastB11 q else em8PowFastB10 q) else (if Nat.ble 72 q then em8PowFastB9 q else em8PowFastB8 q))) else (if Nat.ble 32 q then (if Nat.ble 48 q then (if Nat.ble 56 q then em8PowFastB7 q else em8PowFastB6 q) else (if Nat.ble 40 q then em8PowFastB5 q else em8PowFastB4 q)) else (if Nat.ble 16 q then (if Nat.ble 24 q then em8PowFastB3 q else em8PowFastB2 q) else (if Nat.ble 8 q then em8PowFastB1 q else em8PowFastB0 q))))
private theorem em8PowFast_all_eq :
    (List.range 136).all (fun q => Nat.beq (em8PowFast q) (fpPowFast 8 EM8_HI S_NAT q)) = true := Eq.refl true

theorem em8PowFast_eq {q : Nat} (hq : q < 136) : em8PowFast q = fpPowFast 8 EM8_HI S_NAT q :=
  Nat.eq_of_beq_eq_true (List.all_eq_true.mp em8PowFast_all_eq q (List.mem_range.mpr hq))

/-- Structural kernel-fast `exp(-y / S_NAT)` upper bound (`O(1)` when `y ≥ 17 * S_NAT`, 7-level BST otherwise!). -/
def expNegUpperFpFast (y : Nat) : Nat :=
  if Nat.ble (17 * S_NAT) y then 1
  else
    let q := y / S_STEP
    let r := y % S_STEP
    let a := em8PowFast q
    let b := expSmallLoFp r
    (a * S_NAT + b - 1) / b

theorem expNegUpperFpFast_sound (y : Nat) :
    Real.exp (-((y : ℝ) / (S_NAT : ℝ))) ≤ (expNegUpperFpFast y : ℝ) / (S_NAT : ℝ) := by
  unfold expNegUpperFpFast
  dsimp only
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
  by_cases hbig : Nat.ble (17 * S_NAT) y = true
  · rw [if_pos hbig, Nat.cast_one]
    have hy17 : 17 * S_NAT ≤ y := Nat.le_of_ble_eq_true hbig
    have hyR : (17 : ℝ) ≤ (y : ℝ) / (S_NAT : ℝ) := by
      rw [le_div_iff₀ hS]; exact_mod_cast hy17
    exact (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_17_le_inv_S
  · rw [if_neg hbig]
    have hq136 : y / S_STEP < 136 := by
      have : ¬ 17 * S_NAT ≤ y := fun h => hbig (Nat.ble_eq.mpr h)
      unfold S_NAT S_STEP at *; omega
    have hq_lt : y / S_STEP < 2 ^ 8 := by omega
    rw [em8PowFast_eq hq136]
    set q := y / S_STEP
    set r := y % S_STEP
    have hdecomp : y = q * S_STEP + r := by
      have h := (Nat.div_add_mod y S_STEP).symm; rw [Nat.mul_comm] at h; exact h
    have hy_eq : -((y : ℝ) / (S_NAT : ℝ)) = (q : ℝ) * (-(1 / 8 : ℝ)) + (-((r : ℝ) / (S_NAT : ℝ))) := by
      have hR : (y : ℝ) = (q : ℝ) * (S_STEP : ℝ) + (r : ℝ) := by exact_mod_cast hdecomp
      rw [hR]; unfold S_STEP S_NAT; push_cast; ring
    rw [hy_eq, Real.exp_add, Real.exp_nat_mul]
    have hq : (Real.exp (-(1 / 8 : ℝ))) ^ q ≤ (fpPowFast 8 EM8_HI S_NAT q : ℝ) / (S_NAT : ℝ) := by
      have h1 := fpPowFast_sound 8 EM8_HI S_NAT q (Real.exp (-(1 / 8 : ℝ))) 1 hq_lt
        (Real.exp_pos _).le zero_le_one exp_neg_eighth_le (by rw [div_self hS.ne'])
      simpa using h1
    have hb_pos : (0 : ℝ) < (expSmallLoFp r : ℝ) := by exact_mod_cast expSmallLoFp_pos r
    have hr_le : Real.exp (-((r : ℝ) / (S_NAT : ℝ))) ≤ (S_NAT : ℝ) / (expSmallLoFp r : ℝ) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hb_pos]
      have hlo := expSmallLoFp_sound r
      have := (div_le_iff₀ hS).mp hlo
      linarith
    have hmul : (Real.exp (-(1 / 8 : ℝ))) ^ q * Real.exp (-((r : ℝ) / (S_NAT : ℝ))) ≤
        ((fpPowFast 8 EM8_HI S_NAT q : ℝ) / (S_NAT : ℝ)) * ((S_NAT : ℝ) / (expSmallLoFp r : ℝ)) :=
      mul_le_mul hq hr_le (Real.exp_pos _).le (by positivity)
    have hcancel : ((fpPowFast 8 EM8_HI S_NAT q : ℝ) / (S_NAT : ℝ)) * ((S_NAT : ℝ) / (expSmallLoFp r : ℝ)) =
        (fpPowFast 8 EM8_HI S_NAT q : ℝ) / (expSmallLoFp r : ℝ) := by field_simp [hS.ne', hb_pos.ne']
    rw [hcancel] at hmul
    have hnat : fpPowFast 8 EM8_HI S_NAT q * S_NAT ≤
        ((fpPowFast 8 EM8_HI S_NAT q * S_NAT + expSmallLoFp r - 1) / expSmallLoFp r) * expSmallLoFp r := by
      have hpos : 0 < expSmallLoFp r := expSmallLoFp_pos r
      have hdm := Nat.div_add_mod (fpPowFast 8 EM8_HI S_NAT q * S_NAT + expSmallLoFp r - 1) (expSmallLoFp r)
      have hmod := Nat.mod_lt (fpPowFast 8 EM8_HI S_NAT q * S_NAT + expSmallLoFp r - 1) hpos
      rw [Nat.mul_comm] at hdm; omega
    have hR : (fpPowFast 8 EM8_HI S_NAT q : ℝ) * (S_NAT : ℝ) ≤
        (((fpPowFast 8 EM8_HI S_NAT q * S_NAT + expSmallLoFp r - 1) / expSmallLoFp r : Nat) : ℝ) * (expSmallLoFp r : ℝ) := by
      exact_mod_cast hnat
    have hfin : (fpPowFast 8 EM8_HI S_NAT q : ℝ) / (expSmallLoFp r : ℝ) ≤
        (((fpPowFast 8 EM8_HI S_NAT q * S_NAT + expSmallLoFp r - 1) / expSmallLoFp r : Nat) : ℝ) / (S_NAT : ℝ) := by
      rw [div_le_div_iff₀ hb_pos hS]; linarith
    exact hmul.trans hfin

/-- Structural kernel-fast `exp(u / S_NAT)` upper bound (`Option Nat`; `none` only if `u / S_STEP ≥ 65536`). -/
def expIntUpperFpFast (u : Int) : Option Nat :=
  if u < 0 then some (expNegUpperFpFast (-u).toNat)
  else
    let y := u.toNat
    let q := y / S_STEP
    if Nat.ble 65536 q then none
    else some (fpMulUp (fpPowFast 16 E8_HI S_NAT q) (expSmallHiFp (y % S_STEP)))

theorem expIntUpperFpFast_sound {u : Int} {res : Nat} (h : expIntUpperFpFast u = some res) :
    Real.exp ((u : ℝ) / (S_NAT : ℝ)) ≤ (res : ℝ) / (S_NAT : ℝ) := by
  unfold expIntUpperFpFast at h
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
  by_cases hlt : u < 0
  · rw [if_pos hlt] at h; injection h with hres; subst hres
    have hcast : ((-u).toNat : ℝ) = -(u : ℝ) := by
      have h1 : ((-u).toNat : Int) = -u := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    have h1 := expNegUpperFpFast_sound (-u).toNat
    rw [hcast, neg_div, neg_neg] at h1; exact h1
  · rw [if_neg hlt] at h; dsimp only at h
    set y := u.toNat
    set q := y / S_STEP
    set r := y % S_STEP
    by_cases hbig : Nat.ble 65536 q = true
    · rw [if_pos hbig] at h; cases h
    · rw [if_neg hbig] at h; injection h with hres; subst hres
      have hq_lt : q < 2 ^ 16 := by
        have : ¬ 65536 ≤ q := fun h => hbig (Nat.ble_eq.mpr h)
        omega
      have hcast : (y : ℝ) = (u : ℝ) := by
        have h1 : (y : Int) = u := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      have hdecomp : y = q * S_STEP + r := by
        have h1 := (Nat.div_add_mod y S_STEP).symm; rw [Nat.mul_comm] at h1; exact h1
      have hr_le : r ≤ S_STEP := le_of_lt (Nat.mod_lt y (by unfold S_STEP; decide))
      have hy_eq : (u : ℝ) / (S_NAT : ℝ) = (q : ℝ) * (1 / 8 : ℝ) + (r : ℝ) / (S_NAT : ℝ) := by
        rw [← hcast]
        have hR : (y : ℝ) = (q : ℝ) * (S_STEP : ℝ) + (r : ℝ) := by exact_mod_cast hdecomp
        rw [hR]; unfold S_STEP S_NAT; push_cast; ring
      rw [hy_eq, Real.exp_add, Real.exp_nat_mul]
      have hq : (Real.exp (1 / 8 : ℝ)) ^ q ≤ (fpPowFast 16 E8_HI S_NAT q : ℝ) / (S_NAT : ℝ) := by
        have h1 := fpPowFast_sound 16 E8_HI S_NAT q (Real.exp (1 / 8 : ℝ)) 1 hq_lt
          (Real.exp_pos _).le zero_le_one exp_eighth_le (by rw [div_self hS.ne'])
        simpa using h1
      have hr := expSmallHiFp_sound r hr_le
      exact (mul_le_mul hq hr (Real.exp_pos _).le (by positivity)).trans (fpMulUp_sound _ _)

/-- Structural kernel-fast `psiG(t, x / S_NAT) / t^2` upper bound (ZERO `WellFounded.fix`!). -/
def psiGNormUpperFpFast (cut x : Int) : Int :=
  if x ≤ cut then (expNegUpperFpFast (cut - x).toNat : Int)
  else S_INT + (SLOPE_HI * (x - cut) + S_INT - 1) / S_INT

private theorem int_cast_4 : ((4 : Int) : ℝ) = (4 : ℝ) := by norm_num
private theorem int_cast_3 : ((3 : Int) : ℝ) = (3 : ℝ) := by norm_num
private theorem int_cast_2 : ((2 : Int) : ℝ) = (2 : ℝ) := by norm_num

theorem psiGNormUpperFpFast_sound (cut x : Int) :
    let t := Real.exp ((cut : ℝ) / (2 * (S_NAT : ℝ)))
    psiG t ((x : ℝ) / (S_NAT : ℝ)) / t ^ 2 ≤ (psiGNormUpperFpFast cut x : ℝ) / (S_NAT : ℝ) := by
  intro t
  have ht_pos : 0 < t := Real.exp_pos _
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
  have h2log : 2 * Real.log t = (cut : ℝ) / (S_NAT : ℝ) := by dsimp only [t]; rw [Real.log_exp]; ring
  unfold psiG psiGNormUpperFpFast
  by_cases hxc : x ≤ cut
  · have hxcR : (x : ℝ) / (S_NAT : ℝ) ≤ 2 * Real.log t := by
      rw [h2log]; exact div_le_div_of_nonneg_right (by exact_mod_cast hxc) hS.le
    rw [if_pos hxc, if_pos hxcR]
    have ht2 : t ^ 2 = Real.exp ((cut : ℝ) / (S_NAT : ℝ)) := by
      dsimp only [t]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hdiff : Real.exp ((x : ℝ) / (S_NAT : ℝ)) / t ^ 2 = Real.exp (-(((cut - x).toNat : ℝ) / (S_NAT : ℝ))) := by
      rw [ht2, ← Real.exp_sub]
      have hcx : ((cut - x).toNat : ℝ) = (cut : ℝ) - (x : ℝ) := by
        have h1 : ((cut - x).toNat : Int) = cut - x := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      rw [hcx]; congr 1; ring
    rw [hdiff]
    simpa only [Int.cast_natCast] using expNegUpperFpFast_sound (cut - x).toNat
  · have hcx : cut < x := by omega
    have hxcR : ¬ ((x : ℝ) / (S_NAT : ℝ) ≤ 2 * Real.log t) := by
      rw [h2log]; push Not; exact div_lt_div_of_pos_right (by exact_mod_cast hcx) hS
    rw [if_neg hxc, if_neg hxcR, mul_div_cancel_left₀ _ (sq_pos_of_pos ht_pos).ne', h2log]
    have hslope := slope_bounds.2
    have hxd_nn : 0 ≤ (x : ℝ) / (S_NAT : ℝ) - (cut : ℝ) / (S_NAT : ℝ) := by
      have : (cut : ℝ) ≤ (x : ℝ) := by exact_mod_cast (le_of_lt hcx)
      rw [← sub_div]; exact div_nonneg (by linarith) hS.le
    have hrew : (3 / 4 : ℝ) * ((x : ℝ) / (S_NAT : ℝ) - (cut : ℝ) / (S_NAT : ℝ)) / (2 * Real.log 2) =
        (3 / (8 * Real.log 2)) * (((x - cut : Int) : ℝ) / (S_NAT : ℝ)) := by push_cast; ring
    rw [hrew]
    have h1 : (3 / (8 * Real.log 2)) * (((x - cut : Int) : ℝ) / (S_NAT : ℝ)) ≤
        ((SLOPE_HI : ℝ) / (S_NAT : ℝ)) * (((x - cut : Int) : ℝ) / (S_NAT : ℝ)) :=
      mul_le_mul_of_nonneg_right hslope (by push_cast; rw [sub_div]; exact hxd_nn)
    have hS_posI : (0 : Int) < S_INT := by unfold S_INT; decide
    have hceilI : SLOPE_HI * (x - cut) ≤ ((SLOPE_HI * (x - cut) + S_INT - 1) / S_INT) * S_INT := by
      have hdm := Int.mul_ediv_add_emod (SLOPE_HI * (x - cut) + S_INT - 1) S_INT
      have hmod := Int.emod_lt_of_pos (SLOPE_HI * (x - cut) + S_INT - 1) hS_posI
      nlinarith
    have hceilR : (SLOPE_HI : ℝ) * ((x - cut : Int) : ℝ) ≤
        ((((SLOPE_HI * (x - cut) + S_INT - 1) / S_INT : Int) : ℝ)) * (S_NAT : ℝ) := by
      have h1 := (Int.cast_le (R := ℝ)).mpr hceilI
      simp only [Int.cast_mul] at h1
      exact h1
    have h2 : ((SLOPE_HI : ℝ) / (S_NAT : ℝ)) * (((x - cut : Int) : ℝ) / (S_NAT : ℝ)) ≤
        ((((SLOPE_HI * (x - cut) + S_INT - 1) / S_INT : Int) : ℝ)) / (S_NAT : ℝ) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hS]; nlinarith
    have h3 : (1 : ℝ) + ((((SLOPE_HI * (x - cut) + S_INT - 1) / S_INT : Int) : ℝ)) / (S_NAT : ℝ) =
        (((S_INT + (SLOPE_HI * (x - cut) + S_INT - 1) / S_INT : Int) : ℝ)) / (S_NAT : ℝ) := by
      rw [Int.cast_add]; change (1 : ℝ) + _ = ((S_NAT : ℝ) + _) / (S_NAT : ℝ); field_simp [hS.ne']
    linarith

/-- Compute tightest integer `c` satisfying `psiGNormUpperFpFast cut x * S_INT ≤ w * x + c * S_INT`! -/
def needCFast (cut w x : Int) : Int :=
  (psiGNormUpperFpFast cut x * S_INT - w * x + S_INT - 1) / S_INT

theorem needCFast_sound (cut w c x : Int) (hc : needCFast cut w x ≤ c) :
    let t := Real.exp ((cut : ℝ) / (2 * (S_NAT : ℝ)))
    psiG t ((x : ℝ) / (S_NAT : ℝ)) / t ^ 2 ≤
      ((w : ℝ) / (S_NAT : ℝ)) * ((x : ℝ) / (S_NAT : ℝ)) + (c : ℝ) / (S_NAT : ℝ) := by
  intro t
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
  have hS_posI : (0 : Int) < S_INT := by unfold S_INT; decide
  set a : Int := psiGNormUpperFpFast cut x * S_INT - w * x
  have hceilI : a ≤ needCFast cut w x * S_INT := by
    unfold needCFast
    have hdm := Int.mul_ediv_add_emod (a + S_INT - 1) S_INT
    have hmod := Int.emod_lt_of_pos (a + S_INT - 1) hS_posI
    dsimp only [a] at hdm hmod ⊢; nlinarith
  have hleI : psiGNormUpperFpFast cut x * S_INT ≤ w * x + c * S_INT := by
    have : needCFast cut w x * S_INT ≤ c * S_INT := Int.mul_le_mul_of_nonneg_right hc hS_posI.le
    dsimp only [a] at hceilI; linarith
  have hleR : (psiGNormUpperFpFast cut x : ℝ) * (S_NAT : ℝ) ≤ (w : ℝ) * (x : ℝ) + (c : ℝ) * (S_NAT : ℝ) := by
    have h1 := (Int.cast_le (R := ℝ)).mpr hleI
    simp only [Int.cast_add, Int.cast_mul] at h1
    exact h1
  have hdiv : (psiGNormUpperFpFast cut x : ℝ) / (S_NAT : ℝ) ≤
      ((w : ℝ) / (S_NAT : ℝ)) * ((x : ℝ) / (S_NAT : ℝ)) + (c : ℝ) / (S_NAT : ℝ) := by
    have h2 : ((w : ℝ) / (S_NAT : ℝ)) * ((x : ℝ) / (S_NAT : ℝ)) + (c : ℝ) / (S_NAT : ℝ) =
        ((w : ℝ) * (x : ℝ) + (c : ℝ) * (S_NAT : ℝ)) / ((S_NAT : ℝ) * (S_NAT : ℝ)) := by field_simp [hS.ne']
    rw [h2, div_le_div_iff₀ hS (by positivity)]; nlinarith
  exact (psiGNormUpperFpFast_sound cut x).trans hdiv

/-- Decode one 128-bit packed term code: `code = (((y * 128 + L) * 2048 + i) * 8 + tag)` (`code = 0` = empty lane). -/
def decodeTermCode (code : Nat) : Option W4FastTerm :=
  let tag := code % 8
  let r1  := code / 8
  let i   := r1 % 2048
  let r2  := r1 / 2048
  let L   := r2 % 128
  let y   := r2 / 128
  if Nat.beq tag 0 then some (.lll i y)
  else if Nat.beq tag 1 then some (.pref i y)
  else if Nat.beq tag 2 then some (.primal i L y)
  else if Nat.beq tag 3 then some (.dual i L y)
  else if Nat.beq tag 4 then some (.d0 y)
  else none

def accumOneCode (m β b1 : Nat) (allowPref : Bool) (prefixSlackRhs d0Rhs : Int)
    (code : Nat) (st : Option (List Ev × Int)) : Option (List Ev × Int) :=
  match st with
  | none => none
  | some (evs, rhsAcc) =>
      if Nat.beq code 0 then some (evs, rhsAcc)
      else match decodeTermCode code with
      | none => none
      | some t =>
          if t.valid m β b1 allowPref then
            some (addTermEv m t evs, rhsAcc + (t.mult : Int) * t.rhsInt prefixSlackRhs d0Rhs)
          else none

private theorem accumOneCode_sound {m β b1 : Nat} {allowPref : Bool} {prefixSlackRhs d0Rhs : Int}
    (d : Fin m → ℝ)
    (hsat : ∀ t : W4FastTerm, t.valid m β b1 allowPref = true →
      (t.toConstraint prefixSlackRhs d0Rhs).satisfied (S_NAT : ℝ) d)
    (code : Nat) {evs0 evs1 : List Ev} {rhs0 rhs1 : Int}
    (hs0 : evSortedFrom 0 evs0)
    (hacc : accumOneCode m β b1 allowPref prefixSlackRhs d0Rhs code (some (evs0, rhs0)) = some (evs1, rhs1)) :
    evSortedFrom 0 evs1 ∧
    evalEvs d evs1 - evalEvs d evs0 ≤ ((rhs1 - rhs0 : Int) : ℝ) / (S_NAT : ℝ) := by
  unfold accumOneCode at hacc; dsimp only at hacc
  by_cases hc0 : Nat.beq code 0 = true
  · rw [if_pos hc0] at hacc; injection hacc with hp; injection hp with h1 h2; subst h1; subst h2
    exact ⟨hs0, by simp⟩
  · rw [if_neg hc0] at hacc
    cases hd : decodeTermCode code with
    | none => rw [hd] at hacc; cases hacc
    | some t =>
      rw [hd] at hacc; dsimp only at hacc
      by_cases hv : t.valid m β b1 allowPref = true
      · rw [if_pos hv] at hacc; injection hacc with hp; injection hp with h1 h2; subst h1; subst h2
        refine ⟨evSortedFrom_addTermEv m t hs0, ?_⟩
        rw [evalEvs_addTermEv d prefixSlackRhs d0Rhs t hv evs0]
        have hterm := hsat t hv
        unfold W4Constraint.satisfied at hterm
        have hrhs_eq := W4FastTerm.toConstraint_rhsInt_eq (prefixSlackRhs := prefixSlackRhs) (d0Rhs := d0Rhs) hv
        rw [hrhs_eq] at hterm
        have hmul : (t.mult : ℝ) * (t.toConstraint prefixSlackRhs d0Rhs).lhs d ≤
            (t.mult : ℝ) * ((t.rhsInt prefixSlackRhs d0Rhs : ℝ) / (S_NAT : ℝ)) :=
          mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg _)
        have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
        have hsub : ((rhs0 + (t.mult : Int) * t.rhsInt prefixSlackRhs d0Rhs - rhs0 : Int) : ℝ) / (S_NAT : ℝ) =
            (t.mult : ℝ) * ((t.rhsInt prefixSlackRhs d0Rhs : ℝ) / (S_NAT : ℝ)) := by
          push_cast; ring
        linarith
      · rw [if_neg hv] at hacc; cases hacc

/-- `2 ^ 128` lane width for 4-terms-per-`Nat` packing (4× fewer Lean AST nodes, native GMP `Nat.div`/`Nat.mod`!). -/
def LANE128 : Nat := 340282366920938463463374607431768211456

def accumPackedTerms (m β b1 : Nat) (allowPref : Bool) (prefixSlackRhs d0Rhs : Int) :
    List Nat → List Ev → Int → Option (List Ev × Int)
  | [], evs, rhsAcc => some (evs, rhsAcc)
  | w :: rest, evs, rhsAcc =>
      let c0 := w % LANE128; let w1 := w / LANE128
      let c1 := w1 % LANE128; let w2 := w1 / LANE128
      let c2 := w2 % LANE128; let c3 := w2 / LANE128
      match accumOneCode m β b1 allowPref prefixSlackRhs d0Rhs c3
        (accumOneCode m β b1 allowPref prefixSlackRhs d0Rhs c2
          (accumOneCode m β b1 allowPref prefixSlackRhs d0Rhs c1
            (accumOneCode m β b1 allowPref prefixSlackRhs d0Rhs c0 (some (evs, rhsAcc))))) with
      | none => none
      | some (evs', rhs') => accumPackedTerms m β b1 allowPref prefixSlackRhs d0Rhs rest evs' rhs'

theorem accumPackedTerms_sound {m β b1 : Nat} {allowPref : Bool} {prefixSlackRhs d0Rhs : Int}
    (d : Fin m → ℝ)
    (hsat : ∀ t : W4FastTerm, t.valid m β b1 allowPref = true →
      (t.toConstraint prefixSlackRhs d0Rhs).satisfied (S_NAT : ℝ) d)
    (words : List Nat) (evs0 : List Ev) (rhs0 : Int)
    (hs0 : evSortedFrom 0 evs0)
    {evsF : List Ev} {rhsF : Int}
    (hacc : accumPackedTerms m β b1 allowPref prefixSlackRhs d0Rhs words evs0 rhs0 = some (evsF, rhsF)) :
    evSortedFrom 0 evsF ∧
    evalEvs d evsF - evalEvs d evs0 ≤ ((rhsF - rhs0 : Int) : ℝ) / (S_NAT : ℝ) := by
  induction words generalizing evs0 rhs0 with
  | nil =>
    unfold accumPackedTerms at hacc; injection hacc with hp; injection hp with h1 h2; subst h1; subst h2
    exact ⟨hs0, by simp⟩
  | cons w rest ih =>
    unfold accumPackedTerms at hacc; dsimp only at hacc
    set c0 := w % LANE128; set w1 := w / LANE128
    set c1 := w1 % LANE128; set w2 := w1 / LANE128
    set c2 := w2 % LANE128; set c3 := w2 / LANE128
    cases h0 : accumOneCode m β b1 allowPref prefixSlackRhs d0Rhs c0 (some (evs0, rhs0)) with
    | none => rw [h0] at hacc; simp only [accumOneCode] at hacc; cases hacc
    | some st0 =>
      rcases st0 with ⟨e1, r1⟩
      rw [h0] at hacc
      cases h1 : accumOneCode m β b1 allowPref prefixSlackRhs d0Rhs c1 (some (e1, r1)) with
      | none => rw [h1] at hacc; simp only [accumOneCode] at hacc; cases hacc
      | some st1 =>
        rcases st1 with ⟨e2, r2⟩
        rw [h1] at hacc
        cases h2 : accumOneCode m β b1 allowPref prefixSlackRhs d0Rhs c2 (some (e2, r2)) with
        | none => rw [h2] at hacc; simp only [accumOneCode] at hacc; cases hacc
        | some st2 =>
          rcases st2 with ⟨e3, r3⟩
          rw [h2] at hacc
          cases h3 : accumOneCode m β b1 allowPref prefixSlackRhs d0Rhs c3 (some (e3, r3)) with
          | none => rw [h3] at hacc; cases hacc
          | some st3 =>
            rcases st3 with ⟨e4, r4⟩
            rw [h3] at hacc
            obtain ⟨hs1, hle1⟩ := accumOneCode_sound d hsat c0 hs0 h0
            obtain ⟨hs2, hle2⟩ := accumOneCode_sound d hsat c1 hs1 h1
            obtain ⟨hs3, hle3⟩ := accumOneCode_sound d hsat c2 hs2 h2
            obtain ⟨hs4, hle4⟩ := accumOneCode_sound d hsat c3 hs3 h3
            obtain ⟨hsF, hleF⟩ := ih e4 r4 hs4 hacc
            refine ⟨hsF, ?_⟩
            have hadd : ((rhsF - rhs0 : Int) : ℝ) / (S_NAT : ℝ) =
                ((r1 - rhs0 : Int) : ℝ) / (S_NAT : ℝ) + ((r2 - r1 : Int) : ℝ) / (S_NAT : ℝ) +
                ((r3 - r2 : Int) : ℝ) / (S_NAT : ℝ) + ((r4 - r3 : Int) : ℝ) / (S_NAT : ℝ) +
                ((rhsF - r4 : Int) : ℝ) / (S_NAT : ℝ) := by push_cast; ring
            linarith

/-! ## Section 3: Fast Coordinate, Short-Prefix, Zero-`w`/`c` `FastDl`, Zero-`w`/`zm` `FastDx`, & Master `W4FastPrefixCert` -/

/-- Split `lamEq : Int` into `(lamP, lamN)` so `lamP - lamN = lamEq`. -/
def splitInt (z : Int) : Nat × Nat :=
  if 0 ≤ z then (z.toNat, 0) else (0, (-z).toNat)

theorem splitInt_eq (z : Int) : ((splitInt z).1 : ℝ) - ((splitInt z).2 : ℝ) = (z : ℝ) := by
  unfold splitInt
  split_ifs with h
  · rw [Nat.cast_zero, sub_zero]
    have hz : (z.toNat : Int) = z := Int.toNat_of_nonneg h
    exact_mod_cast hz
  · have hneg : 0 ≤ -z := by omega
    have hz : (((-z).toNat : Int) : ℝ) = ((-z : Int) : ℝ) := congrArg (fun x : Int => (x : ℝ)) (Int.toNat_of_nonneg hneg)
    push_cast at hz ⊢; linarith

/-- Ultra-compact 4-packed Farkas certificate for a single coordinate bound `d_j ≤ boundVal/S` or `boundVal/S ≤ d_j`. -/
structure FastCoordCert where
  denom : Nat
  lamEq : Int
  terms : List Nat
  deriving Repr

def checkFastCoord (m β b1 : Nat) (allowPref : Bool) (prefixSlackRhs d0Rhs : Int)
    (j : Nat) (isUpper : Bool) (boundVal : Int) (cert : FastCoordCert) : Bool :=
  if Nat.beq cert.denom 0 then false
  else
    match accumPackedTerms m β b1 allowPref prefixSlackRhs d0Rhs cert.terms [] 0 with
    | none => false
    | some (evs, rhsAcc) =>
        let D : Int := (cert.denom : Int)
        let rhsBnd : Int := if isUpper then boundVal * D else -(boundVal * D)
        let (lamP, lamN) := splitInt cert.lamEq
        let evsW := if isUpper then insEv j 0 cert.denom 0 0 evs else insEv j cert.denom 0 0 0 evs
        decide (rhsAcc ≤ rhsBnd) && checkZeroJump m lamP lamN 0 0 0 evsW

theorem checkFastCoord_sound {m β b1 : Nat} {allowPref : Bool} {prefixSlackRhs d0Rhs : Int}
    (j : Fin m) (isUpper : Bool) (boundVal : Int) (cert : FastCoordCert)
    (hchk : checkFastCoord m β b1 allowPref prefixSlackRhs d0Rhs j.val isUpper boundVal cert = true)
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (hsat : ∀ t : W4FastTerm, t.valid m β b1 allowPref = true →
      (t.toConstraint prefixSlackRhs d0Rhs).satisfied (S_NAT : ℝ) d) :
    if isUpper then d j ≤ (boundVal : ℝ) / (S_NAT : ℝ)
    else (boundVal : ℝ) / (S_NAT : ℝ) ≤ d j := by
  unfold checkFastCoord at hchk
  by_cases hd0 : Nat.beq cert.denom 0 = true
  · rw [if_pos hd0] at hchk; cases hchk
  · rw [if_neg hd0] at hchk
    have hD_pos : (0 : ℝ) < (cert.denom : ℝ) := by
      have : cert.denom ≠ 0 := fun h => hd0 (by rw [h]; rfl)
      exact_mod_cast Nat.pos_of_ne_zero this
    cases hacc : accumPackedTerms m β b1 allowPref prefixSlackRhs d0Rhs cert.terms [] 0 with
    | none => rw [hacc] at hchk; cases hchk
    | some res =>
      rcases res with ⟨evs, rhsAcc⟩
      rw [hacc] at hchk; dsimp only at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨hrhs, hjump⟩
      obtain ⟨hsEvs, hleEvs⟩ := accumPackedTerms_sound d hsat cert.terms [] 0 trivial hacc
      simp only [evalEvs, sub_zero] at hleEvs
      have hsum_range : rangeSum d 0 m = 0 := by
        unfold rangeSum
        have : ∀ i : Fin m, (if 0 ≤ i.val ∧ i.val < m then d i else 0) = d i := fun i => if_pos ⟨Nat.zero_le _, i.isLt⟩
        simp_rw [this]; exact hsum0
      have hptj : ptVal d j.val = d j := by unfold ptVal; rw [dif_pos j.isLt]
      have hS_pos : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
      cases isUpper
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrhs hjump ⊢
        have hjz := checkZeroJump_sound d (insEv j.val cert.denom 0 0 0 evs) 0 0 0
          (evSortedFrom_insEv _ _ _ _ _ hsEvs) hjump
        rw [hsum_range, mul_zero, add_zero, evalEvs_insEv, hptj] at hjz
        simp only [Nat.cast_zero, sub_zero, zero_mul, add_zero] at hjz
        have hrhsR : (rhsAcc : ℝ) ≤ -((boundVal : ℝ) * (cert.denom : ℝ)) := by exact_mod_cast hrhs
        have hdiv : (rhsAcc : ℝ) / (S_NAT : ℝ) ≤ -((boundVal : ℝ) * (cert.denom : ℝ)) / (S_NAT : ℝ) :=
          div_le_div_of_nonneg_right hrhsR hS_pos.le
        have h1 : (cert.denom : ℝ) * ((boundVal : ℝ) / (S_NAT : ℝ)) ≤ (cert.denom : ℝ) * d j := by
          have : -((boundVal : ℝ) * (cert.denom : ℝ)) / (S_NAT : ℝ) = -((cert.denom : ℝ) * ((boundVal : ℝ) / (S_NAT : ℝ))) := by ring
          linarith
        exact le_of_mul_le_mul_left h1 hD_pos
      · simp only [↓reduceIte] at hrhs hjump ⊢
        have hjz := checkZeroJump_sound d (insEv j.val 0 cert.denom 0 0 evs) 0 0 0
          (evSortedFrom_insEv _ _ _ _ _ hsEvs) hjump
        rw [hsum_range, mul_zero, add_zero, evalEvs_insEv, hptj] at hjz
        simp only [Nat.cast_zero, zero_sub, zero_mul, add_zero] at hjz
        have hrhsR : (rhsAcc : ℝ) ≤ (boundVal : ℝ) * (cert.denom : ℝ) := by exact_mod_cast hrhs
        have hdiv : (rhsAcc : ℝ) / (S_NAT : ℝ) ≤ ((boundVal : ℝ) * (cert.denom : ℝ)) / (S_NAT : ℝ) :=
          div_le_div_of_nonneg_right hrhsR hS_pos.le
        have h1 : (cert.denom : ℝ) * d j ≤ (cert.denom : ℝ) * ((boundVal : ℝ) / (S_NAT : ℝ)) := by
          have : ((boundVal : ℝ) * (cert.denom : ℝ)) / (S_NAT : ℝ) = (cert.denom : ℝ) * ((boundVal : ℝ) / (S_NAT : ℝ)) := by ring
          linarith
        exact le_of_mul_le_mul_left h1 hD_pos

/-- Fast `O(|terms|)` short-prefix certificate (`β < m* < mDetMin`, `d_0 ≤ u0 / S_NAT`). -/
structure W4FastShortCert where
  m    : Nat
  β    : Nat
  b1   : Nat
  u0   : Int
  cert : FastCoordCert
  deriving Repr

def checkW4FastShortCert (c : W4FastShortCert) : Bool :=
  Nat.ble 1 c.m && checkFastCoord c.m c.β c.b1 false 0 0 0 true c.u0 c.cert

theorem checkW4FastShortCert_sound {k : Nat} (c : W4FastShortCert) (hchk : checkW4FastShortCert c = true)
    (B : Hex.Matrix Int k k) (hclean : HasW4SlideCleanD B c.β c.b1) (hm : c.m ≤ k) :
    ∃ (hm0 : 0 < c.m), dVec B c.m hm ⟨0, hm0⟩ ≤ (c.u0 : ℝ) / (S_NAT : ℝ) := by
  unfold checkW4FastShortCert at hchk
  simp only [Bool.and_eq_true] at hchk
  have hm0 : 0 < c.m := Nat.le_of_ble_eq_true hchk.1
  refine ⟨hm0, ?_⟩
  have h := checkFastCoord_sound (m := c.m) (β := c.β) (b1 := c.b1) (allowPref := false)
    (prefixSlackRhs := 0) (d0Rhs := 0) ⟨0, hm0⟩ true c.u0 c.cert hchk.2
    (dVec B c.m hm) (dVec_sum_zero B hclean.ind hm0 hm)
    (fun t hv => t.valid_sound hclean hm0 hm (fun h => by cases h) (fun h => by cases h) hv)
  simpa using h

/-- Sparse `L`/`U` step: either an exact `FastCoordCert` anchor, or `O(1)` LLL propagation! -/
inductive FastBoundStep where
  | anchor (val : Int) (cert : FastCoordCert)
  | lll    (val : Int)
  deriving Repr

def FastBoundStep.val : FastBoundStep → Int
  | .anchor v _ => v
  | .lll v      => v

def checkLSteps (m β b1 : Nat) (prefixSlackRhs d0Rhs : Int) : Nat → Int → List FastBoundStep → Bool
  | _, _, [] => true
  | j, prevL, .anchor v cert :: rest =>
      checkFastCoord m β b1 true prefixSlackRhs d0Rhs j false v cert &&
        checkLSteps m β b1 prefixSlackRhs d0Rhs (j + 1) v rest
  | j, prevL, .lll v :: rest =>
      Nat.ble 1 j && decide (v ≤ prevL - W4_LLL_RHS) &&
        checkLSteps m β b1 prefixSlackRhs d0Rhs (j + 1) v rest

def checkUStepsRev (m β b1 : Nat) (prefixSlackRhs d0Rhs : Int) : Nat → Int → List FastBoundStep → Bool
  | _, _, [] => true
  | j, nextU, .anchor v cert :: rest =>
      checkFastCoord m β b1 true prefixSlackRhs d0Rhs j true v cert &&
        checkUStepsRev m β b1 prefixSlackRhs d0Rhs (j - 1) v rest
  | j, nextU, .lll v :: rest =>
      Nat.ble (j + 2) m && decide (nextU + W4_LLL_RHS ≤ v) &&
        checkUStepsRev m β b1 prefixSlackRhs d0Rhs (j - 1) v rest

theorem checkLSteps_sound {m β b1 : Nat} {prefixSlackRhs d0Rhs : Int}
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (hsat : ∀ t : W4FastTerm, t.valid m β b1 true = true →
      (t.toConstraint prefixSlackRhs d0Rhs).satisfied (S_NAT : ℝ) d)
    (hlll : ∀ j : Nat, (hj : j + 1 < m) → d ⟨j, by omega⟩ ≤ d ⟨j + 1, hj⟩ + (W4_LLL_RHS : ℝ) / (S_NAT : ℝ)) :
    ∀ (steps : List FastBoundStep) (j : Nat) (prevL : Int) (hjlen : j + steps.length = m),
      (∀ (hj : 0 < j), (prevL : ℝ) / (S_NAT : ℝ) ≤ d ⟨j - 1, by omega⟩) →
      checkLSteps m β b1 prefixSlackRhs d0Rhs j prevL steps = true →
      ∀ (i : Fin m), j ≤ i.val → ((steps.getD (i.val - j) (.lll 0)).val : ℝ) / (S_NAT : ℝ) ≤ d i
  | [], j, _, hjlen, _, _, i, hij => by
    simp only [List.length_nil, Nat.add_zero] at hjlen; omega
  | .anchor v cert :: rest, j, prevL, hjlen, _, hchk, i, hij => by
    simp only [List.length_cons] at hjlen
    have hjm : j < m := by omega
    unfold checkLSteps at hchk; simp only [Bool.and_eq_true] at hchk
    have hv : (v : ℝ) / (S_NAT : ℝ) ≤ d ⟨j, hjm⟩ := by
      simpa using checkFastCoord_sound ⟨j, hjm⟩ false v cert hchk.1 d hsum0 hsat
    by_cases hji : i.val = j
    · have : i = ⟨j, hjm⟩ := Fin.ext hji; subst this; simpa [FastBoundStep.val] using hv
    · have hgt : j + 1 ≤ i.val := by omega
      have hsub : i.val - j = (i.val - (j + 1)) + 1 := by omega
      have ih := checkLSteps_sound d hsum0 hsat hlll rest (j + 1) v (by omega)
        (fun _ => by simpa using hv) hchk.2 i hgt
      simpa [hsub] using ih
  | .lll v :: rest, j, prevL, hjlen, hprev, hchk, i, hij => by
    simp only [List.length_cons] at hjlen
    have hjm : j < m := by omega
    unfold checkLSteps at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hj1 : 0 < j := Nat.le_of_ble_eq_true hchk.1.1
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
    have hvR : (v : ℝ) ≤ (prevL : ℝ) - (W4_LLL_RHS : ℝ) := by exact_mod_cast hchk.1.2
    have hp := hprev hj1
    have hl := hlll (j - 1) (by omega)
    have hjm1 : (⟨j - 1 + 1, by omega⟩ : Fin m) = ⟨j, hjm⟩ := by ext; simp; omega
    rw [hjm1] at hl
    have hv : (v : ℝ) / (S_NAT : ℝ) ≤ d ⟨j, hjm⟩ := by
      have h1 : (v : ℝ) / (S_NAT : ℝ) ≤ (prevL : ℝ) / (S_NAT : ℝ) - (W4_LLL_RHS : ℝ) / (S_NAT : ℝ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right hvR hS.le
      linarith
    by_cases hji : i.val = j
    · have : i = ⟨j, hjm⟩ := Fin.ext hji; subst this; simpa [FastBoundStep.val] using hv
    · have hgt : j + 1 ≤ i.val := by omega
      have hsub : i.val - j = (i.val - (j + 1)) + 1 := by omega
      have ih := checkLSteps_sound d hsum0 hsat hlll rest (j + 1) v (by omega)
        (fun _ => by simpa using hv) hchk.2 i hgt
      simpa [hsub] using ih

theorem checkUStepsRev_sound {m β b1 : Nat} {prefixSlackRhs d0Rhs : Int}
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (hsat : ∀ t : W4FastTerm, t.valid m β b1 true = true →
      (t.toConstraint prefixSlackRhs d0Rhs).satisfied (S_NAT : ℝ) d)
    (hlll : ∀ j : Nat, (hj : j + 1 < m) → d ⟨j, by omega⟩ ≤ d ⟨j + 1, hj⟩ + (W4_LLL_RHS : ℝ) / (S_NAT : ℝ)) :
    ∀ (stepsRev : List FastBoundStep) (j : Nat) (nextU : Int),
      stepsRev.length = j + 1 ∨ (stepsRev = [] ∧ j = 0) →
      j < m →
      (∀ (hj : j + 1 < m), d ⟨j + 1, hj⟩ ≤ (nextU : ℝ) / (S_NAT : ℝ)) →
      checkUStepsRev m β b1 prefixSlackRhs d0Rhs j nextU stepsRev = true →
      ∀ (i : Fin m), i.val < stepsRev.length →
        d i ≤ ((stepsRev.getD (j - i.val) (.lll 0)).val : ℝ) / (S_NAT : ℝ)
  | [], _, _, _, _, _, _, _, hi => by simp at hi
  | .anchor v cert :: rest, j, nextU, hlen, hjm, _, hchk, i, hi => by
    have hlen' : rest.length = j := by rcases hlen with h | ⟨h, _⟩ <;> simp at h; omega
    unfold checkUStepsRev at hchk; simp only [Bool.and_eq_true] at hchk
    have hv : d ⟨j, hjm⟩ ≤ (v : ℝ) / (S_NAT : ℝ) := by
      simpa using checkFastCoord_sound ⟨j, hjm⟩ true v cert hchk.1 d hsum0 hsat
    by_cases hji : i.val = j
    · have : i = ⟨j, hjm⟩ := Fin.ext hji; subst this; simpa [FastBoundStep.val] using hv
    · have hlt : i.val < j := by simp only [List.length_cons] at hi; omega
      have hjpos : 0 < j := by omega
      have hsub : j - i.val = ((j - 1) - i.val) + 1 := by omega
      have hlenR : rest.length = (j - 1) + 1 ∨ (rest = [] ∧ j - 1 = 0) := Or.inl (by omega)
      have ih := checkUStepsRev_sound d hsum0 hsat hlll rest (j - 1) v hlenR (by omega)
        (fun hj1 => by have : (⟨j - 1 + 1, hj1⟩ : Fin m) = ⟨j, hjm⟩ := by ext; simp; omega
                       rw [this]; exact hv)
        hchk.2 i (by omega)
      simpa [hsub] using ih
  | .lll v :: rest, j, nextU, hlen, hjm, hnext, hchk, i, hi => by
    have hlen' : rest.length = j := by rcases hlen with h | ⟨h, _⟩ <;> simp at h; omega
    unfold checkUStepsRev at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hj1 : j + 1 < m := by have := Nat.le_of_ble_eq_true hchk.1.1; omega
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
    have hvR : (nextU : ℝ) + (W4_LLL_RHS : ℝ) ≤ (v : ℝ) := by exact_mod_cast hchk.1.2
    have hn := hnext hj1
    have hl := hlll j hj1
    have hv : d ⟨j, hjm⟩ ≤ (v : ℝ) / (S_NAT : ℝ) := by
      have h1 : (nextU : ℝ) / (S_NAT : ℝ) + (W4_LLL_RHS : ℝ) / (S_NAT : ℝ) ≤ (v : ℝ) / (S_NAT : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hvR hS.le
      linarith
    by_cases hji : i.val = j
    · have : i = ⟨j, hjm⟩ := Fin.ext hji; subst this; simpa [FastBoundStep.val] using hv
    · have hlt : i.val < j := by simp only [List.length_cons] at hi; omega
      have hjpos : 0 < j := by omega
      have hsub : j - i.val = ((j - 1) - i.val) + 1 := by omega
      have hlenR : rest.length = (j - 1) + 1 ∨ (rest = [] ∧ j - 1 = 0) := Or.inl (by omega)
      have ih := checkUStepsRev_sound d hsum0 hsat hlll rest (j - 1) v hlenR (by omega)
        (fun hj' => by have : (⟨j - 1 + 1, hj'⟩ : Fin m) = ⟨j, hjm⟩ := by ext; simp; omega
                       rw [this]; exact hv)
        hchk.2 i (by omega)
      simpa [hsub] using ih

/-- Ultra-compact `FastDlCert` — ZERO `w`, ZERO `c`, ONLY 5 fields + 4-packed `List Nat` terms! -/
structure FastDlCert where
  cut     : Int
  rhsPoly : Int
  lamEq   : Int
  terms   : List Nat
  mBound  : Int
  deriving Repr

/-- Single-pass `O(m)` lockstep scan over `(evs, L, U)` computing BOTH `w_i` and `c_i` on the fly! -/
def checkFastDlScan (cut : Int) (lamP lamN : Nat) :
    Nat → Nat → Nat → List Ev → List Int → List Int → Int → Option Int
  | _, _, _, _, [], [], sumC => some sumC
  | i, prefP, prefN, evs, l :: ls, u :: us, sumC =>
      if decide (l ≤ u) then
        let (pp, pn, prefP', prefN', evs') :=
          match evs with
          | [] => (0, 0, prefP, prefN, [])
          | e :: rest =>
              if Nat.beq e.idx i then (e.pp, e.pn, prefP + e.dp, prefN + e.dn, rest)
              else (0, 0, prefP, prefN, e :: rest)
        let w : Int := ((pp + prefP' + lamP : Nat) : Int) - ((pn + prefN' + lamN : Nat) : Int)
        let c0 := max (needCFast cut w l) (needCFast cut w u)
        let c := if decide (l < cut) && decide (cut < u) then max c0 (needCFast cut w cut) else c0
        checkFastDlScan cut lamP lamN (i + 1) prefP' prefN' evs' ls us (sumC + c)
      else none
  | _, _, _, _, _, _, _ => none

theorem checkFastDlScan_sound {m : Nat} (cut : Int) (lamP lamN : Nat) (d : Fin m → ℝ) :
    ∀ (ls us : List Int) (i prefP prefN : Nat) (evs : List Ev) (acc sumC : Int),
      i + ls.length = m →
      evSortedFrom i evs →
      (∀ (j : Fin m), i ≤ j.val →
        (ls.getD (j.val - i) 0 : ℝ) / (S_NAT : ℝ) ≤ d j ∧
        d j ≤ (us.getD (j.val - i) 0 : ℝ) / (S_NAT : ℝ)) →
      checkFastDlScan cut lamP lamN i prefP prefN evs ls us acc = some sumC →
      (∑ j : Fin m, if i ≤ j.val then psiG (Real.exp ((cut : ℝ) / (2 * (S_NAT : ℝ)))) (d j) /
          (Real.exp ((cut : ℝ) / (2 * (S_NAT : ℝ)))) ^ 2 else 0) ≤
        (evalEvs d evs + (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * rangeSum d i m) / (S_NAT : ℝ) +
        ((sumC - acc : Int) : ℝ) / (S_NAT : ℝ)
  | [], [], i, prefP, prefN, evs, acc, sumC, hi, hs, _, hchk => by
    unfold checkFastDlScan at hchk; injection hchk with hsum; subst hsum
    simp only [List.length_nil, Nat.add_zero] at hi; subst hi
    rw [evalEvs_zero_of_ge d hs, rangeSum_zero_of_ge d le_rfl]
    have hz : (∑ j : Fin i, if i ≤ j.val then psiG (Real.exp ((cut : ℝ) / (2 * (S_NAT : ℝ)))) (d j) /
        (Real.exp ((cut : ℝ) / (2 * (S_NAT : ℝ)))) ^ 2 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _; rw [if_neg (by omega)]
    rw [hz]; simp
  | l :: ls, u :: us, i, prefP, prefN, evs, acc, sumC, hi, hs, hLU, hchk => by
    simp only [List.length_cons] at hi
    have him : i < m := by omega
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
    set t := Real.exp ((cut : ℝ) / (2 * (S_NAT : ℝ)))
    have ht_pos : 0 < t := Real.exp_pos _
    have h2logt : 2 * Real.log t = (cut : ℝ) / (S_NAT : ℝ) := by dsimp only [t]; rw [Real.log_exp]; ring
    have hdi := hLU ⟨i, him⟩ le_rfl
    simp only [Nat.sub_self, List.getD_cons_zero] at hdi
    have hpt : ptVal d i = d ⟨i, him⟩ := by unfold ptVal; rw [dif_pos him]
    have hsplit : (∑ j : Fin m, if i ≤ j.val then psiG t (d j) / t ^ 2 else 0) =
        psiG t (d ⟨i, him⟩) / t ^ 2 + (∑ j : Fin m, if i + 1 ≤ j.val then psiG t (d j) / t ^ 2 else 0) := by
      have hr : (∑ j : Fin m, if i ≤ j.val then psiG t (d j) / t ^ 2 else 0) =
          (∑ j : Fin m, ((if j = ⟨i, him⟩ then psiG t (d j) / t ^ 2 else 0) +
            (if i + 1 ≤ j.val then psiG t (d j) / t ^ 2 else 0))) := by
        apply Finset.sum_congr rfl; intro j _
        by_cases hji : j = ⟨i, him⟩
        · subst hji; simp
        · have : j.val ≠ i := fun h => hji (Fin.ext h)
          by_cases hle : i ≤ j.val
          · have hgt : i + 1 ≤ j.val := by omega
            simp [hji, hle, hgt]
          · have hng : ¬ (i + 1 ≤ j.val) := by omega
            simp [hji, hle, hng]
      rw [hr, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
    have hcoord_gen : ∀ (w : Int), l ≤ u →
        let c0 := max (needCFast cut w l) (needCFast cut w u)
        let c := if decide (l < cut) && decide (cut < u) then max c0 (needCFast cut w cut) else c0
        psiG t (d ⟨i, him⟩) / t ^ 2 ≤ ((w : ℝ) / (S_NAT : ℝ)) * d ⟨i, him⟩ + (c : ℝ) / (S_NAT : ℝ) := by
      intro w hlu c0 c
      have hc_l : needCFast cut w l ≤ c := by
        dsimp only [c, c0]; split_ifs
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
        · exact le_max_left _ _
      have hc_u : needCFast cut w u ≤ c := by
        dsimp only [c, c0]; split_ifs
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · exact le_max_right _ _
      have hl_ok := needCFast_sound cut w c l hc_l
      have hu_ok := needCFast_sound cut w c u hc_u
      by_cases hstr : l < cut ∧ cut < u
      · have hmb : (decide (l < cut) && decide (cut < u)) = true := by simp [hstr.1, hstr.2]
        have hc_m : needCFast cut w cut ≤ c := by dsimp only [c]; rw [if_pos hmb]; exact le_max_right _ _
        have hm_ok := needCFast_sound cut w c cut hc_m
        by_cases hle_c : d ⟨i, him⟩ ≤ (cut : ℝ) / (S_NAT : ℝ)
        · exact psiG_div_sq_le_linear_on_subinterval ht_pos
            (div_le_div_of_nonneg_right (by exact_mod_cast le_of_lt hstr.1) hS.le)
            (Or.inl (by rw [h2logt])) hl_ok hm_ok (d ⟨i, him⟩) hdi.1 hle_c
        · exact psiG_div_sq_le_linear_on_subinterval ht_pos
            (div_le_div_of_nonneg_right (by exact_mod_cast le_of_lt hstr.2) hS.le)
            (Or.inr (by rw [h2logt])) hm_ok hu_ok (d ⟨i, him⟩) (le_of_not_ge hle_c) hdi.2
      · have hno : (u : ℝ) / (S_NAT : ℝ) ≤ 2 * Real.log t ∨ 2 * Real.log t ≤ (l : ℝ) / (S_NAT : ℝ) := by
          rw [h2logt]
          by_cases h1 : u ≤ cut
          · exact Or.inl (div_le_div_of_nonneg_right (by exact_mod_cast h1) hS.le)
          · exact Or.inr (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : cut ≤ l)) hS.le)
        exact psiG_div_sq_le_linear_on_subinterval ht_pos
          (div_le_div_of_nonneg_right (by exact_mod_cast hlu) hS.le)
          hno hl_ok hu_ok (d ⟨i, him⟩) hdi.1 hdi.2
    unfold checkFastDlScan at hchk
    by_cases hluB : decide (l ≤ u) = true
    · rw [if_pos hluB] at hchk
      have hlu : l ≤ u := of_decide_eq_true hluB
      have hLU' : ∀ j : Fin m, i + 1 ≤ j.val →
          (ls.getD (j.val - (i + 1)) 0 : ℝ) / (S_NAT : ℝ) ≤ d j ∧
          d j ≤ (us.getD (j.val - (i + 1)) 0 : ℝ) / (S_NAT : ℝ) := fun j hj => by
        have hsub : j.val - i = (j.val - (i + 1)) + 1 := by omega
        simpa [hsub] using hLU j (by omega)
      cases evs with
      | nil =>
        dsimp only at hchk
        set w : Int := ((0 + prefP + lamP : Nat) : Int) - ((0 + prefN + lamN : Nat) : Int)
        set c0 := max (needCFast cut w l) (needCFast cut w u)
        set c := if decide (l < cut) && decide (cut < u) then max c0 (needCFast cut w cut) else c0
        have ih : (∑ j : Fin m, if i + 1 ≤ j.val then psiG t (d j) / t ^ 2 else 0) ≤
            (evalEvs d [] + (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * rangeSum d (i + 1) m) / (S_NAT : ℝ) +
            ((sumC - (acc + c) : Int) : ℝ) / (S_NAT : ℝ) :=
          checkFastDlScan_sound cut lamP lamN d ls us (i + 1) prefP prefN [] (acc + c) sumC (by omega) trivial hLU' hchk
        have hcoord : psiG t (d ⟨i, him⟩) / t ^ 2 ≤ ((w : ℝ) / (S_NAT : ℝ)) * d ⟨i, him⟩ + (c : ℝ) / (S_NAT : ℝ) :=
          hcoord_gen w hlu
        have hwR : (w : ℝ) = ((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ)) := by
          dsimp only [w]; push_cast; ring
        rw [hsplit, rangeSum_cons_at d him, hpt]
        simp only [evalEvs] at ih ⊢
        set R1 := rangeSum d (i + 1) m
        have hrew : (0 + (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * (d ⟨i, him⟩ + R1)) / (S_NAT : ℝ) +
            ((sumC - acc : Int) : ℝ) / (S_NAT : ℝ) =
            ((w : ℝ) / (S_NAT : ℝ)) * d ⟨i, him⟩ + (c : ℝ) / (S_NAT : ℝ) +
            ((0 + (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * R1) / (S_NAT : ℝ) +
              ((sumC - (acc + c) : Int) : ℝ) / (S_NAT : ℝ)) := by
          rw [hwR]; push_cast; ring
        linarith
      | cons e rest =>
        dsimp only at hchk
        by_cases hei : Nat.beq e.idx i = true
        · rw [if_pos hei] at hchk; dsimp only at hchk
          have hidx : e.idx = i := Nat.eq_of_beq_eq_true hei
          set w : Int := ((e.pp + (prefP + e.dp) + lamP : Nat) : Int) - ((e.pn + (prefN + e.dn) + lamN : Nat) : Int)
          set c0 := max (needCFast cut w l) (needCFast cut w u)
          set c := if decide (l < cut) && decide (cut < u) then max c0 (needCFast cut w cut) else c0
          have hs' : evSortedFrom (i + 1) rest := by rw [← hidx]; exact hs.2
          have ih : (∑ j : Fin m, if i + 1 ≤ j.val then psiG t (d j) / t ^ 2 else 0) ≤
              (evalEvs d rest + ((((prefP + e.dp : Nat) : ℝ) - ((prefN + e.dn : Nat) : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * rangeSum d (i + 1) m) / (S_NAT : ℝ) +
              ((sumC - (acc + c) : Int) : ℝ) / (S_NAT : ℝ) :=
            checkFastDlScan_sound cut lamP lamN d ls us (i + 1) (prefP + e.dp) (prefN + e.dn) rest (acc + c) sumC (by omega) hs' hLU' hchk
          have hcoord : psiG t (d ⟨i, him⟩) / t ^ 2 ≤ ((w : ℝ) / (S_NAT : ℝ)) * d ⟨i, him⟩ + (c : ℝ) / (S_NAT : ℝ) :=
            hcoord_gen w hlu
          have hwR : (w : ℝ) = ((e.pp : ℝ) - (e.pn : ℝ)) + ((e.dp : ℝ) - (e.dn : ℝ)) +
              (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) := by
            dsimp only [w]; push_cast; ring
          rw [hsplit, evalEvs, hidx, rangeSum_cons_at d him, hpt]
          simp only [Nat.cast_add] at ih
          set R1 := rangeSum d (i + 1) m
          set E1 := evalEvs d rest
          have hrew : (((e.pp : ℝ) - (e.pn : ℝ)) * d ⟨i, him⟩ + ((e.dp : ℝ) - (e.dn : ℝ)) * (d ⟨i, him⟩ + R1) +
              E1 + (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * (d ⟨i, him⟩ + R1)) / (S_NAT : ℝ) +
              ((sumC - acc : Int) : ℝ) / (S_NAT : ℝ) =
              ((w : ℝ) / (S_NAT : ℝ)) * d ⟨i, him⟩ + (c : ℝ) / (S_NAT : ℝ) +
              ((E1 + (((prefP : ℝ) + (e.dp : ℝ) - ((prefN : ℝ) + (e.dn : ℝ))) + ((lamP : ℝ) - (lamN : ℝ))) * R1) / (S_NAT : ℝ) +
                ((sumC - (acc + c) : Int) : ℝ) / (S_NAT : ℝ)) := by
            rw [hwR]; push_cast; ring
          linarith
        · rw [if_neg hei] at hchk; dsimp only at hchk
          have hgt : i + 1 ≤ e.idx := by
            have h1 := hs.1; have h2 : e.idx ≠ i := fun h => hei (by subst h; simp); omega
          set w : Int := ((0 + prefP + lamP : Nat) : Int) - ((0 + prefN + lamN : Nat) : Int)
          set c0 := max (needCFast cut w l) (needCFast cut w u)
          set c := if decide (l < cut) && decide (cut < u) then max c0 (needCFast cut w cut) else c0
          have hs' : evSortedFrom (i + 1) (e :: rest) := ⟨hgt, hs.2⟩
          have ih : (∑ j : Fin m, if i + 1 ≤ j.val then psiG t (d j) / t ^ 2 else 0) ≤
              (evalEvs d (e :: rest) + (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * rangeSum d (i + 1) m) / (S_NAT : ℝ) +
              ((sumC - (acc + c) : Int) : ℝ) / (S_NAT : ℝ) :=
            checkFastDlScan_sound cut lamP lamN d ls us (i + 1) prefP prefN (e :: rest) (acc + c) sumC (by omega) hs' hLU' hchk
          have hcoord : psiG t (d ⟨i, him⟩) / t ^ 2 ≤ ((w : ℝ) / (S_NAT : ℝ)) * d ⟨i, him⟩ + (c : ℝ) / (S_NAT : ℝ) :=
            hcoord_gen w hlu
          have hwR : (w : ℝ) = ((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ)) := by
            dsimp only [w]; push_cast; ring
          rw [hsplit, rangeSum_cons_at d him, hpt]
          set R1 := rangeSum d (i + 1) m
          set E1 := evalEvs d (e :: rest)
          have hrew : (E1 + (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * (d ⟨i, him⟩ + R1)) / (S_NAT : ℝ) +
              ((sumC - acc : Int) : ℝ) / (S_NAT : ℝ) =
              ((w : ℝ) / (S_NAT : ℝ)) * d ⟨i, him⟩ + (c : ℝ) / (S_NAT : ℝ) +
              ((E1 + (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * R1) / (S_NAT : ℝ) +
                ((sumC - (acc + c) : Int) : ℝ) / (S_NAT : ℝ)) := by
            rw [hwR]; push_cast; ring
          linarith
    · rw [if_neg hluB] at hchk; cases hchk
  | [], _ :: _, _, _, _, _, _, _, _, _, _, hchk => by cases hchk
  | _ :: _, [], _, _, _, _, _, _, _, _, _, hchk => by cases hchk

def checkFastDlCert (m β b1 : Nat) (prefixSlackRhs d0Rhs : Int) (L U : List Int) (cert : FastDlCert) : Bool :=
  match accumPackedTerms m β b1 true prefixSlackRhs d0Rhs cert.terms [] 0 with
  | none => false
  | some (evs, rhsAcc) =>
      let (lamP, lamN) := splitInt cert.lamEq
      match checkFastDlScan cert.cut lamP lamN 0 0 0 evs L U 0 with
      | none => false
      | some sumC =>
          decide (rhsAcc ≤ cert.rhsPoly) &&
            decide (cert.rhsPoly + sumC * S_INT ≤ cert.mBound * S_INT)

theorem checkFastDlCert_sound {m β b1 : Nat} {prefixSlackRhs d0Rhs : Int}
    (L U : List Int) (hLlen : L.length = m) (cert : FastDlCert)
    (hchk : checkFastDlCert m β b1 prefixSlackRhs d0Rhs L U cert = true)
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (hsat : ∀ t : W4FastTerm, t.valid m β b1 true = true →
      (t.toConstraint prefixSlackRhs d0Rhs).satisfied (S_NAT : ℝ) d)
    (hLU : ∀ j : Fin m, (L.getD j.val 0 : ℝ) / (S_NAT : ℝ) ≤ d j ∧ d j ≤ (U.getD j.val 0 : ℝ) / (S_NAT : ℝ)) :
    let t := Real.exp ((cert.cut : ℝ) / (2 * (S_NAT : ℝ)))
    (∑ i : Fin m, psiG t (d i) / t ^ 2) ≤ (cert.mBound : ℝ) / (S_NAT : ℝ) := by
  intro t
  unfold checkFastDlCert at hchk
  cases hacc : accumPackedTerms m β b1 true prefixSlackRhs d0Rhs cert.terms [] 0 with
  | none => rw [hacc] at hchk; cases hchk
  | some res =>
    rcases res with ⟨evs, rhsAcc⟩
    rw [hacc] at hchk; dsimp only at hchk
    cases hsc : checkFastDlScan cert.cut (splitInt cert.lamEq).1 (splitInt cert.lamEq).2 0 0 0 evs L U 0 with
    | none => rw [hsc] at hchk; cases hchk
    | some sumC =>
      rw [hsc] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨hrhs, hmb⟩
      obtain ⟨hsEvs, hleEvs⟩ := accumPackedTerms_sound d hsat cert.terms [] 0 trivial hacc
      simp only [evalEvs, sub_zero] at hleEvs
      have hscan := checkFastDlScan_sound cert.cut (splitInt cert.lamEq).1 (splitInt cert.lamEq).2 d L U 0 0 0 evs 0 sumC
        (by omega) hsEvs (fun j _ => by simpa using hLU j) hsc
      have hfull : (∑ j : Fin m, if 0 ≤ j.val then psiG t (d j) / t ^ 2 else 0) =
          ∑ j : Fin m, psiG t (d j) / t ^ 2 := by
        apply Finset.sum_congr rfl; intro j _; simp
      have hsum_range : rangeSum d 0 m = 0 := by
        unfold rangeSum
        have : ∀ i : Fin m, (if 0 ≤ i.val ∧ i.val < m then d i else 0) = d i := fun i => if_pos ⟨Nat.zero_le _, i.isLt⟩
        simp_rw [this]; exact hsum0
      rw [hfull, hsum_range, mul_zero, add_zero] at hscan
      simp only [sub_zero] at hscan
      have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
      have hrhsR : (rhsAcc : ℝ) ≤ (cert.rhsPoly : ℝ) := by exact_mod_cast hrhs
      have hdiv1 : evalEvs d evs / (S_NAT : ℝ) ≤ (cert.rhsPoly : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ)) := by
        have h1 : evalEvs d evs ≤ (cert.rhsPoly : ℝ) / (S_NAT : ℝ) :=
          le_trans hleEvs (div_le_div_of_nonneg_right hrhsR hS.le)
        rw [← div_div]; exact div_le_div_of_nonneg_right h1 hS.le
      have hmbR : (cert.rhsPoly : ℝ) + (sumC : ℝ) * (S_NAT : ℝ) ≤ (cert.mBound : ℝ) * (S_NAT : ℝ) := by
        have h1 := (Int.cast_le (R := ℝ)).mpr hmb
        simp only [Int.cast_add, Int.cast_mul] at h1
        exact h1
      have hdiv2 : (cert.rhsPoly : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ)) + (sumC : ℝ) / (S_NAT : ℝ) ≤
          (cert.mBound : ℝ) / (S_NAT : ℝ) := by
        have h1 : (cert.rhsPoly : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ)) + (sumC : ℝ) / (S_NAT : ℝ) =
            ((cert.rhsPoly : ℝ) + (sumC : ℝ) * (S_NAT : ℝ)) / ((S_NAT : ℝ) * (S_NAT : ℝ)) := by field_simp [hS.ne']
        have h2 : (cert.mBound : ℝ) / (S_NAT : ℝ) = ((cert.mBound : ℝ) * (S_NAT : ℝ)) / ((S_NAT : ℝ) * (S_NAT : ℝ)) := by
          field_simp [hS.ne']
        rw [h1, h2]; exact div_le_div_of_nonneg_right hmbR (by positivity)
      linarith

/-- Ultra-compact `FastDxCert` — ZERO `w`, ZERO `zeroMask`, ONLY 6 fields + 4-packed `List Nat` terms! -/
structure FastDxCert where
  vLo     : Int
  vHi     : Int
  rhsPoly : Int
  lamEq   : Int
  terms   : List Nat
  mBound  : Int
  deriving Repr

/-- Single-pass `O(m)` lockstep scan over `(evs, L)` computing `w_i` & zero-mask on the fly! -/
def checkFastDxScan (vHi : Int) (lamP lamN : Nat) :
    Nat → Nat → Nat → List Ev → List Int → Int → Int → Option (Int × Int)
  | _, _, _, _, [], actCnt, sumW => some (actCnt, sumW)
  | i, prefP, prefN, evs, l :: ls, actCnt, sumW =>
      let (pp, pn, prefP', prefN', evs') :=
        match evs with
        | [] => (0, 0, prefP, prefN, [])
        | e :: rest =>
            if Nat.beq e.idx i then (e.pp, e.pn, prefP + e.dp, prefN + e.dn, rest)
            else (0, 0, prefP, prefN, e :: rest)
      let w : Int := ((pp + prefP' + lamP : Nat) : Int) - ((pn + prefN' + lamN : Nat) : Int)
      if (w == 0) && decide (vHi - TWO_LN2_LO < l) then
        checkFastDxScan vHi lamP lamN (i + 1) prefP' prefN' evs' ls actCnt sumW
      else if decide (0 ≤ w) && decide (w ≤ SLOPE_LO) then
        checkFastDxScan vHi lamP lamN (i + 1) prefP' prefN' evs' ls (actCnt + 1) (sumW + w)
      else none

theorem checkFastDxScan_sound {m : Nat} (vLo vHi : Int) (lamP lamN : Nat) (s : ℝ)
    (hs_lo : Real.exp ((vLo : ℝ) / (2 * (S_NAT : ℝ))) ≤ s)
    (hs_hi : s ≤ Real.exp ((vHi : ℝ) / (2 * (S_NAT : ℝ))))
    (d : Fin m → ℝ) (ls : List Int) :
    ∀ (i prefP prefN : Nat) (evs : List Ev) (a0 s0 actCnt sumW : Int),
      i + ls.length = m →
      evSortedFrom i evs →
      (∀ (j : Fin m), i ≤ j.val → (ls.getD (j.val - i) 0 : ℝ) / (S_NAT : ℝ) ≤ d j) →
      checkFastDxScan vHi lamP lamN i prefP prefN evs ls a0 s0 = some (actCnt, sumW) →
      (∑ j : Fin m, if i ≤ j.val then psiH s (d j) / s ^ 2 else 0) ≤
        ((actCnt - a0 : Int) : ℝ) / 4 +
        (evalEvs d evs + (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * rangeSum d i m) / (S_NAT : ℝ) +
        (((sumW - s0 : Int) : ℝ) / (S_NAT : ℝ)) * (((TWO_LN2_HI - vLo : Int) : ℝ) / (S_NAT : ℝ)) := by
  induction ls with
  | nil =>
    intro i prefP prefN evs a0 s0 actCnt sumW hi hs _ hchk
    unfold checkFastDxScan at hchk; injection hchk with hp; injection hp with h1 h2; subst h1; subst h2
    simp only [List.length_nil, Nat.add_zero] at hi; subst hi
    rw [evalEvs_zero_of_ge d hs, rangeSum_zero_of_ge d le_rfl]
    have hz : (∑ j : Fin i, if i ≤ j.val then psiH s (d j) / s ^ 2 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _; rw [if_neg (by omega)]
    rw [hz]; simp
  | cons l ls ihLs =>
    intro i prefP prefN evs a0 s0 actCnt sumW hi hs hL hchk
    simp only [List.length_cons] at hi
    have him : i < m := by omega
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
    have hs0_pos : 0 < Real.exp ((vLo : ℝ) / (2 * (S_NAT : ℝ))) := Real.exp_pos _
    have hs_pos : 0 < s := lt_of_lt_of_le hs0_pos hs_lo
    have hdi := hL ⟨i, him⟩ le_rfl
    simp only [Nat.sub_self, List.getD_cons_zero] at hdi
    have hpt : ptVal d i = d ⟨i, him⟩ := by unfold ptVal; rw [dif_pos him]
    have hsplit : (∑ j : Fin m, if i ≤ j.val then psiH s (d j) / s ^ 2 else 0) =
        psiH s (d ⟨i, him⟩) / s ^ 2 + (∑ j : Fin m, if i + 1 ≤ j.val then psiH s (d j) / s ^ 2 else 0) := by
      have hr : (∑ j : Fin m, if i ≤ j.val then psiH s (d j) / s ^ 2 else 0) =
          (∑ j : Fin m, ((if j = ⟨i, him⟩ then psiH s (d j) / s ^ 2 else 0) +
            (if i + 1 ≤ j.val then psiH s (d j) / s ^ 2 else 0))) := by
        apply Finset.sum_congr rfl; intro j _
        by_cases hji : j = ⟨i, him⟩
        · subst hji; simp
        · have : j.val ≠ i := fun h => hji (Fin.ext h)
          by_cases hle : i ≤ j.val
          · have hgt : i + 1 ≤ j.val := by omega
            simp [hji, hle, hgt]
          · have hng : ¬ (i + 1 ≤ j.val) := by omega
            simp [hji, hle, hng]
      rw [hr, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
    have hL' : ∀ j : Fin m, i + 1 ≤ j.val → (ls.getD (j.val - (i + 1)) 0 : ℝ) / (S_NAT : ℝ) ≤ d j := fun j hj => by
      have hsub : j.val - i = (j.val - (i + 1)) + 1 := by omega
      simpa [hsub] using hL j (by omega)
    have hzero_step : vHi - TWO_LN2_LO < l → psiH s (d ⟨i, him⟩) / s ^ 2 = 0 := fun hlt => by
      have h2log1 : 2 * Real.log (Real.exp ((vHi : ℝ) / (2 * (S_NAT : ℝ)))) = (vHi : ℝ) / (S_NAT : ℝ) := by
        rw [Real.log_exp]; ring
      have hgt : 2 * Real.log (Real.exp ((vHi : ℝ) / (2 * (S_NAT : ℝ)))) - 2 * Real.log 2 < d ⟨i, him⟩ := by
        rw [h2log1]
        have h2lo := two_log_two_bounds.1
        have hltR : ((vHi - TWO_LN2_LO : Int) : ℝ) / (S_NAT : ℝ) < (l : ℝ) / (S_NAT : ℝ) :=
          div_lt_div_of_pos_right (by exact_mod_cast hlt) hS
        push_cast at hltR; rw [sub_div] at hltR; linarith
      exact psiH_div_sq_eq_zero_of_gt hs_pos hs_hi hgt
    have hact_step : ∀ (w : Int), 0 ≤ w → w ≤ SLOPE_LO →
        psiH s (d ⟨i, him⟩) / s ^ 2 ≤ (1 / 4 : ℝ) + ((w : ℝ) / (S_NAT : ℝ)) * d ⟨i, him⟩ +
          ((w : ℝ) / (S_NAT : ℝ)) * (((TWO_LN2_HI - vLo : Int) : ℝ) / (S_NAT : ℝ)) := fun w hw0 hw1 => by
      have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hslope_pos : (0 : ℝ) < 3 / (8 * Real.log 2) := by positivity
      have hw_nn : (0 : ℝ) ≤ (w : ℝ) / (S_NAT : ℝ) := div_nonneg (by exact_mod_cast hw0) hS.le
      have hw_le_slope : (w : ℝ) / (S_NAT : ℝ) ≤ 3 / (8 * Real.log 2) :=
        le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hw1) hS.le) slope_bounds.1
      set θ : ℝ := ((w : ℝ) / (S_NAT : ℝ)) / (3 / (8 * Real.log 2))
      have hθ0 : 0 ≤ θ := div_nonneg hw_nn hslope_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hslope_pos).mpr hw_le_slope
      have hmix := psiH_div_sq_le_mix hs0_pos hs_lo hθ0 hθ1 (d ⟨i, him⟩)
      have hθ_mul : θ * (3 / (8 * Real.log 2)) = (w : ℝ) / (S_NAT : ℝ) := div_mul_cancel₀ _ hslope_pos.ne'
      have h2log0 : 2 * Real.log (Real.exp ((vLo : ℝ) / (2 * (S_NAT : ℝ)))) = (vLo : ℝ) / (S_NAT : ℝ) := by
        rw [Real.log_exp]; ring
      have hcut_le : -(2 * Real.log (Real.exp ((vLo : ℝ) / (2 * (S_NAT : ℝ)))) - 2 * Real.log 2) ≤
          ((TWO_LN2_HI - vLo : Int) : ℝ) / (S_NAT : ℝ) := by
        rw [h2log0]; have h2hi := two_log_two_bounds.2; push_cast; rw [sub_div]; linarith
      have h1 : θ * ((3 / (8 * Real.log 2)) * (d ⟨i, him⟩ - (2 * Real.log (Real.exp ((vLo : ℝ) / (2 * (S_NAT : ℝ)))) - 2 * Real.log 2))) =
          ((w : ℝ) / (S_NAT : ℝ)) * d ⟨i, him⟩ + ((w : ℝ) / (S_NAT : ℝ)) * (-(2 * Real.log (Real.exp ((vLo : ℝ) / (2 * (S_NAT : ℝ)))) - 2 * Real.log 2)) := by
        rw [← mul_assoc, hθ_mul]; ring
      have h2 := mul_le_mul_of_nonneg_left hcut_le hw_nn
      linarith
    have hstep_comb : ∀ (w : Int) (prefP' prefN' : Nat) (evs' : List Ev),
        evSortedFrom (i + 1) evs' →
        (evalEvs d evs + (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * rangeSum d i m) =
          (w : ℝ) * d ⟨i, him⟩ + (evalEvs d evs' + (((prefP' : ℝ) - (prefN' : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * rangeSum d (i + 1) m) →
        (if (w == 0) && decide (vHi - TWO_LN2_LO < l) then
          checkFastDxScan vHi lamP lamN (i + 1) prefP' prefN' evs' ls a0 s0
        else if decide (0 ≤ w) && decide (w ≤ SLOPE_LO) then
          checkFastDxScan vHi lamP lamN (i + 1) prefP' prefN' evs' ls (a0 + 1) (s0 + w)
        else none) = some (actCnt, sumW) →
        (∑ j : Fin m, if i ≤ j.val then psiH s (d j) / s ^ 2 else 0) ≤
          ((actCnt - a0 : Int) : ℝ) / 4 +
          (evalEvs d evs + (((prefP : ℝ) - (prefN : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * rangeSum d i m) / (S_NAT : ℝ) +
          (((sumW - s0 : Int) : ℝ) / (S_NAT : ℝ)) * (((TWO_LN2_HI - vLo : Int) : ℝ) / (S_NAT : ℝ)) := by
      intro w prefP' prefN' evs' hs' hsplitEv hbr
      by_cases hzB : ((w == 0) && decide (vHi - TWO_LN2_LO < l)) = true
      · rw [if_pos hzB] at hbr
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hzB
        have ih := ihLs (i + 1) prefP' prefN' evs' a0 s0 actCnt sumW (by omega) hs' hL' hbr
        rw [hsplit, hzero_step hzB.2, zero_add, hsplitEv, hzB.1]; simp only [Int.cast_zero, zero_mul, zero_add]; exact ih
      · rw [if_neg hzB] at hbr
        by_cases haB : (decide (0 ≤ w) && decide (w ≤ SLOPE_LO)) = true
        · rw [if_pos haB] at hbr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at haB
          have ih := ihLs (i + 1) prefP' prefN' evs' (a0 + 1) (s0 + w) actCnt sumW (by omega) hs' hL' hbr
          have hcoord := hact_step w haB.1 haB.2
          rw [hsplit, hsplitEv]
          set E' := evalEvs d evs' + (((prefP' : ℝ) - (prefN' : ℝ)) + ((lamP : ℝ) - (lamN : ℝ))) * rangeSum d (i + 1) m
          set K := ((TWO_LN2_HI - vLo : Int) : ℝ) / (S_NAT : ℝ)
          have hrew : ((actCnt - a0 : Int) : ℝ) / 4 + ((w : ℝ) * d ⟨i, him⟩ + E') / (S_NAT : ℝ) +
              (((sumW - s0 : Int) : ℝ) / (S_NAT : ℝ)) * K =
              ((1 / 4 : ℝ) + ((w : ℝ) / (S_NAT : ℝ)) * d ⟨i, him⟩ + ((w : ℝ) / (S_NAT : ℝ)) * K) +
              (((actCnt - (a0 + 1) : Int) : ℝ) / 4 + E' / (S_NAT : ℝ) +
                (((sumW - (s0 + w) : Int) : ℝ) / (S_NAT : ℝ)) * K) := by
            push_cast; ring
          rw [hrew]; linarith
        · rw [if_neg haB] at hbr; cases hbr
    unfold checkFastDxScan at hchk
    cases evs with
    | nil =>
      dsimp only at hchk
      refine hstep_comb (((0 + prefP + lamP : Nat) : Int) - ((0 + prefN + lamN : Nat) : Int)) prefP prefN [] trivial ?_ hchk
      rw [rangeSum_cons_at d him, hpt]; simp only [evalEvs]; push_cast; ring
    | cons e rest =>
      dsimp only at hchk
      by_cases hei : Nat.beq e.idx i = true
      · rw [if_pos hei] at hchk; dsimp only at hchk
        have hidx : e.idx = i := Nat.eq_of_beq_eq_true hei
        have hs' : evSortedFrom (i + 1) rest := by rw [← hidx]; exact hs.2
        refine hstep_comb (((e.pp + (prefP + e.dp) + lamP : Nat) : Int) - ((e.pn + (prefN + e.dn) + lamN : Nat) : Int))
          (prefP + e.dp) (prefN + e.dn) rest hs' ?_ hchk
        rw [evalEvs, hidx, rangeSum_cons_at d him, hpt]; push_cast; ring
      · rw [if_neg hei] at hchk; dsimp only at hchk
        have hgt : i + 1 ≤ e.idx := by
          have h1 := hs.1; have h2 : e.idx ≠ i := fun h => hei (by subst h; simp); omega
        refine hstep_comb (((0 + prefP + lamP : Nat) : Int) - ((0 + prefN + lamN : Nat) : Int))
          prefP prefN (e :: rest) ⟨hgt, hs.2⟩ ?_ hchk
        rw [rangeSum_cons_at d him, hpt]; push_cast; ring

def checkFastDxCert (m β b1 : Nat) (prefixSlackRhs d0Rhs : Int) (L : List Int) (cert : FastDxCert) : Bool :=
  match accumPackedTerms m β b1 true prefixSlackRhs d0Rhs cert.terms [] 0 with
  | none => false
  | some (evs, rhsAcc) =>
      let (lamP, lamN) := splitInt cert.lamEq
      match checkFastDxScan cert.vHi lamP lamN 0 0 0 evs L 0 0 with
      | none => false
      | some (actCnt, sumW) =>
          let cutShift : Int := TWO_LN2_HI - cert.vLo
          decide (rhsAcc ≤ cert.rhsPoly) &&
            decide (4 * cert.rhsPoly + actCnt * S_INT * S_INT + 4 * sumW * cutShift ≤ 4 * cert.mBound * S_INT)

theorem checkFastDxCert_sound {m β b1 : Nat} {prefixSlackRhs d0Rhs : Int}
    (L : List Int) (hLlen : L.length = m) (cert : FastDxCert)
    (hchk : checkFastDxCert m β b1 prefixSlackRhs d0Rhs L cert = true)
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (hsat : ∀ t : W4FastTerm, t.valid m β b1 true = true →
      (t.toConstraint prefixSlackRhs d0Rhs).satisfied (S_NAT : ℝ) d)
    (hL : ∀ j : Fin m, (L.getD j.val 0 : ℝ) / (S_NAT : ℝ) ≤ d j)
    (s : ℝ) (hs_lo : Real.exp ((cert.vLo : ℝ) / (2 * (S_NAT : ℝ))) ≤ s)
    (hs_hi : s ≤ Real.exp ((cert.vHi : ℝ) / (2 * (S_NAT : ℝ)))) :
    (∑ i : Fin m, psiH s (d i) / s ^ 2) ≤ (cert.mBound : ℝ) / (S_NAT : ℝ) := by
  unfold checkFastDxCert at hchk
  cases hacc : accumPackedTerms m β b1 true prefixSlackRhs d0Rhs cert.terms [] 0 with
  | none => rw [hacc] at hchk; cases hchk
  | some resA =>
    rcases resA with ⟨evs, rhsAcc⟩
    rw [hacc] at hchk; dsimp only at hchk
    cases hsc : checkFastDxScan cert.vHi (splitInt cert.lamEq).1 (splitInt cert.lamEq).2 0 0 0 evs L 0 0 with
    | none => rw [hsc] at hchk; cases hchk
    | some resC =>
      rcases resC with ⟨actCnt, sumW⟩
      rw [hsc] at hchk; dsimp only at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨hrhs, hmb⟩
      obtain ⟨hsEvs, hleEvs⟩ := accumPackedTerms_sound d hsat cert.terms [] 0 trivial hacc
      simp only [evalEvs, sub_zero] at hleEvs
      have hscan := checkFastDxScan_sound cert.vLo cert.vHi (splitInt cert.lamEq).1 (splitInt cert.lamEq).2 s hs_lo hs_hi
        d L 0 0 0 evs 0 0 actCnt sumW (by omega) hsEvs (fun j _ => by simpa using hL j) hsc
      have hfull : (∑ j : Fin m, if 0 ≤ j.val then psiH s (d j) / s ^ 2 else 0) =
          ∑ j : Fin m, psiH s (d j) / s ^ 2 := by
        apply Finset.sum_congr rfl; intro j _; simp
      have hsum_range : rangeSum d 0 m = 0 := by
        unfold rangeSum
        have : ∀ i : Fin m, (if 0 ≤ i.val ∧ i.val < m then d i else 0) = d i := fun i => if_pos ⟨Nat.zero_le _, i.isLt⟩
        simp_rw [this]; exact hsum0
      rw [hfull, hsum_range, mul_zero, add_zero] at hscan
      simp only [sub_zero] at hscan
      have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
      have hrhsR : (rhsAcc : ℝ) ≤ (cert.rhsPoly : ℝ) := by exact_mod_cast hrhs
      have hdiv1 : evalEvs d evs / (S_NAT : ℝ) ≤ (cert.rhsPoly : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ)) := by
        have h1 : evalEvs d evs ≤ (cert.rhsPoly : ℝ) / (S_NAT : ℝ) :=
          le_trans hleEvs (div_le_div_of_nonneg_right hrhsR hS.le)
        rw [← div_div]; exact div_le_div_of_nonneg_right h1 hS.le
      have hmbR : 4 * (cert.rhsPoly : ℝ) + (actCnt : ℝ) * (S_NAT : ℝ) * (S_NAT : ℝ) +
          4 * (sumW : ℝ) * ((TWO_LN2_HI - cert.vLo : Int) : ℝ) ≤ 4 * (cert.mBound : ℝ) * (S_NAT : ℝ) := by
        have h1 := (Int.cast_le (R := ℝ)).mpr hmb
        simp only [Int.cast_add, Int.cast_mul, int_cast_4] at h1
        exact h1
      have hcomb : (actCnt : ℝ) / 4 + (cert.rhsPoly : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ)) +
          ((sumW : ℝ) / (S_NAT : ℝ)) * (((TWO_LN2_HI - cert.vLo : Int) : ℝ) / (S_NAT : ℝ)) ≤
          (cert.mBound : ℝ) / (S_NAT : ℝ) := by
        have hrew : (actCnt : ℝ) / 4 + (cert.rhsPoly : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ)) +
            ((sumW : ℝ) / (S_NAT : ℝ)) * (((TWO_LN2_HI - cert.vLo : Int) : ℝ) / (S_NAT : ℝ)) =
            (4 * (cert.rhsPoly : ℝ) + (actCnt : ℝ) * (S_NAT : ℝ) * (S_NAT : ℝ) +
              4 * (sumW : ℝ) * ((TWO_LN2_HI - cert.vLo : Int) : ℝ)) / (4 * (S_NAT : ℝ) * (S_NAT : ℝ)) := by
          field_simp [hS.ne']; ring
        have hrew2 : (cert.mBound : ℝ) / (S_NAT : ℝ) =
            (4 * (cert.mBound : ℝ) * (S_NAT : ℝ)) / (4 * (S_NAT : ℝ) * (S_NAT : ℝ)) := by
          field_simp [hS.ne']
        rw [hrew, hrew2]; exact div_le_div_of_nonneg_right hmbR (by positivity)
      linarith

/-! ## Section 4: Master `W4FastPrefixCert` & `W4PrefixBound` Bridge -/

structure FastDlSlice where
  cert  : FastDlCert
  cutHi : Int
  deriving Repr

/-- Ultra-fast, `k`-independent (`m ≤ k`) Wave-4 prefix certificate bundle! -/
structure W4FastPrefixCert where
  m              : Nat
  β              : Nat
  b1             : Nat
  B              : Nat
  E              : Nat
  prefixSlackRhs : Int
  d0Rhs          : Int
  epsNum         : Nat
  dlMaxNum       : Nat
  dxMaxNum       : Nat
  lSteps         : List FastBoundStep
  uStepsRev      : List FastBoundStep
  dlCutLo        : Int
  dlSlices       : List FastDlSlice
  dlCutHi        : Int
  dlTailCert     : FastDlCert
  dxVLo          : Int
  dxCerts        : List FastDxCert
  deriving Repr

def checkFastDlSliceNum (dlMaxNum : Nat) (lhsNum : Int) : Option Nat → Bool
  | none => false
  | some expHi => Nat.ble (expHi * lhsNum.toNat) (4 * dlMaxNum * dlMaxNum * S_NAT)

def checkFastDlSlice (m β b1 B epsNum dlMaxNum : Nat) (prefixSlackRhs d0Rhs : Int)
    (L U : List Int) (sl : FastDlSlice) : Bool :=
  decide (sl.cert.cut ≤ sl.cutHi) &&
  checkFastDlCert m β b1 prefixSlackRhs d0Rhs L U sl.cert &&
  let lhsNum : Int := 4 * ((S_INT + 2 * (epsNum : Int)) * sl.cert.mBound) - 3 * (B : Int) * S_INT * S_INT
  if lhsNum ≤ 0 then true
  else checkFastDlSliceNum dlMaxNum lhsNum (expIntUpperFpFast sl.cutHi)

def checkFastDlChain (m β b1 B epsNum dlMaxNum : Nat) (prefixSlackRhs d0Rhs : Int)
    (L U : List Int) : Int → Int → List FastDlSlice → Bool
  | curCut, targetCut, [] => decide (targetCut ≤ curCut)
  | curCut, targetCut, sl :: rest =>
      decide (sl.cert.cut ≤ curCut) &&
      checkFastDlSlice m β b1 B epsNum dlMaxNum prefixSlackRhs d0Rhs L U sl &&
      checkFastDlChain m β b1 B epsNum dlMaxNum prefixSlackRhs d0Rhs L U sl.cutHi targetCut rest

def checkFastDxSliceNum (dxMaxNum : Nat) (num : Int) : Option Nat → Bool
  | none => false
  | some expHi => Nat.ble (expHi * num.toNat) (4 * dxMaxNum * dxMaxNum)

def checkFastDxSlice (m β b1 E epsNum dxMaxNum : Nat) (prefixSlackRhs d0Rhs : Int)
    (L : List Int) (cert : FastDxCert) : Bool :=
  decide (cert.vLo ≤ cert.vHi) &&
  checkFastDxCert m β b1 prefixSlackRhs d0Rhs L cert &&
  let num : Int := 4 * cert.mBound + 3 * (E : Int) * S_INT + 3 * (m : Int) * (epsNum : Int)
  if num ≤ 0 then true
  else checkFastDxSliceNum dxMaxNum num (expIntUpperFpFast cert.vHi)

def checkFastDxChain (m β b1 E epsNum dxMaxNum : Nat) (prefixSlackRhs d0Rhs : Int)
    (L : List Int) : Int → Int → List FastDxCert → Bool
  | curV, targetV, [] => decide (targetV ≤ curV)
  | curV, targetV, cert :: rest =>
      decide (cert.vLo ≤ curV) &&
      checkFastDxSlice m β b1 E epsNum dxMaxNum prefixSlackRhs d0Rhs L cert &&
      checkFastDxChain m β b1 E epsNum dxMaxNum prefixSlackRhs d0Rhs L cert.vHi targetV rest

def checkFastLoAux (m maxNum : Nat) : Option Nat → Bool
  | none => false
  | some eLo => Nat.ble (m * eLo * S_NAT) (maxNum * maxNum)

def checkFastLo (m maxNum : Nat) (cutLo : Int) : Bool :=
  checkFastLoAux m maxNum (expIntUpperFpFast cutLo)

def checkFastDlTail (m β b1 B epsNum : Nat) (prefixSlackRhs d0Rhs dlCutHi : Int)
    (L U : List Int) (tail : FastDlCert) : Bool :=
  (tail.cut == dlCutHi) &&
  checkFastDlCert m β b1 prefixSlackRhs d0Rhs L U tail &&
  (if tail.mBound ≤ 0 then true
   else Nat.ble (4 * ((S_NAT + 2 * epsNum) * tail.mBound.toNat)) (3 * B * S_NAT * S_NAT))

def dxVHiOf (m E epsNum : Nat) : Int :=
  ((((E * S_NAT + m * S_NAT + m * epsNum) * 23258300) / (m * S_NAT) + 1 : Nat) : Int)

def checkW4FastPrefixCert (c : W4FastPrefixCert) : Bool :=
  if Nat.beq c.m 0 || !Nat.beq c.lSteps.length c.m || !Nat.beq c.uStepsRev.length c.m ||
      !Nat.ble (4 * c.epsNum) S_NAT then false
  else
    let L : List Int := c.lSteps.map FastBoundStep.val
    let U : List Int := (c.uStepsRev.map FastBoundStep.val).reverse
    checkLSteps c.m c.β c.b1 c.prefixSlackRhs c.d0Rhs 0 0 c.lSteps &&
    checkUStepsRev c.m c.β c.b1 c.prefixSlackRhs c.d0Rhs (c.m - 1) 0 c.uStepsRev &&
    checkFastLo c.m c.dlMaxNum c.dlCutLo &&
    checkFastDlTail c.m c.β c.b1 c.B c.epsNum c.prefixSlackRhs c.d0Rhs c.dlCutHi L U c.dlTailCert &&
    checkFastDlChain c.m c.β c.b1 c.B c.epsNum c.dlMaxNum c.prefixSlackRhs c.d0Rhs L U c.dlCutLo c.dlCutHi c.dlSlices &&
    checkFastLo c.m c.dxMaxNum c.dxVLo &&
    checkFastDxChain c.m c.β c.b1 c.E c.epsNum c.dxMaxNum c.prefixSlackRhs c.d0Rhs L c.dxVLo (dxVHiOf c.m c.E c.epsNum) c.dxCerts

private theorem checkFastDlSlice_sound {m β b1 B epsNum dlMaxNum : Nat} {prefixSlackRhs d0Rhs : Int}
    {L U : List Int} (hLlen : L.length = m) {sl : FastDlSlice}
    (hchk : checkFastDlSlice m β b1 B epsNum dlMaxNum prefixSlackRhs d0Rhs L U sl = true)
    (heps : 4 * epsNum ≤ S_NAT)
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (hsat : ∀ t : W4FastTerm, t.valid m β b1 true = true →
      (t.toConstraint prefixSlackRhs d0Rhs).satisfied (S_NAT : ℝ) d)
    (hLU : ∀ j : Fin m, (L.getD j.val 0 : ℝ) / (S_NAT : ℝ) ≤ d j ∧ d j ≤ (U.getD j.val 0 : ℝ) / (S_NAT : ℝ))
    (p : Fin m → Nat) (hsumP : (∑ i : Fin m, p i) = B)
    {t : ℝ} (ht_lo : Real.exp ((sl.cert.cut : ℝ) / (2 * (S_NAT : ℝ))) ≤ t)
    (ht_hi : t ≤ Real.exp ((sl.cutHi : ℝ) / (2 * (S_NAT : ℝ))))
    (hhi : ∀ i : Fin m, d i - 2 * (p i : ℝ) * Real.log 2 ≤ 2 * Real.log t)
    (hlo : ∀ i : Fin m, 0 < p i →
      2 * Real.log t - 2 * ((epsNum : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤ d i - 2 * ((p i : ℝ) - 1) * Real.log 2) :
    (∑ i : Fin m, Real.exp (d i) / (4 : ℝ) ^ (p i)) ≤ ((dlMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2 := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
  unfold checkFastDlSlice at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨_, hdlOk⟩, hnumOk⟩
  have ht0_pos : 0 < Real.exp ((sl.cert.cut : ℝ) / (2 * (S_NAT : ℝ))) := Real.exp_pos _
  have ht_pos : 0 < t := lt_of_lt_of_le ht0_pos ht_lo
  have hε0 : (0 : ℝ) ≤ (epsNum : ℝ) / (S_NAT : ℝ) := by positivity
  have hε1 : (epsNum : ℝ) / (S_NAT : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 4)]
    have : (4 : ℝ) * (epsNum : ℝ) ≤ (S_NAT : ℝ) := by exact_mod_cast heps
    linarith
  have hsumP_le := greedyP_sum_bound ht_pos hε0 hε1 d p hsumP hhi hlo
  have hcert := checkFastDlCert_sound L U hLlen sl.cert hdlOk d hsum0 hsat hLU
  have hanti : (∑ i : Fin m, psiG t (d i) / t ^ 2) ≤
      ∑ i : Fin m, psiG (Real.exp ((sl.cert.cut : ℝ) / (2 * (S_NAT : ℝ)))) (d i) /
        (Real.exp ((sl.cert.cut : ℝ) / (2 * (S_NAT : ℝ)))) ^ 2 :=
    Finset.sum_le_sum fun i _ => psiG_div_sq_antitone ht0_pos ht_lo (d i)
  have hmB : (∑ i : Fin m, psiG t (d i) / t ^ 2) ≤ (sl.cert.mBound : ℝ) / (S_NAT : ℝ) := le_trans hanti hcert
  set lhsNum : Int := 4 * ((S_INT + 2 * (epsNum : Int)) * sl.cert.mBound) - 3 * (B : Int) * S_INT * S_INT
  have hexcess : (1 + 2 * ((epsNum : ℝ) / (S_NAT : ℝ))) * (∑ i : Fin m, psiG t (d i) / t ^ 2) -
      (3 / 4 : ℝ) * (B : ℝ) ≤ (lhsNum : ℝ) / (4 * (S_NAT : ℝ) * (S_NAT : ℝ)) := by
    have h1e_nn : (0 : ℝ) ≤ 1 + 2 * ((epsNum : ℝ) / (S_NAT : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hmB h1e_nn
    have hrew : (1 + 2 * ((epsNum : ℝ) / (S_NAT : ℝ))) * ((sl.cert.mBound : ℝ) / (S_NAT : ℝ)) -
        (3 / 4 : ℝ) * (B : ℝ) = (lhsNum : ℝ) / (4 * (S_NAT : ℝ) * (S_NAT : ℝ)) := by
      dsimp only [lhsNum]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, int_cast_4, int_cast_3, int_cast_2]
      change _ = (4 * (((S_NAT : ℝ) + 2 * (epsNum : ℝ)) * (sl.cert.mBound : ℝ)) - 3 * (B : ℝ) * (S_NAT : ℝ) * (S_NAT : ℝ)) / _
      field_simp [hS.ne']
    linarith
  split_ifs at hnumOk with hneg
  · have hle0 : (lhsNum : ℝ) ≤ 0 := by exact_mod_cast hneg
    have hle0' : (lhsNum : ℝ) / (4 * (S_NAT : ℝ) * (S_NAT : ℝ)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle0 (by positivity)
    exact le_trans (le_trans hsumP_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (le_trans hexcess hle0'))) (sq_nonneg _)
  · generalize hexp : expIntUpperFpFast sl.cutHi = o at hnumOk
    cases o with
    | none => simp [checkFastDlSliceNum] at hnumOk
    | some expHi =>
      simp only [checkFastDlSliceNum] at hnumOk
      have hnat : expHi * lhsNum.toNat ≤ 4 * dlMaxNum * dlMaxNum * S_NAT := Nat.le_of_ble_eq_true hnumOk
      have ht2_le : t ^ 2 ≤ (expHi : ℝ) / (S_NAT : ℝ) := by
        have hsq : t ^ 2 ≤ (Real.exp ((sl.cutHi : ℝ) / (2 * (S_NAT : ℝ)))) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_hi 2
        have hexp2 : (Real.exp ((sl.cutHi : ℝ) / (2 * (S_NAT : ℝ)))) ^ 2 = Real.exp ((sl.cutHi : ℝ) / (S_NAT : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [hexp2] at hsq; exact le_trans hsq (expIntUpperFpFast_sound hexp)
      have hlhs_pos : 0 < lhsNum := lt_of_not_ge hneg
      have hpos_div : 0 ≤ (lhsNum : ℝ) / (4 * (S_NAT : ℝ) * (S_NAT : ℝ)) := by
        have : (0 : ℝ) < (lhsNum : ℝ) := by exact_mod_cast hlhs_pos
        positivity
      have hmul1 := le_trans (mul_le_mul_of_nonneg_left hexcess (sq_nonneg t)) (mul_le_mul_of_nonneg_right ht2_le hpos_div)
      have hlhs_toNat : (lhsNum.toNat : ℝ) = (lhsNum : ℝ) := by
        have h1 : (lhsNum.toNat : Int) = lhsNum := Int.toNat_of_nonneg (le_of_lt hlhs_pos)
        exact_mod_cast h1
      have hnumR : (expHi : ℝ) * (lhsNum : ℝ) ≤ 4 * (dlMaxNum : ℝ) * (dlMaxNum : ℝ) * (S_NAT : ℝ) := by
        have h1 : ((expHi * lhsNum.toNat : Nat) : ℝ) ≤ ((4 * dlMaxNum * dlMaxNum * S_NAT : Nat) : ℝ) :=
          Nat.cast_le.mpr hnat
        simp only [Nat.cast_mul, Nat.cast_ofNat] at h1
        rw [hlhs_toNat] at h1
        exact h1
      have hfin : ((expHi : ℝ) / (S_NAT : ℝ)) * ((lhsNum : ℝ) / (4 * (S_NAT : ℝ) * (S_NAT : ℝ))) ≤
          ((dlMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2 := by
        rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      exact le_trans hsumP_le (le_trans hmul1 hfin)

private theorem checkFastDlChain_sound {m β b1 B epsNum dlMaxNum : Nat} {prefixSlackRhs d0Rhs : Int}
    {L U : List Int} (hLlen : L.length = m) (heps : 4 * epsNum ≤ S_NAT)
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (hsat : ∀ t : W4FastTerm, t.valid m β b1 true = true →
      (t.toConstraint prefixSlackRhs d0Rhs).satisfied (S_NAT : ℝ) d)
    (hLU : ∀ j : Fin m, (L.getD j.val 0 : ℝ) / (S_NAT : ℝ) ≤ d j ∧ d j ≤ (U.getD j.val 0 : ℝ) / (S_NAT : ℝ))
    (p : Fin m → Nat) (hsumP : (∑ i : Fin m, p i) = B) {t : ℝ}
    (hhi : ∀ i : Fin m, d i - 2 * (p i : ℝ) * Real.log 2 ≤ 2 * Real.log t)
    (hlo : ∀ i : Fin m, 0 < p i →
      2 * Real.log t - 2 * ((epsNum : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤ d i - 2 * ((p i : ℝ) - 1) * Real.log 2) :
    ∀ (slices : List FastDlSlice) (curCut targetCut : Int),
      checkFastDlChain m β b1 B epsNum dlMaxNum prefixSlackRhs d0Rhs L U curCut targetCut slices = true →
      Real.exp ((curCut : ℝ) / (2 * (S_NAT : ℝ))) ≤ t →
      t < Real.exp ((targetCut : ℝ) / (2 * (S_NAT : ℝ))) →
      (∑ i : Fin m, Real.exp (d i) / (4 : ℝ) ^ (p i)) ≤ ((dlMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2
  | [], curCut, targetCut, hchk, ht_lo, ht_hi => by
    unfold checkFastDlChain at hchk; simp only [decide_eq_true_eq] at hchk
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
    have hleR : (targetCut : ℝ) ≤ (curCut : ℝ) := by exact_mod_cast hchk
    have hle := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hleR (by positivity : (0 : ℝ) ≤ 2 * (S_NAT : ℝ)))
    linarith
  | sl :: rest, curCut, targetCut, hchk, ht_lo, ht_hi => by
    unfold checkFastDlChain at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hcut_le, hslOk⟩, hrestOk⟩
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
    by_cases hle_hi : t ≤ Real.exp ((sl.cutHi : ℝ) / (2 * (S_NAT : ℝ)))
    · have hcutR : (sl.cert.cut : ℝ) ≤ (curCut : ℝ) := by exact_mod_cast hcut_le
      have ht_sl_lo := le_trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hcutR (by positivity : (0 : ℝ) ≤ 2 * (S_NAT : ℝ)))) ht_lo
      exact checkFastDlSlice_sound hLlen hslOk heps d hsum0 hsat hLU p hsumP ht_sl_lo hle_hi hhi hlo
    · exact checkFastDlChain_sound hLlen heps d hsum0 hsat hLU p hsumP hhi hlo rest sl.cutHi targetCut hrestOk (le_of_not_ge hle_hi) ht_hi

private theorem checkFastDxSlice_sound {m β b1 E epsNum dxMaxNum : Nat} {prefixSlackRhs d0Rhs : Int}
    {L : List Int} (hLlen : L.length = m) {cert : FastDxCert}
    (hchk : checkFastDxSlice m β b1 E epsNum dxMaxNum prefixSlackRhs d0Rhs L cert = true)
    (heps : 4 * epsNum ≤ S_NAT)
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (hsat : ∀ t : W4FastTerm, t.valid m β b1 true = true →
      (t.toConstraint prefixSlackRhs d0Rhs).satisfied (S_NAT : ℝ) d)
    (hL : ∀ j : Fin m, (L.getD j.val 0 : ℝ) / (S_NAT : ℝ) ≤ d j)
    (e : Fin m → Nat) (hsumE : (∑ i : Fin m, e i) = E) {s : ℝ}
    (hs_lo : Real.exp ((cert.vLo : ℝ) / (2 * (S_NAT : ℝ))) ≤ s)
    (hs_hi : s ≤ Real.exp ((cert.vHi : ℝ) / (2 * (S_NAT : ℝ))))
    (hlo : ∀ i : Fin m,
      2 * Real.log s - 2 * ((epsNum : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤ d i + 2 * ((e i : ℝ) + 1) * Real.log 2)
    (hhi : ∀ i : Fin m, 0 < e i → d i + 2 * (e i : ℝ) * Real.log 2 ≤ 2 * Real.log s) :
    (∑ i : Fin m, if 0 < e i then ((2 : ℝ) ^ (e i)) ^ 2 * Real.exp (d i) else 0) ≤ ((dxMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2 := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
  unfold checkFastDxSlice at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨_, hdxOk⟩, hnumOk⟩
  have hs_pos : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs_lo
  have hε0 : (0 : ℝ) ≤ (epsNum : ℝ) / (S_NAT : ℝ) := by positivity
  have hε1 : (epsNum : ℝ) / (S_NAT : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 4)]
    have : (4 : ℝ) * (epsNum : ℝ) ≤ (S_NAT : ℝ) := by exact_mod_cast heps
    linarith
  have hsumE_le := greedyE_sum_bound hs_pos hε0 hε1 d e hsumE hlo hhi
  have hcert := checkFastDxCert_sound L hLlen cert hdxOk d hsum0 hsat hL s hs_lo hs_hi
  set num : Int := 4 * cert.mBound + 3 * (E : Int) * S_INT + 3 * (m : Int) * (epsNum : Int)
  have hbr : (∑ i : Fin m, psiH s (d i) / s ^ 2) + (3 / 4 : ℝ) * (E : ℝ) +
      (3 / 4 : ℝ) * (m : ℝ) * ((epsNum : ℝ) / (S_NAT : ℝ)) ≤ (num : ℝ) / (4 * (S_NAT : ℝ)) := by
    have hrew : (cert.mBound : ℝ) / (S_NAT : ℝ) + (3 / 4 : ℝ) * (E : ℝ) +
        (3 / 4 : ℝ) * (m : ℝ) * ((epsNum : ℝ) / (S_NAT : ℝ)) = (num : ℝ) / (4 * (S_NAT : ℝ)) := by
      dsimp only [num]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, int_cast_4, int_cast_3]
      change _ = (4 * (cert.mBound : ℝ) + 3 * (E : ℝ) * (S_NAT : ℝ) + 3 * (m : ℝ) * (epsNum : ℝ)) / _
      field_simp [hS.ne']
    linarith
  split_ifs at hnumOk with hneg
  · have hle0 : (num : ℝ) ≤ 0 := by exact_mod_cast hneg
    exact le_trans (le_trans hsumE_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) (le_trans hbr (div_nonpos_of_nonpos_of_nonneg hle0 (by positivity))))) (sq_nonneg _)
  · generalize hexp : expIntUpperFpFast cert.vHi = o at hnumOk
    cases o with
    | none => simp [checkFastDxSliceNum] at hnumOk
    | some expHi =>
      simp only [checkFastDxSliceNum] at hnumOk
      have hnat : expHi * num.toNat ≤ 4 * dxMaxNum * dxMaxNum := Nat.le_of_ble_eq_true hnumOk
      have hs2_le : s ^ 2 ≤ (expHi : ℝ) / (S_NAT : ℝ) := by
        have hsq : s ^ 2 ≤ (Real.exp ((cert.vHi : ℝ) / (2 * (S_NAT : ℝ)))) ^ 2 := pow_le_pow_left₀ hs_pos.le hs_hi 2
        have hexp2 : (Real.exp ((cert.vHi : ℝ) / (2 * (S_NAT : ℝ)))) ^ 2 = Real.exp ((cert.vHi : ℝ) / (S_NAT : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [hexp2] at hsq; exact le_trans hsq (expIntUpperFpFast_sound hexp)
      have hnum_pos : 0 < num := lt_of_not_ge hneg
      have hpos_div : 0 ≤ (num : ℝ) / (4 * (S_NAT : ℝ)) := by
        have : (0 : ℝ) < (num : ℝ) := by exact_mod_cast hnum_pos
        positivity
      have hmul1 := le_trans (mul_le_mul_of_nonneg_left hbr (sq_nonneg s)) (mul_le_mul_of_nonneg_right hs2_le hpos_div)
      have hnum_toNat : (num.toNat : ℝ) = (num : ℝ) := by
        have h1 : (num.toNat : Int) = num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
        exact_mod_cast h1
      have hnumR : (expHi : ℝ) * (num : ℝ) ≤ 4 * (dxMaxNum : ℝ) * (dxMaxNum : ℝ) := by
        have h1 : ((expHi * num.toNat : Nat) : ℝ) ≤ ((4 * dxMaxNum * dxMaxNum : Nat) : ℝ) :=
          Nat.cast_le.mpr hnat
        simp only [Nat.cast_mul, Nat.cast_ofNat] at h1
        rw [hnum_toNat] at h1
        exact h1
      have hfin : ((expHi : ℝ) / (S_NAT : ℝ)) * ((num : ℝ) / (4 * (S_NAT : ℝ))) ≤ ((dxMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2 := by
        rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      exact le_trans hsumE_le (le_trans hmul1 hfin)

private theorem checkFastDxChain_sound {m β b1 E epsNum dxMaxNum : Nat} {prefixSlackRhs d0Rhs : Int}
    {L : List Int} (hLlen : L.length = m) (heps : 4 * epsNum ≤ S_NAT)
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (hsat : ∀ t : W4FastTerm, t.valid m β b1 true = true →
      (t.toConstraint prefixSlackRhs d0Rhs).satisfied (S_NAT : ℝ) d)
    (hL : ∀ j : Fin m, (L.getD j.val 0 : ℝ) / (S_NAT : ℝ) ≤ d j)
    (e : Fin m → Nat) (hsumE : (∑ i : Fin m, e i) = E) {s : ℝ}
    (hlo : ∀ i : Fin m,
      2 * Real.log s - 2 * ((epsNum : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤ d i + 2 * ((e i : ℝ) + 1) * Real.log 2)
    (hhi : ∀ i : Fin m, 0 < e i → d i + 2 * (e i : ℝ) * Real.log 2 ≤ 2 * Real.log s) :
    ∀ (certs : List FastDxCert) (curV targetV : Int),
      checkFastDxChain m β b1 E epsNum dxMaxNum prefixSlackRhs d0Rhs L curV targetV certs = true →
      Real.exp ((curV : ℝ) / (2 * (S_NAT : ℝ))) ≤ s →
      s < Real.exp ((targetV : ℝ) / (2 * (S_NAT : ℝ))) →
      (∑ i : Fin m, if 0 < e i then ((2 : ℝ) ^ (e i)) ^ 2 * Real.exp (d i) else 0) ≤ ((dxMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2
  | [], curV, targetV, hchk, hs_lo, hs_hi => by
    unfold checkFastDxChain at hchk; simp only [decide_eq_true_eq] at hchk
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
    have hleR : (targetV : ℝ) ≤ (curV : ℝ) := by exact_mod_cast hchk
    have hle := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hleR (by positivity : (0 : ℝ) ≤ 2 * (S_NAT : ℝ)))
    linarith
  | cert :: rest, curV, targetV, hchk, hs_lo, hs_hi => by
    unfold checkFastDxChain at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hv_le, hdxOk⟩, hrestOk⟩
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
    by_cases hle_hi : s ≤ Real.exp ((cert.vHi : ℝ) / (2 * (S_NAT : ℝ)))
    · have hvR : (cert.vLo : ℝ) ≤ (curV : ℝ) := by exact_mod_cast hv_le
      have hs_c_lo := le_trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hvR (by positivity : (0 : ℝ) ≤ 2 * (S_NAT : ℝ)))) hs_lo
      exact checkFastDxSlice_sound hLlen hdxOk heps d hsum0 hsat hL e hsumE hs_c_lo hle_hi hlo hhi
    · exact checkFastDxChain_sound hLlen heps d hsum0 hsat hL e hsumE hlo hhi rest cert.vHi targetV hrestOk (le_of_not_ge hle_hi) hs_hi

private theorem checkFastLo_sound {m maxNum : Nat} {cutLo : Int}
    (hchk : checkFastLo m maxNum cutLo = true) {x : ℝ} (hx : 0 < x)
    (hx_le : x ≤ Real.exp ((cutLo : ℝ) / (2 * (S_NAT : ℝ)))) :
    (m : ℝ) * x ^ 2 ≤ ((maxNum : ℝ) / (S_NAT : ℝ)) ^ 2 := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
  unfold checkFastLo at hchk
  generalize hexp : expIntUpperFpFast cutLo = o at hchk
  cases o with
  | none => simp [checkFastLoAux] at hchk
  | some eLo =>
    simp only [checkFastLoAux] at hchk
    have hnat : m * eLo * S_NAT ≤ maxNum * maxNum := Nat.le_of_ble_eq_true hchk
    have hx2 : x ^ 2 ≤ (eLo : ℝ) / (S_NAT : ℝ) := by
      have hsq := pow_le_pow_left₀ hx.le hx_le 2
      have hexp2 : (Real.exp ((cutLo : ℝ) / (2 * (S_NAT : ℝ)))) ^ 2 = Real.exp ((cutLo : ℝ) / (S_NAT : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hexp2] at hsq; exact le_trans hsq (expIntUpperFpFast_sound hexp)
    have hloR : (m : ℝ) * (eLo : ℝ) * (S_NAT : ℝ) ≤ (maxNum : ℝ) * (maxNum : ℝ) := by
      have h1 : ((m * eLo * S_NAT : Nat) : ℝ) ≤ ((maxNum * maxNum : Nat) : ℝ) := Nat.cast_le.mpr hnat
      simp only [Nat.cast_mul] at h1
      exact h1
    have hfin : (m : ℝ) * ((eLo : ℝ) / (S_NAT : ℝ)) ≤ ((maxNum : ℝ) / (S_NAT : ℝ)) ^ 2 := by
      rw [← mul_div_assoc, div_pow, div_le_div_iff₀ hS (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hloR hS.le
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hx2 (by positivity)) hfin

private theorem checkFastDlTail_sound {m β b1 B epsNum : Nat} {prefixSlackRhs d0Rhs dlCutHi : Int}
    {L U : List Int} (hLlen : L.length = m) (heps : 4 * epsNum ≤ S_NAT) {tail : FastDlCert}
    (hchk : checkFastDlTail m β b1 B epsNum prefixSlackRhs d0Rhs dlCutHi L U tail = true)
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (hsat : ∀ t : W4FastTerm, t.valid m β b1 true = true →
      (t.toConstraint prefixSlackRhs d0Rhs).satisfied (S_NAT : ℝ) d)
    (hLU : ∀ j : Fin m, (L.getD j.val 0 : ℝ) / (S_NAT : ℝ) ≤ d j ∧ d j ≤ (U.getD j.val 0 : ℝ) / (S_NAT : ℝ))
    (p : Fin m → Nat) (hsumP : (∑ i : Fin m, p i) = B) {t : ℝ} (ht : 0 < t)
    (ht_ge : Real.exp ((dlCutHi : ℝ) / (2 * (S_NAT : ℝ))) ≤ t)
    (hpHi : ∀ i : Fin m, d i - 2 * (p i : ℝ) * Real.log 2 ≤ 2 * Real.log t)
    (hpLo : ∀ i : Fin m, 0 < p i →
      2 * Real.log t - 2 * ((epsNum : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤ d i - 2 * ((p i : ℝ) - 1) * Real.log 2) :
    (∑ i : Fin m, Real.exp (d i) / (4 : ℝ) ^ (p i)) ≤ 0 := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
  unfold checkFastDlTail at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨htailCut, htailCert⟩, htailLe⟩
  have hε0 : (0 : ℝ) ≤ (epsNum : ℝ) / (S_NAT : ℝ) := by positivity
  have hε1 : (epsNum : ℝ) / (S_NAT : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 4)]
    have : (4 : ℝ) * (epsNum : ℝ) ≤ (S_NAT : ℝ) := by exact_mod_cast heps
    linarith
  have hsumP_le := greedyP_sum_bound ht hε0 hε1 d p hsumP hpHi hpLo
  have hcert := checkFastDlCert_sound L U hLlen tail htailCert d hsum0 hsat hLU
  have ht_ge' : Real.exp ((tail.cut : ℝ) / (2 * (S_NAT : ℝ))) ≤ t := by rw [htailCut]; exact ht_ge
  have hanti : (∑ i : Fin m, psiG t (d i) / t ^ 2) ≤
      ∑ i : Fin m, psiG (Real.exp ((tail.cut : ℝ) / (2 * (S_NAT : ℝ)))) (d i) /
        (Real.exp ((tail.cut : ℝ) / (2 * (S_NAT : ℝ)))) ^ 2 :=
    Finset.sum_le_sum fun i _ => psiG_div_sq_antitone (Real.exp_pos _) ht_ge' (d i)
  have hmB : (∑ i : Fin m, psiG t (d i) / t ^ 2) ≤ (tail.mBound : ℝ) / (S_NAT : ℝ) := le_trans hanti hcert
  have htailR : 4 * (((S_NAT : ℝ) + 2 * (epsNum : ℝ)) * (tail.mBound : ℝ)) ≤
      3 * (B : ℝ) * (S_NAT : ℝ) * (S_NAT : ℝ) := by
    split_ifs at htailLe with hmb
    · have hmbR : (tail.mBound : ℝ) ≤ 0 := by exact_mod_cast hmb
      have h1 : 4 * (((S_NAT : ℝ) + 2 * (epsNum : ℝ)) * (tail.mBound : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonneg_of_nonpos (by positivity) hmbR)
      linarith [show (0 : ℝ) ≤ 3 * (B : ℝ) * (S_NAT : ℝ) * (S_NAT : ℝ) by positivity]
    · have hnat : 4 * ((S_NAT + 2 * epsNum) * tail.mBound.toNat) ≤ 3 * B * S_NAT * S_NAT :=
        Nat.le_of_ble_eq_true htailLe
      have hmb_pos : 0 < tail.mBound := lt_of_not_ge hmb
      have hmb_toNat : (tail.mBound.toNat : ℝ) = (tail.mBound : ℝ) := by
        have h1 : (tail.mBound.toNat : Int) = tail.mBound := Int.toNat_of_nonneg (le_of_lt hmb_pos)
        exact_mod_cast h1
      have h1 : ((4 * ((S_NAT + 2 * epsNum) * tail.mBound.toNat) : Nat) : ℝ) ≤
          ((3 * B * S_NAT * S_NAT : Nat) : ℝ) := Nat.cast_le.mpr hnat
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at h1
      rw [hmb_toNat] at h1
      exact h1
  have hle0 : (1 + 2 * ((epsNum : ℝ) / (S_NAT : ℝ))) * (∑ i : Fin m, psiG t (d i) / t ^ 2) -
      (3 / 4 : ℝ) * (B : ℝ) ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hmB (by positivity : (0 : ℝ) ≤ 1 + 2 * ((epsNum : ℝ) / (S_NAT : ℝ)))
    have hle' : (1 + 2 * ((epsNum : ℝ) / (S_NAT : ℝ))) * ((tail.mBound : ℝ) / (S_NAT : ℝ)) ≤
        (3 / 4 : ℝ) * (B : ℝ) := by
      have hrew : (1 + 2 * ((epsNum : ℝ) / (S_NAT : ℝ))) * ((tail.mBound : ℝ) / (S_NAT : ℝ)) =
          (((S_NAT : ℝ) + 2 * (epsNum : ℝ)) * (tail.mBound : ℝ)) / ((S_NAT : ℝ) * (S_NAT : ℝ)) := by
        field_simp [hS.ne']
      rw [hrew, div_le_iff₀ (by positivity)]
      have hasso : (3 : ℝ) * (B : ℝ) * (S_NAT : ℝ) * (S_NAT : ℝ) = 4 * ((3 / 4 : ℝ) * (B : ℝ) * ((S_NAT : ℝ) * (S_NAT : ℝ))) := by ring
      rw [hasso] at htailR; linarith
    linarith
  exact le_trans hsumP_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hle0)

private theorem greedyE_s_lt_dxVHiOf {m E epsNum : Nat} (hm_pos : 0 < m)
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (e : Fin m → Nat) (hsumE : (∑ i : Fin m, e i) = E) {s : ℝ} (hs : 0 < s)
    (heLo : ∀ i : Fin m,
      2 * Real.log s - 2 * ((epsNum : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤ d i + 2 * ((e i : ℝ) + 1) * Real.log 2) :
    s < Real.exp ((dxVHiOf m E epsNum : ℝ) / (2 * (S_NAT : ℝ))) := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
  have h2log := greedyE_two_log_s_upper hm_pos d hsum0 e hsumE heLo
  have hln2_hi : 2 * Real.log 2 ≤ (TWO_LN2_HI : ℝ) / (S_NAT : ℝ) := two_log_two_bounds.2
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hmul := mul_le_mul_of_nonneg_left hln2_hi (by positivity : 0 ≤ (E : ℝ) / (m : ℝ) + 1 + (epsNum : ℝ) / (S_NAT : ℝ))
  have hdiv_lt : ((E : ℝ) / (m : ℝ) + 1 + (epsNum : ℝ) / (S_NAT : ℝ)) *
      ((TWO_LN2_HI : ℝ) / (S_NAT : ℝ)) < (dxVHiOf m E epsNum : ℝ) / (S_NAT : ℝ) := by
    set A : Nat := (E * S_NAT + m * S_NAT + m * epsNum) * 23258300
    set D : Nat := m * S_NAT
    have hD_pos : 0 < D := Nat.mul_pos hm_pos (by unfold S_NAT; decide)
    have hltN : A < (A / D + 1) * D := by
      have hmod : A % D < D := Nat.mod_lt A hD_pos
      have heq : D * (A / D) + A % D = A := Nat.div_add_mod A D
      have hmul_c : (A / D + 1) * D = D * (A / D) + D := by ring
      omega
    have hdiv_gt : (A : ℝ) < ((A / D + 1 : Nat) : ℝ) * (D : ℝ) := by exact_mod_cast hltN
    have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have h2ln_eq : (TWO_LN2_HI : ℝ) = ((23258300 : Nat) : ℝ) := rfl
    have hA_eq : ((E : ℝ) / (m : ℝ) + 1 + (epsNum : ℝ) / (S_NAT : ℝ)) *
        ((TWO_LN2_HI : ℝ) / (S_NAT : ℝ)) = (A : ℝ) / ((D : ℝ) * (S_NAT : ℝ)) := by
      rw [h2ln_eq]; simp only [A, D, Nat.cast_mul, Nat.cast_add]; field_simp [hmR.ne', hS.ne']
    have hdx_eq : (dxVHiOf m E epsNum : ℝ) = ((A / D + 1 : Nat) : ℝ) := by
      unfold dxVHiOf; simp only [A, D, Int.cast_natCast]
    rw [hA_eq, hdx_eq, div_lt_div_iff₀ (by positivity) hS]
    exact (by simpa [mul_assoc] using mul_lt_mul_of_pos_right hdiv_gt hS)
  have := Real.exp_lt_exp.mpr (by linarith : Real.log s < (dxVHiOf m E epsNum : ℝ) / (2 * (S_NAT : ℝ)))
  rwa [Real.exp_log hs] at this

/-- **Master `W4FastPrefixCert` Soundness Theorem** (`k`-independent: works for ANY `k ≥ cert.m`!): -/
theorem checkW4FastPrefixCert_sound {k : Nat} (cert : W4FastPrefixCert)
    (hchk : checkW4FastPrefixCert cert = true)
    (B : Hex.Matrix Int k k) (hclean : HasW4SlideCleanD B cert.β cert.b1)
    (hm : cert.m ≤ k)
    (hpref : ∀ r : Nat, (hr : r ≤ cert.m) →
      ((r : ℝ) / (cert.m : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet B cert.m hm : ℝ) -
        Real.log (Hex.GramSchmidt.Int.gramDet B r (by omega) : ℝ) ≤
      (cert.prefixSlackRhs : ℝ) / (W4_SCALE : ℝ))
    {T : ℝ} (hT : 0 < T)
    (hd0Rhs : (cert.d0Rhs : ℝ) / (W4_SCALE : ℝ) ≤ 2 * Real.log T)
    (hb0 : T ^ 2 * (Hex.GramSchmidt.Int.gramDet B cert.m hm : ℝ) ^ ((1 : ℝ) / (cert.m : ℝ)) ≤ gsoNormR B 0)
    (p e : Fin cert.m → Nat)
    (hsumP : (∑ i : Fin cert.m, p i) = cert.B)
    (hsumE : (∑ i : Fin cert.m, e i) = cert.E)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hpHi : ∀ i : Fin cert.m, dVec B cert.m hm i - 2 * (p i : ℝ) * Real.log 2 ≤ 2 * Real.log t)
    (hpLo : ∀ i : Fin cert.m, 0 < p i →
      2 * Real.log t - 2 * ((cert.epsNum : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤
        dVec B cert.m hm i - 2 * ((p i : ℝ) - 1) * Real.log 2)
    (heLo : ∀ i : Fin cert.m,
      2 * Real.log s - 2 * ((cert.epsNum : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤
        dVec B cert.m hm i + 2 * ((e i : ℝ) + 1) * Real.log 2)
    (heHi : ∀ i : Fin cert.m, 0 < e i → dVec B cert.m hm i + 2 * (e i : ℝ) * Real.log 2 ≤ 2 * Real.log s) :
    (∑ i : Fin cert.m, Real.exp (dVec B cert.m hm i) / (4 : ℝ) ^ (p i)) ≤
      ((cert.dlMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2 ∧
    (∑ i : Fin cert.m, if 0 < e i then ((2 : ℝ) ^ (e i)) ^ 2 * Real.exp (dVec B cert.m hm i) else 0) ≤
      ((cert.dxMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2 := by
  unfold checkW4FastPrefixCert at hchk
  by_cases hbad : (Nat.beq cert.m 0 || !Nat.beq cert.lSteps.length cert.m || !Nat.beq cert.uStepsRev.length cert.m ||
      !Nat.ble (4 * cert.epsNum) S_NAT) = true
  · rw [if_pos hbad] at hchk; cases hchk
  · rw [if_neg hbad] at hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hbad
    have hm_pos : 0 < cert.m := by
      have : cert.m ≠ 0 := fun h => hbad.1.1.1 (by rw [h]; rfl)
      omega
    have hLlen_steps : cert.lSteps.length = cert.m :=
      Nat.eq_of_beq_eq_true (Bool.eq_true_of_not_eq_false hbad.1.1.2)
    have hUlen_steps : cert.uStepsRev.length = cert.m :=
      Nat.eq_of_beq_eq_true (Bool.eq_true_of_not_eq_false hbad.1.2)
    have heps : 4 * cert.epsNum ≤ S_NAT :=
      Nat.le_of_ble_eq_true (Bool.eq_true_of_not_eq_false hbad.2)
    dsimp only at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hlOk, huOk⟩, hdlLoOk⟩, hdlTailOk⟩, hdlChainOk⟩, hdxLoOk⟩, hdxChainOk⟩
    set d := dVec B cert.m hm
    set L : List Int := cert.lSteps.map FastBoundStep.val
    set U : List Int := (cert.uStepsRev.map FastBoundStep.val).reverse
    have hLlen : L.length = cert.m := by simp [L, hLlen_steps]
    have hsum0 : (∑ i : Fin cert.m, d i) = 0 := dVec_sum_zero B hclean.ind hm_pos hm
    have hsat : ∀ tm : W4FastTerm, tm.valid cert.m cert.β cert.b1 true = true →
        (tm.toConstraint cert.prefixSlackRhs cert.d0Rhs).satisfied (S_NAT : ℝ) d :=
      fun tm hv => tm.valid_sound hclean hm_pos hm (fun _ => hpref) (fun _ => ⟨T, hT, hd0Rhs, hb0⟩) hv
    have hlll : ∀ j : Nat, (hj : j + 1 < cert.m) →
        d ⟨j, by omega⟩ ≤ d ⟨j + 1, hj⟩ + (W4_LLL_RHS : ℝ) / (S_NAT : ℝ) := by
      intro j hj
      have hstep := w4_lllStep_satisfied B hclean.ind hclean.lll hm hj
      unfold W4Constraint.satisfied W4Constraint.lhs W4Constraint.rhsInt ptVal at hstep
      have hj0 : j < cert.m := by omega
      simp only [hj0, hj, ↓reduceDIte] at hstep
      have hscale_eq : (W4_SCALE : ℝ) = (S_NAT : ℝ) := by unfold W4_SCALE S_NAT; norm_num
      rw [hscale_eq] at hstep; linarith
    have hL : ∀ j : Fin cert.m, (L.getD j.val 0 : ℝ) / (S_NAT : ℝ) ≤ d j := by
      intro j
      have h1 := checkLSteps_sound d hsum0 hsat hlll cert.lSteps 0 0 (by omega) (fun h => by omega) hlOk j (Nat.zero_le _)
      have hget : L.getD j.val 0 = (cert.lSteps.getD j.val (.lll 0)).val := by
        simp only [L, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : j.val < cert.lSteps.length), Option.map_some, Option.getD_some]
      rw [hget]; simpa only [Nat.sub_zero] using h1
    have hU : ∀ j : Fin cert.m, d j ≤ (U.getD j.val 0 : ℝ) / (S_NAT : ℝ) := by
      intro j
      have h1 := checkUStepsRev_sound d hsum0 hsat hlll cert.uStepsRev (cert.m - 1) 0
        (Or.inl (by omega)) (by omega) (fun h => by omega) huOk j (by omega)
      have hget : U.getD j.val 0 = (cert.uStepsRev.getD (cert.m - 1 - j.val) (.lll 0)).val := by
        have hlenR : (cert.uStepsRev.map FastBoundStep.val).length = cert.m := by simp [hUlen_steps]
        have hlt1 : j.val < U.length := by simp [U, hUlen_steps]
        have hlt2 : cert.m - 1 - j.val < cert.uStepsRev.length := by omega
        simp only [U, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2,
          Option.getD_some, List.getElem_reverse, List.getElem_map, hlenR]
      rw [hget]; exact h1
    have hLU : ∀ j : Fin cert.m, (L.getD j.val 0 : ℝ) / (S_NAT : ℝ) ≤ d j ∧ d j ≤ (U.getD j.val 0 : ℝ) / (S_NAT : ℝ) :=
      fun j => ⟨hL j, hU j⟩
    constructor
    · by_cases ht_small : t ≤ Real.exp ((cert.dlCutLo : ℝ) / (2 * (S_NAT : ℝ)))
      · exact (greedyP_small_t_bound ht d p hpHi).trans (checkFastLo_sound hdlLoOk ht ht_small)
      · by_cases ht_mid : t < Real.exp ((cert.dlCutHi : ℝ) / (2 * (S_NAT : ℝ)))
        · exact checkFastDlChain_sound hLlen heps d hsum0 hsat hLU p hsumP hpHi hpLo
            cert.dlSlices cert.dlCutLo cert.dlCutHi hdlChainOk (le_of_not_ge ht_small) ht_mid
        · exact (checkFastDlTail_sound hLlen heps hdlTailOk d hsum0 hsat hLU p hsumP ht
            (le_of_not_gt ht_mid) hpHi hpLo).trans (sq_nonneg _)
    · by_cases hs_small : s ≤ Real.exp ((cert.dxVLo : ℝ) / (2 * (S_NAT : ℝ)))
      · exact (greedyE_small_s_bound hs d e heHi).trans (checkFastLo_sound hdxLoOk hs hs_small)
      · exact checkFastDxChain_sound hLlen heps d hsum0 hsat hL e hsumE heLo heHi
          cert.dxCerts cert.dxVLo (dxVHiOf cert.m cert.E cert.epsNum) hdxChainOk (le_of_not_ge hs_small)
          (greedyE_s_lt_dxVHiOf hm_pos d hsum0 e hsumE hs heLo)

end HermiteSVP.W4.FastCert

#print axioms HermiteSVP.W4.FastCert.checkW4FastShortCert_sound
#print axioms HermiteSVP.W4.FastCert.checkW4FastPrefixCert_sound
