import Submission.BkzMath.CohnElkiesFast
import Submission.BkzMath.JointDZCert

/-!
# Fast `O(N log N)` Kronecker + Higher-Order Taylor Kernel Bridge for Joint Delsarte–Zubrilina (`Joint-DZ`)

Combines:
1. `CohnElkiesFast` (`checkLagPairBin`, `polyShiftScaleBin`, `polyMobiusBin`,
   `polyMobiusIntervalBin`, `checkSosSlimI`) — `O(N log N)` binary-split Kronecker GMP checks
   with zero `R` witness list and automatic `O(N)` all-nonneg fast path when `w.N = []`,
2. `JointDZ` / `DelsarteSpherical` (`joint_dz_upperTriangular`, `checkDelsarteAntiI_sound`),
3. Reduced-denominator per-bin endpoints `(binLo, binHi, binDen)` and reduced tail cutoff
   `(tauMNum, tauMDen)` (preventing `(tau0Den * eDen)^N` blowup inside Möbius transforms),
4. Parameterized Taylor bin polynomial `binPolyOrdI` (`ord = 2, 4, 6` via
   `Real.sum_le_exp_of_nonneg` at `3, 5, 7`), recovering `> 95%` of bin discretization slack
   at zero polynomial degree increase.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000

namespace HermiteSVP.Bkz.JointDZFast

open scoped BigOperators Nat
open HermiteSVP.Bkz.CohnElkies
open HermiteSVP.Bkz.CohnElkiesCert
open HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical
open HermiteSVP.Bkz.Zubrilina
open HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.JointDZ
open HermiteSVP.Bkz.JointDZCert

private theorem polyEvalR_fast_eq : ∀ (p : List Int) (x : ℝ),
    HermiteSVP.Bkz.CohnElkiesCertFast.polyEvalR p x = CohnElkiesCert.polyEvalR p x
  | [], _ => rfl
  | c :: cs, x => by
      simp [HermiteSVP.Bkz.CohnElkiesCertFast.polyEvalR, CohnElkiesCert.polyEvalR, polyEvalR_fast_eq cs x]

private theorem polyScaleI_fast_eq (c : Int) (p : List Int) :
    CohnElkiesCert.polyScaleI c p = HermiteSVP.Bkz.CohnElkiesCertFast.polyScaleI c p := rfl

private theorem polyAddI_len_le : ∀ (p q : List Int), (CohnElkiesCert.polyAddI p q).length ≤ max p.length q.length
  | [], q => by simp [CohnElkiesCert.polyAddI]
  | p, [] => by cases p <;> simp [CohnElkiesCert.polyAddI]
  | _ :: ps, _ :: qs => by
      simp only [CohnElkiesCert.polyAddI, List.length_cons]
      have := polyAddI_len_le ps qs
      omega

private theorem polyMulI_len_le : ∀ (p q : List Int), (CohnElkiesCert.polyMulI p q).length ≤ p.length + q.length
  | [], _ => by simp [CohnElkiesCert.polyMulI]
  | _ :: ps, q => by
      simp only [CohnElkiesCert.polyMulI, List.length_cons]
      refine (polyAddI_len_le _ _).trans ?_
      have h2 := polyMulI_len_le ps q
      simp only [CohnElkiesCert.polyScaleI, List.length_map, List.length_cons]
      omega

private theorem polyAddI_scale_len_le (c : Int) (p q : List Int) :
    (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI c p) q).length ≤ max p.length q.length := by
  have := polyAddI_len_le (CohnElkiesCert.polyScaleI c p) q
  simpa [CohnElkiesCert.polyScaleI] using this

/-! ## Section 1: Higher-Order Taylor Bin Polynomial (`ord = 2, 4, 6`) -/

/-- Exact integer polynomial `T_ord(u)` and positive denominator `D_ord` satisfying
`polyEvalR T_ord u / D_ord = ∑_{k=0}^{ord} w^k / k!` where `w = (u - lo / den) / 2`. -/
def taylorBinPoly (ord lo den : Nat) : List Int × Nat :=
  let d : Int := (den : Int)
  let l : Int := (lo : Int)
  let d2 : Int := 2 * d
  let lin : List Int := [-l, d]
  match ord with
  | 4 =>
    let lin2 := CohnElkiesCert.polyMulI lin lin
    let lin3 := CohnElkiesCert.polyMulI lin2 lin
    let lin4 := CohnElkiesCert.polyMulI lin2 lin2
    let t := CohnElkiesCert.polyAddI [24 * d2 ^ 4]
      (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI (24 * d2 ^ 3) lin)
      (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI (12 * d2 ^ 2) lin2)
      (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI (4 * d2) lin3) lin4)))
    (t, 384 * den ^ 4)
  | 6 =>
    let lin2 := CohnElkiesCert.polyMulI lin lin
    let lin3 := CohnElkiesCert.polyMulI lin2 lin
    let lin4 := CohnElkiesCert.polyMulI lin2 lin2
    let lin5 := CohnElkiesCert.polyMulI lin4 lin
    let lin6 := CohnElkiesCert.polyMulI lin4 lin2
    let t := CohnElkiesCert.polyAddI [720 * d2 ^ 6]
      (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI (720 * d2 ^ 5) lin)
      (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI (360 * d2 ^ 4) lin2)
      (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI (120 * d2 ^ 3) lin3)
      (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI (30 * d2 ^ 2) lin4)
      (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI (6 * d2) lin5) lin6)))))
    (t, 46080 * den ^ 6)
  | _ =>
    let lin2 := CohnElkiesCert.polyMulI lin lin
    let t := CohnElkiesCert.polyAddI [2 * d2 ^ 2]
      (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI (2 * d2) lin) lin2)
    (t, 8 * den ^ 2)

/-- Higher-order Taylor bin upper-bound polynomial:
`H_b(u) = D_ord * (gamNum * T_ord(u) / D_ord - gamDen * P(u))`. -/
def binPolyOrdI (ord : Nat) (P : List Int) (lo den gamNum gamDen : Nat) : List Int :=
  let (tPoly, tDenPow) := taylorBinPoly ord lo den
  CohnElkiesCert.polyAddI
    (CohnElkiesCert.polyScaleI (gamNum : Int) tPoly)
    (CohnElkiesCert.polyScaleI (-((tDenPow * gamDen : Nat) : Int)) P)

private theorem taylorBinPoly_len_le (ord lo den : Nat) :
    (taylorBinPoly ord lo den).1.length ≤ 16 := by
  unfold taylorBinPoly
  dsimp only
  have h2 : (CohnElkiesCert.polyMulI [-(lo : Int), (den : Int)] [-(lo : Int), (den : Int)]).length ≤ 4 :=
    (polyMulI_len_le _ _).trans (by simp only [List.length_cons, List.length_nil]; decide)
  have h4 : (CohnElkiesCert.polyMulI
      (CohnElkiesCert.polyMulI [-(lo : Int), (den : Int)] [-(lo : Int), (den : Int)])
      (CohnElkiesCert.polyMulI [-(lo : Int), (den : Int)] [-(lo : Int), (den : Int)])).length ≤ 8 :=
    (polyMulI_len_le _ _).trans (by omega)
  split
  · -- ord = 4
    refine (polyAddI_len_le _ _).trans (max_le (by simp only [List.length_cons, List.length_nil]; decide) ?_)
    refine (polyAddI_scale_len_le _ _ _).trans (max_le (by simp only [List.length_cons, List.length_nil]; decide) ?_)
    refine (polyAddI_scale_len_le _ _ _).trans (max_le (h2.trans (by decide)) ?_)
    refine (polyAddI_scale_len_le _ _ _).trans (max_le ?_ (h4.trans (by decide)))
    exact (polyMulI_len_le _ _).trans (by simp only [List.length_cons, List.length_nil]; omega)
  · -- ord = 6
    refine (polyAddI_len_le _ _).trans (max_le (by simp only [List.length_cons, List.length_nil]; decide) ?_)
    refine (polyAddI_scale_len_le _ _ _).trans (max_le (by simp only [List.length_cons, List.length_nil]; decide) ?_)
    refine (polyAddI_scale_len_le _ _ _).trans (max_le (h2.trans (by decide)) ?_)
    refine (polyAddI_scale_len_le _ _ _).trans (max_le ?_ ?_)
    · exact (polyMulI_len_le _ _).trans (by simp only [List.length_cons, List.length_nil]; omega)
    · refine (polyAddI_scale_len_le _ _ _).trans (max_le (h4.trans (by decide)) ?_)
      refine (polyAddI_scale_len_le _ _ _).trans (max_le ?_ ?_)
      · exact (polyMulI_len_le _ _).trans (by simp only [List.length_cons, List.length_nil]; omega)
      · exact (polyMulI_len_le _ _).trans (by omega)
  · -- ord = other (2)
    refine (polyAddI_len_le _ _).trans (max_le (by simp only [List.length_cons, List.length_nil]; decide) ?_)
    exact (polyAddI_scale_len_le _ _ _).trans (max_le (by simp only [List.length_cons, List.length_nil]; decide) (h2.trans (by decide)))

private theorem binPolyOrdI_len_le (ord : Nat) (P : List Int) (lo den gamNum gamDen : Nat) :
    (binPolyOrdI ord P lo den gamNum gamDen).length ≤ max 16 P.length := by
  unfold binPolyOrdI
  have ht := taylorBinPoly_len_le ord lo den
  cases h : taylorBinPoly ord lo den with
  | mk tPoly tDenPow =>
    rw [h] at ht
    dsimp only at ht ⊢
    refine (polyAddI_len_le _ _).trans ?_
    simp only [CohnElkiesCert.polyScaleI, List.length_map]
    omega

private theorem taylorBinPoly_spec (ord lo den : Nat) (hden : 0 < den)
    {u : ℝ} (hu : (lo : ℝ) / (den : ℝ) ≤ u) :
    0 < (taylorBinPoly ord lo den).2 ∧
    CohnElkiesCert.polyEvalR (taylorBinPoly ord lo den).1 u ≤
      ((taylorBinPoly ord lo den).2 : ℝ) * Real.exp ((u - (lo : ℝ) / (den : ℝ)) / 2) := by
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  let w : ℝ := (u - (lo : ℝ) / (den : ℝ)) / 2
  have hw_nn : 0 ≤ w := div_nonneg (by linarith) (by norm_num)
  have hlin_eval : CohnElkiesCert.polyEvalR [-((lo : Int)), (den : Int)] u = 2 * (den : ℝ) * w := by
    simp only [CohnElkiesCert.polyEvalR, Int.cast_neg, Int.cast_natCast, mul_zero, add_zero]
    dsimp only [w]; field_simp [hdenR.ne']; ring
  unfold taylorBinPoly
  dsimp only
  split
  · -- ord = 4
    refine ⟨by positivity, ?_⟩
    have hsum := Real.sum_le_exp_of_nonneg hw_nn 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial, Nat.succ_eq_add_one, Nat.cast_one, div_one, pow_one, Nat.cast_mul] at hsum
    norm_num at hsum
    have heval : CohnElkiesCert.polyEvalR
        (CohnElkiesCert.polyAddI [24 * (2 * (den : Int)) ^ 4]
          (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI (24 * (2 * (den : Int)) ^ 3) [-(lo : Int), (den : Int)])
          (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI (12 * (2 * (den : Int)) ^ 2)
            (CohnElkiesCert.polyMulI [-(lo : Int), (den : Int)] [-(lo : Int), (den : Int)]))
          (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI (4 * (2 * (den : Int)))
            (CohnElkiesCert.polyMulI (CohnElkiesCert.polyMulI [-(lo : Int), (den : Int)] [-(lo : Int), (den : Int)])
              [-(lo : Int), (den : Int)]))
            (CohnElkiesCert.polyMulI (CohnElkiesCert.polyMulI [-(lo : Int), (den : Int)] [-(lo : Int), (den : Int)])
              (CohnElkiesCert.polyMulI [-(lo : Int), (den : Int)] [-(lo : Int), (den : Int)])))))) u =
        (384 * (den : ℝ) ^ 4) * (1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24) := by
      simp only [CohnElkiesCert.polyEvalR_add, CohnElkiesCert.polyEvalR_scale, CohnElkiesCert.polyEvalR_mul]
      rw [hlin_eval]
      simp only [CohnElkiesCert.polyEvalR, mul_zero, add_zero]
      push_cast; ring
    rw [heval]
    push_cast
    have hpos : (0 : ℝ) ≤ 384 * (den : ℝ) ^ 4 := by positivity
    have hsum' : 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 ≤ Real.exp w := by linarith
    exact mul_le_mul_of_nonneg_left hsum' hpos
  · -- ord = 6
    refine ⟨by positivity, ?_⟩
    have hsum := Real.sum_le_exp_of_nonneg hw_nn 7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial, Nat.succ_eq_add_one, Nat.cast_one, div_one, pow_one, Nat.cast_mul] at hsum
    norm_num at hsum
    have heval : CohnElkiesCert.polyEvalR
        (CohnElkiesCert.polyAddI [720 * (2 * (den : Int)) ^ 6]
          (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI (720 * (2 * (den : Int)) ^ 5) [-(lo : Int), (den : Int)])
          (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI (360 * (2 * (den : Int)) ^ 4)
            (CohnElkiesCert.polyMulI [-(lo : Int), (den : Int)] [-(lo : Int), (den : Int)]))
          (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI (120 * (2 * (den : Int)) ^ 3)
            (CohnElkiesCert.polyMulI (CohnElkiesCert.polyMulI [-(lo : Int), (den : Int)] [-(lo : Int), (den : Int)])
              [-(lo : Int), (den : Int)]))
          (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI (30 * (2 * (den : Int)) ^ 2)
            (CohnElkiesCert.polyMulI (CohnElkiesCert.polyMulI [-(lo : Int), (den : Int)] [-(lo : Int), (den : Int)])
              (CohnElkiesCert.polyMulI [-(lo : Int), (den : Int)] [-(lo : Int), (den : Int)])))
          (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI (6 * (2 * (den : Int)))
            (CohnElkiesCert.polyMulI
              (CohnElkiesCert.polyMulI (CohnElkiesCert.polyMulI [-(lo : Int), (den : Int)] [-(lo : Int), (den : Int)])
                (CohnElkiesCert.polyMulI [-(lo : Int), (den : Int)] [-(lo : Int), (den : Int)]))
              [-(lo : Int), (den : Int)]))
            (CohnElkiesCert.polyMulI
              (CohnElkiesCert.polyMulI (CohnElkiesCert.polyMulI [-(lo : Int), (den : Int)] [-(lo : Int), (den : Int)])
                (CohnElkiesCert.polyMulI [-(lo : Int), (den : Int)] [-(lo : Int), (den : Int)]))
              (CohnElkiesCert.polyMulI [-(lo : Int), (den : Int)] [-(lo : Int), (den : Int)])))))))) u =
        (46080 * (den : ℝ) ^ 6) *
          (1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 + w ^ 5 / 120 + w ^ 6 / 720) := by
      simp only [CohnElkiesCert.polyEvalR_add, CohnElkiesCert.polyEvalR_scale, CohnElkiesCert.polyEvalR_mul]
      rw [hlin_eval]
      simp only [CohnElkiesCert.polyEvalR, mul_zero, add_zero]
      push_cast; ring
    rw [heval]
    push_cast
    have hpos : (0 : ℝ) ≤ 46080 * (den : ℝ) ^ 6 := by positivity
    have hsum' : 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 + w ^ 5 / 120 + w ^ 6 / 720 ≤ Real.exp w := by
      linarith
    exact mul_le_mul_of_nonneg_left hsum' hpos
  · -- ord = other (2)
    refine ⟨by positivity, ?_⟩
    have hsum := Real.sum_le_exp_of_nonneg hw_nn 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial, Nat.succ_eq_add_one, Nat.cast_one, div_one, pow_one, Nat.cast_mul] at hsum
    norm_num at hsum
    have heval : CohnElkiesCert.polyEvalR
        (CohnElkiesCert.polyAddI [2 * (2 * (den : Int)) ^ 2]
          (CohnElkiesCert.polyAddI (CohnElkiesCert.polyScaleI (2 * (2 * (den : Int))) [-(lo : Int), (den : Int)])
            (CohnElkiesCert.polyMulI [-(lo : Int), (den : Int)] [-(lo : Int), (den : Int)]))) u =
        (8 * (den : ℝ) ^ 2) * (1 + w + w ^ 2 / 2) := by
      simp only [CohnElkiesCert.polyEvalR_add, CohnElkiesCert.polyEvalR_scale, CohnElkiesCert.polyEvalR_mul]
      rw [hlin_eval]
      simp only [CohnElkiesCert.polyEvalR, mul_zero, add_zero]
      push_cast; ring
    rw [heval]
    push_cast
    have hpos : (0 : ℝ) ≤ 8 * (den : ℝ) ^ 2 := by positivity
    have hsum' : 1 + w + w ^ 2 / 2 ≤ Real.exp w := by linarith
    exact mul_le_mul_of_nonneg_left hsum' hpos

/-! ## Section 2: Slim `O(N log N)` Joint-DZ Certificate Structure & Checkers -/

structure JointDZCertSlimI where
  d : Nat
  tau0Num : Nat
  tau0Den : Nat
  eDen : Nat
  eNums : List Nat                                -- length M + 1, eNums[0] = eDen, eNums[J] = 2*eDen
  J : Nat                                         -- 0 < J < M
  taylorOrd : Nat                                 -- 2, 4, or 6
  scP : Nat
  scQ : Nat
  a : List Int                                    -- Laguerre coefficients
  gamDen : Nat                                    -- > 0
  gamNums : List Nat                              -- length M
  rDen : Nat                                      -- > 0
  rNums : List Nat                                -- length M (antitone for b ≥ J)
  expSplit : Nat                                  -- m ≥ 1
  expTerms : Nat                                  -- K ≥ 1
  bCaps : List Nat                                -- length M - J
  aCaps : List (List Nat)                         -- J lists each of length M - J
  kappaEmptyNum : Nat                             -- numerator of κ_∅ = kappaEmptyNum / rDen
  deltaNums : List Nat                            -- length J, antitone: κ_j ≤ κ_∅ + Δ_j
  shortCaps : List Nat                            -- length J: pair cap on [1, E_{j+1})
  shortCerts : List (Option DelsarteAntiCertI)    -- length J: `some` Delsarte cert or `none` (uses 2^d - 1)
  wP : SosWitnessSlimI
  wQR : SosWitnessSlimI
  wQL : SosWitnessSlimI
  wBins : List SosWitnessSlimI                    -- length M (`⟨1, [], [], []⟩` triggers O(N) all-nonneg check!)

/-- Reduced-denominator `O(N log N)` Kronecker single-bin checker (`binLo / binDen = τ₀ E_b`,
`binHi / binDen = τ₀ E_{b+1}`) with higher-order Taylor `binPolyOrdI` and `checkSosSlimI`. -/
def checkJointDZBinSlimI (c : JointDZCertSlimI) (P : List Int) (b binLo binHi binDen : Nat) : Bool :=
  let tDen := c.tau0Den * c.eDen
  let eLo := c.eNums.getD b 0
  let eHi := c.eNums.getD (b + 1) 0
  if decide (0 < binDen) &&
     (binLo * tDen == c.tau0Num * eLo * binDen) &&
     (binHi * tDen == c.tau0Num * eHi * binDen) then
    let gamNum := c.gamNums.getD b 0
    let rNum := c.rNums.getD b 0
    let Hb := binPolyOrdI c.taylorOrd P binLo binDen gamNum c.gamDen
    let Fb := polyMobiusIntervalBin Hb binLo binHi binDen
    let w := c.wBins.getD b ⟨0, [], [], []⟩
    let (eN, eD) := expSeriesNumDen binLo (2 * binDen * c.expSplit) c.expTerms
    checkSosSlimI Fb w &&
    decide (gamNum * c.rDen * eD ^ c.expSplit ≤ rNum * c.gamDen * eN ^ c.expSplit)
  else false

/-- Single short-shell antipodal cap check (Delsarte LP cert if `some`, or `2^d - 1 ≤ cap` if `none`). -/
def checkJointDZShortCapSlimI (c : JointDZCertSlimI) (j : Nat) : Bool :=
  let cap := c.shortCaps.getD j 0
  match c.shortCerts.getD j none with
  | none => decide (2 ^ c.d - 1 ≤ cap)
  | some dcert =>
    let eHi := c.eNums.getD (j + 1) 0
    let cNum := 2 * eHi - c.eDen
    let cDen := 2 * eHi
    checkDelsarteAntiI c.d (cNum * cNum) (cDen * cDen) cap dcert

/-- Pure-`Nat` metadata + coset-budget + final Hermite-bound check for `JointDZCertSlimI`. -/
def checkJointDZMetaSlimI (c : JointDZCertSlimI) (P0 Q0 : Int) (gNum gDen : Nat) : Bool :=
  let M := c.gamNums.length
  if decide (2 ≤ c.d) &&
     decide (0 < c.tau0Num) && decide (0 < c.tau0Den) && decide (0 < c.eDen) &&
     decide (0 < c.J) && decide (c.J < M) &&
     (c.eNums.length == M + 1) &&
     (c.rNums.length == M) &&
     (c.wBins.length == M) &&
     (c.bCaps.length == M - c.J) &&
     (c.aCaps.length == c.J) &&
     (c.deltaNums.length == c.J) &&
     (c.shortCaps.length == c.J) &&
     (c.shortCerts.length == c.J) &&
     decide (0 < c.scP) && decide (0 < c.scQ) &&
     decide (0 < c.gamDen) && decide (0 < c.rDen) && decide (0 < gDen) &&
     decide (0 < c.expSplit) && decide (0 < c.expTerms) &&
     decide (0 < c.a.length) then
    let eM := c.eNums.getD M 0
    if (c.eNums.getD 0 0 == c.eDen) &&
       (c.eNums.getD c.J 0 == 2 * c.eDen) &&
       decide (eM < 4 * c.eDen) &&
       isStrictlyInc c.eNums &&
       isAntitoneList (c.rNums.drop c.J) &&
       isAntitoneList c.deltaNums &&
       decide (c.d * (eM - 2 * c.eDen) * (eM - 2 * c.eDen) < eM * eM) then
      if decide (0 < P0) && decide (0 < Q0) then
        let tailLen := M - c.J
        let okBCaps := allRange tailLen fun idx =>
          checkBCap c.d c.eDen (c.eNums.getD (c.J + idx + 1) 0) (c.bCaps.getD idx 0)
        let okACaps := allRange c.J fun j =>
          let row := c.aCaps.getD j []
          (row.length == tailLen) &&
          allRange tailLen fun idx =>
            checkACap c.d c.eDen (c.eNums.getD (j + 1) 0) (c.eNums.getD (c.J + idx + 1) 0)
              (c.bCaps.getD idx 0) (row.getD idx 0)
        let rDiff : Nat → Nat := fun b => c.rNums.getD b 0 - c.rNums.getD (b + 1) 0
        let kappaEmptyCalc := sumRange tailLen fun idx =>
          rDiff (c.J + idx) * c.bCaps.getD idx 0
        let okKappaShort := allRange c.J fun j =>
          let row := c.aCaps.getD j []
          let kj := c.rNums.getD j 0 + sumRange tailLen fun idx =>
            rDiff (c.J + idx) * row.getD idx 0
          decide (kj ≤ c.kappaEmptyNum + c.deltaNums.getD j 0)
        let shortSum := sumRange c.J fun j =>
          (c.deltaNums.getD j 0 - c.deltaNums.getD (j + 1) 0) * c.shortCaps.getD j 0
        let totalBonusNum := (2 ^ c.d - 1) * c.kappaEmptyNum + shortSum
        let pEff := P0.toNat * c.rDen + 2 * totalBonusNum
        let qEff := Q0.toNat * c.rDen
        okBCaps &&
        okACaps &&
        decide (kappaEmptyCalc ≤ c.kappaEmptyNum) &&
        okKappaShort &&
        decide (c.tau0Num ^ c.d * 5000000 ^ c.d * pEff ^ 2 * gDen ^ c.d ≤
                c.tau0Den ^ c.d * 31415926 ^ c.d * qEff ^ 2 * gNum ^ c.d)
      else false
    else false
  else false

/-! ## Section 3: Master Soundness Theorem (`checkJointDZCertSlimReducedI_sound`) -/

theorem checkJointDZCertSlimReducedI_sound (c : JointDZCertSlimI) (P Q : List Int)
    (gNum gDen tauMNum tauMDen : Nat)
    (hlag : checkLagPairBin c.d c.a P Q = true)
    (hPlen : decide (P.length ≤ 65500) = true)
    (hMeta : checkJointDZMetaSlimI c (P.headD 0) (Q.headD 0) gNum gDen = true)
    (htauM : (decide (0 < tauMDen) &&
      (tauMNum * (c.tau0Den * c.eDen) == c.tau0Num * c.eNums.getD c.gamNums.length 0 * tauMDen)) = true)
    (hchkP : checkSosSlimI (CohnElkiesCertFast.polyScaleI (-1) (polyShiftScaleBin P tauMNum tauMDen c.scP)) c.wP = true)
    (hchkQR : checkSosSlimI (polyShiftScaleBin Q tauMNum tauMDen c.scQ) c.wQR = true)
    (hchkQL : checkSosSlimI (polyMobiusBin Q tauMNum tauMDen) c.wQL = true)
    (hBins : ∀ b, b < c.gamNums.length →
      ∃ binLo binHi binDen, checkJointDZBinSlimI c P b binLo binHi binDen = true)
    (hShort : ∀ j, j < c.J → checkJointDZShortCapSlimI c j = true)
    (R : _root_.Matrix (Fin c.d) (Fin c.d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin c.d, 0 < R i i) :
    ∃ v : Fin c.d → ℤ, v ≠ 0 ∧
      ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((gNum : ℝ) / (gDen : ℝ)) * (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) := by
  unfold checkJointDZMetaSlimI at hMeta
  simp only [] at hMeta
  set M := c.gamNums.length
  split at hMeta
  · rename_i hshape
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hshape
    rcases hshape with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd2, htau0N⟩, htau0D⟩, heDen⟩, hJpos⟩, hJM⟩,
        heNumsLen⟩, hrNumsLen⟩, hwBinsLen⟩, hbCapsLen⟩, haCapsLen⟩,
        hdeltaLen⟩, hshortCapsLen⟩, hshortCertsLen⟩,
        hscP⟩, hscQ⟩, hgamDen⟩, hrDen⟩, hgDen⟩, hexpSplit⟩, hexpTerms⟩, haLen⟩
    have hd1 : 1 ≤ c.d := by omega
    have hd0 : 0 < c.d := by omega
    have hP_len_le : P.length ≤ 65500 := of_decide_eq_true hPlen
    set eM := c.eNums.getD M 0
    split at hMeta
    · rename_i hpart
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpart
      rcases hpart with ⟨⟨⟨⟨⟨⟨he0, heJ⟩, heM_lt4⟩, heInc⟩, hrAnti⟩, hdeltaAnti⟩, heM_welchN⟩
      set P0 := P.headD 0
      set Q0 := Q.headD 0
      split at hMeta
      · rename_i hPQ0
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hPQ0 hMeta htauM
        rcases hPQ0 with ⟨hP0_pos, hQ0_pos⟩
        rcases htauM with ⟨htauMDen_pos, htauM_mul⟩
        rcases hMeta with ⟨⟨⟨⟨hokBCaps, hokACaps⟩, hkapEmptyN⟩, hokKapShort⟩, hboundNat⟩
        have htau0DR : (0 : ℝ) < (c.tau0Den : ℝ) := by exact_mod_cast htau0D
        have heDenR : (0 : ℝ) < (c.eDen : ℝ) := by exact_mod_cast heDen
        have hrDenR : (0 : ℝ) < (c.rDen : ℝ) := by exact_mod_cast hrDen
        have hgamDenR : (0 : ℝ) < (c.gamDen : ℝ) := by exact_mod_cast hgamDen
        set tDen : Nat := c.tau0Den * c.eDen
        have htDen : 0 < tDen := Nat.mul_pos htau0D heDen
        have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDen
        have htauMDenR : (0 : ℝ) < (tauMDen : ℝ) := by exact_mod_cast htauMDen_pos
        let τ0 : ℝ := (c.tau0Num : ℝ) / (c.tau0Den : ℝ)
        have hτ0_pos : 0 < τ0 := div_pos (by exact_mod_cast htau0N) htau0DR
        let E : Fin (M + 1) → ℝ := fun k => (c.eNums.getD k.val 0 : ℝ) / (c.eDen : ℝ)
        have heNums_lt : ∀ i j : Nat, i < j → j < M + 1 →
            c.eNums.getD i 0 < c.eNums.getD j 0 := by
          intro i j hij hj
          induction j with
          | zero => omega
          | succ j ih =>
            have hstep := isStrictlyInc_step c.eNums heInc j (by omega)
            by_cases h : i = j
            · subst h; exact hstep
            · exact (ih (by omega) (by omega)).trans hstep
        have hE_mono : StrictMono E := by
          intro i j hij; dsimp only [E]
          exact div_lt_div_of_pos_right (by exact_mod_cast heNums_lt i.val j.val hij j.isLt) heDenR
        have hE0 : E ⟨0, Nat.zero_lt_succ M⟩ = 1 := by dsimp only [E]; rw [he0, div_self heDenR.ne']
        have hEJ : E ⟨c.J, by omega⟩ = 2 := by
          dsimp only [E]; rw [heJ]; push_cast; field_simp [heDenR.ne']
        have hEM_lt : E ⟨M, Nat.lt_succ_self M⟩ < 4 := by
          dsimp only [E]; rw [div_lt_iff₀ heDenR]
          have : (eM : ℝ) < ((4 * c.eDen : Nat) : ℝ) := by exact_mod_cast heM_lt4
          push_cast at this; linarith
        have heM_gt2 : 2 * c.eDen < eM := by
          have := heNums_lt c.J M hJM (Nat.lt_succ_self M); rw [heJ] at this; exact this
        have hEM_welch : (c.d : ℝ) * (zubC (E ⟨M, Nat.lt_succ_self M⟩)) ^ 2 < 1 := by
          dsimp only [E, zubC]
          have heMR : (0 : ℝ) < (eM : ℝ) := by exact_mod_cast (by omega : 0 < eM)
          have hsub : ((eM - 2 * c.eDen : Nat) : ℝ) = (eM : ℝ) - 2 * (c.eDen : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl
          have hc_eq : 1 - 2 / ((eM : ℝ) / (c.eDen : ℝ)) =
              ((eM - 2 * c.eDen : Nat) : ℝ) / (eM : ℝ) := by
            rw [hsub]; field_simp [heMR.ne', heDenR.ne']
          rw [hc_eq, div_pow, mul_div_assoc', div_lt_one (pow_pos heMR 2)]
          have hcast : ((c.d * (eM - 2 * c.eDen) * (eM - 2 * c.eDen) : Nat) : ℝ) <
              ((eM * eM : Nat) : ℝ) := by exact_mod_cast heM_welchN
          push_cast at hcast; linarith
        let g : Fin M → ℝ := fun b => (c.rNums.getD b.val 0 : ℝ) / (c.rDen : ℝ)
        have hg_nn : ∀ b : Fin M, 0 ≤ g b := fun b => div_nonneg (Nat.cast_nonneg _) hrDenR.le
        have hg_anti : ∀ b₁ b₂ : Fin M, c.J ≤ b₁.val → b₁ ≤ b₂ → g b₂ ≤ g b₁ := by
          intro b₁ b₂ hb₁ hle; dsimp only [g]
          refine div_le_div_of_nonneg_right ?_ hrDenR.le
          have hdrop := isAntitoneList_le hrAnti (i := b₁.val - c.J) (j := b₂.val - c.J)
            (by omega) (by rw [List.length_drop, hrNumsLen]; omega)
          rw [getD_drop, getD_drop, Nat.add_sub_cancel' hb₁, Nat.add_sub_cancel' (hb₁.trans hle)] at hdrop
          exact_mod_cast hdrop
        let κEmpty : ℝ := (c.kappaEmptyNum : ℝ) / (c.rDen : ℝ)
        have hκEmpty_nn : 0 ≤ κEmpty := div_nonneg (Nat.cast_nonneg _) hrDenR.le
        let Δ : Fin c.J → ℝ := fun j => (c.deltaNums.getD j.val 0 : ℝ) / (c.rDen : ℝ)
        have hΔ_nn : ∀ j : Fin c.J, 0 ≤ Δ j := fun j => div_nonneg (Nat.cast_nonneg _) hrDenR.le
        have hΔ_anti : ∀ j₁ j₂ : Fin c.J, j₁ ≤ j₂ → Δ j₂ ≤ Δ j₁ := by
          intro j₁ j₂ hle; dsimp only [Δ]
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast isAntitoneList_le hdeltaAnti hle (by omega)) hrDenR.le
        have hΔ_diff_eq : ∀ j : Fin c.J,
            Δ j - Zubrilina.gExt Δ (j.val + 1) =
              ((c.deltaNums.getD j.val 0 - c.deltaNums.getD (j.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ) := by
          intro j; dsimp only [Δ, Zubrilina.gExt]
          split_ifs with hlt
          · have hstep : c.deltaNums.getD (j.val + 1) 0 ≤ c.deltaNums.getD j.val 0 :=
              isAntitoneList_le hdeltaAnti (Nat.le_succ j.val) (by omega)
            rw [Nat.cast_sub hstep, sub_div]
          · have h0 : c.deltaNums.getD (j.val + 1) 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            rw [h0, Nat.sub_zero, sub_zero]
        have hg_diff_eq : ∀ b : Fin M, c.J ≤ b.val →
            g b - Zubrilina.gExt g (b.val + 1) =
              ((c.rNums.getD b.val 0 - c.rNums.getD (b.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ) := by
          intro b hbJ; dsimp only [g, Zubrilina.gExt]
          split_ifs with hlt
          · have hstep : c.rNums.getD (b.val + 1) 0 ≤ c.rNums.getD b.val 0 := by
              have hdrop := isAntitoneList_le hrAnti (i := b.val - c.J) (j := b.val + 1 - c.J)
                (by omega) (by rw [List.length_drop, hrNumsLen]; omega)
              rw [getD_drop, getD_drop, Nat.add_sub_cancel' hbJ, Nat.add_sub_cancel' (by omega)] at hdrop
              exact hdrop
            rw [Nat.cast_sub hstep, sub_div]
          · have h0 : c.rNums.getD (b.val + 1) 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            rw [h0, Nat.sub_zero, sub_zero]
        have hBCap_le : ∀ (idx : Nat) (_hidx : idx < M - c.J),
            zubB c.d (E ⟨c.J + idx + 1, by omega⟩) ≤ c.bCaps.getD idx 0 := by
          intro idx hidx
          have hchkB := allRange_true hokBCaps idx hidx
          have hs_gt2 : 2 * c.eDen < c.eNums.getD (c.J + idx + 1) 0 := by
            have := heNums_lt c.J (c.J + idx + 1) (by omega) (by omega); rw [heJ] at this; exact this
          exact checkBCap_sound hd1 heDen hs_gt2 hchkB
        have hACap_le : ∀ (j : Nat) (_hj : j < c.J) (idx : Nat) (_hidx : idx < M - c.J),
            zubA c.d (E ⟨j + 1, by omega⟩) (E ⟨c.J + idx + 1, by omega⟩) ≤
              (c.aCaps.getD j []).getD idx 0 := by
          intro j hj idx hidx
          have hrow := allRange_true hokACaps j hj
          simp only [Bool.and_eq_true, beq_iff_eq] at hrow
          have hchkA := allRange_true hrow.2 idx hidx
          have ha_pos : 0 < c.eNums.getD (j + 1) 0 := by
            have := heNums_lt 0 (j + 1) (by omega) (by omega); rw [he0] at this; omega
          have hs_gt2 : 2 * c.eDen < c.eNums.getD (c.J + idx + 1) 0 := by
            have := heNums_lt c.J (c.J + idx + 1) (by omega) (by omega); rw [heJ] at this; exact this
          exact checkACap_sound hd2 heDen ha_pos hs_gt2 (hBCap_le idx hidx) hchkA
        have hreindex_tail : ∀ (F : Fin M → ℝ),
            (∑ b : Fin M, if c.J ≤ b.val then F b else 0) =
              ∑ idx : Fin (M - c.J), F ⟨c.J + idx.val, by omega⟩ := by
          intro F; rw [← Finset.sum_filter]
          refine Finset.sum_bij'
            (fun (b : Fin M) hb => ⟨b.val - c.J, by have := (Finset.mem_filter.mp hb).2; omega⟩)
            (fun idx _ => ⟨c.J + idx.val, by omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun idx _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
            (fun b hb => by have := (Finset.mem_filter.mp hb).2; ext; dsimp; omega)
            (fun idx _ => by ext; dsimp; omega)
            (fun b hb => by have := (Finset.mem_filter.mp hb).2; congr 1; ext; dsimp; omega)
        have hκEmpty_le : zubKappaEmpty c.d c.J E g ≤ κEmpty := by
          unfold zubKappaEmpty; rw [hreindex_tail]
          have hstep :
              (∑ idx : Fin (M - c.J),
                  (g ⟨c.J + idx.val, by omega⟩ - Zubrilina.gExt g (c.J + idx.val + 1)) *
                    (zubB c.d (E ⟨c.J + idx.val + 1, by omega⟩) : ℝ)) ≤
                (∑ idx : Fin (M - c.J),
                  (((c.rNums.getD (c.J + idx.val) 0 - c.rNums.getD (c.J + idx.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ)) *
                    ((c.bCaps.getD idx.val 0 : Nat) : ℝ)) := by
            refine Finset.sum_le_sum fun idx _ => ?_
            rw [hg_diff_eq ⟨c.J + idx.val, by omega⟩ (by simp)]
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) hrDenR.le)
            exact_mod_cast hBCap_le idx.val idx.isLt
          refine hstep.trans ?_
          have hsum_eq :
              (∑ idx : Fin (M - c.J),
                  (((c.rNums.getD (c.J + idx.val) 0 - c.rNums.getD (c.J + idx.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ)) *
                    ((c.bCaps.getD idx.val 0 : Nat) : ℝ)) =
                ((sumRange (M - c.J) fun idx =>
                    (c.rNums.getD (c.J + idx) 0 - c.rNums.getD (c.J + idx + 1) 0) * c.bCaps.getD idx 0 : Nat) : ℝ) /
                  (c.rDen : ℝ) := by
            rw [sumRange_eq, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun idx _ => by push_cast; ring
          rw [hsum_eq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hkapEmptyN) hrDenR.le
        have hκShort_le : ∀ j : Fin c.J,
            zubKappaShort c.d c.J E g ⟨j.val, by omega⟩ ≤ κEmpty + Δ j := by
          intro j
          have hkapJ := allRange_true hokKapShort j.val j.isLt
          simp only [decide_eq_true_eq] at hkapJ
          unfold zubKappaShort; rw [hreindex_tail]
          have hstep :
              g ⟨j.val, by omega⟩ + (∑ idx : Fin (M - c.J),
                  (g ⟨c.J + idx.val, by omega⟩ - Zubrilina.gExt g (c.J + idx.val + 1)) *
                    (zubA c.d (E ⟨j.val + 1, by omega⟩) (E ⟨c.J + idx.val + 1, by omega⟩) : ℝ)) ≤
                g ⟨j.val, by omega⟩ + (∑ idx : Fin (M - c.J),
                  (((c.rNums.getD (c.J + idx.val) 0 - c.rNums.getD (c.J + idx.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ)) *
                    (((c.aCaps.getD j.val []).getD idx.val 0 : Nat) : ℝ)) := by
            refine add_le_add (le_refl _) (Finset.sum_le_sum fun idx _ => ?_)
            rw [hg_diff_eq ⟨c.J + idx.val, by omega⟩ (by simp)]
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) hrDenR.le)
            exact_mod_cast hACap_le j.val j.isLt idx.val idx.isLt
          refine hstep.trans ?_
          have hsum_eq :
              g ⟨j.val, by omega⟩ + (∑ idx : Fin (M - c.J),
                  (((c.rNums.getD (c.J + idx.val) 0 - c.rNums.getD (c.J + idx.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ)) *
                    (((c.aCaps.getD j.val []).getD idx.val 0 : Nat) : ℝ)) =
                ((c.rNums.getD j.val 0 + sumRange (M - c.J) fun idx =>
                    (c.rNums.getD (c.J + idx) 0 - c.rNums.getD (c.J + idx + 1) 0) *
                      (c.aCaps.getD j.val []).getD idx 0 : Nat) : ℝ) / (c.rDen : ℝ) := by
            dsimp only [g]
            rw [sumRange_eq, ← Fin.sum_univ_eq_sum_range, Nat.cast_add, Nat.cast_sum, add_div, Finset.sum_div]
            congr 1; refine Finset.sum_congr rfl fun idx _ => by push_cast; ring
          rw [hsum_eq]
          have hrhs_eq : κEmpty + Δ j =
              ((c.kappaEmptyNum + c.deltaNums.getD j.val 0 : Nat) : ℝ) / (c.rDen : ℝ) := by
            dsimp only [κEmpty, Δ]; rw [Nat.cast_add, add_div]
          rw [hrhs_eq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hkapJ) hrDenR.le
        let shortCaps : Fin c.J → Nat := fun j => c.shortCaps.getD j.val 0
        have hshortCap : ∀ (j : Fin c.J) (N : Nat) (u : Fin N → Fin c.d → ℝ),
            (∀ i : Fin N, ∑ a : Fin c.d, (u i a) ^ 2 = 1) →
            (∀ i l : Fin N, i ≠ l →
              (∑ a : Fin c.d, u i a * u l a) ^ 2 ≤ (1 - 1 / (2 * E ⟨j.val + 1, by omega⟩)) ^ 2) →
            N ≤ 2 ^ c.d - 1 →
            N ≤ shortCaps j := by
          intro j N u hu_norm hu_ip hNpar
          have hchkS := hShort j.val j.isLt
          unfold checkJointDZShortCapSlimI at hchkS
          dsimp only [shortCaps]
          cases hopt : c.shortCerts.getD j.val none with
          | none =>
            rw [hopt] at hchkS
            simp only [decide_eq_true_eq] at hchkS
            exact hNpar.trans hchkS
          | some dcert =>
            rw [hopt] at hchkS
            dsimp only at hchkS
            set eHi : Nat := c.eNums.getD (j.val + 1) 0
            have heHi_gt : c.eDen < eHi := by
              have := heNums_lt 0 (j.val + 1) (by omega) (by omega); rw [he0] at this; exact this
            have hcos_eq :
                (1 - 1 / (2 * E ⟨j.val + 1, by omega⟩)) ^ 2 =
                  (((2 * eHi - c.eDen) * (2 * eHi - c.eDen) : Nat) : ℝ) /
                    (((2 * eHi) * (2 * eHi) : Nat) : ℝ) := by
              have heHiR : (0 : ℝ) < (eHi : ℝ) := by exact_mod_cast (by omega : 0 < eHi)
              have hsub : ((2 * eHi - c.eDen : Nat) : ℝ) = 2 * (eHi : ℝ) - (c.eDen : ℝ) := by
                rw [Nat.cast_sub (by omega)]; push_cast; rfl
              have hc1 : 1 - 1 / (2 * E ⟨j.val + 1, by omega⟩) =
                  ((2 * eHi - c.eDen : Nat) : ℝ) / (2 * (eHi : ℝ)) := by
                change 1 - 1 / (2 * ((eHi : ℝ) / (c.eDen : ℝ))) = _
                rw [hsub]; field_simp [heHiR.ne', heDenR.ne']
              rw [hc1, div_pow]; push_cast; ring
            have hu_ip' : ∀ i l : Fin N, i ≠ l →
                (∑ a : Fin c.d, u i a * u l a) ^ 2 ≤
                  (((2 * eHi - c.eDen) * (2 * eHi - c.eDen) : Nat) : ℝ) /
                    (((2 * eHi) * (2 * eHi) : Nat) : ℝ) := by
              intro i l hil; rw [← hcos_eq]; exact hu_ip i l hil
            exact checkDelsarteAntiI_sound dcert hchkS u hu_norm hu_ip'
        let coeffs : Fin c.a.length → ℝ := fun i =>
          ((c.a[i.val] : Int) : ℝ) * ((2 ^ i.val * i.val.factorial : Nat) : ℝ)
        have hP_eq : ∀ u : ℝ,
            ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
              CohnElkiesCert.polyEvalR P u := fun u => by
          have h1 := (checkLagPairBin_eval c.d hd0 c.a P Q hlag u).1
          have h2 := (polyEvalR_buildLagNat c.d c.a u).1
          rw [polyEvalR_fast_eq, polyEvalR_fast_eq] at h1 h2
          rw [h1, h2]
          have h3 := HermiteSVP.Bkz.CohnElkiesCertFast.polyEvalR_buildLaguerreComb hd1 false c.a u
          rw [polyEvalR_fast_eq] at h3
          rw [h3]
          refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
        have hQ_eq : ∀ u : ℝ,
            ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
              CohnElkiesCert.polyEvalR Q u := fun u => by
          have h1 := (checkLagPairBin_eval c.d hd0 c.a P Q hlag u).2
          have h2 := (polyEvalR_buildLagNat c.d c.a u).2
          rw [polyEvalR_fast_eq, polyEvalR_fast_eq] at h1 h2
          rw [h1, h2]
          have h3 := HermiteSVP.Bkz.CohnElkiesCertFast.polyEvalR_buildLaguerreComb hd1 true c.a u
          rw [polyEvalR_fast_eq] at h3
          rw [h3]
          refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
        have hP0_val : CohnElkiesCert.polyEvalR P 0 = (P0 : ℝ) := by
          cases hP : P with
          | nil => simp [P0, hP, CohnElkiesCert.polyEvalR]
          | cons a as => simp [P0, hP, CohnElkiesCert.polyEvalR]
        have hQ0_val : CohnElkiesCert.polyEvalR Q 0 = (Q0 : ℝ) := by
          cases hQ : Q with
          | nil => simp [Q0, hQ, CohnElkiesCert.polyEvalR]
          | cons a as => simp [Q0, hQ, CohnElkiesCert.polyEvalR]
        have hP0R : 0 < (P0 : ℝ) := by exact_mod_cast hP0_pos
        have hQ0R : 0 < (Q0 : ℝ) := by exact_mod_cast hQ0_pos
        let tauM : ℝ := τ0 * E ⟨M, Nat.lt_succ_self M⟩
        have htauM_eq : tauM = (tauMNum : ℝ) / (tauMDen : ℝ) := by
          have h1 : tauM = ((c.tau0Num * eM : Nat) : ℝ) / (tDen : ℝ) := by
            dsimp only [tauM, τ0, E, tDen]; push_cast; field_simp [htau0DR.ne', heDenR.ne']; ring
          rw [h1, div_eq_div_iff htDenR.ne' htauMDenR.ne']
          have hmR : ((tauMNum * (c.tau0Den * c.eDen) : Nat) : ℝ) =
              ((c.tau0Num * eM * tauMDen : Nat) : ℝ) := by exact_mod_cast htauM_mul
          dsimp only [tDen]; push_cast at hmR ⊢; linarith
        have hP_tail : ∀ u : ℝ, τ0 * E ⟨M, Nat.lt_succ_self M⟩ ≤ u →
            ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u ≤ 0 := by
          intro u hu; rw [hP_eq u]
          let y : ℝ := (u - tauM) / (c.scP : ℝ)
          have hscPR : (0 : ℝ) < (c.scP : ℝ) := by exact_mod_cast hscP
          have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscPR.le
          have hsos := checkSosSlimI_sound _ c.wP hchkP y hy_nn
          rw [HermiteSVP.Bkz.CohnElkiesCertFast.polyEvalR_scale,
              polyEvalR_shiftScaleBin P tauMNum tauMDen c.scP htauMDen_pos y, polyEvalR_fast_eq] at hsos
          have hu_eq : ((tauMNum : ℝ) + (tauMDen : ℝ) * (c.scP : ℝ) * y) / (tauMDen : ℝ) = u := by
            dsimp only [y]; rw [htauM_eq]; field_simp [htauMDenR.ne', hscPR.ne']; ring
          rw [hu_eq] at hsos
          have hneg : 0 ≤ -(CohnElkiesCert.polyEvalR P u) := by
            have : 0 ≤ (tauMDen : ℝ) ^ (P.length - 1) * (-CohnElkiesCert.polyEvalR P u) := by
              simp only [Int.cast_neg, Int.cast_one] at hsos; linarith
            exact nonneg_of_mul_nonneg_right this (pow_pos htauMDenR _)
          linarith
        have hQ_ge : ∀ u : ℝ, 0 ≤ u →
            0 ≤ ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k *
              laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u := by
          intro u hu; rw [hQ_eq u]
          by_cases hu_ge : tauM ≤ u
          · let y : ℝ := (u - tauM) / (c.scQ : ℝ)
            have hscQR : (0 : ℝ) < (c.scQ : ℝ) := by exact_mod_cast hscQ
            have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscQR.le
            have hsos := checkSosSlimI_sound _ c.wQR hchkQR y hy_nn
            rw [polyEvalR_shiftScaleBin Q tauMNum tauMDen c.scQ htauMDen_pos y, polyEvalR_fast_eq] at hsos
            have hu_eq : ((tauMNum : ℝ) + (tauMDen : ℝ) * (c.scQ : ℝ) * y) / (tauMDen : ℝ) = u := by
              dsimp only [y]; rw [htauM_eq]; field_simp [htauMDenR.ne', hscQR.ne']; ring
            rw [hu_eq] at hsos
            exact nonneg_of_mul_nonneg_right hsos (pow_pos htauMDenR _)
          · have hu_lt : u < tauM := not_le.mp hu_ge
            let t : ℝ := u / (tauM - u)
            have ht_nn : 0 ≤ t := div_nonneg hu (by linarith)
            have hsos := checkSosSlimI_sound _ c.wQL hchkQL t ht_nn
            rw [polyEvalR_mobiusBin Q tauMNum tauMDen htauMDen_pos ht_nn, polyEvalR_fast_eq] at hsos
            have hu_eq : ((tauMNum : ℝ) * t) / ((tauMDen : ℝ) * (1 + t)) = u := by
              have h1t : 1 + t ≠ 0 := by linarith
              have h1 : ((tauMNum : ℝ) * t) / ((tauMDen : ℝ) * (1 + t)) =
                  tauM * t / (1 + t) := by rw [htauM_eq]; field_simp [htauMDenR.ne', h1t]
              rw [h1, div_eq_iff h1t]; dsimp only [t]
              have hsub : tauM - u ≠ 0 := by linarith
              field_simp [hsub]; ring
            rw [hu_eq] at hsos
            exact nonneg_of_mul_nonneg_right hsos (pow_pos (mul_pos htauMDenR (by linarith)) _)
        have hP_bin : ∀ (b : Fin M) (u : ℝ), τ0 * E b.castSucc ≤ u → u ≤ τ0 * E b.succ →
            (∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u) *
              Real.exp (-u / 2) ≤ g b := by
          intro b u hlo hhi; rw [hP_eq u]
          obtain ⟨binLo, binHi, binDen, hbin⟩ := hBins b.val b.isLt
          unfold checkJointDZBinSlimI at hbin
          simp only [] at hbin
          split at hbin
          · rename_i hred
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hred hbin
            rcases hred with ⟨⟨hbinDen_pos, hlo_mul⟩, hhi_mul⟩
            rcases hbin with ⟨hbinSos, hbinExp⟩
            have hbinDenR : (0 : ℝ) < (binDen : ℝ) := by exact_mod_cast hbinDen_pos
            set gamNum : Nat := c.gamNums.getD b.val 0
            set rNum : Nat := c.rNums.getD b.val 0
            set Hb : List Int := binPolyOrdI c.taylorOrd P binLo binDen gamNum c.gamDen
            have htauLo_eq : τ0 * E b.castSucc = (binLo : ℝ) / (binDen : ℝ) := by
              have h1 : τ0 * E b.castSucc = ((c.tau0Num * c.eNums.getD b.val 0 : Nat) : ℝ) / (tDen : ℝ) := by
                dsimp only [τ0, E, tDen]; rw [Fin.val_castSucc]; push_cast; field_simp [htau0DR.ne', heDenR.ne']
              rw [h1, div_eq_div_iff htDenR.ne' hbinDenR.ne']
              have hmR : ((binLo * (c.tau0Den * c.eDen) : Nat) : ℝ) =
                  ((c.tau0Num * c.eNums.getD b.val 0 * binDen : Nat) : ℝ) := by exact_mod_cast hlo_mul
              dsimp only [tDen]; push_cast at hmR ⊢; linarith
            have htauHi_eq : τ0 * E b.succ = (binHi : ℝ) / (binDen : ℝ) := by
              have h1 : τ0 * E b.succ = ((c.tau0Num * c.eNums.getD (b.val + 1) 0 : Nat) : ℝ) / (tDen : ℝ) := by
                dsimp only [τ0, E, tDen]; rw [Fin.val_succ]; push_cast; field_simp [htau0DR.ne', heDenR.ne']
              rw [h1, div_eq_div_iff htDenR.ne' hbinDenR.ne']
              have hmR : ((binHi * (c.tau0Den * c.eDen) : Nat) : ℝ) =
                  ((c.tau0Num * c.eNums.getD (b.val + 1) 0 * binDen : Nat) : ℝ) := by exact_mod_cast hhi_mul
              dsimp only [tDen]; push_cast at hmR ⊢; linarith
            have hlo_lt_hi_nat : binLo < binHi := by
              have h1 : c.tau0Num * c.eNums.getD b.val 0 * binDen <
                  c.tau0Num * c.eNums.getD (b.val + 1) 0 * binDen :=
                Nat.mul_lt_mul_of_pos_right
                  (Nat.mul_lt_mul_of_pos_left (heNums_lt b.val (b.val + 1) (Nat.lt_succ_self _) (by omega)) htau0N)
                  hbinDen_pos
              rw [← hlo_mul, ← hhi_mul] at h1
              exact Nat.lt_of_mul_lt_mul_right h1
            have hlo_lt_hi : (binLo : ℝ) / (binDen : ℝ) < (binHi : ℝ) / (binDen : ℝ) := by
              rw [← htauLo_eq, ← htauHi_eq]
              exact mul_lt_mul_of_pos_left
                (hE_mono (show b.castSucc < b.succ by change b.val < b.val + 1; omega)) hτ0_pos
            have hHb_halfOpen : ∀ t : ℝ, (binLo : ℝ) / (binDen : ℝ) ≤ t → t < (binHi : ℝ) / (binDen : ℝ) →
                0 ≤ CohnElkiesCert.polyEvalR Hb t := by
              intro t htlo hthi
              let y : ℝ := (t - (binLo : ℝ) / (binDen : ℝ)) / ((binHi : ℝ) / (binDen : ℝ) - t)
              have hy_nn : 0 ≤ y := div_nonneg (by linarith) (by linarith)
              have hsos := checkSosSlimI_sound _ (c.wBins.getD b.val ⟨0, [], [], []⟩) hbinSos y hy_nn
              have hHb_le : Hb.length ≤ 65536 := by
                dsimp only [Hb]
                have := binPolyOrdI_len_le c.taylorOrd P binLo binDen gamNum c.gamDen
                omega
              rw [polyEvalR_mobiusIntervalBin Hb binLo binHi binDen hbinDen_pos hlo_lt_hi_nat.le hHb_le hy_nn,
                  polyEvalR_fast_eq] at hsos
              have ht_eq : ((binLo : ℝ) + (binHi : ℝ) * y) / ((binDen : ℝ) * (1 + y)) = t := by
                have h1y : 1 + y ≠ 0 := by linarith
                have hsub : (binHi : ℝ) / (binDen : ℝ) - t ≠ 0 := by linarith
                have hsub2 : (binHi : ℝ) - t * (binDen : ℝ) ≠ 0 := by
                  have := (lt_div_iff₀ hbinDenR).mp hthi; linarith
                rw [div_eq_iff (mul_ne_zero hbinDenR.ne' h1y)]; dsimp only [y]
                field_simp [hbinDenR.ne', hsub, hsub2, h1y]; ring
              rw [ht_eq] at hsos
              exact nonneg_of_mul_nonneg_right hsos (pow_pos (mul_pos hbinDenR (by linarith)) _)
            have hHb_nonneg : 0 ≤ CohnElkiesCert.polyEvalR Hb u := by
              rw [htauLo_eq] at hlo; rw [htauHi_eq] at hhi
              by_cases hlt : u < (binHi : ℝ) / (binDen : ℝ)
              · exact hHb_halfOpen u hlo hlt
              · by_contra hneg; push Not at hneg
                have hcont := (ZubrilinaCert.continuous_polyEvalR Hb).continuousAt (x := u)
                rw [Metric.continuousAt_iff] at hcont
                obtain ⟨δ, hδ_pos, hδ⟩ := hcont (-CohnElkiesCert.polyEvalR Hb u) (by linarith)
                let step : ℝ := min (δ / 2) (((binHi : ℝ) / (binDen : ℝ) - (binLo : ℝ) / (binDen : ℝ)) / 2)
                have hstep_pos : 0 < step := lt_min (by linarith) (by linarith)
                have hstep_ltδ : step < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
                have hstep_le : step ≤ (binHi : ℝ) / (binDen : ℝ) - (binLo : ℝ) / (binDen : ℝ) :=
                  (min_le_right _ _).trans (by linarith)
                let u' : ℝ := u - step
                have hdist : dist u' u < δ := by
                  rw [Real.dist_eq, show u' - u = -step by dsimp only [u']; ring, abs_neg, abs_of_pos hstep_pos]
                  exact hstep_ltδ
                have hclose := hδ hdist; rw [Real.dist_eq] at hclose
                have hu'_neg : CohnElkiesCert.polyEvalR Hb u' < 0 := by have := (abs_lt.mp hclose).2; linarith
                have hu'_nn : 0 ≤ CohnElkiesCert.polyEvalR Hb u' :=
                  hHb_halfOpen u' (by dsimp only [u']; linarith) (by dsimp only [u']; linarith)
                linarith
            rw [htauLo_eq] at hlo
            have htb := taylorBinPoly_spec c.taylorOrd binLo binDen hbinDen_pos hlo
            set tPoly : List Int := (taylorBinPoly c.taylorOrd binLo binDen).1
            set tDenPow : Nat := (taylorBinPoly c.taylorOrd binLo binDen).2
            have htDenPow_pos : (0 : ℝ) < (tDenPow : ℝ) := by exact_mod_cast htb.1
            have hHb_eval :
                CohnElkiesCert.polyEvalR Hb u =
                  (gamNum : ℝ) * CohnElkiesCert.polyEvalR tPoly u -
                    (tDenPow : ℝ) * (c.gamDen : ℝ) * CohnElkiesCert.polyEvalR P u := by
              dsimp only [Hb, binPolyOrdI, tPoly, tDenPow]
              rw [CohnElkiesCert.polyEvalR_add, CohnElkiesCert.polyEvalR_scale, CohnElkiesCert.polyEvalR_scale]
              push_cast; ring
            rw [hHb_eval] at hHb_nonneg
            have hP_le_gam : CohnElkiesCert.polyEvalR P u ≤
                ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp ((u - (binLo : ℝ) / (binDen : ℝ)) / 2) := by
              rw [← mul_div_right_comm, le_div_iff₀ hgamDenR]
              have h1 := mul_le_mul_of_nonneg_left htb.2 (Nat.cast_nonneg gamNum)
              have h2 : (tDenPow : ℝ) * (CohnElkiesCert.polyEvalR P u * (c.gamDen : ℝ)) ≤
                  (tDenPow : ℝ) * ((gamNum : ℝ) * Real.exp ((u - (binLo : ℝ) / (binDen : ℝ)) / 2)) := by
                linarith
              exact le_of_mul_le_mul_left h2 htDenPow_pos
            have hPexp_le : CohnElkiesCert.polyEvalR P u * Real.exp (-u / 2) ≤
                ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp (-((binLo : ℝ) / (binDen : ℝ)) / 2) := by
              calc
                CohnElkiesCert.polyEvalR P u * Real.exp (-u / 2)
                    ≤ ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp ((u - (binLo : ℝ) / (binDen : ℝ)) / 2) *
                        Real.exp (-u / 2) :=
                      mul_le_mul_of_nonneg_right hP_le_gam (Real.exp_pos _).le
                _ = ((gamNum : ℝ) / (c.gamDen : ℝ)) *
                      (Real.exp ((u - (binLo : ℝ) / (binDen : ℝ)) / 2) * Real.exp (-u / 2)) := by ring
                _ = ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp (-((binLo : ℝ) / (binDen : ℝ)) / 2) := by
                      rw [← Real.exp_add]; congr 2; ring
            set xDen : Nat := 2 * binDen * c.expSplit
            have hxDen : 0 < xDen := Nat.mul_pos (Nat.mul_pos (by norm_num) hbinDen_pos) hexpSplit
            have hexpSpec := expSeriesNumDen_le_exp binLo xDen c.expTerms hxDen hexpTerms
            set eN : Nat := (expSeriesNumDen binLo xDen c.expTerms).1
            set eD : Nat := (expSeriesNumDen binLo xDen c.expTerms).2
            have heD_pos : (0 : ℝ) < (eD : ℝ) := by exact_mod_cast hexpSpec.1
            have hpow_exp : ((eN : ℝ) / (eD : ℝ)) ^ c.expSplit ≤ Real.exp (((binLo : ℝ) / (binDen : ℝ)) / 2) := by
              have h1 : ((eN : ℝ) / (eD : ℝ)) ^ c.expSplit ≤ (Real.exp ((binLo : ℝ) / (xDen : ℝ))) ^ c.expSplit :=
                pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) heD_pos.le) hexpSpec.2 c.expSplit
              refine h1.trans_eq ?_
              rw [← Real.exp_nat_mul]; congr 1; dsimp only [xDen]
              have hexpSplitR : (c.expSplit : ℝ) ≠ 0 := by exact_mod_cast hexpSplit.ne'
              push_cast; field_simp [hbinDenR.ne', hexpSplitR]
            have hgam_le_g :
                ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp (-((binLo : ℝ) / (binDen : ℝ)) / 2) ≤ g b := by
              dsimp only [g]
              have hcast :
                  (gamNum : ℝ) * (c.rDen : ℝ) * (eD : ℝ) ^ c.expSplit ≤
                    (rNum : ℝ) * (c.gamDen : ℝ) * (eN : ℝ) ^ c.expSplit := by
                have h' : ((gamNum * c.rDen * eD ^ c.expSplit : Nat) : ℝ) ≤
                    ((rNum * c.gamDen * eN ^ c.expSplit : Nat) : ℝ) := by exact_mod_cast hbinExp
                push_cast at h'; exact h'
              have hdiv : (gamNum : ℝ) / (c.gamDen : ℝ) ≤
                  ((rNum : ℝ) / (c.rDen : ℝ)) * ((eN : ℝ) / (eD : ℝ)) ^ c.expSplit := by
                rw [div_pow, div_mul_div_comm, div_le_div_iff₀ hgamDenR (mul_pos hrDenR (pow_pos heD_pos _))]
                linarith
              have hmul := mul_le_mul_of_nonneg_right
                (hdiv.trans (mul_le_mul_of_nonneg_left hpow_exp (div_nonneg (Nat.cast_nonneg _) hrDenR.le)))
                (Real.exp_pos (-((binLo : ℝ) / (binDen : ℝ)) / 2)).le
              refine hmul.trans_eq ?_
              rw [mul_assoc, ← Real.exp_add]
              have : ((binLo : ℝ) / (binDen : ℝ)) / 2 + -((binLo : ℝ) / (binDen : ℝ)) / 2 = 0 := by ring
              rw [this, Real.exp_zero, mul_one]
            exact hPexp_le.trans hgam_le_g
          · simp at hbin
        have hR_upper' : ∀ i j : Fin c.d, j < i → R i j = 0 := fun i j hij => hupper hij
        obtain ⟨v, hv_ne, hv_le⟩ := joint_dz_upperTriangular hd2 R hR_upper' hdiag coeffs hτ0_pos
          hJpos hJM E hE0 hE_mono hEJ hEM_lt hEM_welch g hg_nn hg_anti
          hκEmpty_nn hκEmpty_le Δ hΔ_nn hΔ_anti hκShort_le shortCaps hshortCap
          (by rw [hP_eq, hP0_val]; exact hP0R)
          (by rw [hQ_eq, hQ0_val]; exact hQ0R)
          hQ_ge hP_bin hP_tail
        rw [hP_eq 0, hQ_eq 0, hP0_val, hQ0_val] at hv_le
        have hprimal_eq : primalSq R v 0 =
            ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 := by
          unfold primalSq
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1; simp only [Pi.zero_apply, add_zero]
          exact (Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) fun j _ hj => by
            have hij : j < i := not_le.mp (by simpa [Finset.mem_Ici] using hj)
            rw [hR_upper' i j hij, zero_mul]).symm
        set shortSum : Nat := sumRange c.J fun j =>
          (c.deltaNums.getD j 0 - c.deltaNums.getD (j + 1) 0) * c.shortCaps.getD j 0
        set totalBonusNum : Nat := (2 ^ c.d - 1) * c.kappaEmptyNum + shortSum
        set pEff : Nat := P0.toNat * c.rDen + 2 * totalBonusNum
        set qEff : Nat := Q0.toNat * c.rDen
        have hshort_eq :
            (∑ j : Fin c.J, (Δ j - Zubrilina.gExt Δ (j.val + 1)) * (shortCaps j : ℝ)) =
              (shortSum : ℝ) / (c.rDen : ℝ) := by
          dsimp only [shortSum, shortCaps]
          rw [sumRange_eq, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by rw [hΔ_diff_eq j]; push_cast; ring
        have hP0_toNat : ((P0.toNat : Nat) : ℝ) = (P0 : ℝ) := by
          have : (P0.toNat : Int) = P0 := Int.toNat_of_nonneg hP0_pos.le; exact_mod_cast this
        have hQ0_toNat : ((Q0.toNat : Nat) : ℝ) = (Q0 : ℝ) := by
          have : (Q0.toNat : Int) = Q0 := Int.toNat_of_nonneg hQ0_pos.le; exact_mod_cast this
        have hratio_eq :
            ((P0 : ℝ) + 2 * (((2 ^ c.d - 1 : Nat) : ℝ) * κEmpty +
              ∑ j : Fin c.J, (Δ j - Zubrilina.gExt Δ (j.val + 1)) * (shortCaps j : ℝ))) / (Q0 : ℝ) =
              (pEff : ℝ) / (qEff : ℝ) := by
          rw [hshort_eq]; dsimp only [pEff, qEff, totalBonusNum, κEmpty]
          push_cast; rw [hP0_toNat, hQ0_toNat]
          field_simp [hrDenR.ne', hQ0R.ne']
        have hqEff_pos : (0 : ℝ) < (qEff : ℝ) := by
          dsimp only [qEff]; push_cast; rw [hQ0_toNat]; exact mul_pos hQ0R hrDenR
        have hconst_le :
            (τ0 / (2 * Real.pi)) *
              (((P0 : ℝ) + 2 * (((2 ^ c.d - 1 : Nat) : ℝ) * κEmpty +
                ∑ j : Fin c.J, (Δ j - Zubrilina.gExt Δ (j.val + 1)) * (shortCaps j : ℝ))) /
                (Q0 : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
            (gNum : ℝ) / (gDen : ℝ) := by
          rw [hratio_eq]
          have hpi2 : ((31415926 : ℝ) / 5000000) < 2 * Real.pi := by have := pi_gt_zub; linarith
          have htau0_pi_le : τ0 / (2 * Real.pi) ≤
              ((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926) := by
            dsimp only [τ0]
            have h1 : (c.tau0Num : ℝ) / (c.tau0Den : ℝ) / (2 * Real.pi) ≤
                (c.tau0Num : ℝ) / (c.tau0Den : ℝ) / ((31415926 : ℝ) / 5000000) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi2.le
            refine h1.trans_eq ?_; field_simp [htau0DR.ne']
          have hnatR :
              (c.tau0Num : ℝ) ^ c.d * (5000000 : ℝ) ^ c.d * (pEff : ℝ) ^ 2 * (gDen : ℝ) ^ c.d ≤
              (c.tau0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d * (qEff : ℝ) ^ 2 * (gNum : ℝ) ^ c.d := by
            have hcast :
                ((c.tau0Num ^ c.d * 5000000 ^ c.d * pEff ^ 2 * gDen ^ c.d : Nat) : ℝ) ≤
                ((c.tau0Den ^ c.d * 31415926 ^ c.d * qEff ^ 2 * gNum ^ c.d : Nat) : ℝ) := by
              exact_mod_cast hboundNat
            push_cast at hcast; exact hcast
          have hpow_le :
              (((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926) *
                ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ))) ^ c.d ≤
              ((gNum : ℝ) / (gDen : ℝ)) ^ c.d := by
            rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
            have hdR : (c.d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd0)
            have hexp : (2 : ℝ) / (c.d : ℝ) * (c.d : ℝ) = 2 := by field_simp [hdR]
            rw [hexp, show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
            rw [div_pow, div_pow, div_pow, mul_pow, mul_pow]
            have hden1 : (0 : ℝ) < (c.tau0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d := by positivity
            have hden2 : (0 : ℝ) < (qEff : ℝ) ^ 2 := by positivity
            have hden3 : (0 : ℝ) < (gDen : ℝ) ^ c.d := by positivity
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden1 hden2) hden3]
            linarith
          have hstep1 :
              (τ0 / (2 * Real.pi)) * ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
              (((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926)) *
                ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) :=
            mul_le_mul_of_nonneg_right htau0_pi_le (by positivity)
          have hstep2 :
              (((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926)) *
                ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
              (gNum : ℝ) / (gDen : ℝ) := by
            by_contra hgt; push Not at hgt
            have := pow_lt_pow_left₀ hgt (by positivity) (Nat.ne_of_gt hd0)
            linarith
          exact hstep1.trans hstep2
        have hdet_nn : 0 ≤ (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) :=
          Real.rpow_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _) _
        refine ⟨v, hv_ne, ?_⟩
        rw [← hprimal_eq]
        exact hv_le.trans (mul_le_mul_of_nonneg_right hconst_le hdet_nn)
      · simp at hMeta
    · simp at hMeta
  · simp at hMeta

end HermiteSVP.Bkz.JointDZFast
