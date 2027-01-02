import Submission.W6.W8BellmanFast

/-!
# Wave-13 Piecewise-Linear-in-`(P, z)` Ultra-Fast Pure-`Nat` Bellman–Farkas Verifier (`W13PLZBellman`)

Extends `W8BellmanFast` from piecewise-constant-in-`z` to piecewise-linear-in-`(P, z)`:
  `V_t(P, z) = evalSegU(X_i, X_{i+1}, Y[r][i], Y[r][i+1], P) - (MZ[r] / 64) * (z - uReal Z[r])`
with non-negative Q6 slope `MZ[r] / 64 ≥ 0` per `Z`-bin `r`.

Key properties (100% continuous real soundness, zero `sorry`, zero `native_decide`, strictly
`[propext, Classical.choice, Quot.sound]`):
1. Reuses `W8BellmanFast.checkTag8U` and `W8BellmanFast.psi7U` unmodified (folding `MZ` into
   `lamNpEff/lamNnEff` outside the `(i, j)` loop — zero per-cell overhead!).
2. Supports exact `skipAbove` pruning via `checkListNatPLZMono`: on a `lov/1`-aligned `Z`-lattice
   (`Z[r+1] - Z[r] = lov`), every non-top row checks ONLY ONE `nxt` row with ZERO polygon split!
3. Drop-in theorem `w13PLZBinValid_of_split` proving the exact `W8BinValid` proposition so
   `W12Helpers.w12TopDW5Bin_of_4m` plugs in unchanged.
-/

set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 800000

namespace HermiteSVP.W13.PLZBellman

open scoped BigOperators

open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs
open HermiteSVP.W6.PolyTop34 HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast

/-! ## Section 1: Data Structures & Helpers -/

/-- Pure shifted-`Nat` Piecewise-Linear-in-`(P, z)` Bellman layer.
    Row `r` (`[Z[r], Z[r+1]]`) represents `evalSegU(X, Y[r], P) - (MZ[r] / 64) * (z - uReal Z[r])`. -/
structure W13PLZLayer where
  X  : List Nat
  Z  : List Nat
  Y  : List (Option (List Nat))
  MZ : List Nat

/-- Value semantics on row `r` of a `W13PLZLayer` at `(x, z)`. -/
def PLZLayerHolds (L : W13PLZLayer) (r : Nat) (x z val : ℝ) : Prop :=
  ∃ yr z0 mzr, L.Y[r]? = some (some yr) ∧ L.Z[r]? = some z0 ∧ L.MZ[r]? = some mzr ∧
    yr.length = L.X.length ∧
    SegListNatHolds L.X yr x (val + ((mzr : ℝ) / 64) * (z - uReal z0))

/-- Monotonicity check across adjacent `Z`-bins: `∀ i, 64 * ya[i] + shift64 ≤ 64 * yr[i]`
    where `shift64 = mzc * (z1u - z0u)`. -/
def checkListNatPLZMono (shift64 : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    match Nat.ble (Nat.add (Nat.mul 64 a) shift64) (Nat.mul 64 b) with
    | false => false
    | true => checkListNatPLZMono shift64 as bs
  | _, _ => false

@[inline] def splitU (u : Nat) : Nat × Nat :=
  match Nat.ble BIAS u with
  | true => (Nat.sub u BIAS, 0)
  | false => (0, Nat.sub BIAS u)

theorem splitU_eq (u : Nat) :
    ((splitU u).1 : ℝ) - ((splitU u).2 : ℝ) = (u : ℝ) - (BIAS : ℝ) := by
  unfold splitU
  cases h : Nat.ble BIAS u with
  | true =>
    have h1 := sub_cast_of_ble h
    simp only [Nat.cast_zero, sub_zero]; exact h1
  | false =>
    have hle : u ≤ BIAS := by
      by_contra hgt
      have ht : Nat.ble BIAS u = true := Nat.ble_eq.mpr (by omega)
      rw [h] at ht; cases ht
    have h1 := sub_cast_of_ble (Nat.ble_eq.mpr hle)
    simp only [Nat.cast_zero, zero_sub]; linarith

theorem splitU_div_eq (u : Nat) :
    (((splitU u).1 : ℝ) - ((splitU u).2 : ℝ)) / (D16 : ℝ) = uReal u := by
  unfold uReal; rw [splitU_eq]

private theorem evalSegU_plz_mono {x0u x1u a0 a1 b0 b1 mzc z0u z1u : Nat} {x z : ℝ}
    (hdx : x0u < x1u) (hx0 : uReal x0u ≤ x) (hx1 : x ≤ uReal x1u)
    (hz01 : z0u ≤ z1u) (hz1 : z ≤ uReal z1u)
    (h0 : 64 * a0 + mzc * (z1u - z0u) ≤ 64 * b0)
    (h1 : 64 * a1 + mzc * (z1u - z0u) ≤ 64 * b1) :
    evalSegU x0u x1u a0 a1 x + ((mzc : ℝ) / 64) * (z - uReal z0u) ≤ evalSegU x0u x1u b0 b1 x := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  have hdxR : (0 : ℝ) < (x1u : ℝ) - (x0u : ℝ) := by
    have : (x0u : ℝ) < (x1u : ℝ) := by exact_mod_cast hdx
    linarith
  have hlo : (x0u : ℝ) ≤ x * (D16 : ℝ) + (BIAS : ℝ) := by
    unfold uReal at hx0; rw [div_le_iff₀ hD16] at hx0; linarith
  have hhi : x * (D16 : ℝ) + (BIAS : ℝ) ≤ (x1u : ℝ) := by
    unfold uReal at hx1; rw [le_div_iff₀ hD16] at hx1; linarith
  set t := (x * (D16 : ℝ) + (BIAS : ℝ) - (x0u : ℝ)) / ((x1u : ℝ) - (x0u : ℝ))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hdxR.le
  have ht1 : t ≤ 1 := (div_le_one hdxR).mpr (by linarith)
  have hrew : ∀ (p q : Nat),
      evalSegU x0u x1u p q x = ((1 - t) * ((p : ℝ) - (BIAS : ℝ)) + t * ((q : ℝ) - (BIAS : ℝ))) / (D16 : ℝ) := by
    intro p q; unfold evalSegU; dsimp only [t]; field_simp [hdxR.ne', hD16.ne']; ring
  have hdz : ((z1u - z0u : Nat) : ℝ) = (z1u : ℝ) - (z0u : ℝ) := by
    exact sub_cast_of_ble (Nat.ble_eq.mpr hz01)
  have h0R : 64 * (a0 : ℝ) + (mzc : ℝ) * ((z1u : ℝ) - (z0u : ℝ)) ≤ 64 * (b0 : ℝ) := by
    have h0' : ((64 * a0 + mzc * (z1u - z0u) : Nat) : ℝ) ≤ ((64 * b0 : Nat) : ℝ) := by exact_mod_cast h0
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h0'; rw [hdz] at h0'; exact h0'
  have h1R : 64 * (a1 : ℝ) + (mzc : ℝ) * ((z1u : ℝ) - (z0u : ℝ)) ≤ 64 * (b1 : ℝ) := by
    have h1' : ((64 * a1 + mzc * (z1u - z0u) : Nat) : ℝ) ≤ ((64 * b1 : Nat) : ℝ) := by exact_mod_cast h1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1'; rw [hdz] at h1'; exact h1'
  have hz_step : ((mzc : ℝ) / 64) * (z - uReal z0u) ≤
      ((mzc : ℝ) / 64) * (((z1u : ℝ) - (z0u : ℝ)) / (D16 : ℝ)) := by
    have hm : (0 : ℝ) ≤ (mzc : ℝ) / 64 := by positivity
    have hzu : z - uReal z0u ≤ ((z1u : ℝ) - (z0u : ℝ)) / (D16 : ℝ) := by
      have : uReal z1u - uReal z0u = ((z1u : ℝ) - (z0u : ℝ)) / (D16 : ℝ) := by
        unfold uReal; ring
      linarith
    exact mul_le_mul_of_nonneg_left hzu hm
  rw [hrew a0 a1, hrew b0 b1]
  have hcomb : (1 - t) * (64 * (a0 : ℝ) + (mzc : ℝ) * ((z1u : ℝ) - (z0u : ℝ))) +
      t * (64 * (a1 : ℝ) + (mzc : ℝ) * ((z1u : ℝ) - (z0u : ℝ))) ≤
      (1 - t) * (64 * (b0 : ℝ)) + t * (64 * (b1 : ℝ)) := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hcomb (show (0 : ℝ) ≤ 64 * (D16 : ℝ) by positivity)
  have hgoal : ((1 - t) * ((a0 : ℝ) - (BIAS : ℝ)) + t * ((a1 : ℝ) - (BIAS : ℝ))) / (D16 : ℝ) +
      ((mzc : ℝ) / 64) * (((z1u : ℝ) - (z0u : ℝ)) / (D16 : ℝ)) ≤
      ((1 - t) * ((b0 : ℝ) - (BIAS : ℝ)) + t * ((b1 : ℝ) - (BIAS : ℝ))) / (D16 : ℝ) := by
    have hL : ((1 - t) * (64 * (a0 : ℝ) + (mzc : ℝ) * ((z1u : ℝ) - (z0u : ℝ))) +
        t * (64 * (a1 : ℝ) + (mzc : ℝ) * ((z1u : ℝ) - (z0u : ℝ)))) / (64 * (D16 : ℝ)) -
        ((1 - t) * (64 * (b0 : ℝ)) + t * (64 * (b1 : ℝ))) / (64 * (D16 : ℝ)) =
        ((1 - t) * ((a0 : ℝ) - (BIAS : ℝ)) + t * ((a1 : ℝ) - (BIAS : ℝ))) / (D16 : ℝ) +
        ((mzc : ℝ) / 64) * (((z1u : ℝ) - (z0u : ℝ)) / (D16 : ℝ)) -
        ((1 - t) * ((b0 : ℝ) - (BIAS : ℝ)) + t * ((b1 : ℝ) - (BIAS : ℝ))) / (D16 : ℝ) := by
      field_simp [hD16.ne']; ring
    linarith
  linarith

private theorem segListNatHolds_plz_mono : ∀ (xs ya yb : List Nat) (mzc z0u z1u : Nat) (x z val : ℝ),
    checkStrictSortedNat xs = true →
    ya.length = xs.length → yb.length = xs.length →
    z0u ≤ z1u → z ≤ uReal z1u →
    checkListNatPLZMono (Nat.mul mzc (Nat.sub z1u z0u)) ya yb = true →
    SegListNatHolds xs ya x val →
    SegListNatHolds xs yb x (val + ((mzc : ℝ) / 64) * (z - uReal z0u)) := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; trivial
  | cons x0 rest ih =>
    intro ya yb mzc z0u z1u x z val hs hlena hlenb hz01 hz1 hle hseg
    cases rest with
    | nil => simp [checkStrictSortedNat] at hs
    | cons x1 rest' =>
      cases ya with
      | nil => simp at hlena
      | cons a0 arest =>
        cases arest with
        | nil => simp at hlena
        | cons a1 arest' =>
          cases yb with
          | nil => simp at hlenb
          | cons b0 brest =>
            cases brest with
            | nil => simp at hlenb
            | cons b1 brest' =>
              obtain ⟨_, _, _, heq, hx01, _⟩ := checkStrictSortedNat_head hs
              injection heq with h1 h2; injection h2 with h3 _; subst h1; subst h3
              unfold checkListNatPLZMono at hle
              cases h0 : Nat.ble (Nat.add (Nat.mul 64 a0) (Nat.mul mzc (Nat.sub z1u z0u))) (Nat.mul 64 b0) with
              | false => rw [h0] at hle; cases hle
              | true =>
                rw [h0] at hle
                have hle_tail := hle
                unfold checkListNatPLZMono at hle
                cases h1 : Nat.ble (Nat.add (Nat.mul 64 a1) (Nat.mul mzc (Nat.sub z1u z0u))) (Nat.mul 64 b1) with
                | false => rw [h1] at hle; cases hle
                | true =>
                  rcases hseg with ⟨hseg0, hsegT⟩
                  refine ⟨fun hxlo hxhi => ?_, ?_⟩
                  · have h0' : 64 * a0 + mzc * (z1u - z0u) ≤ 64 * b0 := by
                      simpa [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] using Nat.ble_eq.mp h0
                    have h1' : 64 * a1 + mzc * (z1u - z0u) ≤ 64 * b1 := by
                      simpa [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] using Nat.ble_eq.mp h1
                    have hm := evalSegU_plz_mono hx01 hxlo hxhi hz01 hz1 h0' h1'
                    linarith [hseg0 hxlo hxhi]
                  · cases rest' with
                    | nil => trivial
                    | cons x2 rest'' =>
                      exact ih (a1 :: arest') (b1 :: brest') mzc z0u z1u x z val
                        (checkStrictSortedNat_tail hs)
                        (by simp at hlena ⊢; omega) (by simp at hlenb ⊢; omega)
                        hz01 hz1 hle_tail hsegT

/-! ## Section 2: Hoisted Pure-`Nat` PLZ Cell & Loop Verifier -/

/-- Hoisted pure-`Nat` PLZ cell check calling `W8BellmanFast.psi7U` and `W8BellmanFast.checkTag8U`!
    `lamNpEff = 64 * lamNp + mNeg * lamD`, `lamNnEff = 64 * lamNn + mPos * lamD`. -/
def checkCellPLZCoreU (x0u x1u dx c1x c2x cpX cnX
    y0u y1u dy yn0u dynp dynn
    cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN : Nat) (usePsi : Bool)
    (k : Nat → Nat → List Nat → Bool) (w idx : Nat) (ws : List Nat) : Bool :=
  let dxdy := Nat.mul dx dy
  let ldxdy := Nat.mul lamD dxdy
  let lamNnDxdy := Nat.mul lamNnEff dxdy
  let lamNpDxdy := Nat.mul lamNpEff dxdy
  let baseAp := Nat.add lamNnDxdy (Nat.mul c1x dy)
  let An     := Nat.add lamNpDxdy (Nat.mul c2x dy)
  let Bp     := Nat.add lamNpDxdy (Nat.mul (Nat.mul t64l dynp) dx)
  let baseBn := Nat.add lamNnDxdy (Nat.mul (Nat.mul t64l dynn) dx)
  let baseCp := Nat.add (Nat.add (Nat.mul cpX dy) (Nat.mul cAddP ldxdy))
                        (Nat.mul (Nat.mul t64l (Nat.mul dynp y0u)) dx)
  let baseCn := Nat.add (Nat.add (Nat.mul cnX dy) (Nat.mul cAddN ldxdy))
                        (Nat.mul (Nat.mul t64l (Nat.add (Nat.mul yn0u dy) (Nat.mul dynn y0u))) dx)
  match usePsi with
  | false =>
    withTag6 w idx ws fun tag w1 idx1 ws1 =>
      match checkTag8U x0u x1u y0u y1u cLoP cLoN z1p z1n
        aL dL bLp' bLn' aU dU bUp' bUn' baseAp An Bp baseBn baseCp baseCn tag with
      | .fail => false
      | _ => k w1 idx1 ws1
  | true =>
    let shN_ldxdy := Nat.mul shN ldxdy
    let shP_ldxdy := Nat.mul shP ldxdy
    let ldxdy64 := Nat.mul 64 ldxdy
    let lS :=
      match Nat.ble (Nat.add y1u z1n) (Nat.add z1p x0u) with
      | true => activePsi7Lo (Nat.add shP x0u) (Nat.add shN y1u)
      | false => activePsi7Lo (Nat.add shP z1n) (Nat.add shN z1p)
    let lE0 :=
      match Nat.ble (Nat.add cLoP x1u) (Nat.add y0u cLoN) with
      | true => activePsi7Hi (Nat.add shP x1u) (Nat.add shN y0u)
      | false => activePsi7Hi (Nat.add shP cLoN) (Nat.add shN cLoP)
    let cnt := match Nat.ble lS lE0 with | true => Nat.add (Nat.sub lE0 lS) 1 | false => 1
    psi7U x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
      baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64
      k cnt lS w idx ws

@[inline] def checkCellPLZFastU (x0u x1u dx c1x c2x cpX cnX x0cP x1zP aLx0 aUx1
    y0u y1u dy yn0u dynp dynn
    cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN : Nat) (usePsi : Bool)
    (k : Nat → Nat → List Nat → Bool) (w idx : Nat) (ws : List Nat) : Bool :=
  match Nat.blt (Nat.add y1u cLoN) x0cP with
  | true => k w idx ws
  | false =>
  match Nat.blt x1zP (Nat.add y0u z1n) with
  | true => k w idx ws
  | false =>
  match Nat.blt (Nat.add (Nat.mul dL y1u) bLn') aLx0 with
  | true => k w idx ws
  | false =>
  match Nat.blt aUx1 (Nat.add (Nat.mul dU y0u) bUn') with
  | true => k w idx ws
  | false =>
    checkCellPLZCoreU x0u x1u dx c1x c2x cpX cnX
      y0u y1u dy yn0u dynp dynn
      cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
      shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN usePsi k w idx ws

private theorem checkCellPLZCoreU_cont {x0u x1u dx c1x c2x cpX cnX
    y0u y1u dy yn0u dynp dynn
    cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN : Nat} {usePsi : Bool}
    {k : Nat → Nat → List Nat → Bool} {w idx : Nat} {ws : List Nat}
    (h : checkCellPLZCoreU x0u x1u dx c1x c2x cpX cnX
           y0u y1u dy yn0u dynp dynn
           cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
           shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN usePsi k w idx ws = true) :
    ∃ w' idx' ws', k w' idx' ws' = true := by
  unfold checkCellPLZCoreU at h
  cases usePsi with
  | false =>
    obtain ⟨tag, w1, idx1, ws1, hf⟩ := withTag6_true h
    cases hres : checkTag8U x0u x1u y0u y1u cLoP cLoN z1p z1n
      aL dL bLp' bLn' aU dU bUp' bUn' _ _ _ _ _ _ tag with
    | fail => rw [hres] at hf; cases hf
    | ok => rw [hres] at hf; exact ⟨w1, idx1, ws1, hf⟩
    | emp => rw [hres] at hf; exact ⟨w1, idx1, ws1, hf⟩
  | true => exact psi7U_cont _ _ _ _ _ h

private theorem checkCellPLZFastU_cont {x0u x1u dx c1x c2x cpX cnX x0cP x1zP aLx0 aUx1
    y0u y1u dy yn0u dynp dynn
    cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN : Nat} {usePsi : Bool}
    {k : Nat → Nat → List Nat → Bool} {w idx : Nat} {ws : List Nat}
    (h : checkCellPLZFastU x0u x1u dx c1x c2x cpX cnX x0cP x1zP aLx0 aUx1
           y0u y1u dy yn0u dynp dynn
           cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
           shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN usePsi k w idx ws = true) :
    ∃ w' idx' ws', k w' idx' ws' = true := by
  unfold checkCellPLZFastU at h
  cases h1 : Nat.blt (Nat.add y1u cLoN) x0cP <;> simp only [h1] at h
  · cases h2 : Nat.blt x1zP (Nat.add y0u z1n) <;> simp only [h2] at h
    · cases h3 : Nat.blt (Nat.add (Nat.mul dL y1u) bLn') aLx0 <;> simp only [h3] at h
      · cases h4 : Nat.blt aUx1 (Nat.add (Nat.mul dU y0u) bUn') <;> simp only [h4] at h
        · exact checkCellPLZCoreU_cont h
        · exact ⟨w, idx, ws, h⟩
      · exact ⟨w, idx, ws, h⟩
    · exact ⟨w, idx, ws, h⟩
  · exact ⟨w, idx, ws, h⟩

private theorem checkCellPLZCoreU_sound
    {x0u x1u dx c1x c2x cpX cnX yc0u dycp dycn y0u y1u dy yn0u dynp dynn
     cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
     shP shN lamNp lamNn mPos mNeg lamD cAddP cAddN : Nat}
    {usePsi : Bool} {k : Nat → Nat → List Nat → Bool} {w idx : Nat} {ws : List Nat} {X' Y' : ℝ}
    (hcon : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n
              aL dL bLp' bLn' aU dU bUp' bUn' X' Y')
    (hdx : 0 < dx) (hdy : 0 < dy) (hlamD : 0 < lamD)
    (hc12 : (c1x : ℝ) - (c2x : ℝ) = -(64 * (lamD : ℝ) * ((dycp : ℝ) - (dycn : ℝ))))
    (hcpn : (cpX : ℝ) - (cnX : ℝ) = 64 * (lamD : ℝ) * ((yc0u : ℝ) * (dx : ℝ) - ((dycp : ℝ) - (dycn : ℝ)) * (x0u : ℝ)))
    (hchk : checkCellPLZCoreU x0u x1u dx c1x c2x cpX cnX
              y0u y1u dy yn0u dynp dynn
              cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
              shP shN (Nat.add (Nat.mul 64 lamNp) (Nat.mul mNeg lamD))
              (Nat.add (Nat.mul 64 lamNn) (Nat.mul mPos lamD))
              lamD (Nat.mul 64 lamD) cAddP cAddN usePsi k w idx ws = true) :
    let x := (X' - (BIAS : ℝ)) / (D16 : ℝ); let y := (Y' - (BIAS : ℝ)) / (D16 : ℝ)
    (if usePsi then psiHatR (((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + x - y) else 0) +
    (((lamNp : ℝ) - (lamNn : ℝ)) / (lamD : ℝ)) * (y - x) +
    (((mNeg : ℝ) - (mPos : ℝ)) / 64) * (y - x) +
    (((cAddN : ℝ) - (cAddP : ℝ)) / (64 * (D16 : ℝ))) +
    (((yn0u : ℝ) - (BIAS : ℝ)) + ((dynp : ℝ) - (dynn : ℝ)) * (Y' - (y0u : ℝ)) / (dy : ℝ)) / (D16 : ℝ) ≤
    (((yc0u : ℝ) - (BIAS : ℝ)) + ((dycp : ℝ) - (dycn : ℝ)) * (X' - (x0u : ℝ)) / (dx : ℝ)) / (D16 : ℝ) := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  have hdxR : (0 : ℝ) < (dx : ℝ) := by exact_mod_cast hdx
  have hdyR : (0 : ℝ) < (dy : ℝ) := by exact_mod_cast hdy
  have hlDR : (0 : ℝ) < (lamD : ℝ) := by exact_mod_cast hlamD
  have hscale : (0 : ℝ) < 64 * (lamD : ℝ) * (dx : ℝ) * (dy : ℝ) * (D16 : ℝ) := by positivity
  unfold checkCellPLZCoreU at hchk; dsimp only at hchk
  set dxdy := Nat.mul dx dy
  set ldxdy := Nat.mul lamD dxdy
  set lamNpEff := Nat.add (Nat.mul 64 lamNp) (Nat.mul mNeg lamD)
  set lamNnEff := Nat.add (Nat.mul 64 lamNn) (Nat.mul mPos lamD)
  set baseAp := Nat.add (Nat.mul lamNnEff dxdy) (Nat.mul c1x dy)
  set An     := Nat.add (Nat.mul lamNpEff dxdy) (Nat.mul c2x dy)
  set Bp     := Nat.add (Nat.mul lamNpEff dxdy) (Nat.mul (Nat.mul (Nat.mul 64 lamD) dynp) dx)
  set baseBn := Nat.add (Nat.mul lamNnEff dxdy) (Nat.mul (Nat.mul (Nat.mul 64 lamD) dynn) dx)
  set baseCp := Nat.add (Nat.add (Nat.mul cpX dy) (Nat.mul cAddP ldxdy))
                        (Nat.mul (Nat.mul (Nat.mul 64 lamD) (Nat.mul dynp y0u)) dx)
  set baseCn := Nat.add (Nat.add (Nat.mul cnX dy) (Nat.mul cAddN ldxdy))
                        (Nat.mul (Nat.mul (Nat.mul 64 lamD) (Nat.add (Nat.mul yn0u dy) (Nat.mul dynn y0u))) dx)
  have hbaseA : (baseAp : ℝ) - (An : ℝ) =
      -(64 * ((lamNp : ℝ) - (lamNn : ℝ)) + ((mNeg : ℝ) - (mPos : ℝ)) * (lamD : ℝ)) * (dx : ℝ) * (dy : ℝ) -
      64 * (lamD : ℝ) * ((dycp : ℝ) - (dycn : ℝ)) * (dy : ℝ) := by
    dsimp only [baseAp, An, dxdy, lamNpEff, lamNnEff]
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast
    linear_combination (dy : ℝ) * hc12
  have hbaseB : (Bp : ℝ) - (baseBn : ℝ) =
      (64 * ((lamNp : ℝ) - (lamNn : ℝ)) + ((mNeg : ℝ) - (mPos : ℝ)) * (lamD : ℝ)) * (dx : ℝ) * (dy : ℝ) +
      64 * (lamD : ℝ) * ((dynp : ℝ) - (dynn : ℝ)) * (dx : ℝ) := by
    dsimp only [Bp, baseBn, dxdy, lamNpEff, lamNnEff]
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast; ring
  have hbaseC : (baseCp : ℝ) - (baseCn : ℝ) =
      64 * (lamD : ℝ) * ((yc0u : ℝ) * (dx : ℝ) - ((dycp : ℝ) - (dycn : ℝ)) * (x0u : ℝ)) * (dy : ℝ) -
      64 * (lamD : ℝ) * ((yn0u : ℝ) * (dy : ℝ) - ((dynp : ℝ) - (dynn : ℝ)) * (y0u : ℝ)) * (dx : ℝ) -
      ((cAddN : ℝ) - (cAddP : ℝ)) * (lamD : ℝ) * (dx : ℝ) * (dy : ℝ) := by
    dsimp only [baseCp, baseCn, ldxdy, dxdy]
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast
    linear_combination (dy : ℝ) * hcpn
  cases usePsi with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    obtain ⟨tag, w1, idx1, ws1, hf⟩ := withTag6_true hchk
    have hne : checkTag8U x0u x1u y0u y1u cLoP cLoN z1p z1n
        aL dL bLp' bLn' aU dU bUp' bUn' baseAp An Bp baseBn baseCp baseCn tag ≠ .fail := by
      intro hfail; rw [hfail] at hf; cases hf
    have hlin := (checkTag8U_sound hcon hne).2
    have hdiff_id : (64 * (lamD : ℝ) * (dx : ℝ) * (dy : ℝ) * (D16 : ℝ)) *
        ((((lamNp : ℝ) - (lamNn : ℝ)) / (lamD : ℝ)) * ((Y' - (BIAS : ℝ)) / (D16 : ℝ) - (X' - (BIAS : ℝ)) / (D16 : ℝ)) +
         (((mNeg : ℝ) - (mPos : ℝ)) / 64) * ((Y' - (BIAS : ℝ)) / (D16 : ℝ) - (X' - (BIAS : ℝ)) / (D16 : ℝ)) +
         (((cAddN : ℝ) - (cAddP : ℝ)) / (64 * (D16 : ℝ))) +
         (((yn0u : ℝ) - (BIAS : ℝ)) + ((dynp : ℝ) - (dynn : ℝ)) * (Y' - (y0u : ℝ)) / (dy : ℝ)) / (D16 : ℝ) -
         (((yc0u : ℝ) - (BIAS : ℝ)) + ((dycp : ℝ) - (dycn : ℝ)) * (X' - (x0u : ℝ)) / (dx : ℝ)) / (D16 : ℝ)) =
        (((baseAp : ℝ) - (An : ℝ)) * X' + ((Bp : ℝ) - (baseBn : ℝ)) * Y') - ((baseCp : ℝ) - (baseCn : ℝ)) := by
      rw [hbaseA, hbaseB, hbaseC]
      set dLam := (lamNp : ℝ) - (lamNn : ℝ)
      set dM := (mNeg : ℝ) - (mPos : ℝ)
      set dC := (cAddN : ℝ) - (cAddP : ℝ)
      set dYc := (dycp : ℝ) - (dycn : ℝ)
      set dYn := (dynp : ℝ) - (dynn : ℝ)
      field_simp [hD16.ne', hdxR.ne', hdyR.ne', hlDR.ne']; ring
    have hle0 : (64 * (lamD : ℝ) * (dx : ℝ) * (dy : ℝ) * (D16 : ℝ)) *
        ((((lamNp : ℝ) - (lamNn : ℝ)) / (lamD : ℝ)) * ((Y' - (BIAS : ℝ)) / (D16 : ℝ) - (X' - (BIAS : ℝ)) / (D16 : ℝ)) +
         (((mNeg : ℝ) - (mPos : ℝ)) / 64) * ((Y' - (BIAS : ℝ)) / (D16 : ℝ) - (X' - (BIAS : ℝ)) / (D16 : ℝ)) +
         (((cAddN : ℝ) - (cAddP : ℝ)) / (64 * (D16 : ℝ))) +
         (((yn0u : ℝ) - (BIAS : ℝ)) + ((dynp : ℝ) - (dynn : ℝ)) * (Y' - (y0u : ℝ)) / (dy : ℝ)) / (D16 : ℝ) -
         (((yc0u : ℝ) - (BIAS : ℝ)) + ((dycp : ℝ) - (dycn : ℝ)) * (X' - (x0u : ℝ)) / (dx : ℝ)) / (D16 : ℝ)) ≤ 0 := by
      rw [hdiff_id]; linarith
    have hsub := nonpos_of_mul_nonpos_right hle0 hscale
    linarith
  | true =>
    simp only [↓reduceIte]
    rcases hcon with ⟨hx0, hx1, hy0, hy1, hcLo, hz1, hlS, huS⟩
    have hcon_full : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n
        aL dL bLp' bLn' aU dU bUp' bUn' X' Y' := ⟨hx0, hx1, hy0, hy1, hcLo, hz1, hlS, huS⟩
    simp only [Nat.cast_zero, sub_zero] at hx0 hx1 hy0 hy1
    set z1Cp := if Nat.ble (Nat.add y1u z1n) (Nat.add z1p x0u) then y1u else z1p
    set z1Cn := if Nat.ble (Nat.add y1u z1n) (Nat.add z1p x0u) then x0u else z1n
    set cLoCp := if Nat.ble (Nat.add cLoP x1u) (Nat.add y0u cLoN) then y0u else cLoP
    set cLoCn := if Nat.ble (Nat.add cLoP x1u) (Nat.add y0u cLoN) then x1u else cLoN
    have hz1C_ge : Y' - X' ≤ (z1Cp : ℝ) - (z1Cn : ℝ) := by
      dsimp only [z1Cp, z1Cn]; split_ifs <;> linarith
    have hcLoC_le : (cLoCp : ℝ) - (cLoCn : ℝ) ≤ Y' - X' := by
      dsimp only [cLoCp, cLoCn]; split_ifs <;> linarith
    set uLoP := Nat.add shP z1Cn; set uLoN := Nat.add shN z1Cp
    set uHiP := Nat.add shP cLoCn; set uHiN := Nat.add shN cLoCp
    have hlS_eq : (match Nat.ble (Nat.add y1u z1n) (Nat.add z1p x0u) with
        | true => activePsi7Lo (Nat.add shP x0u) (Nat.add shN y1u)
        | false => activePsi7Lo (Nat.add shP z1n) (Nat.add shN z1p)) = activePsi7Lo uLoP uLoN := by
      dsimp only [uLoP, uLoN, z1Cp, z1Cn]
      cases Nat.ble (Nat.add y1u z1n) (Nat.add z1p x0u) <;> rfl
    have hlE0_eq : (match Nat.ble (Nat.add cLoP x1u) (Nat.add y0u cLoN) with
        | true => activePsi7Hi (Nat.add shP x1u) (Nat.add shN y0u)
        | false => activePsi7Hi (Nat.add shP cLoN) (Nat.add shN cLoP)) = activePsi7Hi uHiP uHiN := by
      dsimp only [uHiP, uHiN, cLoCp, cLoCn]
      cases Nat.ble (Nat.add cLoP x1u) (Nat.add y0u cLoN) <;> rfl
    rw [hlS_eq, hlE0_eq] at hchk
    set lS := activePsi7Lo uLoP uLoN
    set lE0 := activePsi7Hi uHiP uHiN
    have hcnt_eq : (match Nat.ble lS lE0 with | true => Nat.add (Nat.sub lE0 lS) 1 | false => 1) =
        max lS lE0 + 1 - lS := by
      cases h : Nat.ble lS lE0 with
      | true =>
        have hle : lS ≤ lE0 := Nat.ble_eq.mp h
        simp only [Nat.add_eq, Nat.sub_eq, max_eq_right hle]
        exact (Nat.sub_add_comm hle).symm
      | false =>
        have hgt : lE0 < lS := by
          by_contra hle
          have ht : Nat.ble lS lE0 = true := Nat.ble_eq.mpr (by omega)
          rw [h] at ht; cases ht
        rw [max_eq_left hgt.le, Nat.add_sub_cancel_left]
    simp only [hcnt_eq] at hchk
    have hu_eq : ((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + (X' - (BIAS : ℝ)) / (D16 : ℝ) - (Y' - (BIAS : ℝ)) / (D16 : ℝ) =
        ((shP : ℝ) - (shN : ℝ) + X' - Y') / (D16 : ℝ) := by ring
    have huLo : ((uLoP : ℝ) - (uLoN : ℝ)) / (D16 : ℝ) ≤
        ((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + (X' - (BIAS : ℝ)) / (D16 : ℝ) - (Y' - (BIAS : ℝ)) / (D16 : ℝ) := by
      rw [hu_eq]; dsimp only [uLoP, uLoN]; simp only [Nat.add_eq]; push_cast
      exact div_le_div_of_nonneg_right (by linarith) hD16.le
    have huHi : ((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + (X' - (BIAS : ℝ)) / (D16 : ℝ) - (Y' - (BIAS : ℝ)) / (D16 : ℝ) ≤
        ((uHiP : ℝ) - (uHiN : ℝ)) / (D16 : ℝ) := by
      rw [hu_eq]; dsimp only [uHiP, uHiN]; simp only [Nat.add_eq]; push_cast
      exact div_le_div_of_nonneg_right (by linarith) hD16.le
    have hloop := psi7U_sound hcon_full (max lS lE0 + 1 - lS) lS w idx ws hchk
    set Rbound : ℝ :=
      (((yc0u : ℝ) - (BIAS : ℝ)) + ((dycp : ℝ) - (dycn : ℝ)) * (X' - (x0u : ℝ)) / (dx : ℝ)) / (D16 : ℝ) -
      (((lamNp : ℝ) - (lamNn : ℝ)) / (lamD : ℝ)) * ((Y' - (BIAS : ℝ)) / (D16 : ℝ) - (X' - (BIAS : ℝ)) / (D16 : ℝ)) -
      (((mNeg : ℝ) - (mPos : ℝ)) / 64) * ((Y' - (BIAS : ℝ)) / (D16 : ℝ) - (X' - (BIAS : ℝ)) / (D16 : ℝ)) -
      (((cAddN : ℝ) - (cAddP : ℝ)) / (64 * (D16 : ℝ))) -
      (((yn0u : ℝ) - (BIAS : ℝ)) + ((dynp : ℝ) - (dynn : ℝ)) * (Y' - (y0u : ℝ)) / (dy : ℝ)) / (D16 : ℝ)
    have h7 : psiHat7R (((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + (X' - (BIAS : ℝ)) / (D16 : ℝ) - (Y' - (BIAS : ℝ)) / (D16 : ℝ)) ≤ Rbound := by
      apply psiHat7R_le_of_active huLo huHi
      intro l hl1 hl2
      have hlin := hloop l hl1 (by have : lS ≤ max lS lE0 := Nat.le_max_left _ _; omega)
      set m64 := psi7Slope l; set q16 := psi7Q16 l
      have hdiff_id : (64 * (lamD : ℝ) * (dx : ℝ) * (dy : ℝ) * (D16 : ℝ)) *
          (psi7LineR l (((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + (X' - (BIAS : ℝ)) / (D16 : ℝ) - (Y' - (BIAS : ℝ)) / (D16 : ℝ)) - Rbound) =
          ((((Nat.add (Nat.mul m64 ldxdy) baseAp : Nat) : ℝ) - (An : ℝ)) * X' +
           ((Bp : ℝ) - ((Nat.add (Nat.mul m64 ldxdy) baseBn : Nat) : ℝ)) * Y') -
          (((Nat.add baseCp (Nat.mul m64 (Nat.mul shN ldxdy)) : Nat) : ℝ) -
           ((Nat.add baseCn (Nat.add (Nat.mul m64 (Nat.mul shP ldxdy)) (Nat.mul q16 (Nat.mul 64 ldxdy))) : Nat) : ℝ)) := by
        unfold psi7LineR; dsimp only [Rbound, m64, q16, ldxdy, dxdy]
        simp only [Nat.add_eq, Nat.mul_eq]; push_cast
        have hA' : ((psi7Slope l : ℝ) * ((lamD : ℝ) * ((dx : ℝ) * (dy : ℝ))) + (baseAp : ℝ)) - (An : ℝ) =
            ((psi7Slope l : ℝ) * (lamD : ℝ) - 64 * ((lamNp : ℝ) - (lamNn : ℝ)) - ((mNeg : ℝ) - (mPos : ℝ)) * (lamD : ℝ)) * (dx : ℝ) * (dy : ℝ) -
            64 * (lamD : ℝ) * ((dycp : ℝ) - (dycn : ℝ)) * (dy : ℝ) := by
          linear_combination hbaseA
        have hB' : (Bp : ℝ) - ((psi7Slope l : ℝ) * ((lamD : ℝ) * ((dx : ℝ) * (dy : ℝ))) + (baseBn : ℝ)) =
            (64 * ((lamNp : ℝ) - (lamNn : ℝ)) + ((mNeg : ℝ) - (mPos : ℝ)) * (lamD : ℝ) - (psi7Slope l : ℝ) * (lamD : ℝ)) * (dx : ℝ) * (dy : ℝ) +
            64 * (lamD : ℝ) * ((dynp : ℝ) - (dynn : ℝ)) * (dx : ℝ) := by
          linear_combination hbaseB
        have hC' : ((baseCp : ℝ) + (psi7Slope l : ℝ) * ((shN : ℝ) * ((lamD : ℝ) * ((dx : ℝ) * (dy : ℝ))))) -
            ((baseCn : ℝ) + ((psi7Slope l : ℝ) * ((shP : ℝ) * ((lamD : ℝ) * ((dx : ℝ) * (dy : ℝ)))) +
             (psi7Q16 l : ℝ) * (64 * ((lamD : ℝ) * ((dx : ℝ) * (dy : ℝ)))))) =
            64 * (lamD : ℝ) * ((yc0u : ℝ) * (dx : ℝ) - ((dycp : ℝ) - (dycn : ℝ)) * (x0u : ℝ)) * (dy : ℝ) -
            64 * (lamD : ℝ) * ((yn0u : ℝ) * (dy : ℝ) - ((dynp : ℝ) - (dynn : ℝ)) * (y0u : ℝ)) * (dx : ℝ) -
            ((cAddN : ℝ) - (cAddP : ℝ)) * (lamD : ℝ) * (dx : ℝ) * (dy : ℝ) -
            ((psi7Slope l : ℝ) * ((shP : ℝ) - (shN : ℝ)) + 64 * (psi7Q16 l : ℝ)) * (lamD : ℝ) * (dx : ℝ) * (dy : ℝ) := by
          linear_combination hbaseC
        rw [hA', hB', hC']
        set dLam := (lamNp : ℝ) - (lamNn : ℝ)
        set dM := (mNeg : ℝ) - (mPos : ℝ)
        set dC := (cAddN : ℝ) - (cAddP : ℝ)
        set dYc := (dycp : ℝ) - (dycn : ℝ)
        set dYn := (dynp : ℝ) - (dynn : ℝ)
        set dSh := (shP : ℝ) - (shN : ℝ)
        field_simp [hD16.ne', hdxR.ne', hdyR.ne', hlDR.ne']; ring
      have hle0 : (64 * (lamD : ℝ) * (dx : ℝ) * (dy : ℝ) * (D16 : ℝ)) *
          (psi7LineR l (((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + (X' - (BIAS : ℝ)) / (D16 : ℝ) - (Y' - (BIAS : ℝ)) / (D16 : ℝ)) - Rbound) ≤ 0 := by
        rw [hdiff_id]; linarith
      have hsub := nonpos_of_mul_nonpos_right hle0 hscale
      linarith
    have h16 := (psiHatR_le_psiHat7R _).trans h7
    dsimp only [Rbound] at h16; linarith

private theorem checkCellPLZFastU_sound
    {x0u x1u dx c1x c2x cpX cnX yc0u dycp dycn y0u y1u dy yn0u dynp dynn
     cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
     shP shN lamNp lamNn mPos mNeg lamD cAddP cAddN : Nat}
    {usePsi : Bool} {k : Nat → Nat → List Nat → Bool} {w idx : Nat} {ws : List Nat} {X' Y' : ℝ}
    (hcon : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n
              aL dL bLp' bLn' aU dU bUp' bUn' X' Y')
    (hdx : 0 < dx) (hdy : 0 < dy) (hlamD : 0 < lamD)
    (hc12 : (c1x : ℝ) - (c2x : ℝ) = -(64 * (lamD : ℝ) * ((dycp : ℝ) - (dycn : ℝ))))
    (hcpn : (cpX : ℝ) - (cnX : ℝ) = 64 * (lamD : ℝ) * ((yc0u : ℝ) * (dx : ℝ) - ((dycp : ℝ) - (dycn : ℝ)) * (x0u : ℝ)))
    (hchk : checkCellPLZFastU x0u x1u dx c1x c2x cpX cnX
              (Nat.add x0u cLoP) (Nat.add x1u z1p) (Nat.add (Nat.mul aL x0u) bLp') (Nat.add (Nat.mul aU x1u) bUp')
              y0u y1u dy yn0u dynp dynn
              cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
              shP shN (Nat.add (Nat.mul 64 lamNp) (Nat.mul mNeg lamD))
              (Nat.add (Nat.mul 64 lamNn) (Nat.mul mPos lamD))
              lamD (Nat.mul 64 lamD) cAddP cAddN usePsi k w idx ws = true) :
    let x := (X' - (BIAS : ℝ)) / (D16 : ℝ); let y := (Y' - (BIAS : ℝ)) / (D16 : ℝ)
    (if usePsi then psiHatR (((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + x - y) else 0) +
    (((lamNp : ℝ) - (lamNn : ℝ)) / (lamD : ℝ)) * (y - x) +
    (((mNeg : ℝ) - (mPos : ℝ)) / 64) * (y - x) +
    (((cAddN : ℝ) - (cAddP : ℝ)) / (64 * (D16 : ℝ))) +
    (((yn0u : ℝ) - (BIAS : ℝ)) + ((dynp : ℝ) - (dynn : ℝ)) * (Y' - (y0u : ℝ)) / (dy : ℝ)) / (D16 : ℝ) ≤
    (((yc0u : ℝ) - (BIAS : ℝ)) + ((dycp : ℝ) - (dycn : ℝ)) * (X' - (x0u : ℝ)) / (dx : ℝ)) / (D16 : ℝ) := by
  have ⟨h1, h2, h3, h4⟩ := box_skip_false hcon
  unfold checkCellPLZFastU at hchk
  rw [h1, h2, h3, h4] at hchk
  exact checkCellPLZCoreU_sound hcon hdx hdy hlamD hc12 hcpn hchk

/-! ## Section 3: PLZ `checkJUPLZ`, `checkIUPLZ`, `checkBaseIUPLZ`, `checkTransPLZU`, `checkBaseLayerPLZU` -/

def checkJUPLZ (x0u x1u dx c1x c2x cpX cnX x0cP x1zP aLx0 aUx1
    cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN : Nat) (usePsi : Bool)
    (k : Nat → Nat → List Nat → Bool) (y0u yn0u : Nat) :
    List Nat → List Nat → Nat → Nat → List Nat → Bool
  | y1u :: rX, yn1u :: rY, w, idx, ws =>
    let next := fun w1 idx1 ws1 =>
      checkJUPLZ x0u x1u dx c1x c2x cpX cnX x0cP x1zP aLx0 aUx1
        cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN usePsi k y1u yn1u rX rY w1 idx1 ws1
    match Nat.blt (Nat.add y1u cLoN) x0cP with
    | true => next w idx ws
    | false =>
    match Nat.blt x1zP (Nat.add y0u z1n) with
    | true => next w idx ws
    | false =>
    match Nat.blt (Nat.add (Nat.mul dL y1u) bLn') aLx0 with
    | true => next w idx ws
    | false =>
    match Nat.blt aUx1 (Nat.add (Nat.mul dU y0u) bUn') with
    | true => next w idx ws
    | false =>
      let dy := Nat.sub y1u y0u
      match Nat.ble yn0u yn1u with
      | true =>
        checkCellPLZCoreU x0u x1u dx c1x c2x cpX cnX
          y0u y1u dy yn0u (Nat.sub yn1u yn0u) 0
          cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
          shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN usePsi next w idx ws
      | false =>
        checkCellPLZCoreU x0u x1u dx c1x c2x cpX cnX
          y0u y1u dy yn0u 0 (Nat.sub yn0u yn1u)
          cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
          shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN usePsi next w idx ws
  | _, _, w, idx, ws => k w idx ws

def checkIUPLZ (cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN : Nat) (usePsi : Bool)
    (y0u yn0u : Nat) (nXr nYr : List Nat)
    (k : Nat → Nat → List Nat → Bool) (x0u yc0u : Nat) :
    List Nat → List Nat → Nat → Nat → List Nat → Bool
  | x1u :: rX, yc1u :: rY, w, idx, ws =>
    let dx := Nat.sub x1u x0u
    let x0cP := Nat.add x0u cLoP
    let x1zP := Nat.add x1u z1p
    let aLx0 := Nat.add (Nat.mul aL x0u) bLp'
    let aUx1 := Nat.add (Nat.mul aU x1u) bUp'
    let next := fun w1 idx1 ws1 =>
      checkIUPLZ cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN usePsi y0u yn0u nXr nYr k x1u yc1u rX rY w1 idx1 ws1
    match Nat.ble yc0u yc1u with
    | true =>
      let dycp := Nat.sub yc1u yc0u
      checkJUPLZ x0u x1u dx 0 (Nat.mul t64l dycp) (Nat.mul t64l (Nat.mul yc0u dx)) (Nat.mul t64l (Nat.mul dycp x0u))
        x0cP x1zP aLx0 aUx1
        cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN usePsi next y0u yn0u nXr nYr w idx ws
    | false =>
      let dycn := Nat.sub yc0u yc1u
      checkJUPLZ x0u x1u dx (Nat.mul t64l dycn) 0 (Nat.mul t64l (Nat.add (Nat.mul yc0u dx) (Nat.mul dycn x0u))) 0
        x0cP x1zP aLx0 aUx1
        cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN usePsi next y0u yn0u nXr nYr w idx ws
  | _, _, w, idx, ws => k w idx ws

def checkBaseIUPLZ (y0u y1u cLoP cLoN cHiP cHiN : Nat) (useCLo useCHi : Bool)
    (aL dL bLp' bLn' aU dU bUp' bUn' shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN : Nat) (usePsi : Bool)
    (k : Nat → Nat → List Nat → Bool) (x0u yc0u : Nat) :
    List Nat → List Nat → Nat → Nat → List Nat → Bool
  | x1u :: rX, yc1u :: rY, w, idx, ws =>
    let dx := Nat.sub x1u x0u
    let cLoPair :=
      match useCLo with
      | true => match Nat.ble (Nat.add cLoP x1u) (Nat.add y0u cLoN) with | true => (y0u, x1u) | false => (cLoP, cLoN)
      | false => (y0u, x1u)
    let z1Pair :=
      match useCHi with
      | true => match Nat.ble (Nat.add y1u cHiN) (Nat.add cHiP x0u) with | true => (y1u, x0u) | false => (cHiP, cHiN)
      | false => (y1u, x0u)
    let cLoP' := cLoPair.1; let cLoN' := cLoPair.2
    let z1p' := z1Pair.1; let z1n' := z1Pair.2
    let next := fun w1 idx1 ws1 =>
      checkBaseIUPLZ y0u y1u cLoP cLoN cHiP cHiN useCLo useCHi
        aL dL bLp' bLn' aU dU bUp' bUn' shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN usePsi k x1u yc1u rX rY w1 idx1 ws1
    match Nat.ble yc0u yc1u with
    | true =>
      let dycp := Nat.sub yc1u yc0u
      checkCellPLZFastU x0u x1u dx 0 (Nat.mul t64l dycp) (Nat.mul t64l (Nat.mul yc0u dx)) (Nat.mul t64l (Nat.mul dycp x0u))
        (Nat.add x0u cLoP') (Nat.add x1u z1p') (Nat.add (Nat.mul aL x0u) bLp') (Nat.add (Nat.mul aU x1u) bUp')
        y0u y1u 1 BIAS 0 0
        cLoP' cLoN' z1p' z1n' aL dL bLp' bLn' aU dU bUp' bUn'
        shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN usePsi next w idx ws
    | false =>
      let dycn := Nat.sub yc0u yc1u
      checkCellPLZFastU x0u x1u dx (Nat.mul t64l dycn) 0 (Nat.mul t64l (Nat.add (Nat.mul yc0u dx) (Nat.mul dycn x0u))) 0
        (Nat.add x0u cLoP') (Nat.add x1u z1p') (Nat.add (Nat.mul aL x0u) bLp') (Nat.add (Nat.mul aU x1u) bUp')
        y0u y1u 1 BIAS 0 0
        cLoP' cLoN' z1p' z1n' aL dL bLp' bLn' aU dU bUp' bUn'
        shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN usePsi next w idx ws
  | _, _, w, idx, ws => k w idx ws

def checkRpsPLZU (spec : BellmanStepSpec) (shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn' : Nat)
    (x0u : Nat) (curXr : List Nat) (y0u : Nat) (nxtXr : List Nat)
    (lovLbU splitUVal dzc mzc : Nat) (lovNextOpt : Option Nat) (yrOpt : Option (Nat × List Nat))
    (k : Nat → Nat → List Nat → Bool) (z0u : Nat) :
    List Nat → List (Option (List Nat)) → List Nat → Nat → Nat → List Nat → Bool
  | z1u :: restZ, ynpOpt :: restY, mzn :: restMZ, w, idx, ws =>
    let cont := fun w1 idx1 ws1 =>
      checkRpsPLZU spec shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn'
        x0u curXr y0u nxtXr lovLbU splitUVal dzc mzc lovNextOpt yrOpt k z1u restZ restY restMZ w1 idx1 ws1
    let skipLov := match spec.enforceLov with
      | true => match restZ.isEmpty with | true => Nat.blt z1u lovLbU | false => Nat.ble z1u lovLbU
      | false => false
    match skipLov with
    | true => cont w idx ws
    | false =>
      match ynpOpt with
      | none => cont w idx ws
      | some ynp =>
        let cLoU := match spec.enforceLov with
          | true => match Nat.ble lovLbU z0u with | true => z0u | false => lovLbU
          | false => z0u
        match yrOpt with
        | none =>
          let (cLoP, cLoN) := splitU cLoU
          let (z1p, z1n) := splitU z1u
          checkEmptyIU cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' y0u nxtXr cont x0u curXr w idx ws
        | some (yc0u, yrR) =>
          let skipAbove := match lovNextOpt with
            | none => false
            | some lnU => match spec.enforceLov with | true => Nat.ble lnU z0u | false => true
          match skipAbove with
          | true => cont w idx ws
          | false =>
            match Nat.beq ynp.length (Nat.add nxtXr.length 1) with
            | false => false
            | true =>
              match ynp with
              | [] => false
              | yn0u :: ynR =>
                let (nz0p, nz0n) := splitU z0u
                let lamNnEff := Nat.add lamNn64 (Nat.mul mzn lamD)
                let baseCP := Nat.mul mzn nz0n
                let baseCN := Nat.mul mzn nz0p
                let runCase1 := fun (loU hiU : Nat) (k1 : Nat → Nat → List Nat → Bool) (w0 idx0 : Nat) (ws0 : List Nat) =>
                  let (pLo, nLo) := splitU loU
                  let (pHi, nHi) := splitU hiU
                  checkIUPLZ pLo nLo pHi nHi aL dL bLp' bLn' aU dU bUp' bUn'
                    shP shN lamNp64 lamNnEff lamD t64l baseCP (Nat.add baseCN (Nat.mul mzc dzc))
                    spec.usePsi y0u yn0u nxtXr ynR k1 x0u yc0u curXr yrR w0 idx0 ws0
                let runCase2 := fun (loU hiU : Nat) (k2 : Nat → Nat → List Nat → Bool) (w0 idx0 : Nat) (ws0 : List Nat) =>
                  let (pLo, nLo) := splitU loU
                  let (pHi, nHi) := splitU hiU
                  let (lvP, lvN) := splitU lovLbU
                  checkIUPLZ pLo nLo pHi nHi aL dL bLp' bLn' aU dU bUp' bUn'
                    shP shN (Nat.add lamNp64 (Nat.mul mzc lamD)) lamNnEff lamD t64l
                    (Nat.add baseCP (Nat.mul mzc lvP)) (Nat.add baseCN (Nat.mul mzc lvN))
                    spec.usePsi y0u yn0u nxtXr ynR k2 x0u yc0u curXr yrR w0 idx0 ws0
                let doSplit := match spec.enforceLov with
                  | true => Nat.blt 0 mzc
                  | false => false
                match doSplit with
                | false => runCase1 cLoU z1u cont w idx ws
                | true =>
                  let hasC2 := Nat.blt cLoU splitUVal
                  let hasC1 := Nat.blt splitUVal z1u
                  let hi2 := match Nat.ble z1u splitUVal with | true => z1u | false => splitUVal
                  let lo1 := match Nat.ble cLoU splitUVal with | true => splitUVal | false => cLoU
                  match hasC2 with
                  | true =>
                    match hasC1 with
                    | true => runCase2 cLoU hi2 (fun w1 idx1 ws1 => runCase1 lo1 z1u cont w1 idx1 ws1) w idx ws
                    | false => runCase2 cLoU hi2 cont w idx ws
                  | false =>
                    match hasC1 with
                    | true => runCase1 lo1 z1u cont w idx ws
                    | false => runCase1 cLoU z1u cont w idx ws
  | _, _, _, w, idx, ws => k w idx ws

/-- Traverses `cur` rows from TOP (`r = nr - 1`) down to BOTTOM (`r = 0`), passing `(z0u, z1u)`! -/
def checkLoopRPLZU (spec : BellmanStepSpec) (lov16 shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn' : Nat)
    (x0u : Nat) (curXr : List Nat) (y0u : Nat) (nxtXr : List Nat) (nz0u : Nat) (nzRest : List Nat)
    (nxtY : List (Option (List Nat))) (nxtMZ : List Nat) (k : Nat → Nat → List Nat → Bool) :
    List (Nat × Nat) → List (Option (List Nat)) → List Nat → Option (Nat × List Nat) → Nat → Nat → List Nat → Bool
  | (z0u, z1u) :: rZ, yrOpt :: rY, mzc :: rMZ, aboveOpt, w, idx, ws =>
    match Nat.ble lov16 z0u && Nat.ble z0u z1u with
    | false => false
    | true =>
      let lovLbU := Nat.sub z0u lov16
      let splitUVal := Nat.sub z1u lov16
      let dzc := Nat.sub z1u z0u
      match yrOpt with
      | none =>
        checkRpsPLZU spec shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn'
          x0u curXr y0u nxtXr lovLbU splitUVal dzc 0 none none
          (fun w1 idx1 ws1 =>
            checkLoopRPLZU spec lov16 shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn'
              x0u curXr y0u nxtXr nz0u nzRest nxtY nxtMZ k rZ rY rMZ aboveOpt w1 idx1 ws1)
          nz0u nzRest nxtY nxtMZ w idx ws
      | some yr =>
        match Nat.beq yr.length (Nat.add curXr.length 1) with
        | false => false
        | true =>
          let monoOk := match aboveOpt with
            | none => true
            | some (_, ya) => checkListNatPLZMono (Nat.mul mzc dzc) ya yr
          match monoOk with
          | false => false
          | true =>
            match yr with
            | [] => false
            | yc0u :: yrR =>
              let lovNextOpt := aboveOpt.map Prod.fst
              checkRpsPLZU spec shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn'
                x0u curXr y0u nxtXr lovLbU splitUVal dzc mzc lovNextOpt (some (yc0u, yrR))
                (fun w1 idx1 ws1 =>
                  checkLoopRPLZU spec lov16 shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn'
                    x0u curXr y0u nxtXr nz0u nzRest nxtY nxtMZ k rZ rY rMZ (some (lovLbU, yr)) w1 idx1 ws1)
                nz0u nzRest nxtY nxtMZ w idx ws
  | _, _, _, _, w, idx, ws => k w idx ws

def zipAdjNat : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: zipAdjNat (b :: rest)
  | _ => []

/-! ### Fast O(N) 2-Pointer + Specialized-Tag Transition Verifier (`plzCheckTransFast`) -/

private inductive PlzCurX | mk (x0u x1u dx aLx0 aUx1 : Nat)
private inductive PlzNxtX | mk (y0u y1u dy dLy1 dUy0 : Nat)
private inductive PlzNxtCell | mk (y0u y1u dy dLy1 dUy0 yBp yBn yCp yCn : Nat)
private inductive PlzNxtZ | mk (nz0u nz1u : Nat) (isLast : Bool) (yn0u : Nat) (ynR : List Nat) (mzn : Nat)

@[inline] private def plzToOk (b : Bool) : TagRes :=
  match b with | true => .ok | false => .fail

private def plzListNatLe : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    match Nat.ble a b with | false => false | true => plzListNatLe as bs
  | _, _ => false

private def plzActiveLoBin (p n : Nat) : Nat :=
  match Nat.ble n (Nat.add p 11792) with
  | true =>
    match Nat.ble (Nat.add 11792 n) p with
    | false => 3
    | true =>
      match Nat.ble (Nat.add 37856 n) p with
      | false => 4
      | true => match Nat.ble (Nat.add 75392 n) p with | true => 6 | false => 5
  | false =>
    match Nat.ble n (Nat.add p 37856) with
    | true => 2
    | false => match Nat.ble n (Nat.add p 75392) with | true => 1 | false => 0

private def plzActiveHiBin (p n : Nat) : Nat :=
  match Nat.ble p (Nat.add 11792 n) with
  | true =>
    match Nat.ble (Nat.add p 11792) n with
    | false => 3
    | true =>
      match Nat.ble (Nat.add p 37856) n with
      | false => 2
      | true => match Nat.ble (Nat.add p 75392) n with | true => 0 | false => 1
  | false =>
    match Nat.ble p (Nat.add 37856 n) with
    | true => 4
    | false => match Nat.ble p (Nat.add 75392 n) with | true => 5 | false => 6

private def plzTag_4_1 (x1u cLoP cLoN Ap An Bp Bn Cp Cn : Nat) : TagRes :=
  match Nat.ble Bp Bn with
  | false => .fail
  | true =>
    let abp := Nat.add Ap Bp
    let abn := Nat.add An Bn
    match Nat.ble abn abp with
    | false => .fail
    | true =>
      let w1 := Nat.sub Bn Bp
      let w2 := Nat.sub abp abn
      plzToOk (Nat.ble (Nat.add (Nat.add (Nat.mul w1 cLoN) (Nat.mul w2 x1u)) Cn)
        (Nat.add (Nat.mul w1 cLoP) Cp))

private def plzTag_1_5 (x1u z1p z1n Ap An Bp Bn Cp Cn : Nat) : TagRes :=
  match Nat.ble Bn Bp with
  | false => .fail
  | true =>
    let abp := Nat.add Ap Bp
    let abn := Nat.add An Bn
    match Nat.ble abn abp with
    | false => .fail
    | true =>
      let w1 := Nat.sub abp abn
      let w2 := Nat.sub Bp Bn
      plzToOk (Nat.ble (Nat.add (Nat.add (Nat.mul w1 x1u) (Nat.mul w2 z1p)) Cn)
        (Nat.add (Nat.mul w2 z1n) Cp))

private def plzTag_0_4 (x0u cLoP cLoN Ap An Bp Bn Cp Cn : Nat) : TagRes :=
  match Nat.ble Bp Bn with
  | false => .fail
  | true =>
    let abp := Nat.add Ap Bp
    let abn := Nat.add An Bn
    match Nat.ble abp abn with
    | false => .fail
    | true =>
      let w1 := Nat.sub abn abp
      let w2 := Nat.sub Bn Bp
      plzToOk (Nat.ble (Nat.add (Nat.mul w2 cLoN) Cn)
        (Nat.add (Nat.add (Nat.mul w1 x0u) (Nat.mul w2 cLoP)) Cp))

private def plzEmp3_065 (x0u z1p z1n aL dL bLp bLn : Nat) : Bool :=
  match Nat.ble aL dL with
  | true => false
  | false =>
    match Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.sub aL dL) x0u) bLp) (Nat.mul dL z1n))
                  (Nat.add bLn (Nat.mul dL z1p)) with
    | true => false
    | false => true

private def plzEmp3_047 (x0u cLoP cLoN aU dU bUp bUn : Nat) : Bool :=
  match Nat.ble dU aU with
  | true => false
  | false =>
    match Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.sub dU aU) x0u) (Nat.mul dU cLoP)) bUn)
                  (Nat.add (Nat.mul dU cLoN) bUp) with
    | true => false
    | false => true

private def plzEmp3_265 (y0u z1p z1n aL dL bLp bLn : Nat) : Bool :=
  match Nat.ble aL dL with
  | true => false
  | false =>
    match Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.sub aL dL) y0u) bLp) (Nat.mul aL z1n))
                  (Nat.add bLn (Nat.mul aL z1p)) with
    | true => false
    | false => true

private def plzEmp3_247 (y0u cLoP cLoN aU dU bUp bUn : Nat) : Bool :=
  match Nat.ble dU aU with
  | true => false
  | false =>
    match Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.sub dU aU) y0u) (Nat.mul aU cLoP)) bUn)
                  (Nat.add (Nat.mul aU cLoN) bUp) with
    | true => false
    | false => true

private def plzTag_6_3 (y1u aL dL bLp bLn Ap An Bp Bn Cp Cn : Nat) : TagRes :=
  match aL with
  | 0 => .fail
  | Nat.succ _ =>
    match Nat.ble An Ap with
    | false => .fail
    | true =>
      let w2P := Nat.add (Nat.mul Ap dL) (Nat.mul Bp aL)
      let w2N := Nat.add (Nat.mul An dL) (Nat.mul Bn aL)
      match Nat.ble w2N w2P with
      | false => .fail
      | true =>
        plzToOk (Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.sub Ap An) bLn) (Nat.mul (Nat.sub w2P w2N) y1u)) (Nat.mul aL Cn))
          (Nat.add (Nat.mul (Nat.sub Ap An) bLp) (Nat.mul aL Cp)))

private def plzTag_4_3 (y1u cLoP cLoN Ap An Bp Bn Cp Cn : Nat) : TagRes :=
  match Nat.ble An Ap with
  | false => .fail
  | true =>
    let abp := Nat.add Ap Bp
    let abn := Nat.add An Bn
    match Nat.ble abn abp with
    | false => .fail
    | true =>
      let w1 := Nat.sub Ap An
      let w2 := Nat.sub abp abn
      plzToOk (Nat.ble (Nat.add (Nat.add (Nat.mul w1 cLoN) (Nat.mul w2 y1u)) Cn)
        (Nat.add (Nat.mul w1 cLoP) Cp))

private def plzTag_3_0 (x0u y1u Ap An Bp Bn Cp Cn : Nat) : TagRes :=
  match Nat.ble Bn Bp with
  | false => .fail
  | true =>
    match Nat.ble Ap An with
    | false => .fail
    | true =>
      plzToOk (Nat.ble (Nat.add (Nat.mul (Nat.sub Bp Bn) y1u) Cn)
        (Nat.add (Nat.mul (Nat.sub An Ap) x0u) Cp))

private def plzTag_7_0 (x0u aU dU bUp bUn Ap An Bp Bn Cp Cn : Nat) : TagRes :=
  match dU with
  | 0 => .fail
  | Nat.succ _ =>
    match Nat.ble Bn Bp with
    | false => .fail
    | true =>
      let w2P := Nat.add (Nat.mul An dU) (Nat.mul Bn aU)
      let w2N := Nat.add (Nat.mul Ap dU) (Nat.mul Bp aU)
      match Nat.ble w2N w2P with
      | false => .fail
      | true =>
        plzToOk (Nat.ble (Nat.add (Nat.mul (Nat.sub Bp Bn) bUp) (Nat.mul dU Cn))
          (Nat.add (Nat.add (Nat.mul (Nat.sub Bp Bn) bUn) (Nat.mul (Nat.sub w2P w2N) x0u)) (Nat.mul dU Cp)))

private def plzTag_0_6 (x0u aL dL bLp bLn Ap An Bp Bn Cp Cn : Nat) : TagRes :=
  match dL with
  | 0 => .fail
  | Nat.succ _ =>
    match Nat.ble Bp Bn with
    | false => .fail
    | true =>
      let w1P := Nat.add (Nat.mul An dL) (Nat.mul Bn aL)
      let w1N := Nat.add (Nat.mul Ap dL) (Nat.mul Bp aL)
      match Nat.ble w1N w1P with
      | false => .fail
      | true =>
        plzToOk (Nat.ble (Nat.add (Nat.mul (Nat.sub Bn Bp) bLn) (Nat.mul dL Cn))
          (Nat.add (Nat.add (Nat.mul (Nat.sub w1P w1N) x0u) (Nat.mul (Nat.sub Bn Bp) bLp)) (Nat.mul dL Cp)))

private def plzTag_6_1 (x1u aL dL bLp bLn Ap An Bp Bn Cp Cn : Nat) : TagRes :=
  match dL with
  | 0 => .fail
  | Nat.succ _ =>
    match Nat.ble Bp Bn with
    | false => .fail
    | true =>
      let w2P := Nat.add (Nat.mul Ap dL) (Nat.mul Bp aL)
      let w2N := Nat.add (Nat.mul An dL) (Nat.mul Bn aL)
      match Nat.ble w2N w2P with
      | false => .fail
      | true =>
        plzToOk (Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.sub Bn Bp) bLn) (Nat.mul (Nat.sub w2P w2N) x1u)) (Nat.mul dL Cn))
          (Nat.add (Nat.mul (Nat.sub Bn Bp) bLp) (Nat.mul dL Cp)))

private def plzTag_5_2 (y0u z1p z1n Ap An Bp Bn Cp Cn : Nat) : TagRes :=
  match Nat.ble Ap An with
  | false => .fail
  | true =>
    let abp := Nat.add Ap Bp
    let abn := Nat.add An Bn
    match Nat.ble abp abn with
    | false => .fail
    | true =>
      let w1 := Nat.sub An Ap
      let w2 := Nat.sub abn abp
      plzToOk (Nat.ble (Nat.add (Nat.mul w1 z1p) Cn)
        (Nat.add (Nat.add (Nat.mul w1 z1n) (Nat.mul w2 y0u)) Cp))

private def plzTag_1_7 (x1u aU dU bUp bUn Ap An Bp Bn Cp Cn : Nat) : TagRes :=
  match dU with
  | 0 => .fail
  | Nat.succ _ =>
    match Nat.ble Bn Bp with
    | false => .fail
    | true =>
      let w1P := Nat.add (Nat.mul Ap dU) (Nat.mul Bp aU)
      let w1N := Nat.add (Nat.mul An dU) (Nat.mul Bn aU)
      match Nat.ble w1N w1P with
      | false => .fail
      | true =>
        plzToOk (Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.sub w1P w1N) x1u) (Nat.mul (Nat.sub Bp Bn) bUp)) (Nat.mul dU Cn))
          (Nat.add (Nat.mul (Nat.sub Bp Bn) bUn) (Nat.mul dU Cp)))

private def plzTag_6_5 (z1p z1n aL dL bLp bLn Ap An Bp Bn Cp Cn : Nat) : TagRes :=
  match Nat.ble aL dL with
  | true => .fail
  | false =>
    let abp := Nat.add Ap Bp
    let abn := Nat.add An Bn
    match Nat.ble abn abp with
    | false => .fail
    | true =>
      let w2P := Nat.add (Nat.mul dL Ap) (Nat.mul aL Bp)
      let w2N := Nat.add (Nat.mul dL An) (Nat.mul aL Bn)
      match Nat.ble w2N w2P with
      | false => .fail
      | true =>
        let det := Nat.sub aL dL
        let w1 := Nat.sub abp abn
        let w2 := Nat.sub w2P w2N
        plzToOk (Nat.ble (Nat.add (Nat.add (Nat.mul w1 bLn) (Nat.mul w2 z1p)) (Nat.mul det Cn))
          (Nat.add (Nat.add (Nat.mul w1 bLp) (Nat.mul w2 z1n)) (Nat.mul det Cp)))

private def plzTag_4_6 (cLoP cLoN aL dL bLp bLn Ap An Bp Bn Cp Cn : Nat) : TagRes :=
  match Nat.ble aL dL with
  | true => .fail
  | false =>
    let abp := Nat.add Ap Bp
    let abn := Nat.add An Bn
    match Nat.ble abn abp with
    | false => .fail
    | true =>
      let w1P := Nat.add (Nat.mul dL An) (Nat.mul aL Bn)
      let w1N := Nat.add (Nat.mul dL Ap) (Nat.mul aL Bp)
      match Nat.ble w1N w1P with
      | false => .fail
      | true =>
        let det := Nat.sub aL dL
        let w1 := Nat.sub w1P w1N
        let w2 := Nat.sub abp abn
        plzToOk (Nat.ble (Nat.add (Nat.add (Nat.mul w1 cLoN) (Nat.mul w2 bLn)) (Nat.mul det Cn))
          (Nat.add (Nat.add (Nat.mul w1 cLoP) (Nat.mul w2 bLp)) (Nat.mul det Cp)))

private def plzTag_5_0 (x0u z1p z1n Ap An Bp Bn Cp Cn : Nat) : TagRes :=
  match Nat.ble Bn Bp with
  | false => .fail
  | true =>
    let abp := Nat.add Ap Bp
    let abn := Nat.add An Bn
    match Nat.ble abp abn with
    | false => .fail
    | true =>
      let w1 := Nat.sub Bp Bn
      let w2 := Nat.sub abn abp
      plzToOk (Nat.ble (Nat.add (Nat.mul w1 z1p) Cn)
        (Nat.add (Nat.add (Nat.mul w1 z1n) (Nat.mul w2 x0u)) Cp))

private def plzTag_4_7 (cLoP cLoN aU dU bUp bUn Ap An Bp Bn Cp Cn : Nat) : TagRes :=
  match Nat.ble dU aU with
  | true => .fail
  | false =>
    let abp := Nat.add Ap Bp
    let abn := Nat.add An Bn
    match Nat.ble abn abp with
    | false => .fail
    | true =>
      let w1P := Nat.add (Nat.mul dU Ap) (Nat.mul aU Bp)
      let w1N := Nat.add (Nat.mul dU An) (Nat.mul aU Bn)
      match Nat.ble w1N w1P with
      | false => .fail
      | true =>
        let det := Nat.sub dU aU
        let w1 := Nat.sub w1P w1N
        let w2 := Nat.sub abp abn
        plzToOk (Nat.ble (Nat.add (Nat.add (Nat.mul w1 cLoN) (Nat.mul w2 bUp)) (Nat.mul det Cn))
          (Nat.add (Nat.add (Nat.mul w1 cLoP) (Nat.mul w2 bUn)) (Nat.mul det Cp)))

private def plzCheckEmpHot (x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn tag : Nat) : Bool :=
  match Nat.beq tag 167 with
  | true => plzEmp3_047 x0u cLoP cLoN aU dU bUp bUn
  | false =>
  match Nat.beq tag 181 with
  | true => plzEmp3_065 x0u z1p z1n aL dL bLp bLn
  | false =>
  match Nat.beq tag 295 with
  | true => plzEmp3_247 y0u cLoP cLoN aU dU bUp bUn
  | false =>
  match Nat.beq tag 309 with
  | true => plzEmp3_265 y0u z1p z1n aL dL bLp bLn
  | false =>
  checkEmptyTag8 x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn tag

private def plzCheckTagCold (x0u x1u y0u y1u cLoP cLoN z1p z1n
    aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn tag : Nat) : TagRes :=
  match Nat.beq tag 40 with
  | true => plzTag_5_0 x0u z1p z1n Ap An Bp Bn Cp Cn
  | false =>
  match Nat.beq tag 15 with
  | true => plzTag_1_7 x1u aU dU bUp bUn Ap An Bp Bn Cp Cn
  | false =>
  match Nat.beq tag 6 with
  | true => plzTag_0_6 x0u aL dL bLp bLn Ap An Bp Bn Cp Cn
  | false =>
  match Nat.beq tag 49 with
  | true => plzTag_6_1 x1u aL dL bLp bLn Ap An Bp Bn Cp Cn
  | false =>
  match Nat.beq tag 51 with
  | true => plzTag_6_3 y1u aL dL bLp bLn Ap An Bp Bn Cp Cn
  | false =>
  match Nat.beq tag 42 with
  | true => plzTag_5_2 y0u z1p z1n Ap An Bp Bn Cp Cn
  | false =>
  match Nat.beq tag 35 with
  | true => plzTag_4_3 y1u cLoP cLoN Ap An Bp Bn Cp Cn
  | false =>
  match Nat.beq tag 39 with
  | true => plzTag_4_7 cLoP cLoN aU dU bUp bUn Ap An Bp Bn Cp Cn
  | false =>
  match Nat.beq tag 24 with
  | true => plzTag_3_0 x0u y1u Ap An Bp Bn Cp Cn
  | false =>
  match Nat.beq tag 53 with
  | true => plzTag_6_5 z1p z1n aL dL bLp bLn Ap An Bp Bn Cp Cn
  | false =>
  match Nat.beq tag 38 with
  | true => plzTag_4_6 cLoP cLoN aL dL bLp bLn Ap An Bp Bn Cp Cn
  | false =>
  checkTag8U x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn tag

private def plzCheckTagHot (x0u x1u y0u y1u cLoP cLoN z1p z1n
    aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn tag : Nat) : TagRes :=
  match Nat.beq tag 33 with
  | true => plzTag_4_1 x1u cLoP cLoN Ap An Bp Bn Cp Cn
  | false =>
  match Nat.beq tag 13 with
  | true => plzTag_1_5 x1u z1p z1n Ap An Bp Bn Cp Cn
  | false =>
  match Nat.beq tag 4 with
  | true => plzTag_0_4 x0u cLoP cLoN Ap An Bp Bn Cp Cn
  | false =>
  match Nat.beq tag 56 with
  | true => plzTag_7_0 x0u aU dU bUp bUn Ap An Bp Bn Cp Cn
  | false =>
  plzCheckTagCold x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn tag

private def plzPsi7Step (x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 l tag : Nat) : TagRes :=
  match l with
  | 0 =>
    plzCheckTagHot x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
      baseAp An Bp baseBn baseCp (Nat.add baseCn (Nat.mul 26 ldxdy64)) tag
  | _ =>
    let m64 := psi7Slope l
    let q16 := psi7Q16 l
    let m_ldxdy := Nat.mul m64 ldxdy
    plzCheckTagHot x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
      (Nat.add m_ldxdy baseAp) An Bp (Nat.add m_ldxdy baseBn)
      (Nat.add baseCp (Nat.mul m64 shN_ldxdy))
      (Nat.add baseCn (Nat.add (Nat.mul m64 shP_ldxdy) (Nat.mul q16 ldxdy64))) tag

private def plzPsi7CPS (x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 : Nat)
    (k : Nat → Nat → List Nat → Bool) :
    Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, _, w, idx, ws => k w idx ws
  | Nat.succ n, l, w, idx, ws =>
    match idx with
    | 0 =>
      match ws with
      | [] =>
        match plzPsi7Step x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
          baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 l 0 with
        | .fail => false
        | .emp => k 0 0 []
        | .ok => plzPsi7CPS x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
            baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 k
            n (Nat.add l 1) 0 0 []
      | w0 :: rest =>
        match plzPsi7Step x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
          baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 l (Nat.mod w0 1024) with
        | .fail => false
        | .emp => k (Nat.div w0 1024) 5 rest
        | .ok => plzPsi7CPS x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
            baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 k
            n (Nat.add l 1) (Nat.div w0 1024) 5 rest
    | Nat.succ r =>
      match plzPsi7Step x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 l (Nat.mod w 1024) with
      | .fail => false
      | .emp => k (Nat.div w 1024) r ws
      | .ok => plzPsi7CPS x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
          baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 k
          n (Nat.add l 1) (Nat.div w 1024) r ws

private def plzCheckCellFeasCPS (x0u x1u dx c1x c2x cpX cnX y0u y1u dy yBp yBn yCp yCn
    cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row : Nat) (usePsi : Bool)
    (k : Nat → Nat → List Nat → Bool) (tag0 w1 idx1 : Nat) (ws1 : List Nat) : Bool :=
  let dxdy := Nat.mul dx dy
  let ldxdy := Nat.mul lamD dxdy
  let lamNnDxdy := Nat.mul lamNnEff dxdy
  let lamNpDxdy := Nat.mul lamNpEff dxdy
  let baseAp := Nat.add lamNnDxdy (Nat.mul c1x dy)
  let An     := Nat.add lamNpDxdy (Nat.mul c2x dy)
  let Bp     := Nat.add lamNpDxdy (Nat.mul yBp dx)
  let baseBn := Nat.add lamNnDxdy (Nat.mul yBn dx)
  let baseCp := Nat.add (Nat.add (Nat.mul cpX dy) (Nat.mul cAddP ldxdy)) (Nat.mul yCp dx)
  let baseCn := Nat.add (Nat.add (Nat.mul cnX dy) (Nat.mul cAddN ldxdy)) (Nat.mul yCn dx)
  match usePsi with
  | false =>
    match plzCheckTagHot x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
      baseAp An Bp baseBn baseCp baseCn tag0 with
    | .fail => false
    | _ => k w1 idx1 ws1
  | true =>
    let lS :=
      match Nat.ble (Nat.add y1u z1n) (Nat.add z1p x0u) with
      | true => plzActiveLoBin (Nat.add shP x0u) (Nat.add shN y1u)
      | false => lSRow
    let lE0 :=
      match Nat.ble (Nat.add cLoP x1u) (Nat.add y0u cLoN) with
      | true => plzActiveHiBin (Nat.add shP x1u) (Nat.add shN y0u)
      | false => lE0Row
    let shN_ldxdy := Nat.mul shN ldxdy
    let shP_ldxdy := Nat.mul shP ldxdy
    let ldxdy64 := Nat.mul 64 ldxdy
    match plzPsi7Step x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
      baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 lS tag0 with
    | .fail => false
    | .emp => k w1 idx1 ws1
    | .ok =>
      match Nat.ble lS lE0 with
      | false => k w1 idx1 ws1
      | true =>
        match Nat.sub lE0 lS with
        | 0 => k w1 idx1 ws1
        | n' => plzPsi7CPS x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
            baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 k
            n' (Nat.add lS 1) w1 idx1 ws1

private def plzCheckCellEntryCPS (x0u x1u dx c1x c2x cpX cnX y0u y1u dy yBp yBn yCp yCn
    cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row : Nat) (usePsi : Bool)
    (k : Nat → Nat → List Nat → Bool) (w idx : Nat) (ws : List Nat) : Bool :=
  match idx with
  | 0 =>
    match ws with
    | [] =>
      plzCheckCellFeasCPS x0u x1u dx c1x c2x cpX cnX y0u y1u dy yBp yBn yCp yCn
        cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi k
        0 0 0 []
    | w0 :: rest =>
      let tag0 := Nat.mod w0 1024
      match Nat.ble 64 tag0 with
      | true =>
        match plzCheckEmpHot x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' tag0 with
        | true => k (Nat.div w0 1024) 5 rest
        | false => false
      | false =>
        plzCheckCellFeasCPS x0u x1u dx c1x c2x cpX cnX y0u y1u dy yBp yBn yCp yCn
          cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi k
          tag0 (Nat.div w0 1024) 5 rest
  | Nat.succ r =>
    let tag0 := Nat.mod w 1024
    match Nat.ble 64 tag0 with
    | true =>
      match plzCheckEmpHot x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' tag0 with
      | true => k (Nat.div w 1024) r ws
      | false => false
    | false =>
      plzCheckCellFeasCPS x0u x1u dx c1x c2x cpX cnX y0u y1u dy yBp yBn yCp yCn
        cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi k
        tag0 (Nat.div w 1024) r ws

private def plzSkipJLeft (x0cP aLx0 cLoN : Nat) : List PlzNxtCell → List PlzNxtCell
  | PlzNxtCell.mk y0u y1u dy dLy1 dUy0 yBp yBn yCp yCn :: rX =>
    match Nat.ble x0cP (Nat.add y1u cLoN) with
    | false => plzSkipJLeft x0cP aLx0 cLoN rX
    | true =>
    match Nat.ble aLx0 dLy1 with
    | false => plzSkipJLeft x0cP aLx0 cLoN rX
    | true => PlzNxtCell.mk y0u y1u dy dLy1 dUy0 yBp yBn yCp yCn :: rX
  | [] => []

private def plzCheckJActiveCPS (x0u x1u dx c1x c2x cpX cnX x1zP aUx1
    cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row : Nat) (usePsi : Bool)
    (k : Nat → Nat → List Nat → Bool) :
    List PlzNxtCell → Nat → Nat → List Nat → Bool
  | PlzNxtCell.mk y0u y1u dy _ dUy0 yBp yBn yCp yCn :: rX, w, idx, ws =>
    match Nat.ble (Nat.add y0u z1n) x1zP with
    | false => k w idx ws
    | true =>
    match Nat.ble dUy0 aUx1 with
    | false => k w idx ws
    | true =>
      match idx with
      | 0 =>
        match ws with
        | [] =>
          plzCheckCellFeasCPS x0u x1u dx c1x c2x cpX cnX y0u y1u dy yBp yBn yCp yCn
            cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
            shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi
            (fun w1 idx1 ws1 =>
              plzCheckJActiveCPS x0u x1u dx c1x c2x cpX cnX x1zP aUx1
                cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
                shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi k rX w1 idx1 ws1)
            0 0 0 []
        | w0 :: rest =>
          let tag0 := Nat.mod w0 1024
          match Nat.ble 64 tag0 with
          | true =>
            match plzCheckEmpHot x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' tag0 with
            | true =>
              plzCheckJActiveCPS x0u x1u dx c1x c2x cpX cnX x1zP aUx1
                cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
                shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi k rX (Nat.div w0 1024) 5 rest
            | false => false
          | false =>
            plzCheckCellFeasCPS x0u x1u dx c1x c2x cpX cnX y0u y1u dy yBp yBn yCp yCn
              cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
              shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi
              (fun w1 idx1 ws1 =>
                plzCheckJActiveCPS x0u x1u dx c1x c2x cpX cnX x1zP aUx1
                  cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
                  shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi k rX w1 idx1 ws1)
              tag0 (Nat.div w0 1024) 5 rest
      | Nat.succ r =>
        let tag0 := Nat.mod w 1024
        match Nat.ble 64 tag0 with
        | true =>
          match plzCheckEmpHot x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' tag0 with
          | true =>
            plzCheckJActiveCPS x0u x1u dx c1x c2x cpX cnX x1zP aUx1
              cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
              shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi k rX (Nat.div w 1024) r ws
          | false => false
        | false =>
          plzCheckCellFeasCPS x0u x1u dx c1x c2x cpX cnX y0u y1u dy yBp yBn yCp yCn
            cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
            shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi
            (fun w1 idx1 ws1 =>
              plzCheckJActiveCPS x0u x1u dx c1x c2x cpX cnX x1zP aUx1
                cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
                shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi k rX w1 idx1 ws1)
            tag0 (Nat.div w 1024) r ws
  | [], w, idx, ws => k w idx ws

private def plzCheckICPS (cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN lSRow lE0Row : Nat) (usePsi : Bool)
    (k : Nat → Nat → List Nat → Bool) :
    List PlzNxtCell → List PlzCurX → Nat → List Nat → Nat → Nat → List Nat → Bool
  | nX, PlzCurX.mk x0u x1u dx aLx0 aUx1 :: rCX, yc0u, yc1u :: rCY, w, idx, ws =>
    let snX := plzSkipJLeft (Nat.add x0u cLoP) aLx0 cLoN nX
    let x1zP := Nat.add x1u z1p
    let kNext := fun w1 idx1 ws1 =>
      plzCheckICPS cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN lSRow lE0Row usePsi k snX rCX yc1u rCY w1 idx1 ws1
    match Nat.ble yc0u yc1u with
    | true =>
      let dycp := Nat.sub yc1u yc0u
      plzCheckJActiveCPS x0u x1u dx 0 (Nat.mul t64l dycp) (Nat.mul t64l (Nat.mul yc0u dx)) (Nat.mul t64l (Nat.mul dycp x0u))
        x1zP aUx1 cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi kNext snX w idx ws
    | false =>
      let dycn := Nat.sub yc0u yc1u
      plzCheckJActiveCPS x0u x1u dx (Nat.mul t64l dycn) 0 (Nat.mul t64l (Nat.add (Nat.mul yc0u dx) (Nat.mul dycn x0u))) 0
        x1zP aUx1 cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi kNext snX w idx ws
  | _, _, _, _, w, idx, ws => k w idx ws

private def plzBuildNxtCells (t64l : Nat) : List PlzNxtX → Nat → List Nat → List PlzNxtCell
  | PlzNxtX.mk y0u y1u dy dLy1 dUy0 :: rX, yn0u, yn1u :: rY =>
    match Nat.ble yn0u yn1u with
    | true =>
      let dynp := Nat.sub yn1u yn0u
      let yBp := Nat.mul t64l dynp
      let yCp := Nat.mul yBp y0u
      let yCn := Nat.mul t64l (Nat.mul yn0u dy)
      .mk y0u y1u dy dLy1 dUy0 yBp 0 yCp yCn :: plzBuildNxtCells t64l rX yn1u rY
    | false =>
      let dynn := Nat.sub yn0u yn1u
      let yBn := Nat.mul t64l dynn
      let yCn := Nat.mul t64l (Nat.add (Nat.mul yn0u dy) (Nat.mul dynn y0u))
      .mk y0u y1u dy dLy1 dUy0 0 yBn 0 yCn :: plzBuildNxtCells t64l rX yn1u rY
  | _, _, _ => []

private def plzRunRowCPS (usePsi : Bool) (shP shN lamD t64l aL dL bLp' bLn' aU dU bUp' bUn' : Nat)
    (curX : List PlzCurX) (nxtCells : List PlzNxtCell)
    (yc0u : Nat) (yrR : List Nat)
    (loU hiU lamNpEff lamNnEff cAddP cAddN : Nat)
    (k : Nat → Nat → List Nat → Bool) (w idx : Nat) (ws : List Nat) : Bool :=
  let (pLo, nLo) := splitU loU
  let (pHi, nHi) := splitU hiU
  let lSRow := plzActiveLoBin (Nat.add shP nHi) (Nat.add shN pHi)
  let lE0Row := plzActiveHiBin (Nat.add shP nLo) (Nat.add shN pLo)
  plzCheckICPS pLo nLo pHi nHi aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN lSRow lE0Row usePsi k
    nxtCells curX yc0u yrR w idx ws

private def plzCheckRpsPairCPS (enforceLov usePsi : Bool) (shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn' : Nat)
    (curX : List PlzCurX) (nxtX : List PlzNxtX)
    (lovLbU splitUVal dzc mzc yc0u : Nat) (yrR : List Nat)
    (nz0u nz1u yn0u : Nat) (ynR : List Nat) (mzn : Nat)
    (k : Nat → Nat → List Nat → Bool) (w idx : Nat) (ws : List Nat) : Bool :=
  let nxtCells := plzBuildNxtCells t64l nxtX yn0u ynR
  let cLoU := match enforceLov with
    | true => match Nat.ble lovLbU nz0u with | true => nz0u | false => lovLbU
    | false => nz0u
  let (nz0p, nz0n) := splitU nz0u
  let lamNnEff := match mzn with | 0 => lamNn64 | _ => Nat.add lamNn64 (Nat.mul mzn lamD)
  let baseCP := match mzn with | 0 => 0 | _ => Nat.mul mzn nz0n
  let baseCN := match mzn with | 0 => 0 | _ => Nat.mul mzn nz0p
  let doSplit := match enforceLov with | true => (match mzc with | 0 => false | Nat.succ _ => true) | false => false
  match doSplit with
  | false =>
    let cAddN := match mzc with | 0 => baseCN | _ => Nat.add baseCN (Nat.mul mzc dzc)
    plzRunRowCPS usePsi shP shN lamD t64l aL dL bLp' bLn' aU dU bUp' bUn' curX nxtCells yc0u yrR cLoU nz1u lamNp64 lamNnEff baseCP cAddN k w idx ws
  | true =>
    let hasC2 := match Nat.ble splitUVal cLoU with | true => false | false => true
    let hasC1 := match Nat.ble nz1u splitUVal with | true => false | false => true
    let hi2 := match Nat.ble nz1u splitUVal with | true => nz1u | false => splitUVal
    let lo1 := match Nat.ble cLoU splitUVal with | true => splitUVal | false => cLoU
    match hasC2 with
    | true =>
      let (lvP, lvN) := splitU lovLbU
      let kAfter2 := match hasC1 with
        | false => k
        | true => fun w1 idx1 ws1 =>
            plzRunRowCPS usePsi shP shN lamD t64l aL dL bLp' bLn' aU dU bUp' bUn' curX nxtCells yc0u yrR lo1 nz1u lamNp64 lamNnEff baseCP (Nat.add baseCN (Nat.mul mzc dzc)) k w1 idx1 ws1
      plzRunRowCPS usePsi shP shN lamD t64l aL dL bLp' bLn' aU dU bUp' bUn' curX nxtCells yc0u yrR cLoU hi2
        (Nat.add lamNp64 (Nat.mul mzc lamD)) lamNnEff
        (Nat.add baseCP (Nat.mul mzc lvP)) (Nat.add baseCN (Nat.mul mzc lvN)) kAfter2 w idx ws
    | false =>
      let lo := match hasC1 with | true => lo1 | false => cLoU
      plzRunRowCPS usePsi shP shN lamD t64l aL dL bLp' bLn' aU dU bUp' bUn' curX nxtCells yc0u yrR lo nz1u lamNp64 lamNnEff baseCP (Nat.add baseCN (Nat.mul mzc dzc)) k w idx ws

private def plzDropAboveTopDown (enforceLov hasAbove : Bool) (prevLovLb : Nat) : List PlzNxtZ → List PlzNxtZ
  | [] => []
  | PlzNxtZ.mk nz0u nz1u isL yn0u ynR mzn :: rest =>
    let skip := match hasAbove with
      | false => false
      | true => match enforceLov with | true => Nat.ble prevLovLb nz0u | false => true
    match skip with
    | true => plzDropAboveTopDown enforceLov hasAbove prevLovLb rest
    | false => PlzNxtZ.mk nz0u nz1u isL yn0u ynR mzn :: rest

private def plzCollectActiveTopDown (enforceLov : Bool) (lovLbU : Nat) : List PlzNxtZ → List PlzNxtZ → List PlzNxtZ
  | [], acc => acc
  | PlzNxtZ.mk nz0u nz1u isL yn0u ynR mzn :: rest, acc =>
    let stop := match enforceLov with
      | false => false
      | true =>
        match isL with
        | true => match Nat.ble lovLbU nz1u with | true => false | false => true
        | false => Nat.ble nz1u lovLbU
    match stop with
    | true => acc
    | false => plzCollectActiveTopDown enforceLov lovLbU rest (PlzNxtZ.mk nz0u nz1u isL yn0u ynR mzn :: acc)

private def plzRunActiveListCPS (enforceLov usePsi : Bool) (shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn' : Nat)
    (curX : List PlzCurX) (nxtX : List PlzNxtX)
    (lovLbU splitUVal dzc mzc yc0u : Nat) (yrR : List Nat)
    (k : Nat → Nat → List Nat → Bool) :
    List PlzNxtZ → Nat → Nat → List Nat → Bool
  | [], w, idx, ws => k w idx ws
  | PlzNxtZ.mk nz0u nz1u _ yn0u ynR mzn :: rest, w, idx, ws =>
    plzCheckRpsPairCPS enforceLov usePsi shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn'
      curX nxtX lovLbU splitUVal dzc mzc yc0u yrR nz0u nz1u yn0u ynR mzn
      (fun w1 idx1 ws1 =>
        plzRunActiveListCPS enforceLov usePsi shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn'
          curX nxtX lovLbU splitUVal dzc mzc yc0u yrR k rest w1 idx1 ws1)
      w idx ws

private def plzRunEmptyListCPS (enforceLov : Bool) (aL dL bLp' bLn' aU dU bUp' bUn' x0u : Nat) (curXr : List Nat)
    (y0u : Nat) (nxtXr : List Nat) (lovLbU : Nat) (k : Nat → Nat → List Nat → Bool) :
    List PlzNxtZ → Nat → Nat → List Nat → Bool
  | [], w, idx, ws => k w idx ws
  | PlzNxtZ.mk nz0u nz1u _ _ _ _ :: rest, w, idx, ws =>
    let cLoU := match enforceLov with
      | true => match Nat.ble lovLbU nz0u with | true => nz0u | false => lovLbU
      | false => nz0u
    let (cLoP, cLoN) := splitU cLoU
    let (z1p, z1n) := splitU nz1u
    checkEmptyIU cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' y0u nxtXr
      (fun w1 idx1 ws1 =>
        plzRunEmptyListCPS enforceLov aL dL bLp' bLn' aU dU bUp' bUn' x0u curXr y0u nxtXr lovLbU k rest w1 idx1 ws1)
      x0u curXr w idx ws

private def plzCheckLoopRFast (enforceLov usePsi : Bool) (lov16 shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn' curXLen x0u : Nat)
    (curXr : List Nat) (y0u : Nat) (nxtXr : List Nat) (curX : List PlzCurX) (nxtX : List PlzNxtX)
    (nxtZAll : List PlzNxtZ) (k : Nat → Nat → List Nat → Bool) :
    List PlzNxtZ → List (Nat × Nat) → List (Option (List Nat)) → List Nat → Bool → Nat → List Nat → Nat → Nat → List Nat → Bool
  | nzTD, (z0u, z1u) :: rZ, yrOpt :: rY, mzc :: rMZ, hasAbove, prevLovLb, prevYa, w, idx, ws =>
    match Nat.ble lov16 z0u with
    | false => false
    | true =>
    match Nat.ble z0u z1u with
    | false => false
    | true =>
      let lovLbU := Nat.sub z0u lov16
      let splitUVal := Nat.sub z1u lov16
      let dzc := Nat.sub z1u z0u
      match yrOpt with
      | none =>
        let actBotUp := plzCollectActiveTopDown enforceLov lovLbU nxtZAll []
        plzRunEmptyListCPS enforceLov aL dL bLp' bLn' aU dU bUp' bUn' x0u curXr y0u nxtXr lovLbU
          (fun w1 idx1 ws1 =>
            plzCheckLoopRFast enforceLov usePsi lov16 shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn' curXLen x0u curXr y0u nxtXr curX nxtX nxtZAll k
              nzTD rZ rY rMZ hasAbove prevLovLb prevYa w1 idx1 ws1)
          actBotUp w idx ws
      | some yr =>
        match Nat.beq yr.length curXLen with
        | false => false
        | true =>
          let monoOk := match hasAbove with
            | false => true
            | true => match mzc with
              | 0 => plzListNatLe prevYa yr
              | _ => checkListNatPLZMono (Nat.mul mzc dzc) prevYa yr
          match monoOk with
          | false => false
          | true =>
            match yr with
            | [] => false
            | yc0u :: yrR =>
              let nzTrim := plzDropAboveTopDown enforceLov hasAbove prevLovLb nzTD
              let actBotUp := plzCollectActiveTopDown enforceLov lovLbU nzTrim []
              plzRunActiveListCPS enforceLov usePsi shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn'
                curX nxtX lovLbU splitUVal dzc mzc yc0u yrR
                (fun w1 idx1 ws1 =>
                  plzCheckLoopRFast enforceLov usePsi lov16 shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn' curXLen x0u curXr y0u nxtXr curX nxtX nxtZAll k
                    nzTrim rZ rY rMZ true lovLbU yr w1 idx1 ws1)
                actBotUp w idx ws
  | _, _, _, _, _, _, _, w, idx, ws => k w idx ws

private def plzBuildCurX (aL bLp' aU bUp' : Nat) : Nat → List Nat → List PlzCurX
  | x0u, x1u :: rest =>
    .mk x0u x1u (Nat.sub x1u x0u) (Nat.add (Nat.mul aL x0u) bLp') (Nat.add (Nat.mul aU x1u) bUp') ::
      plzBuildCurX aL bLp' aU bUp' x1u rest
  | _, [] => []

private def plzBuildNxtX (dL bLn' dU bUn' : Nat) : Nat → List Nat → List PlzNxtX
  | y0u, y1u :: rest =>
    .mk y0u y1u (Nat.sub y1u y0u) (Nat.add (Nat.mul dL y1u) bLn') (Nat.add (Nat.mul dU y0u) bUn') ::
      plzBuildNxtX dL bLn' dU bUn' y1u rest
  | _, [] => []

private def plzBuildNxtZTopDown (nxtXLen : Nat) (z0u : Nat) :
    List Nat → List (Option (List Nat)) → List Nat → List PlzNxtZ → Option (List PlzNxtZ)
  | z1u :: restZ, none :: restY, _ :: restMZ, acc =>
    plzBuildNxtZTopDown nxtXLen z1u restZ restY restMZ acc
  | z1u :: restZ, some ynp :: restY, mzn :: restMZ, acc =>
    match Nat.beq ynp.length nxtXLen with
    | false => none
    | true =>
      match ynp with
      | [] => none
      | yn0u :: ynR =>
        let isL := match restZ with | [] => true | _ :: _ => false
        plzBuildNxtZTopDown nxtXLen z1u restZ restY restMZ (.mk z0u z1u isL yn0u ynR mzn :: acc)
  | [], [], [], acc => some acc
  | _, _, _, _ => none


def checkTransPLZU (sh16 : Int) (spec : BellmanStepSpec) (cur nxt : W13PLZLayer)
    (k : Nat → Nat → List Nat → Bool) (w idx : Nat) (ws : List Nat) : Bool :=
  if !(checkStrictSortedNat cur.X && checkStrictSortedNat cur.Z &&
       checkStrictSortedNat nxt.X && checkStrictSortedNat nxt.Z) then false
  else if !(Nat.beq cur.Y.length (cur.Z.length - 1) && Nat.beq cur.MZ.length (cur.Z.length - 1) &&
            Nat.beq nxt.Y.length (nxt.Z.length - 1) && Nat.beq nxt.MZ.length (nxt.Z.length - 1)) then false
  else if !(decide (0 ≤ spec.lStep.aN) && decide (0 < spec.lStep.aD) &&
            decide (0 ≤ spec.uStep.aN) && decide (0 < spec.uStep.aD) &&
            decide (0 < spec.lamD) && decide (0 ≤ spec.lov16)) then false
  else
    let (shP, shN) := splitI sh16
    let (lamNp, lamNn) := splitI spec.lamN
    let lamD := spec.lamD.toNat
    let lamNp64 := Nat.mul 64 lamNp
    let lamNn64 := Nat.mul 64 lamNn
    let t64l := Nat.mul 64 lamD
    let (bLp, bLn) := splitI spec.lStep.bN
    let (bUp, bUn) := splitI spec.uStep.bN
    let aL := spec.lStep.aN.toNat; let dL := spec.lStep.aD.toNat
    let aU := spec.uStep.aN.toNat; let dU := spec.uStep.aD.toNat
    let bLp' := Nat.add (Nat.mul dL BIAS) bLp; let bLn' := Nat.add (Nat.mul aL BIAS) bLn
    let bUp' := Nat.add (Nat.mul dU BIAS) bUp; let bUn' := Nat.add (Nat.mul aU BIAS) bUn
    match cur.X, nxt.X, nxt.Z with
    | x0u :: curXr, y0u :: nxtXr, nz0u :: nzRest =>
      let curX := plzBuildCurX aL bLp' aU bUp' x0u curXr
      let nxtX := plzBuildNxtX dL bLn' dU bUn' y0u nxtXr
      match plzBuildNxtZTopDown (Nat.add nxtXr.length 1) nz0u nzRest nxt.Y nxt.MZ [] with
      | none => false
      | some nxtZTD =>
        plzCheckLoopRFast spec.enforceLov spec.usePsi spec.lov16.toNat shP shN lamNp64 lamNn64 lamD t64l
          aL dL bLp' bLn' aU dU bUp' bUn' (Nat.add curXr.length 1) x0u curXr y0u nxtXr curX nxtX nxtZTD k
          nxtZTD (zipAdjNat cur.Z).reverse cur.Y.reverse cur.MZ.reverse false 0 [] w idx ws
    | _, _, _ => false

def checkBaseLoopRPLZU (spec : BellmanStepSpec) (lov16 y0u y1u shP shN lamNp64 lamNn64 lamD t64l
    aL dL bLp' bLn' aU dU bUp' bUn' x0u : Nat) (baseXr : List Nat) :
    List (Nat × Nat) → List (Option (List Nat)) → List Nat → Nat → Nat → List Nat → Bool
  | (z0u, z1u) :: rZ, yrOpt :: rY, mzc :: rMZ, w, idx, ws =>
    match Nat.ble lov16 z0u && Nat.ble z0u z1u with
    | false => false
    | true =>
      let lovLbU := Nat.sub z0u lov16
      let splitUVal := Nat.sub z1u lov16
      let dzc := Nat.sub z1u z0u
      let (lovLbP, lovLbN) := splitU lovLbU
      let cont := fun w1 idx1 ws1 =>
        checkBaseLoopRPLZU spec lov16 y0u y1u shP shN lamNp64 lamNn64 lamD t64l
          aL dL bLp' bLn' aU dU bUp' bUn' x0u baseXr rZ rY rMZ w1 idx1 ws1
      match yrOpt with
      | none =>
        checkEmptyBaseIU y0u y1u lovLbP lovLbN spec.enforceLov aL dL bLp' bLn' aU dU bUp' bUn'
          cont x0u baseXr w idx ws
      | some yr =>
        match Nat.beq yr.length (Nat.add baseXr.length 1) with
        | false => false
        | true =>
          match yr with
          | [] => false
          | yc0u :: yrR =>
            let doSplit := match spec.enforceLov with | true => Nat.blt 0 mzc | false => false
            match doSplit with
            | false =>
              checkBaseIUPLZ y0u y1u lovLbP lovLbN 0 0 spec.enforceLov false
                aL dL bLp' bLn' aU dU bUp' bUn' shP shN lamNp64 lamNn64 lamD t64l
                0 (Nat.mul mzc dzc) spec.usePsi cont x0u yc0u baseXr yrR w idx ws
            | true =>
              let (spP, spN) := splitU splitUVal
              checkBaseIUPLZ y0u y1u lovLbP lovLbN spP spN true true
                aL dL bLp' bLn' aU dU bUp' bUn' shP shN (Nat.add lamNp64 (Nat.mul mzc lamD)) lamNn64 lamD t64l
                (Nat.mul mzc lovLbP) (Nat.mul mzc lovLbN) spec.usePsi
                (fun w1 idx1 ws1 =>
                  checkBaseIUPLZ y0u y1u spP spN 0 0 true false
                    aL dL bLp' bLn' aU dU bUp' bUn' shP shN lamNp64 lamNn64 lamD t64l
                    0 (Nat.mul mzc dzc) spec.usePsi cont x0u yc0u baseXr yrR w1 idx1 ws1)
                x0u yc0u baseXr yrR w idx ws
  | _, _, _, _, _, _ => true

def checkBaseLayerPLZU (sh16 pEndLo pEndHi : Int) (spec : BellmanStepSpec) (base : W13PLZLayer)
    (w idx : Nat) (ws : List Nat) : Bool :=
  if !(checkStrictSortedNat base.X && checkStrictSortedNat base.Z) then false
  else if !(Nat.beq base.Y.length (base.Z.length - 1) && Nat.beq base.MZ.length (base.Z.length - 1)) then false
  else if !(decide (0 ≤ spec.lStep.aN) && decide (0 < spec.lStep.aD) &&
            decide (0 ≤ spec.uStep.aN) && decide (0 < spec.uStep.aD) &&
            decide (0 < spec.lamD) && decide (0 ≤ spec.lov16) &&
            decide (0 ≤ pEndLo + (BIAS : Int)) && decide (pEndLo ≤ pEndHi)) then false
  else
    let y0u := (pEndLo + (BIAS : Int)).toNat
    let y1u := (pEndHi + (BIAS : Int)).toNat
    let (shP, shN) := splitI sh16
    let (lamNp, lamNn) := splitI spec.lamN
    let lamD := spec.lamD.toNat
    let lamNp64 := Nat.mul 64 lamNp
    let lamNn64 := Nat.mul 64 lamNn
    let t64l := Nat.mul 64 lamD
    let (bLp, bLn) := splitI spec.lStep.bN
    let (bUp, bUn) := splitI spec.uStep.bN
    let aL := spec.lStep.aN.toNat; let dL := spec.lStep.aD.toNat
    let aU := spec.uStep.aN.toNat; let dU := spec.uStep.aD.toNat
    let bLp' := Nat.add (Nat.mul dL BIAS) bLp; let bLn' := Nat.add (Nat.mul aL BIAS) bLn
    let bUp' := Nat.add (Nat.mul dU BIAS) bUp; let bUn' := Nat.add (Nat.mul aU BIAS) bUn
    match base.X with
    | x0u :: baseXr =>
      checkBaseLoopRPLZU spec spec.lov16.toNat y0u y1u shP shN lamNp64 lamNn64 lamD t64l
        aL dL bLp' bLn' aU dU bUp' bUn' x0u baseXr (zipAdjNat base.Z) base.Y base.MZ w idx ws
    | [] => false

/-! ## Section 4: Split-Chunk Verifiers & Coverage -/

def checkPLZCovTail : List W13PLZLayer → List Int → List Int → List Int → List Int → Bool
  | lay :: rL, pl :: rPl, ph :: rPh, zl :: rZl, zh :: rZh =>
    let xOk := decide ((listFirstNat lay.X : Int) - (BIAS : Int) ≤ pl) &&
               decide (ph ≤ (listLastNat lay.X : Int) - (BIAS : Int))
    let zOk := decide ((listFirstNat lay.Z : Int) - (BIAS : Int) ≤ zl) &&
               decide (zh ≤ (listLastNat lay.Z : Int) - (BIAS : Int))
    if !(xOk && zOk) then false
    else checkPLZCovTail rL rPl rPh rZl rZh
  | [], _, _, _, _ => true
  | _, _, _, _, _ => false

def checkPLZCov (box : HalfBoxFast) : List W13PLZLayer → Bool
  | lay0 :: rest =>
    match box.pLo, box.pHi with
    | pl0 :: rPl, ph0 :: rPh =>
      let x0Ok := decide ((listFirstNat lay0.X : Int) - (BIAS : Int) ≤ pl0) &&
                  decide (ph0 ≤ (listLastNat lay0.X : Int) - (BIAS : Int))
      x0Ok && checkPLZCovTail rest rPl rPh box.zLo box.zHi
    | _, _ => false
  | [] => false

def checkHalfPLZSplitHead (hs : HalfSpecFast) (val16 : Int) (layers : List W13PLZLayer) : Bool :=
  let box := computeHalfBoxFast hs
  if box.empty then true
  else if !(decide (1 ≤ hs.len) && Nat.beq hs.specs.length hs.len && Nat.beq layers.length hs.len &&
            decide (0 ≤ val16 + (BIAS : Int))) then false
  else
    match layers with
    | [] => false
    | lay0 :: layRest =>
      let capU := (val16 + (BIAS : Int)).toNat
      let topOk := match lay0.Y, lay0.MZ with
        | (some y0) :: _, 0 :: _ => Nat.beq y0.length lay0.X.length && checkListNatLeConst capU y0
        | _, _ => false
      topOk && checkPLZCov box (lay0 :: layRest)

def checkTransPLZChunk (sh16 : Int) :
    List BellmanStepSpec → W13PLZLayer → List Nat → List (W13PLZLayer × List Nat) → Bool
  | sp :: restSp, cur, tCur, (nxt, tNxt) :: rest =>
    checkTransPLZU sh16 sp cur nxt (fun _ _ _ => true) 0 0 tCur &&
    checkTransPLZChunk sh16 restSp nxt tNxt rest
  | _, _, _, [] => true
  | [], _, _, _ => false

def checkLayersPLZSplit (sh16 pEndLo pEndHi : Int) :
    List BellmanStepSpec → W13PLZLayer → List Nat → List (W13PLZLayer × List Nat) → Bool
  | [sp], base, tBase, [] => checkBaseLayerPLZU sh16 pEndLo pEndHi sp base 0 0 tBase
  | sp :: restSp, cur, tCur, (nxt, tNxt) :: rest =>
    checkTransPLZU sh16 sp cur nxt (fun _ _ _ => true) 0 0 tCur &&
    checkLayersPLZSplit sh16 pEndLo pEndHi restSp nxt tNxt rest
  | _, _, _, _ => false

theorem checkLayersPLZSplit_append {sh16 pEndLo pEndHi : Int} :
    ∀ (specs1 specs2 : List BellmanStepSpec) (cur : W13PLZLayer) (tCur : List Nat)
      (mid : List (W13PLZLayer × List Nat)) (lastLay : W13PLZLayer) (lastTags : List Nat)
      (tail : List (W13PLZLayer × List Nat)),
    specs1.length = mid.length + 1 →
    checkTransPLZChunk sh16 specs1 cur tCur (mid ++ [(lastLay, lastTags)]) = true →
    checkLayersPLZSplit sh16 pEndLo pEndHi specs2 lastLay lastTags tail = true →
    checkLayersPLZSplit sh16 pEndLo pEndHi (specs1 ++ specs2) cur tCur (mid ++ (lastLay, lastTags) :: tail) = true := by
  intro specs1
  induction specs1 with
  | nil => intro _ _ _ mid _ _ _ hlen; simp at hlen
  | cons sp rSp ih =>
    intro specs2 cur tCur mid lastLay lastTags tail hlen hchk htail
    cases mid with
    | nil =>
      cases rSp with
      | cons _ _ => simp at hlen
      | nil =>
        simp only [List.nil_append, List.cons_append] at hchk ⊢
        unfold checkTransPLZChunk at hchk
        simp only [Bool.and_eq_true] at hchk
        unfold checkLayersPLZSplit
        simp only [Bool.and_eq_true]
        exact ⟨hchk.1, htail⟩
    | cons p restM =>
      rcases p with ⟨nxt, tNxt⟩
      simp only [List.cons_append] at hchk ⊢
      unfold checkTransPLZChunk at hchk
      simp only [Bool.and_eq_true] at hchk
      unfold checkLayersPLZSplit
      simp only [Bool.and_eq_true]
      exact ⟨hchk.1, ih specs2 nxt tNxt restM lastLay lastTags tail (by simp at hlen ⊢; omega) hchk.2 htail⟩

/-! ## Section 5: Continuation & Soundness Proofs -/

private theorem zipAdjNat_length : ∀ (l : List Nat), (zipAdjNat l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    simp only [zipAdjNat, List.length_cons]
    have ih := zipAdjNat_length (b :: rest)
    simp only [List.length_cons] at ih
    omega

private theorem zipAdjNat_getElem? : ∀ (l : List Nat) (i : Nat),
    i < l.length - 1 →
    ∀ a b, l[i]? = some a → l[i + 1]? = some b →
    (zipAdjNat l)[i]? = some (a, b)
  | [], _, hi, _, _, _, _ => by simp at hi
  | [_], _, hi, _, _, _, _ => by simp at hi
  | x :: y :: rest, 0, _, a, b, ha, hb => by
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha hb
    subst ha; subst hb; rfl
  | x :: y :: rest, i + 1, hi, a, b, ha, hb => by
    simp only [zipAdjNat, List.getElem?_cons_succ] at ha hb ⊢
    exact zipAdjNat_getElem? (y :: rest) i (by simp at hi ⊢; omega) a b ha hb

private theorem checkJUPLZ_cont {x0u x1u dx c1x c2x cpX cnX x0cP x1zP aLx0 aUx1
    cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN : Nat} {usePsi : Bool}
    {k : Nat → Nat → List Nat → Bool} :
    ∀ rX rY y0u yn0u w idx ws,
      checkJUPLZ x0u x1u dx c1x c2x cpX cnX x0cP x1zP aLx0 aUx1
        cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN usePsi k y0u yn0u rX rY w idx ws = true →
      ∃ w' idx' ws', k w' idx' ws' = true := by
  intro rX
  induction rX with
  | nil => intro rY y0u yn0u w idx ws h; cases rY <;> exact ⟨w, idx, ws, h⟩
  | cons y1u rX' ih =>
    intro rY y0u yn0u w idx ws h
    cases rY with
    | nil => exact ⟨w, idx, ws, h⟩
    | cons yn1u rY' =>
      unfold checkJUPLZ at h
      cases h1 : Nat.blt (Nat.add y1u cLoN) x0cP <;> simp only [h1] at h
      · cases h2 : Nat.blt x1zP (Nat.add y0u z1n) <;> simp only [h2] at h
        · cases h3 : Nat.blt (Nat.add (Nat.mul dL y1u) bLn') aLx0 <;> simp only [h3] at h
          · cases h4 : Nat.blt aUx1 (Nat.add (Nat.mul dU y0u) bUn') <;> simp only [h4] at h
            · cases hb : Nat.ble yn0u yn1u <;> simp only [hb] at h
              · obtain ⟨w1, idx1, ws1, hk⟩ := checkCellPLZCoreU_cont h
                exact ih rY' y1u yn1u w1 idx1 ws1 hk
              · obtain ⟨w1, idx1, ws1, hk⟩ := checkCellPLZCoreU_cont h
                exact ih rY' y1u yn1u w1 idx1 ws1 hk
            · exact ih rY' y1u yn1u w idx ws h
          · exact ih rY' y1u yn1u w idx ws h
        · exact ih rY' y1u yn1u w idx ws h
      · exact ih rY' y1u yn1u w idx ws h

private theorem checkIUPLZ_cont {cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN : Nat} {usePsi : Bool}
    {y0u yn0u : Nat} {nXr nYr : List Nat} {k : Nat → Nat → List Nat → Bool} :
    ∀ rX rY x0u yc0u w idx ws,
      checkIUPLZ cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN usePsi y0u yn0u nXr nYr k x0u yc0u rX rY w idx ws = true →
      ∃ w' idx' ws', k w' idx' ws' = true := by
  intro rX
  induction rX with
  | nil => intro rY x0u yc0u w idx ws h; cases rY <;> exact ⟨w, idx, ws, h⟩
  | cons x1u rX' ih =>
    intro rY x0u yc0u w idx ws h
    cases rY with
    | nil => exact ⟨w, idx, ws, h⟩
    | cons yc1u rY' =>
      unfold checkIUPLZ at h
      cases hb : Nat.ble yc0u yc1u <;> simp only [hb] at h
      · obtain ⟨w1, idx1, ws1, hk⟩ := checkJUPLZ_cont nXr nYr y0u yn0u w idx ws h
        exact ih rY' x1u yc1u w1 idx1 ws1 hk
      · obtain ⟨w1, idx1, ws1, hk⟩ := checkJUPLZ_cont nXr nYr y0u yn0u w idx ws h
        exact ih rY' x1u yc1u w1 idx1 ws1 hk

private theorem checkBaseIUPLZ_cont {y0u y1u cLoP cLoN cHiP cHiN : Nat} {useCLo useCHi : Bool}
    {aL dL bLp' bLn' aU dU bUp' bUn' shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN : Nat} {usePsi : Bool}
    {k : Nat → Nat → List Nat → Bool} :
    ∀ rX rY x0u yc0u w idx ws,
      checkBaseIUPLZ y0u y1u cLoP cLoN cHiP cHiN useCLo useCHi
        aL dL bLp' bLn' aU dU bUp' bUn' shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN usePsi k x0u yc0u rX rY w idx ws = true →
      ∃ w' idx' ws', k w' idx' ws' = true := by
  intro rX
  induction rX with
  | nil => intro rY x0u yc0u w idx ws h; cases rY <;> exact ⟨w, idx, ws, h⟩
  | cons x1u rX' ih =>
    intro rY x0u yc0u w idx ws h
    cases rY with
    | nil => exact ⟨w, idx, ws, h⟩
    | cons yc1u rY' =>
      unfold checkBaseIUPLZ at h; dsimp only at h
      cases hb : Nat.ble yc0u yc1u <;> simp only [hb] at h
      · obtain ⟨w1, idx1, ws1, hk⟩ := checkCellPLZFastU_cont h
        exact ih rY' x1u yc1u w1 idx1 ws1 hk
      · obtain ⟨w1, idx1, ws1, hk⟩ := checkCellPLZFastU_cont h
        exact ih rY' x1u yc1u w1 idx1 ws1 hk

private theorem checkRpsPLZU_cont {spec : BellmanStepSpec}
    {shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn' x0u : Nat}
    {curXr : List Nat} {y0u : Nat} {nxtXr : List Nat}
    {lovLbU splitUVal dzc mzc : Nat} {lovNextOpt : Option Nat} {yrOpt : Option (Nat × List Nat)}
    {k : Nat → Nat → List Nat → Bool} :
    ∀ rZ rY rMZ z0u w idx ws,
      checkRpsPLZU spec shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn'
        x0u curXr y0u nxtXr lovLbU splitUVal dzc mzc lovNextOpt yrOpt k z0u rZ rY rMZ w idx ws = true →
      ∃ w' idx' ws', k w' idx' ws' = true := by
  intro rZ
  induction rZ with
  | nil => intro rY rMZ z0u w idx ws h; cases rY <;> cases rMZ <;> exact ⟨w, idx, ws, h⟩
  | cons z1u rZ' ih =>
    intro rY rMZ z0u w idx ws h
    cases rY with
    | nil => exact ⟨w, idx, ws, h⟩
    | cons ynpOpt rY' =>
      cases rMZ with
      | nil => exact ⟨w, idx, ws, h⟩
      | cons mzn rMZ' =>
        unfold checkRpsPLZU at h; dsimp only at h
        cases hsk : (match spec.enforceLov with
          | true => match rZ'.isEmpty with | true => Nat.blt z1u lovLbU | false => Nat.ble z1u lovLbU
          | false => false) with
        | true => simp only [hsk] at h; exact ih rY' rMZ' z1u w idx ws h
        | false =>
          simp only [hsk] at h
          cases ynpOpt with
          | none => exact ih rY' rMZ' z1u w idx ws h
          | some ynp =>
            cases yrOpt with
            | none =>
              obtain ⟨w1, idx1, ws1, hk⟩ := checkEmptyIU_cont curXr x0u w idx ws h
              exact ih rY' rMZ' z1u w1 idx1 ws1 hk
            | some p =>
              rcases p with ⟨yc0u, yrR⟩
              cases hsa : (match lovNextOpt with
                | none => false
                | some lnU => match spec.enforceLov with | true => Nat.ble lnU z0u | false => true) with
              | true => simp only [hsa] at h; exact ih rY' rMZ' z1u w idx ws h
              | false =>
                simp only [hsa] at h
                cases hlen : Nat.beq ynp.length (Nat.add nxtXr.length 1) with
                | false => simp only [hlen] at h; cases h
                | true =>
                  simp only [hlen] at h
                  cases ynp with
                  | nil => cases h
                  | cons yn0u ynR =>
                    dsimp only at h
                    cases hsp : (match spec.enforceLov with | true => Nat.blt 0 mzc | false => false) with
                    | false =>
                      simp only [hsp] at h
                      obtain ⟨w1, idx1, ws1, hk⟩ := checkIUPLZ_cont curXr yrR x0u yc0u w idx ws h
                      exact ih rY' rMZ' z1u w1 idx1 ws1 hk
                    | true =>
                      simp only [hsp] at h
                      cases hc2 : Nat.blt (match spec.enforceLov with
                        | true => match Nat.ble lovLbU z0u with | true => z0u | false => lovLbU
                        | false => z0u) splitUVal with
                      | true =>
                        simp only [hc2] at h
                        cases hc1 : Nat.blt splitUVal z1u with
                        | true =>
                          simp only [hc1] at h
                          obtain ⟨w1, idx1, ws1, hk1⟩ := checkIUPLZ_cont curXr yrR x0u yc0u w idx ws h
                          obtain ⟨w2, idx2, ws2, hk2⟩ := checkIUPLZ_cont curXr yrR x0u yc0u w1 idx1 ws1 hk1
                          exact ih rY' rMZ' z1u w2 idx2 ws2 hk2
                        | false =>
                          simp only [hc1] at h
                          obtain ⟨w1, idx1, ws1, hk⟩ := checkIUPLZ_cont curXr yrR x0u yc0u w idx ws h
                          exact ih rY' rMZ' z1u w1 idx1 ws1 hk
                      | false =>
                        simp only [hc2] at h
                        cases hc1 : Nat.blt splitUVal z1u with
                        | true =>
                          simp only [hc1] at h
                          obtain ⟨w1, idx1, ws1, hk⟩ := checkIUPLZ_cont curXr yrR x0u yc0u w idx ws h
                          exact ih rY' rMZ' z1u w1 idx1 ws1 hk
                        | false =>
                          simp only [hc1] at h
                          obtain ⟨w1, idx1, ws1, hk⟩ := checkIUPLZ_cont curXr yrR x0u yc0u w idx ws h
                          exact ih rY' rMZ' z1u w1 idx1 ws1 hk

private theorem checkJUPLZ_sound
    {x0u x1u dx c1x c2x cpX cnX yc0u dycp dycn
     cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
     shP shN lamNp lamNn mPos mNeg lamD cAddP cAddN : Nat}
    {usePsi : Bool} {k : Nat → Nat → List Nat → Bool} {x y tailVal : ℝ}
    (hdx : 0 < dx) (hlamD : 0 < lamD)
    (hx0 : uReal x0u ≤ x) (hx1 : x ≤ uReal x1u)
    (hc12 : (c1x : ℝ) - (c2x : ℝ) = -(64 * (lamD : ℝ) * ((dycp : ℝ) - (dycn : ℝ))))
    (hcpn : (cpX : ℝ) - (cnX : ℝ) = 64 * (lamD : ℝ) * ((yc0u : ℝ) * (dx : ℝ) - ((dycp : ℝ) - (dycn : ℝ)) * (x0u : ℝ)))
    (hcLo : ((cLoP : ℝ) - (cLoN : ℝ)) / (D16 : ℝ) ≤ y - x)
    (hz1 : y - x ≤ ((z1p : ℝ) - (z1n : ℝ)) / (D16 : ℝ))
    (hlS : (aL : ℝ) * (x * (D16 : ℝ) + (BIAS : ℝ)) + ((bLp' : ℝ) - (bLn' : ℝ)) ≤
           (dL : ℝ) * (y * (D16 : ℝ) + (BIAS : ℝ)))
    (huS : (dU : ℝ) * (y * (D16 : ℝ) + (BIAS : ℝ)) ≤
           (aU : ℝ) * (x * (D16 : ℝ) + (BIAS : ℝ)) + ((bUp' : ℝ) - (bUn' : ℝ))) :
    ∀ (rX rY : List Nat) (y0u yn0u w idx : Nat) (ws : List Nat),
      checkStrictSortedNat (y0u :: rX) = true →
      rY.length = rX.length →
      uReal y0u ≤ y →
      y ≤ uReal (listLastNat (y0u :: rX)) →
      SegListNatHolds (y0u :: rX) (yn0u :: rY) y tailVal →
      checkJUPLZ x0u x1u dx c1x c2x cpX cnX
        (Nat.add x0u cLoP) (Nat.add x1u z1p) (Nat.add (Nat.mul aL x0u) bLp') (Nat.add (Nat.mul aU x1u) bUp')
        cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        shP shN (Nat.add (Nat.mul 64 lamNp) (Nat.mul mNeg lamD))
        (Nat.add (Nat.mul 64 lamNn) (Nat.mul mPos lamD))
        lamD (Nat.mul 64 lamD) cAddP cAddN usePsi k y0u yn0u rX rY w idx ws = true →
      (if usePsi then psiHatR (((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + x - y) else 0) +
      (((lamNp : ℝ) - (lamNn : ℝ)) / (lamD : ℝ)) * (y - x) +
      (((mNeg : ℝ) - (mPos : ℝ)) / 64) * (y - x) +
      (((cAddN : ℝ) - (cAddP : ℝ)) / (64 * (D16 : ℝ))) + tailVal ≤
      (((yc0u : ℝ) - (BIAS : ℝ)) + ((dycp : ℝ) - (dycn : ℝ)) * (x * (D16 : ℝ) + (BIAS : ℝ) - (x0u : ℝ)) / (dx : ℝ)) / (D16 : ℝ) := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  intro rX
  induction rX with
  | nil => intro _ _ _ _ _ _ hys; simp [checkStrictSortedNat] at hys
  | cons y1u rX' ih =>
    intro rY y0u yn0u w idx ws hys hylen hylo hyhi hsegN hchk
    cases rY with
    | nil => simp at hylen
    | cons yn1u rY' =>
      obtain ⟨_, _, _, heq, hy01, _⟩ := checkStrictSortedNat_head hys
      injection heq with h1 h2; injection h2 with h3 _; subst h1; subst h3
      rcases hsegN with ⟨hseg0, hsegT⟩
      have h_here : uReal y0u ≤ y → y ≤ uReal y1u →
          (if usePsi then psiHatR (((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + x - y) else 0) +
          (((lamNp : ℝ) - (lamNn : ℝ)) / (lamD : ℝ)) * (y - x) +
          (((mNeg : ℝ) - (mPos : ℝ)) / 64) * (y - x) +
          (((cAddN : ℝ) - (cAddP : ℝ)) / (64 * (D16 : ℝ))) + tailVal ≤
          (((yc0u : ℝ) - (BIAS : ℝ)) + ((dycp : ℝ) - (dycn : ℝ)) * (x * (D16 : ℝ) + (BIAS : ℝ) - (x0u : ℝ)) / (dx : ℝ)) / (D16 : ℝ) := by
        intro hy0' hy1'
        set X' := x * (D16 : ℝ) + (BIAS : ℝ); set Y' := y * (D16 : ℝ) + (BIAS : ℝ)
        have hXeq : (X' - (BIAS : ℝ)) / (D16 : ℝ) = x := by dsimp [X']; field_simp [hD16.ne']; ring
        have hYeq : (Y' - (BIAS : ℝ)) / (D16 : ℝ) = y := by dsimp [Y']; field_simp [hD16.ne']; ring
        have hcon : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n
            aL dL bLp' bLn' aU dU bUp' bUn' X' Y' := by
          unfold uReal at hx0 hx1 hy0' hy1'
          rw [div_le_iff₀ hD16] at hx0 hy0' hcLo
          rw [le_div_iff₀ hD16] at hx1 hy1' hz1
          exact ⟨by simp; dsimp [X']; linarith, by simp; dsimp [X']; linarith,
                 by simp; dsimp [Y']; linarith, by simp; dsimp [Y']; linarith,
                 by dsimp [X', Y']; linarith, by dsimp [X', Y']; linarith, hlS, huS⟩
        have ⟨hs1, hs2, hs3, hs4⟩ := box_skip_false hcon
        unfold checkJUPLZ at hchk; dsimp only at hchk
        rw [hs1, hs2, hs3, hs4] at hchk
        have hdy : 0 < Nat.sub y1u y0u := by simp only [Nat.sub_eq]; omega
        have hdyR : ((Nat.sub y1u y0u : Nat) : ℝ) = (y1u : ℝ) - (y0u : ℝ) :=
          sub_cast_of_ble (Nat.ble_eq.mpr hy01.le)
        have htail_le := hseg0 hy0' hy1'
        unfold evalSegU at htail_le
        cases hb : Nat.ble yn0u yn1u with
        | true =>
          rw [hb] at hchk
          have hcore := checkCellPLZCoreU_sound (yc0u := yc0u) (dycp := dycp) (dycn := dycn)
            (lamNp := lamNp) (lamNn := lamNn) (mPos := mPos) (mNeg := mNeg)
            hcon hdx hdy hlamD hc12 hcpn hchk
          rw [hXeq, hYeq] at hcore
          have hd : ((Nat.sub yn1u yn0u : Nat) : ℝ) - (0 : Nat) = (yn1u : ℝ) - (yn0u : ℝ) := by
            simp only [Nat.cast_zero, sub_zero]; exact sub_cast_of_ble hb
          rw [hd, hdyR] at hcore; dsimp only [X', Y'] at hcore; linarith
        | false =>
          rw [hb] at hchk
          have hcore := checkCellPLZCoreU_sound (yc0u := yc0u) (dycp := dycp) (dycn := dycn)
            (lamNp := lamNp) (lamNn := lamNn) (mPos := mPos) (mNeg := mNeg)
            hcon hdx hdy hlamD hc12 hcpn hchk
          rw [hXeq, hYeq] at hcore
          have hle : yn1u ≤ yn0u := by
            by_contra hgt; have ht := Nat.ble_eq.mpr (by omega : yn0u ≤ yn1u); rw [hb] at ht; cases ht
          have hd : (0 : Nat) - ((Nat.sub yn0u yn1u : Nat) : ℝ) = (yn1u : ℝ) - (yn0u : ℝ) := by
            simp only [Nat.cast_zero, zero_sub]
            have := sub_cast_of_ble (Nat.ble_eq.mpr hle); linarith
          rw [hd, hdyR] at hcore; dsimp only [X', Y'] at hcore; linarith
      cases rX' with
      | nil => simp only [listLastNat, listLastNatGo] at hyhi; exact h_here hylo hyhi
      | cons y2u rX'' =>
        by_cases hyb : y ≤ uReal y1u
        · exact h_here hylo hyb
        · unfold checkJUPLZ at hchk
          have ⟨w1, idx1, ws1, hk⟩ : ∃ w1 idx1 ws1,
              checkJUPLZ x0u x1u dx c1x c2x cpX cnX
                (Nat.add x0u cLoP) (Nat.add x1u z1p) (Nat.add (Nat.mul aL x0u) bLp') (Nat.add (Nat.mul aU x1u) bUp')
                cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
                shP shN (Nat.add (Nat.mul 64 lamNp) (Nat.mul mNeg lamD))
                (Nat.add (Nat.mul 64 lamNn) (Nat.mul mPos lamD))
                lamD (Nat.mul 64 lamD) cAddP cAddN usePsi k y1u yn1u (y2u :: rX'') rY' w1 idx1 ws1 = true := by
            cases h1 : Nat.blt (Nat.add y1u cLoN) (Nat.add x0u cLoP) <;> simp only [h1] at hchk
            · cases h2 : Nat.blt (Nat.add x1u z1p) (Nat.add y0u z1n) <;> simp only [h2] at hchk
              · cases h3 : Nat.blt (Nat.add (Nat.mul dL y1u) bLn') (Nat.add (Nat.mul aL x0u) bLp') <;> simp only [h3] at hchk
                · cases h4 : Nat.blt (Nat.add (Nat.mul aU x1u) bUp') (Nat.add (Nat.mul dU y0u) bUn') <;> simp only [h4] at hchk
                  · cases hb : Nat.ble yn0u yn1u <;> simp only [hb] at hchk
                    · exact checkCellPLZCoreU_cont hchk
                    · exact checkCellPLZCoreU_cont hchk
                  · exact ⟨w, idx, ws, hchk⟩
                · exact ⟨w, idx, ws, hchk⟩
              · exact ⟨w, idx, ws, hchk⟩
            · exact ⟨w, idx, ws, hchk⟩
          exact ih rY' y1u yn1u w1 idx1 ws1 (checkStrictSortedNat_tail hys) (by simp at hylen ⊢; omega)
            (by linarith) (by simpa [listLastNat_cons_cons] using hyhi) hsegT hk

private theorem checkIUPLZ_sound
    {cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
     shP shN lamNp lamNn mPos mNeg lamD cAddP cAddN : Nat} {usePsi : Bool}
    {y0u yn0u : Nat} {nXr nYr : List Nat} {k : Nat → Nat → List Nat → Bool} {x y tailVal : ℝ}
    (hlamD : 0 < lamD)
    (hys : checkStrictSortedNat (y0u :: nXr) = true)
    (hylen : nYr.length = nXr.length)
    (hylo : uReal y0u ≤ y) (hyhi : y ≤ uReal (listLastNat (y0u :: nXr)))
    (hsegN : SegListNatHolds (y0u :: nXr) (yn0u :: nYr) y tailVal)
    (hcLo : ((cLoP : ℝ) - (cLoN : ℝ)) / (D16 : ℝ) ≤ y - x)
    (hz1 : y - x ≤ ((z1p : ℝ) - (z1n : ℝ)) / (D16 : ℝ))
    (hlS : (aL : ℝ) * (x * (D16 : ℝ) + (BIAS : ℝ)) + ((bLp' : ℝ) - (bLn' : ℝ)) ≤
           (dL : ℝ) * (y * (D16 : ℝ) + (BIAS : ℝ)))
    (huS : (dU : ℝ) * (y * (D16 : ℝ) + (BIAS : ℝ)) ≤
           (aU : ℝ) * (x * (D16 : ℝ) + (BIAS : ℝ)) + ((bUp' : ℝ) - (bUn' : ℝ))) :
    ∀ (rX rY : List Nat) (x0u yc0u w idx : Nat) (ws : List Nat),
      checkStrictSortedNat (x0u :: rX) = true →
      rY.length = rX.length →
      checkIUPLZ cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        shP shN (Nat.add (Nat.mul 64 lamNp) (Nat.mul mNeg lamD))
        (Nat.add (Nat.mul 64 lamNn) (Nat.mul mPos lamD))
        lamD (Nat.mul 64 lamD) cAddP cAddN usePsi y0u yn0u nXr nYr k x0u yc0u rX rY w idx ws = true →
      SegListNatHolds (x0u :: rX) (yc0u :: rY) x
        ((if usePsi then psiHatR (((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + x - y) else 0) +
         (((lamNp : ℝ) - (lamNn : ℝ)) / (lamD : ℝ)) * (y - x) +
         (((mNeg : ℝ) - (mPos : ℝ)) / 64) * (y - x) +
         (((cAddN : ℝ) - (cAddP : ℝ)) / (64 * (D16 : ℝ))) + tailVal) := by
  intro rX
  induction rX with
  | nil => intro rY _ _ _ _ _ _ _; cases rY <;> trivial
  | cons x1u rX' ih =>
    intro rY x0u yc0u w idx ws hxs hxlen hchk
    cases rY with
    | nil => simp at hxlen
    | cons yc1u rY' =>
      obtain ⟨_, _, _, heq, hx01, _⟩ := checkStrictSortedNat_head hxs
      injection heq with h1 h2; injection h2 with h3 _; subst h1; subst h3
      have hdx : 0 < Nat.sub x1u x0u := by simp only [Nat.sub_eq]; omega
      have hdxR : ((Nat.sub x1u x0u : Nat) : ℝ) = (x1u : ℝ) - (x0u : ℝ) :=
        sub_cast_of_ble (Nat.ble_eq.mpr hx01.le)
      unfold checkIUPLZ at hchk; dsimp only at hchk
      cases hb : Nat.ble yc0u yc1u with
      | true =>
        rw [hb] at hchk
        have hd : ((Nat.sub yc1u yc0u : Nat) : ℝ) - (0 : Nat) = (yc1u : ℝ) - (yc0u : ℝ) := by
          simp only [Nat.cast_zero, sub_zero]; exact sub_cast_of_ble hb
        refine ⟨fun hx0' hx1' => ?_, ?_⟩
        · have hju := checkJUPLZ_sound (yc0u := yc0u) (dycp := Nat.sub yc1u yc0u) (dycn := 0)
            (lamNp := lamNp) (lamNn := lamNn) (mPos := mPos) (mNeg := mNeg)
            hdx hlamD hx0' hx1'
            (by simp only [Nat.mul_eq, Nat.cast_zero]; push_cast; ring)
            (by simp only [Nat.mul_eq, Nat.cast_zero]; push_cast; ring)
            hcLo hz1 hlS huS nXr nYr y0u yn0u w idx ws hys hylen hylo hyhi hsegN hchk
          unfold evalSegU; rw [hd, hdxR] at hju; exact hju
        · cases rX' with
          | nil => trivial
          | cons x2u rX'' =>
            obtain ⟨w1, idx1, ws1, hk⟩ := checkJUPLZ_cont nXr nYr y0u yn0u w idx ws hchk
            exact ih rY' x1u yc1u w1 idx1 ws1 (checkStrictSortedNat_tail hxs) (by simp at hxlen ⊢; omega) hk
      | false =>
        rw [hb] at hchk
        have hle : yc1u ≤ yc0u := by
          by_contra hgt; have ht := Nat.ble_eq.mpr (by omega : yc0u ≤ yc1u); rw [hb] at ht; cases ht
        have hd : (0 : Nat) - ((Nat.sub yc0u yc1u : Nat) : ℝ) = (yc1u : ℝ) - (yc0u : ℝ) := by
          simp only [Nat.cast_zero, zero_sub]
          have := sub_cast_of_ble (Nat.ble_eq.mpr hle); linarith
        refine ⟨fun hx0' hx1' => ?_, ?_⟩
        · have hju := checkJUPLZ_sound (yc0u := yc0u) (dycp := 0) (dycn := Nat.sub yc0u yc1u)
            (lamNp := lamNp) (lamNn := lamNn) (mPos := mPos) (mNeg := mNeg)
            hdx hlamD hx0' hx1'
            (by simp only [Nat.mul_eq, Nat.cast_zero]; push_cast; ring)
            (by simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_zero]; push_cast; ring)
            hcLo hz1 hlS huS nXr nYr y0u yn0u w idx ws hys hylen hylo hyhi hsegN hchk
          unfold evalSegU; rw [hd, hdxR] at hju; exact hju
        · cases rX' with
          | nil => trivial
          | cons x2u rX'' =>
            obtain ⟨w1, idx1, ws1, hk⟩ := checkJUPLZ_cont nXr nYr y0u yn0u w idx ws hchk
            exact ih rY' x1u yc1u w1 idx1 ws1 (checkStrictSortedNat_tail hxs) (by simp at hxlen ⊢; omega) hk

private theorem checkBaseIUPLZ_sound
    {y0u y1u cLoP cLoN cHiP cHiN : Nat} {useCLo useCHi : Bool}
    {aL dL bLp' bLn' aU dU bUp' bUn' shP shN lamNp lamNn mNeg lamD cAddP cAddN : Nat} {usePsi : Bool}
    {k : Nat → Nat → List Nat → Bool} {x y : ℝ}
    (hlamD : 0 < lamD)
    (hylo : uReal y0u ≤ y) (hyhi : y ≤ uReal y1u)
    (hcLo : useCLo = true → ((cLoP : ℝ) - (cLoN : ℝ)) / (D16 : ℝ) ≤ y - x)
    (hcHi : useCHi = true → y - x ≤ ((cHiP : ℝ) - (cHiN : ℝ)) / (D16 : ℝ))
    (hlS : (aL : ℝ) * (x * (D16 : ℝ) + (BIAS : ℝ)) + ((bLp' : ℝ) - (bLn' : ℝ)) ≤
           (dL : ℝ) * (y * (D16 : ℝ) + (BIAS : ℝ)))
    (huS : (dU : ℝ) * (y * (D16 : ℝ) + (BIAS : ℝ)) ≤
           (aU : ℝ) * (x * (D16 : ℝ) + (BIAS : ℝ)) + ((bUp' : ℝ) - (bUn' : ℝ))) :
    ∀ (rX rY : List Nat) (x0u yc0u w idx : Nat) (ws : List Nat),
      checkStrictSortedNat (x0u :: rX) = true →
      rY.length = rX.length →
      checkBaseIUPLZ y0u y1u cLoP cLoN cHiP cHiN useCLo useCHi
        aL dL bLp' bLn' aU dU bUp' bUn' shP shN
        (Nat.add (Nat.mul 64 lamNp) (Nat.mul mNeg lamD)) (Nat.mul 64 lamNn)
        lamD (Nat.mul 64 lamD) cAddP cAddN usePsi k x0u yc0u rX rY w idx ws = true →
      SegListNatHolds (x0u :: rX) (yc0u :: rY) x
        ((if usePsi then psiHatR (((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + x - y) else 0) +
         (((lamNp : ℝ) - (lamNn : ℝ)) / (lamD : ℝ)) * (y - x) +
         ((mNeg : ℝ) / 64) * (y - x) +
         (((cAddN : ℝ) - (cAddP : ℝ)) / (64 * (D16 : ℝ)))) := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  intro rX
  induction rX with
  | nil => intro rY _ _ _ _ _ _ _; cases rY <;> trivial
  | cons x1u rX' ih =>
    intro rY x0u yc0u w idx ws hxs hxlen hchk
    cases rY with
    | nil => simp at hxlen
    | cons yc1u rY' =>
      obtain ⟨_, _, _, heq, hx01, _⟩ := checkStrictSortedNat_head hxs
      injection heq with h1 h2; injection h2 with h3 _; subst h1; subst h3
      have hdx : 0 < Nat.sub x1u x0u := by simp only [Nat.sub_eq]; omega
      have hdxR : ((Nat.sub x1u x0u : Nat) : ℝ) = (x1u : ℝ) - (x0u : ℝ) :=
        sub_cast_of_ble (Nat.ble_eq.mpr hx01.le)
      unfold checkBaseIUPLZ at hchk; dsimp only at hchk
      generalize hcLoEq : (match useCLo with
        | true => match Nat.ble (Nat.add cLoP x1u) (Nat.add y0u cLoN) with | true => (y0u, x1u) | false => (cLoP, cLoN)
        | false => (y0u, x1u)) = cLoPair at hchk
      generalize hz1Eq : (match useCHi with
        | true => match Nat.ble (Nat.add y1u cHiN) (Nat.add cHiP x0u) with | true => (y1u, x0u) | false => (cHiP, cHiN)
        | false => (y1u, x0u)) = z1Pair at hchk
      have mk_con : uReal x0u ≤ x → x ≤ uReal x1u →
          CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoPair.1 cLoPair.2 z1Pair.1 z1Pair.2
            aL dL bLp' bLn' aU dU bUp' bUn' (x * (D16 : ℝ) + (BIAS : ℝ)) (y * (D16 : ℝ) + (BIAS : ℝ)) := by
        intro hx0' hx1'
        unfold uReal at hx0' hx1' hylo hyhi
        rw [div_le_iff₀ hD16] at hx0' hylo; rw [le_div_iff₀ hD16] at hx1' hyhi
        have hcLo_ok : (cLoPair.1 : ℝ) - (cLoPair.2 : ℝ) ≤ (y * (D16 : ℝ) + (BIAS : ℝ)) - (x * (D16 : ℝ) + (BIAS : ℝ)) := by
          rw [← hcLoEq]; cases he : useCLo
          · linarith
          · cases Nat.ble (Nat.add cLoP x1u) (Nat.add y0u cLoN)
            · have hl := hcLo he; rw [div_le_iff₀ hD16] at hl; linarith
            · linarith
        have hz1_ok : (y * (D16 : ℝ) + (BIAS : ℝ)) - (x * (D16 : ℝ) + (BIAS : ℝ)) ≤ (z1Pair.1 : ℝ) - (z1Pair.2 : ℝ) := by
          rw [← hz1Eq]; cases he : useCHi
          · linarith
          · cases Nat.ble (Nat.add y1u cHiN) (Nat.add cHiP x0u)
            · have hh := hcHi he; rw [le_div_iff₀ hD16] at hh; linarith
            · linarith
        exact ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith, hcLo_ok, hz1_ok, hlS, huS⟩
      have hXeq : ((x * (D16 : ℝ) + (BIAS : ℝ)) - (BIAS : ℝ)) / (D16 : ℝ) = x := by field_simp [hD16.ne']; ring
      have hYeq : ((y * (D16 : ℝ) + (BIAS : ℝ)) - (BIAS : ℝ)) / (D16 : ℝ) = y := by field_simp [hD16.ne']; ring
      have hmn0 : Nat.add (Nat.mul 64 lamNn) (Nat.mul 0 lamD) = Nat.mul 64 lamNn := by
        simp only [Nat.add_eq, Nat.mul_eq, Nat.zero_mul, Nat.add_zero]
      cases hb : Nat.ble yc0u yc1u with
      | true =>
        rw [hb] at hchk
        have hd : ((Nat.sub yc1u yc0u : Nat) : ℝ) - (0 : Nat) = (yc1u : ℝ) - (yc0u : ℝ) := by
          simp only [Nat.cast_zero, sub_zero]; exact sub_cast_of_ble hb
        refine ⟨fun hx0' hx1' => ?_, ?_⟩
        · have hchk1 := hchk; rw [← hmn0] at hchk1
          have hfast := checkCellPLZFastU_sound (yc0u := yc0u) (dycp := Nat.sub yc1u yc0u) (dycn := 0)
            (c1x := 0) (c2x := Nat.mul (Nat.mul 64 lamD) (Nat.sub yc1u yc0u))
            (cpX := Nat.mul (Nat.mul 64 lamD) (Nat.mul yc0u (Nat.sub x1u x0u)))
            (cnX := Nat.mul (Nat.mul 64 lamD) (Nat.mul (Nat.sub yc1u yc0u) x0u))
            (lamNp := lamNp) (lamNn := lamNn) (mPos := 0) (mNeg := mNeg)
            (mk_con hx0' hx1') hdx (by omega) hlamD
            (by simp only [Nat.mul_eq, Nat.cast_zero]; push_cast; ring)
            (by simp only [Nat.mul_eq, Nat.cast_zero]; push_cast; ring)
            hchk1
          rw [hXeq, hYeq, hd, hdxR] at hfast
          simp only [Nat.cast_zero, Nat.cast_one, sub_self, zero_mul, zero_div, add_zero, sub_zero] at hfast
          unfold evalSegU; exact hfast
        · cases rX' with
          | nil => trivial
          | cons x2u rX'' =>
            obtain ⟨w1, idx1, ws1, hk⟩ := checkCellPLZFastU_cont hchk
            exact ih rY' x1u yc1u w1 idx1 ws1 (checkStrictSortedNat_tail hxs) (by simp at hxlen ⊢; omega) hk
      | false =>
        rw [hb] at hchk
        have hle : yc1u ≤ yc0u := by
          by_contra hgt; have ht := Nat.ble_eq.mpr (by omega : yc0u ≤ yc1u); rw [hb] at ht; cases ht
        have hd : (0 : Nat) - ((Nat.sub yc0u yc1u : Nat) : ℝ) = (yc1u : ℝ) - (yc0u : ℝ) := by
          simp only [Nat.cast_zero, zero_sub]
          have := sub_cast_of_ble (Nat.ble_eq.mpr hle); linarith
        refine ⟨fun hx0' hx1' => ?_, ?_⟩
        · have hchk1 := hchk; rw [← hmn0] at hchk1
          have hfast := checkCellPLZFastU_sound (yc0u := yc0u) (dycp := 0) (dycn := Nat.sub yc0u yc1u)
            (c1x := Nat.mul (Nat.mul 64 lamD) (Nat.sub yc0u yc1u)) (c2x := 0)
            (cpX := Nat.mul (Nat.mul 64 lamD) (Nat.add (Nat.mul yc0u (Nat.sub x1u x0u)) (Nat.mul (Nat.sub yc0u yc1u) x0u)))
            (cnX := 0)
            (lamNp := lamNp) (lamNn := lamNn) (mPos := 0) (mNeg := mNeg)
            (mk_con hx0' hx1') hdx (by omega) hlamD
            (by simp only [Nat.mul_eq, Nat.cast_zero]; push_cast; ring)
            (by simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_zero]; push_cast; ring)
            hchk1
          rw [hXeq, hYeq, hd, hdxR] at hfast
          simp only [Nat.cast_zero, Nat.cast_one, sub_self, zero_mul, zero_div, add_zero, sub_zero] at hfast
          unfold evalSegU; exact hfast
        · cases rX' with
          | nil => trivial
          | cons x2u rX'' =>
            obtain ⟨w1, idx1, ws1, hk⟩ := checkCellPLZFastU_cont hchk
            exact ih rY' x1u yc1u w1 idx1 ws1 (checkStrictSortedNat_tail hxs) (by simp at hxlen ⊢; omega) hk

/-! ### Transition & Base Layer Soundness (`checkTransPLZU_sound`, `checkBaseLayerPLZU_sound`) -/

private theorem segListNatHolds_of_le {xs ys : List Nat} {x v1 v2 : ℝ}
    (hle : v1 ≤ v2) (h : SegListNatHolds xs ys x v2) : SegListNatHolds xs ys x v1 := by
  induction xs generalizing ys with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b rest' =>
      cases ys with
      | nil => trivial
      | cons y0 yrest =>
        cases yrest with
        | nil => trivial
        | cons y1 yrest' =>
          exact ⟨fun h1 h2 => hle.trans (h.1 h1 h2), ih h.2⟩

private theorem checkRpsPLZU_sound {sh16 : Int} {spec : BellmanStepSpec}
    {x0u : Nat} {curXr : List Nat} {y0u : Nat} {nxtXr : List Nat}
    {z0c z1c lovLbU splitUVal mzc : Nat} {lovNextOpt : Option Nat} {yrOpt : Option (Nat × List Nat)}
    {k : Nat → Nat → List Nat → Bool} {x y zc tailVal : ℝ}
    (hcurXs : checkStrictSortedNat (x0u :: curXr) = true)
    (hnxtXs : checkStrictSortedNat (y0u :: nxtXr) = true)
    (hxlo : uReal x0u ≤ x) (hxhi : x ≤ uReal (listLastNat (x0u :: curXr)))
    (hylo : uReal y0u ≤ y) (hyhi : y ≤ uReal (listLastNat (y0u :: nxtXr)))
    (haL0 : 0 ≤ spec.lStep.aN) (hdL0 : 0 < spec.lStep.aD)
    (haU0 : 0 ≤ spec.uStep.aN) (hdU0 : 0 < spec.uStep.aD)
    (hlamD : 0 < spec.lamD)
    (hz01c : z0c ≤ z1c) (hzc0 : uReal z0c ≤ zc) (hzc1 : zc ≤ uReal z1c)
    (hlovEq : spec.enforceLov = true → uReal lovLbU = uReal z0c - (spec.lov16 : ℝ) / (D16 : ℝ))
    (_hsplitEq : spec.enforceLov = true → uReal splitUVal = uReal z1c - (spec.lov16 : ℝ) / (D16 : ℝ))
    (hl_xy : spec.lStep.evalR x ≤ y) (hu_xy : y ≤ spec.uStep.evalR x)
    (hlov : spec.enforceLov = true → zc - (spec.lov16 : ℝ) / (D16 : ℝ) ≤ y - x)
    (hskip : ∀ lnU, lovNextOpt = some lnU →
      (spec.enforceLov = true → uReal lnU ≤ y - x →
        ∀ yc0u yrR, yrOpt = some (yc0u, yrR) → yrR.length = curXr.length →
          SegListNatHolds (x0u :: curXr) (yc0u :: yrR) x
            ((if spec.usePsi then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + x - y) else 0) +
             ((spec.lamN : ℝ) / (spec.lamD : ℝ)) * (y - x) + tailVal +
             ((mzc : ℝ) / 64) * (zc - uReal z0c))) ∧
      (spec.enforceLov = false →
        ∀ yc0u yrR, yrOpt = some (yc0u, yrR) → yrR.length = curXr.length →
          SegListNatHolds (x0u :: curXr) (yc0u :: yrR) x
            ((if spec.usePsi then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + x - y) else 0) +
             ((spec.lamN : ℝ) / (spec.lamD : ℝ)) * (y - x) + tailVal +
             ((mzc : ℝ) / 64) * (zc - uReal z0c)))) :
    ∀ (rZ : List Nat) (rY : List (Option (List Nat))) (rMZ : List Nat) (nz0u rp z0n z1n mzn : Nat)
      (ynp : List Nat) (w idx : Nat) (ws : List Nat),
      (nz0u :: rZ)[rp]? = some z0n → (nz0u :: rZ)[rp + 1]? = some z1n →
      rY[rp]? = some (some ynp) → rMZ[rp]? = some mzn →
      uReal z0n ≤ y - x → y - x ≤ uReal z1n → (y - x < uReal z1n ∨ rp + 1 = rZ.length) →
      SegListNatHolds (y0u :: nxtXr) ynp y (tailVal + ((mzn : ℝ) / 64) * ((y - x) - uReal z0n)) →
      checkRpsPLZU spec (splitI sh16).1 (splitI sh16).2
        (Nat.mul 64 (splitI spec.lamN).1) (Nat.mul 64 (splitI spec.lamN).2)
        spec.lamD.toNat (Nat.mul 64 spec.lamD.toNat)
        spec.lStep.aN.toNat spec.lStep.aD.toNat
        (Nat.add (Nat.mul spec.lStep.aD.toNat BIAS) (splitI spec.lStep.bN).1)
        (Nat.add (Nat.mul spec.lStep.aN.toNat BIAS) (splitI spec.lStep.bN).2)
        spec.uStep.aN.toNat spec.uStep.aD.toNat
        (Nat.add (Nat.mul spec.uStep.aD.toNat BIAS) (splitI spec.uStep.bN).1)
        (Nat.add (Nat.mul spec.uStep.aN.toNat BIAS) (splitI spec.uStep.bN).2)
        x0u curXr y0u nxtXr lovLbU splitUVal (Nat.sub z1c z0c) mzc lovNextOpt yrOpt k nz0u rZ rY rMZ w idx ws = true →
      (∀ yc0u yrR, yrOpt = some (yc0u, yrR) → yrR.length = curXr.length →
        SegListNatHolds (x0u :: curXr) (yc0u :: yrR) x
          ((if spec.usePsi then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + x - y) else 0) +
           ((spec.lamN : ℝ) / (spec.lamD : ℝ)) * (y - x) + tailVal +
           ((mzc : ℝ) / 64) * (zc - uReal z0c))) ∧
      (yrOpt = none → False) := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  have hlS := shifted_lStep_ineq haL0 hdL0 hl_xy
  have huS := shifted_uStep_ineq haU0 hdU0 hu_xy
  have hsh := splitI_eq sh16
  have hlamN := splitI_eq spec.lamN
  have hlamDR : ((spec.lamD.toNat : Nat) : ℝ) = (spec.lamD : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ spec.lamD)
  have hlamD_pos : 0 < spec.lamD.toNat := by omega
  have hdzcR : ((Nat.sub z1c z0c : Nat) : ℝ) = (z1c : ℝ) - (z0c : ℝ) :=
    sub_cast_of_ble (Nat.ble_eq.mpr hz01c)
  intro rZ
  induction rZ with
  | nil => intro _ _ _ rp _ _ _ _ _ _ _ _ hz1; simp at hz1
  | cons z1u rZ' ih =>
    intro rY rMZ nz0u rp z0n z1n mzn ynp w idx ws hz0 hz1 hynp hmzn hzx0 hzx1 hzx1s hsegN hchk
    cases rY with
    | nil => simp at hynp
    | cons ynpOpt rY' =>
      cases rMZ with
      | nil => simp at hmzn
      | cons mzn0 rMZ' =>
        cases rp with
        | succ rp' =>
          simp only [List.getElem?_cons_succ] at hz0 hz1 hynp hmzn
          have hzx1s' : y - x < uReal z1n ∨ rp' + 1 = rZ'.length :=
            hzx1s.imp id (fun h => by simp at h; omega)
          unfold checkRpsPLZU at hchk; dsimp only at hchk
          cases hsk : (match spec.enforceLov with
            | true => match rZ'.isEmpty with | true => Nat.blt z1u lovLbU | false => Nat.ble z1u lovLbU
            | false => false) with
          | true => simp only [hsk] at hchk; exact ih rY' rMZ' z1u rp' z0n z1n mzn ynp w idx ws hz0 hz1 hynp hmzn hzx0 hzx1 hzx1s' hsegN hchk
          | false =>
            simp only [hsk] at hchk
            cases ynpOpt with
            | none => exact ih rY' rMZ' z1u rp' z0n z1n mzn ynp w idx ws hz0 hz1 hynp hmzn hzx0 hzx1 hzx1s' hsegN hchk
            | some ynp0 =>
              cases yrOpt with
              | none =>
                obtain ⟨w1, idx1, ws1, hk⟩ := checkEmptyIU_cont curXr x0u w idx ws hchk
                exact ih rY' rMZ' z1u rp' z0n z1n mzn ynp w1 idx1 ws1 hz0 hz1 hynp hmzn hzx0 hzx1 hzx1s' hsegN hk
              | some p =>
                rcases p with ⟨yc0u, yrR⟩
                cases hsa : (match lovNextOpt with
                  | none => false
                  | some lnU => match spec.enforceLov with | true => Nat.ble lnU nz0u | false => true) with
                | true => simp only [hsa] at hchk; exact ih rY' rMZ' z1u rp' z0n z1n mzn ynp w idx ws hz0 hz1 hynp hmzn hzx0 hzx1 hzx1s' hsegN hchk
                | false =>
                  simp only [hsa] at hchk
                  cases hlen : Nat.beq ynp0.length (Nat.add nxtXr.length 1) with
                  | false => simp only [hlen] at hchk; cases hchk
                  | true =>
                    simp only [hlen] at hchk
                    cases ynp0 with
                    | nil => cases hchk
                    | cons yn0u ynR =>
                      dsimp only at hchk
                      cases hsp : (match spec.enforceLov with | true => Nat.blt 0 mzc | false => false) with
                      | false =>
                        simp only [hsp] at hchk
                        obtain ⟨w1, idx1, ws1, hk⟩ := checkIUPLZ_cont curXr yrR x0u yc0u w idx ws hchk
                        exact ih rY' rMZ' z1u rp' z0n z1n mzn ynp w1 idx1 ws1 hz0 hz1 hynp hmzn hzx0 hzx1 hzx1s' hsegN hk
                      | true =>
                        simp only [hsp] at hchk
                        cases hc2 : Nat.blt (match spec.enforceLov with
                          | true => match Nat.ble lovLbU nz0u with | true => nz0u | false => lovLbU
                          | false => nz0u) splitUVal with
                        | true =>
                          simp only [hc2] at hchk
                          cases hc1 : Nat.blt splitUVal z1u with
                          | true =>
                            simp only [hc1] at hchk
                            obtain ⟨w1, idx1, ws1, hk1⟩ := checkIUPLZ_cont curXr yrR x0u yc0u w idx ws hchk
                            obtain ⟨w2, idx2, ws2, hk2⟩ := checkIUPLZ_cont curXr yrR x0u yc0u w1 idx1 ws1 hk1
                            exact ih rY' rMZ' z1u rp' z0n z1n mzn ynp w2 idx2 ws2 hz0 hz1 hynp hmzn hzx0 hzx1 hzx1s' hsegN hk2
                          | false =>
                            simp only [hc1] at hchk
                            obtain ⟨w1, idx1, ws1, hk⟩ := checkIUPLZ_cont curXr yrR x0u yc0u w idx ws hchk
                            exact ih rY' rMZ' z1u rp' z0n z1n mzn ynp w1 idx1 ws1 hz0 hz1 hynp hmzn hzx0 hzx1 hzx1s' hsegN hk
                        | false =>
                          simp only [hc2] at hchk
                          cases hc1 : Nat.blt splitUVal z1u with
                          | true =>
                            simp only [hc1] at hchk
                            obtain ⟨w1, idx1, ws1, hk⟩ := checkIUPLZ_cont curXr yrR x0u yc0u w idx ws hchk
                            exact ih rY' rMZ' z1u rp' z0n z1n mzn ynp w1 idx1 ws1 hz0 hz1 hynp hmzn hzx0 hzx1 hzx1s' hsegN hk
                          | false =>
                            simp only [hc1] at hchk
                            obtain ⟨w1, idx1, ws1, hk⟩ := checkIUPLZ_cont curXr yrR x0u yc0u w idx ws hchk
                            exact ih rY' rMZ' z1u rp' z0n z1n mzn ynp w1 idx1 ws1 hz0 hz1 hynp hmzn hzx0 hzx1 hzx1s' hsegN hk
        | zero =>
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hz0 hz1 hynp hmzn
          rcases hz0 with rfl; rcases hz1 with rfl; rcases hynp with rfl; rcases hmzn.symm with rfl
          unfold checkRpsPLZU at hchk; dsimp only at hchk
          have hlov_lb : spec.enforceLov = true → uReal lovLbU ≤ y - x := fun he => by
            rw [hlovEq he]; linarith [hlov he]
          have hskipLov_f : (match spec.enforceLov with
            | true => match rZ'.isEmpty with | true => Nat.blt z1u lovLbU | false => Nat.ble z1u lovLbU
            | false => false) = false := by
            cases he : spec.enforceLov
            · rfl
            · cases hemp : rZ'.isEmpty with
              | true =>
                cases hlt : Nat.blt z1u lovLbU
                · rfl
                · have h1 : (z1u : ℝ) < (lovLbU : ℝ) := by exact_mod_cast Nat.blt_eq.mp hlt
                  have h2 : uReal z1u < uReal lovLbU := div_lt_div_of_pos_right (by linarith) hD16
                  linarith [hlov_lb he]
              | false =>
                cases hle : Nat.ble z1u lovLbU
                · rfl
                · have h1 : (z1u : ℝ) ≤ (lovLbU : ℝ) := by exact_mod_cast Nat.ble_eq.mp hle
                  have h2 : uReal z1u ≤ uReal lovLbU := div_le_div_of_nonneg_right (by linarith) hD16.le
                  rcases hzx1s with hlt | hlen_eq
                  · linarith [hlov_lb he]
                  · have hne : rZ' ≠ [] := by intro h; simp [h] at hemp
                    cases rZ' with
                    | nil => exact absurd rfl hne
                    | cons _ _ => simp at hlen_eq
          rw [hskipLov_f] at hchk; dsimp only at hchk
          set cLoU := match spec.enforceLov with
            | true => match Nat.ble lovLbU nz0u with | true => nz0u | false => lovLbU
            | false => nz0u
          have hcLoU_le : uReal cLoU ≤ y - x := by
            dsimp only [cLoU]; cases he : spec.enforceLov
            · exact hzx0
            · cases Nat.ble lovLbU nz0u
              · exact hlov_lb he
              · exact hzx0
          cases yrOpt with
          | none =>
            refine ⟨(fun _ _ h => by cases h), fun _ => ?_⟩
            exact checkEmptyIU_sound hnxtXs hylo hyhi
              (by rw [splitU_div_eq]; exact hcLoU_le) (by rw [splitU_div_eq]; exact hzx1)
              hlS huS curXr x0u w idx ws hcurXs hxlo hxhi hchk
          | some p =>
            rcases p with ⟨yc0u, yrR⟩
            refine ⟨fun yc0' yrR' hp hlenR => ?_, (fun h => by cases h)⟩
            injection hp with hp; injection hp with h1 h2; subst h1; subst h2
            cases hsa : (match lovNextOpt with
              | none => false
              | some lnU => match spec.enforceLov with | true => Nat.ble lnU nz0u | false => true) with
            | true =>
              cases hln : lovNextOpt with
              | none => rw [hln] at hsa; cases hsa
              | some lnU =>
                rw [hln] at hsa
                cases he : spec.enforceLov with
                | false => exact (hskip lnU hln).2 he yc0u yrR rfl hlenR
                | true =>
                  rw [he] at hsa
                  have hle : (lnU : ℝ) ≤ (nz0u : ℝ) := by exact_mod_cast Nat.ble_eq.mp hsa
                  have hlnR : uReal lnU ≤ y - x := by
                    have : uReal lnU ≤ uReal nz0u := div_le_div_of_nonneg_right (by linarith) hD16.le
                    linarith
                  exact (hskip lnU hln).1 he hlnR yc0u yrR rfl hlenR
            | false =>
              rw [hsa] at hchk; dsimp only at hchk
              cases hlen : Nat.beq ynp.length (Nat.add nxtXr.length 1) with
              | false => rw [hlen] at hchk; cases hchk
              | true =>
                rw [hlen] at hchk; dsimp only at hchk
                have hynp_len : ynp.length = nxtXr.length + 1 := by
                  have := Nat.eq_of_beq_eq_true hlen; simp only [Nat.add_eq] at this; exact this
                cases ynp with
                | nil => simp at hynp_len
                | cons yn0u ynR =>
                  have hynR_len : ynR.length = nxtXr.length := by simp at hynp_len; omega
                  dsimp only at hchk
                  -- Helper: Case 1 soundness on `[loU, hiU]` containing `y - x`
                  have case1_ok : ∀ (loU hiU : Nat) (k1 : Nat → Nat → List Nat → Bool) (w0 idx0 : Nat) (ws0 : List Nat),
                      uReal loU ≤ y - x → y - x ≤ uReal hiU →
                      checkIUPLZ (splitU loU).1 (splitU loU).2 (splitU hiU).1 (splitU hiU).2
                        spec.lStep.aN.toNat spec.lStep.aD.toNat
                        (Nat.add (Nat.mul spec.lStep.aD.toNat BIAS) (splitI spec.lStep.bN).1)
                        (Nat.add (Nat.mul spec.lStep.aN.toNat BIAS) (splitI spec.lStep.bN).2)
                        spec.uStep.aN.toNat spec.uStep.aD.toNat
                        (Nat.add (Nat.mul spec.uStep.aD.toNat BIAS) (splitI spec.uStep.bN).1)
                        (Nat.add (Nat.mul spec.uStep.aN.toNat BIAS) (splitI spec.uStep.bN).2)
                        (splitI sh16).1 (splitI sh16).2
                        (Nat.mul 64 (splitI spec.lamN).1)
                        (Nat.add (Nat.mul 64 (splitI spec.lamN).2) (Nat.mul mzn spec.lamD.toNat))
                        spec.lamD.toNat (Nat.mul 64 spec.lamD.toNat)
                        (Nat.mul mzn (splitU nz0u).2)
                        (Nat.add (Nat.mul mzn (splitU nz0u).1) (Nat.mul mzc (Nat.sub z1c z0c)))
                        spec.usePsi y0u yn0u nxtXr ynR k1 x0u yc0u curXr yrR w0 idx0 ws0 = true →
                      SegListNatHolds (x0u :: curXr) (yc0u :: yrR) x
                        ((if spec.usePsi then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + x - y) else 0) +
                         ((spec.lamN : ℝ) / (spec.lamD : ℝ)) * (y - x) + tailVal +
                         ((mzc : ℝ) / 64) * (zc - uReal z0c)) := by
                    intro loU hiU k1 w0 idx0 ws0 hlo' hhi' hc1
                    have hmn0 : Nat.add (Nat.mul 64 (splitI spec.lamN).1) (Nat.mul 0 spec.lamD.toNat) =
                        Nat.mul 64 (splitI spec.lamN).1 := by
                      simp only [Nat.add_eq, Nat.mul_eq, Nat.zero_mul, Nat.add_zero]
                    have hiu := checkIUPLZ_sound
                      (lamNp := (splitI spec.lamN).1) (lamNn := (splitI spec.lamN).2)
                      (mPos := mzn) (mNeg := 0)
                      hlamD_pos hnxtXs hynR_len hylo hyhi hsegN
                      (by rw [splitU_div_eq]; exact hlo') (by rw [splitU_div_eq]; exact hhi')
                      hlS huS curXr yrR x0u yc0u w0 idx0 ws0 hcurXs hlenR (by rw [hmn0]; exact hc1)
                    rw [hsh, hlamN, hlamDR] at hiu
                    refine segListNatHolds_of_le ?_ hiu
                    have hcn : ((((Nat.add (Nat.mul mzn (splitU nz0u).1) (Nat.mul mzc (Nat.sub z1c z0c)) : Nat) : ℝ) -
                        ((Nat.mul mzn (splitU nz0u).2 : Nat) : ℝ)) / (64 * (D16 : ℝ))) =
                        ((mzn : ℝ) / 64) * uReal nz0u + ((mzc : ℝ) / 64) * (uReal z1c - uReal z0c) := by
                      simp only [Nat.add_eq, Nat.mul_eq]; push_cast
                      rw [hdzcR]
                      have hsu := splitU_eq nz0u
                      unfold uReal; field_simp [hD16.ne']; nlinarith
                    rw [hcn]
                    have hm : (0 : ℝ) ≤ (mzc : ℝ) / 64 := by positivity
                    have hz_le : ((mzc : ℝ) / 64) * (zc - uReal z0c) ≤ ((mzc : ℝ) / 64) * (uReal z1c - uReal z0c) :=
                      mul_le_mul_of_nonneg_left (by linarith) hm
                    have hms : ((mzn : ℝ) / 64) * (y - x - uReal nz0u) =
                        ((mzn : ℝ) / 64) * (y - x) - ((mzn : ℝ) / 64) * uReal nz0u := mul_sub _ _ _
                    have hzn : (((0 : ℝ) - (mzn : ℝ)) / 64) * (y - x) = -(((mzn : ℝ) / 64) * (y - x)) := by ring
                    simp only [Nat.cast_zero] at hiu ⊢; linarith
                  -- Helper: Case 2 soundness on `[loU, hiU]` when `enforceLov = true`
                  have case2_ok : spec.enforceLov = true →
                      ∀ (loU hiU : Nat) (k2 : Nat → Nat → List Nat → Bool) (w0 idx0 : Nat) (ws0 : List Nat),
                      uReal loU ≤ y - x → y - x ≤ uReal hiU →
                      checkIUPLZ (splitU loU).1 (splitU loU).2 (splitU hiU).1 (splitU hiU).2
                        spec.lStep.aN.toNat spec.lStep.aD.toNat
                        (Nat.add (Nat.mul spec.lStep.aD.toNat BIAS) (splitI spec.lStep.bN).1)
                        (Nat.add (Nat.mul spec.lStep.aN.toNat BIAS) (splitI spec.lStep.bN).2)
                        spec.uStep.aN.toNat spec.uStep.aD.toNat
                        (Nat.add (Nat.mul spec.uStep.aD.toNat BIAS) (splitI spec.uStep.bN).1)
                        (Nat.add (Nat.mul spec.uStep.aN.toNat BIAS) (splitI spec.uStep.bN).2)
                        (splitI sh16).1 (splitI sh16).2
                        (Nat.add (Nat.mul 64 (splitI spec.lamN).1) (Nat.mul mzc spec.lamD.toNat))
                        (Nat.add (Nat.mul 64 (splitI spec.lamN).2) (Nat.mul mzn spec.lamD.toNat))
                        spec.lamD.toNat (Nat.mul 64 spec.lamD.toNat)
                        (Nat.add (Nat.mul mzn (splitU nz0u).2) (Nat.mul mzc (splitU lovLbU).1))
                        (Nat.add (Nat.mul mzn (splitU nz0u).1) (Nat.mul mzc (splitU lovLbU).2))
                        spec.usePsi y0u yn0u nxtXr ynR k2 x0u yc0u curXr yrR w0 idx0 ws0 = true →
                      SegListNatHolds (x0u :: curXr) (yc0u :: yrR) x
                        ((if spec.usePsi then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + x - y) else 0) +
                         ((spec.lamN : ℝ) / (spec.lamD : ℝ)) * (y - x) + tailVal +
                         ((mzc : ℝ) / 64) * (zc - uReal z0c)) := by
                    intro he loU hiU k2 w0 idx0 ws0 hlo' hhi' hc2
                    have hiu := checkIUPLZ_sound
                      (lamNp := (splitI spec.lamN).1) (lamNn := (splitI spec.lamN).2)
                      (mPos := mzn) (mNeg := mzc)
                      hlamD_pos hnxtXs hynR_len hylo hyhi hsegN
                      (by rw [splitU_div_eq]; exact hlo') (by rw [splitU_div_eq]; exact hhi')
                      hlS huS curXr yrR x0u yc0u w0 idx0 ws0 hcurXs hlenR hc2
                    rw [hsh, hlamN, hlamDR] at hiu
                    refine segListNatHolds_of_le ?_ hiu
                    have hcn : ((((Nat.add (Nat.mul mzn (splitU nz0u).1) (Nat.mul mzc (splitU lovLbU).2) : Nat) : ℝ) -
                        ((Nat.add (Nat.mul mzn (splitU nz0u).2) (Nat.mul mzc (splitU lovLbU).1) : Nat) : ℝ)) / (64 * (D16 : ℝ))) =
                        ((mzn : ℝ) / 64) * uReal nz0u - ((mzc : ℝ) / 64) * uReal lovLbU := by
                      simp only [Nat.add_eq, Nat.mul_eq]; push_cast
                      have hsu1 := splitU_eq nz0u; have hsu2 := splitU_eq lovLbU
                      unfold uReal; field_simp [hD16.ne']; nlinarith
                    rw [hcn]
                    have hm : (0 : ℝ) ≤ (mzc : ℝ) / 64 := by positivity
                    have hzc_le : zc - uReal z0c ≤ (y - x) - uReal lovLbU := by
                      rw [hlovEq he]; linarith [hlov he]
                    have hmul := mul_le_mul_of_nonneg_left hzc_le hm
                    rw [mul_sub] at hmul
                    have hms : ((mzn : ℝ) / 64) * (y - x - uReal nz0u) =
                        ((mzn : ℝ) / 64) * (y - x) - ((mzn : ℝ) / 64) * uReal nz0u := mul_sub _ _ _
                    have hsub : (((mzc : ℝ) - (mzn : ℝ)) / 64) * (y - x) =
                        ((mzc : ℝ) / 64) * (y - x) - ((mzn : ℝ) / 64) * (y - x) := by ring
                    linarith
                  cases hsp : (match spec.enforceLov with | true => Nat.blt 0 mzc | false => false) with
                  | false =>
                    rw [hsp] at hchk; dsimp only at hchk
                    exact case1_ok cLoU z1u _ w idx ws hcLoU_le hzx1 hchk
                  | true =>
                    rw [hsp] at hchk; dsimp only at hchk
                    have he : spec.enforceLov = true := by
                      cases h' : spec.enforceLov; rw [h'] at hsp; cases hsp; rfl
                    cases hc2 : Nat.blt cLoU splitUVal with
                    | true =>
                      rw [hc2] at hchk; dsimp only at hchk
                      cases hc1 : Nat.blt splitUVal z1u with
                      | true =>
                        rw [hc1] at hchk; dsimp only at hchk
                        have hhi2 : (match Nat.ble z1u splitUVal with | true => z1u | false => splitUVal) = splitUVal := by
                          have hlt : splitUVal < z1u := Nat.blt_eq.mp hc1
                          have hbf : Nat.ble z1u splitUVal = false := by
                            cases h' : Nat.ble z1u splitUVal with | false => rfl | true => have := Nat.ble_eq.mp h'; omega
                          rw [hbf]
                        have hlo1 : (match Nat.ble cLoU splitUVal with | true => splitUVal | false => cLoU) = splitUVal := by
                          have hlt : cLoU < splitUVal := Nat.blt_eq.mp hc2
                          rw [Nat.ble_eq.mpr hlt.le]
                        rw [hhi2, hlo1] at hchk
                        by_cases hysp : y - x ≤ uReal splitUVal
                        · exact case2_ok he cLoU splitUVal _ w idx ws hcLoU_le hysp hchk
                        · obtain ⟨w1, idx1, ws1, hk1⟩ := checkIUPLZ_cont curXr yrR x0u yc0u w idx ws hchk
                          exact case1_ok splitUVal z1u _ w1 idx1 ws1 (by linarith) hzx1 hk1
                      | false =>
                        rw [hc1] at hchk; dsimp only at hchk
                        have hle : z1u ≤ splitUVal := by
                          by_contra hgt; have ht := Nat.blt_eq.mpr (by omega : splitUVal < z1u); rw [hc1] at ht; cases ht
                        have hhi2 : (match Nat.ble z1u splitUVal with | true => z1u | false => splitUVal) = z1u := by
                          rw [Nat.ble_eq.mpr hle]
                        rw [hhi2] at hchk
                        exact case2_ok he cLoU z1u _ w idx ws hcLoU_le hzx1 hchk
                    | false =>
                      rw [hc2] at hchk; dsimp only at hchk
                      have hle : splitUVal ≤ cLoU := by
                        by_contra hgt; have ht := Nat.blt_eq.mpr (by omega : cLoU < splitUVal); rw [hc2] at ht; cases ht
                      have hlo1 : (match Nat.ble cLoU splitUVal with | true => splitUVal | false => cLoU) = cLoU := by
                        cases h' : Nat.ble cLoU splitUVal with
                        | false => rfl
                        | true => have hle2 := Nat.ble_eq.mp h'; exact (show splitUVal = cLoU by omega)
                      cases hc1 : Nat.blt splitUVal z1u with
                      | true =>
                        rw [hc1, hlo1] at hchk; dsimp only at hchk
                        exact case1_ok cLoU z1u _ w idx ws hcLoU_le hzx1 hchk
                      | false =>
                        rw [hc1] at hchk; dsimp only at hchk
                        exact case1_ok cLoU z1u _ w idx ws hcLoU_le hzx1 hchk

/-! ### Soundness Proofs for Fast O(N) 2-Pointer Transition Verifier (`plzCheckTransFast`) -/

private theorem plzToOk_ne_fail {b : Bool} (h : plzToOk b ≠ .fail) : b = true := by
  cases b <;> simp [plzToOk] at h ⊢

private theorem plzToOk_ne_emp {b : Bool} (h : plzToOk b = .emp) : False := by
  cases b <;> simp [plzToOk] at h

private theorem plzListNatLe_mono : ∀ (ya yr : List Nat),
    plzListNatLe ya yr = true → checkListNatPLZMono 0 ya yr = true
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    unfold plzListNatLe at h
    cases hab : Nat.ble a b with
    | false => rw [hab] at h; cases h
    | true =>
      rw [hab] at h
      have hle : a ≤ b := Nat.ble_eq.mp hab
      have h64 : Nat.ble (Nat.add (Nat.mul 64 a) 0) (Nat.mul 64 b) = true :=
        Nat.ble_eq.mpr (by simp only [Nat.add_eq, Nat.mul_eq]; omega)
      unfold checkListNatPLZMono; rw [h64]
      exact plzListNatLe_mono as bs h
  | [], _ :: _, h => by simp [plzListNatLe] at h
  | _ :: _, [], h => by simp [plzListNatLe] at h

private theorem plzActiveLoBin_eq (p n : Nat) : plzActiveLoBin p n = activePsi7Lo p n := by
  have hT : ∀ {a b}, Nat.ble a b = true → a ≤ b := fun h => Nat.ble_eq.mp h
  have hF : ∀ {a b}, Nat.ble a b = false → b < a := fun {a b} h => by
    have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    omega
  have hbleF : ∀ {a b}, b < a → Nat.ble a b = false := fun {a b} h => by
    cases hb : Nat.ble a b with | false => rfl | true => have := hT hb; omega
  unfold plzActiveLoBin activePsi7Lo
  cases h0 : Nat.ble n (Nat.add p 11792) with
  | true =>
    have h0' := hT h0; simp only [Nat.add_eq] at h0'
    cases h2 : Nat.ble (Nat.add 11792 n) p with
    | false =>
      have h2' := hF h2; simp only [Nat.add_eq] at h2'
      rw [hbleF (by simp only [Nat.add_eq]; omega), hbleF (by simp only [Nat.add_eq]; omega)]
    | true =>
      have h2' := hT h2; simp only [Nat.add_eq] at h2'
      cases h3 : Nat.ble (Nat.add 37856 n) p with
      | false =>
        have h3' := hF h3; simp only [Nat.add_eq] at h3'
        rw [hbleF (by simp only [Nat.add_eq]; omega)]
      | true =>
        cases h4 : Nat.ble (Nat.add 75392 n) p <;> rfl
  | false =>
    have h0' := hF h0; simp only [Nat.add_eq] at h0'
    rw [hbleF (by simp only [Nat.add_eq]; omega), hbleF (by simp only [Nat.add_eq]; omega),
        hbleF (by simp only [Nat.add_eq]; omega)]
    cases h5 : Nat.ble n (Nat.add p 37856) with
    | true => rfl
    | false => cases h6 : Nat.ble n (Nat.add p 75392) <;> rfl

private theorem plzActiveHiBin_eq (p n : Nat) : plzActiveHiBin p n = activePsi7Hi p n := by
  have hT : ∀ {a b}, Nat.ble a b = true → a ≤ b := fun h => Nat.ble_eq.mp h
  have hF : ∀ {a b}, Nat.ble a b = false → b < a := fun {a b} h => by
    have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    omega
  have hbleF : ∀ {a b}, b < a → Nat.ble a b = false := fun {a b} h => by
    cases hb : Nat.ble a b with | false => rfl | true => have := hT hb; omega
  unfold plzActiveHiBin activePsi7Hi
  cases h0 : Nat.ble p (Nat.add 11792 n) with
  | true =>
    have h0' := hT h0; simp only [Nat.add_eq] at h0'
    cases h2 : Nat.ble (Nat.add p 11792) n with
    | false =>
      have h2' := hF h2; simp only [Nat.add_eq] at h2'
      rw [hbleF (by simp only [Nat.add_eq]; omega), hbleF (by simp only [Nat.add_eq]; omega)]
    | true =>
      have h2' := hT h2; simp only [Nat.add_eq] at h2'
      cases h3 : Nat.ble (Nat.add p 37856) n with
      | false =>
        have h3' := hF h3; simp only [Nat.add_eq] at h3'
        rw [hbleF (by simp only [Nat.add_eq]; omega)]
      | true =>
        cases h4 : Nat.ble (Nat.add p 75392) n <;> rfl
  | false =>
    have h0' := hF h0; simp only [Nat.add_eq] at h0'
    rw [hbleF (by simp only [Nat.add_eq]; omega), hbleF (by simp only [Nat.add_eq]; omega),
        hbleF (by simp only [Nat.add_eq]; omega)]
    cases h5 : Nat.ble p (Nat.add 37856 n) with
    | true => rfl
    | false => cases h6 : Nat.ble p (Nat.add 75392 n) <;> rfl

-- Helper: cast Nat.ble a b = true to (a : ℝ) ≤ (b : ℝ), and false to (b : ℝ) < (a : ℝ)
private theorem ble_true_R {a b : Nat} (h : Nat.ble a b = true) : (a : ℝ) ≤ (b : ℝ) := by
  exact_mod_cast Nat.ble_eq.mp h

private theorem ble_false_R {a b : Nat} (h : Nat.ble a b = false) : (b : ℝ) < (a : ℝ) := by
  have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
  exact_mod_cast (show b < a by omega)

private theorem ble_false_lt {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
  omega

private theorem plzEmp3_065_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hok : plzEmp3_065 x0u z1p z1n aL dL bLp bLn = true) : False := by
  rcases h with ⟨hx0, _, _, _, _, hz1, hl, _⟩
  simp only [Nat.cast_zero, sub_zero] at hx0
  unfold plzEmp3_065 at hok
  cases h1 : Nat.ble aL dL with
  | true => rw [h1] at hok; cases hok
  | false =>
    rw [h1] at hok
    cases h2 : Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.sub aL dL) x0u) bLp) (Nat.mul dL z1n))
                       (Nat.add bLn (Nat.mul dL z1p)) with
    | true => rw [h2] at hok; cases hok
    | false =>
      have hlt : dL < aL := ble_false_lt h1
      have hsub : ((Nat.sub aL dL : Nat) : ℝ) = (aL : ℝ) - (dL : ℝ) := sub_cast_of_ble (Nat.ble_eq.mpr hlt.le)
      have h2R := ble_false_R h2
      simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at hsub h2R; rw [hsub] at h2R
      have hdL0 : (0 : ℝ) ≤ (dL : ℝ) := Nat.cast_nonneg _
      have hda0 : (0 : ℝ) < (aL : ℝ) - (dL : ℝ) := by have h' : (dL : ℝ) < (aL : ℝ) := (by exact_mod_cast hlt); linarith
      nlinarith

private theorem plzEmp3_047_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hok : plzEmp3_047 x0u cLoP cLoN aU dU bUp bUn = true) : False := by
  rcases h with ⟨hx0, _, _, _, hcLo, _, _, hu⟩
  simp only [Nat.cast_zero, sub_zero] at hx0
  unfold plzEmp3_047 at hok
  cases h1 : Nat.ble dU aU with
  | true => rw [h1] at hok; cases hok
  | false =>
    rw [h1] at hok
    cases h2 : Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.sub dU aU) x0u) (Nat.mul dU cLoP)) bUn)
                       (Nat.add (Nat.mul dU cLoN) bUp) with
    | true => rw [h2] at hok; cases hok
    | false =>
      have hlt : aU < dU := ble_false_lt h1
      have hsub : ((Nat.sub dU aU : Nat) : ℝ) = (dU : ℝ) - (aU : ℝ) := sub_cast_of_ble (Nat.ble_eq.mpr hlt.le)
      have h2R := ble_false_R h2
      simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at hsub h2R; rw [hsub] at h2R
      have hdU0 : (0 : ℝ) ≤ (dU : ℝ) := Nat.cast_nonneg _
      have hda0 : (0 : ℝ) < (dU : ℝ) - (aU : ℝ) := by
        have : (aU : ℝ) < (dU : ℝ) := by exact_mod_cast hlt
        linarith
      nlinarith

private theorem plzEmp3_265_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hok : plzEmp3_265 y0u z1p z1n aL dL bLp bLn = true) : False := by
  rcases h with ⟨_, _, hy0, _, _, hz1, hl, _⟩
  simp only [Nat.cast_zero, sub_zero] at hy0
  unfold plzEmp3_265 at hok
  cases h1 : Nat.ble aL dL with
  | true => rw [h1] at hok; cases hok
  | false =>
    rw [h1] at hok
    cases h2 : Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.sub aL dL) y0u) bLp) (Nat.mul aL z1n))
                       (Nat.add bLn (Nat.mul aL z1p)) with
    | true => rw [h2] at hok; cases hok
    | false =>
      have hlt : dL < aL := ble_false_lt h1
      have hsub : ((Nat.sub aL dL : Nat) : ℝ) = (aL : ℝ) - (dL : ℝ) := sub_cast_of_ble (Nat.ble_eq.mpr hlt.le)
      have h2R := ble_false_R h2
      simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at hsub h2R; rw [hsub] at h2R
      have haL0 : (0 : ℝ) ≤ (aL : ℝ) := Nat.cast_nonneg _
      have hda0 : (0 : ℝ) < (aL : ℝ) - (dL : ℝ) := by
        have : (dL : ℝ) < (aL : ℝ) := by exact_mod_cast hlt
        linarith
      nlinarith

private theorem plzEmp3_247_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hok : plzEmp3_247 y0u cLoP cLoN aU dU bUp bUn = true) : False := by
  rcases h with ⟨_, _, hy0, _, hcLo, _, _, hu⟩
  simp only [Nat.cast_zero, sub_zero] at hy0
  unfold plzEmp3_247 at hok
  cases h1 : Nat.ble dU aU with
  | true => rw [h1] at hok; cases hok
  | false =>
    rw [h1] at hok
    cases h2 : Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.sub dU aU) y0u) (Nat.mul aU cLoP)) bUn)
                       (Nat.add (Nat.mul aU cLoN) bUp) with
    | true => rw [h2] at hok; cases hok
    | false =>
      have hlt : aU < dU := ble_false_lt h1
      have hsub : ((Nat.sub dU aU : Nat) : ℝ) = (dU : ℝ) - (aU : ℝ) := sub_cast_of_ble (Nat.ble_eq.mpr hlt.le)
      have h2R := ble_false_R h2
      simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at hsub h2R; rw [hsub] at h2R
      have haU0 : (0 : ℝ) ≤ (aU : ℝ) := Nat.cast_nonneg _
      have hda0 : (0 : ℝ) < (dU : ℝ) - (aU : ℝ) := by
        have : (aU : ℝ) < (dU : ℝ) := by exact_mod_cast hlt
        linarith
      nlinarith

private theorem plzCheckEmpHot_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn tag : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hok : plzCheckEmpHot x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn tag = true) : False := by
  unfold plzCheckEmpHot at hok
  cases h1 : Nat.beq tag 167 <;> rw [h1] at hok
  · cases h2 : Nat.beq tag 181 <;> rw [h2] at hok
    · cases h3 : Nat.beq tag 295 <;> rw [h3] at hok
      · cases h4 : Nat.beq tag 309 <;> rw [h4] at hok
        · exact checkEmptyTag8_sound h hok
        · exact plzEmp3_265_sound h hok
      · exact plzEmp3_247_sound h hok
    · exact plzEmp3_065_sound h hok
  · exact plzEmp3_047_sound h hok

-- Fast feasible tag soundness proofs: each closes in a few lines using CellCon8Holds + nlinarith!
private theorem plzTag_4_1_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hne : plzTag_4_1 x1u cLoP cLoN Ap An Bp Bn Cp Cn ≠ .fail) :
    (plzTag_4_1 x1u cLoP cLoN Ap An Bp Bn Cp Cn = .emp → False) ∧
    ((Ap : ℝ) - (An : ℝ)) * X + ((Bp : ℝ) - (Bn : ℝ)) * Y ≤ (Cp : ℝ) - (Cn : ℝ) := by
  rcases h with ⟨_, hx1, _, _, hcLo, _, _, _⟩; simp only [Nat.cast_zero, sub_zero] at hx1
  unfold plzTag_4_1 at hne ⊢
  cases h1 : Nat.ble Bp Bn with
  | false => rw [h1] at hne; exact absurd rfl hne
  | true =>
    simp only [h1] at hne ⊢
    cases h2 : Nat.ble (Nat.add An Bn) (Nat.add Ap Bp) with
    | false => rw [h2] at hne; exact absurd rfl hne
    | true =>
      simp only [h2] at hne ⊢; refine ⟨plzToOk_ne_emp, ?_⟩
      have h3 := ble_true_R (plzToOk_ne_fail hne)
      have hs1 := sub_cast_of_ble h1; have hs2 := sub_cast_of_ble h2
      have hw1 : (0 : ℝ) ≤ (Bn : ℝ) - (Bp : ℝ) := by linarith [ble_true_R h1]
      have hw2 : (0 : ℝ) ≤ ((Ap : ℝ) + (Bp : ℝ)) - ((An : ℝ) + (Bn : ℝ)) := by
        have := ble_true_R h2; simp only [Nat.add_eq, Nat.cast_add] at this; linarith
      simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at hs1 hs2 h3; rw [hs1, hs2] at h3
      nlinarith

private theorem plzTag_1_5_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hne : plzTag_1_5 x1u z1p z1n Ap An Bp Bn Cp Cn ≠ .fail) :
    (plzTag_1_5 x1u z1p z1n Ap An Bp Bn Cp Cn = .emp → False) ∧
    ((Ap : ℝ) - (An : ℝ)) * X + ((Bp : ℝ) - (Bn : ℝ)) * Y ≤ (Cp : ℝ) - (Cn : ℝ) := by
  rcases h with ⟨_, hx1, _, _, _, hz1, _, _⟩; simp only [Nat.cast_zero, sub_zero] at hx1
  unfold plzTag_1_5 at hne ⊢
  cases h1 : Nat.ble Bn Bp with
  | false => rw [h1] at hne; exact absurd rfl hne
  | true =>
    simp only [h1] at hne ⊢
    cases h2 : Nat.ble (Nat.add An Bn) (Nat.add Ap Bp) with
    | false => rw [h2] at hne; exact absurd rfl hne
    | true =>
      simp only [h2] at hne ⊢; refine ⟨plzToOk_ne_emp, ?_⟩
      have h3 := ble_true_R (plzToOk_ne_fail hne)
      have hs1 := sub_cast_of_ble h2; have hs2 := sub_cast_of_ble h1
      have hw1 : (0 : ℝ) ≤ ((Ap : ℝ) + (Bp : ℝ)) - ((An : ℝ) + (Bn : ℝ)) := by
        have := ble_true_R h2; simp only [Nat.add_eq, Nat.cast_add] at this; linarith
      have hw2 : (0 : ℝ) ≤ (Bp : ℝ) - (Bn : ℝ) := by linarith [ble_true_R h1]
      simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at hs1 hs2 h3; rw [hs1, hs2] at h3
      nlinarith

private theorem plzTag_0_4_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hne : plzTag_0_4 x0u cLoP cLoN Ap An Bp Bn Cp Cn ≠ .fail) :
    (plzTag_0_4 x0u cLoP cLoN Ap An Bp Bn Cp Cn = .emp → False) ∧
    ((Ap : ℝ) - (An : ℝ)) * X + ((Bp : ℝ) - (Bn : ℝ)) * Y ≤ (Cp : ℝ) - (Cn : ℝ) := by
  rcases h with ⟨hx0, _, _, _, hcLo, _, _, _⟩; simp only [Nat.cast_zero, sub_zero] at hx0
  unfold plzTag_0_4 at hne ⊢
  cases h1 : Nat.ble Bp Bn with
  | false => rw [h1] at hne; exact absurd rfl hne
  | true =>
    simp only [h1] at hne ⊢
    cases h2 : Nat.ble (Nat.add Ap Bp) (Nat.add An Bn) with
    | false => rw [h2] at hne; exact absurd rfl hne
    | true =>
      simp only [h2] at hne ⊢; refine ⟨plzToOk_ne_emp, ?_⟩
      have h3 := ble_true_R (plzToOk_ne_fail hne)
      have hs1 := sub_cast_of_ble h2; have hs2 := sub_cast_of_ble h1
      have hw1 : (0 : ℝ) ≤ ((An : ℝ) + (Bn : ℝ)) - ((Ap : ℝ) + (Bp : ℝ)) := by
        have := ble_true_R h2; simp only [Nat.add_eq, Nat.cast_add] at this; linarith
      have hw2 : (0 : ℝ) ≤ (Bn : ℝ) - (Bp : ℝ) := by linarith [ble_true_R h1]
      simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at hs1 hs2 h3; rw [hs1, hs2] at h3
      nlinarith

private theorem plzTag_6_3_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hne : plzTag_6_3 y1u aL dL bLp bLn Ap An Bp Bn Cp Cn ≠ .fail) :
    (plzTag_6_3 y1u aL dL bLp bLn Ap An Bp Bn Cp Cn = .emp → False) ∧
    ((Ap : ℝ) - (An : ℝ)) * X + ((Bp : ℝ) - (Bn : ℝ)) * Y ≤ (Cp : ℝ) - (Cn : ℝ) := by
  rcases h with ⟨_, _, _, hy1, _, _, hl, _⟩; simp only [Nat.cast_zero, sub_zero] at hy1
  unfold plzTag_6_3 at hne ⊢
  cases aL with
  | zero => exact absurd rfl hne
  | succ aL' =>
    have haL_pos : (0 : ℝ) < ((Nat.succ aL' : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    cases h1 : Nat.ble An Ap with
    | false => rw [h1] at hne; exact absurd rfl hne
    | true =>
      simp only [h1] at hne ⊢
      cases h2 : Nat.ble (Nat.add (Nat.mul An dL) (Nat.mul Bn (Nat.succ aL'))) (Nat.add (Nat.mul Ap dL) (Nat.mul Bp (Nat.succ aL'))) with
      | false => rw [h2] at hne; exact absurd rfl hne
      | true =>
        simp only [h2] at hne ⊢; refine ⟨plzToOk_ne_emp, ?_⟩
        have h3 := ble_true_R (plzToOk_ne_fail hne)
        have hs1 := sub_cast_of_ble h1; have hs2 := sub_cast_of_ble h2
        have hw1 : (0 : ℝ) ≤ (Ap : ℝ) - (An : ℝ) := by linarith [ble_true_R h1]
        have hw2 : (0 : ℝ) ≤ ((Ap : ℝ) * (dL : ℝ) + (Bp : ℝ) * ((Nat.succ aL' : Nat) : ℝ)) -
            ((An : ℝ) * (dL : ℝ) + (Bn : ℝ) * ((Nat.succ aL' : Nat) : ℝ)) := by
          have := ble_true_R h2; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at this; linarith
        simp only [Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hs1 hs2 h3; rw [hs1, hs2] at h3; simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at *
        nlinarith

private theorem plzTag_4_3_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hne : plzTag_4_3 y1u cLoP cLoN Ap An Bp Bn Cp Cn ≠ .fail) :
    (plzTag_4_3 y1u cLoP cLoN Ap An Bp Bn Cp Cn = .emp → False) ∧
    ((Ap : ℝ) - (An : ℝ)) * X + ((Bp : ℝ) - (Bn : ℝ)) * Y ≤ (Cp : ℝ) - (Cn : ℝ) := by
  rcases h with ⟨_, _, _, hy1, hcLo, _, _, _⟩; simp only [Nat.cast_zero, sub_zero] at hy1
  unfold plzTag_4_3 at hne ⊢
  cases h1 : Nat.ble An Ap with
  | false => rw [h1] at hne; exact absurd rfl hne
  | true =>
    simp only [h1] at hne ⊢
    cases h2 : Nat.ble (Nat.add An Bn) (Nat.add Ap Bp) with
    | false => rw [h2] at hne; exact absurd rfl hne
    | true =>
      simp only [h2] at hne ⊢; refine ⟨plzToOk_ne_emp, ?_⟩
      have h3 := ble_true_R (plzToOk_ne_fail hne)
      have hs1 := sub_cast_of_ble h1; have hs2 := sub_cast_of_ble h2
      have hw1 : (0 : ℝ) ≤ (Ap : ℝ) - (An : ℝ) := by linarith [ble_true_R h1]
      have hw2 : (0 : ℝ) ≤ ((Ap : ℝ) + (Bp : ℝ)) - ((An : ℝ) + (Bn : ℝ)) := by
        have := ble_true_R h2; simp only [Nat.add_eq, Nat.cast_add] at this; linarith
      simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at hs1 hs2 h3; rw [hs1, hs2] at h3
      nlinarith

private theorem plzTag_3_0_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hne : plzTag_3_0 x0u y1u Ap An Bp Bn Cp Cn ≠ .fail) :
    (plzTag_3_0 x0u y1u Ap An Bp Bn Cp Cn = .emp → False) ∧
    ((Ap : ℝ) - (An : ℝ)) * X + ((Bp : ℝ) - (Bn : ℝ)) * Y ≤ (Cp : ℝ) - (Cn : ℝ) := by
  rcases h with ⟨hx0, _, _, hy1, _, _, _, _⟩; simp only [Nat.cast_zero, sub_zero] at hx0 hy1
  unfold plzTag_3_0 at hne ⊢
  cases h1 : Nat.ble Bn Bp with
  | false => rw [h1] at hne; exact absurd rfl hne
  | true =>
    simp only [h1] at hne ⊢
    cases h2 : Nat.ble Ap An with
    | false => rw [h2] at hne; exact absurd rfl hne
    | true =>
      simp only [h2] at hne ⊢; refine ⟨plzToOk_ne_emp, ?_⟩
      have h3 := ble_true_R (plzToOk_ne_fail hne)
      have hs1 := sub_cast_of_ble h1; have hs2 := sub_cast_of_ble h2
      have hw1 : (0 : ℝ) ≤ (Bp : ℝ) - (Bn : ℝ) := by linarith [ble_true_R h1]
      have hw2 : (0 : ℝ) ≤ (An : ℝ) - (Ap : ℝ) := by linarith [ble_true_R h2]
      simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at hs1 hs2 h3; rw [hs1, hs2] at h3
      nlinarith

private theorem plzTag_7_0_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hne : plzTag_7_0 x0u aU dU bUp bUn Ap An Bp Bn Cp Cn ≠ .fail) :
    (plzTag_7_0 x0u aU dU bUp bUn Ap An Bp Bn Cp Cn = .emp → False) ∧
    ((Ap : ℝ) - (An : ℝ)) * X + ((Bp : ℝ) - (Bn : ℝ)) * Y ≤ (Cp : ℝ) - (Cn : ℝ) := by
  rcases h with ⟨hx0, _, _, _, _, _, _, hu⟩; simp only [Nat.cast_zero, sub_zero] at hx0
  unfold plzTag_7_0 at hne ⊢
  cases dU with
  | zero => exact absurd rfl hne
  | succ dU' =>
    have hdU_pos : (0 : ℝ) < ((Nat.succ dU' : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    cases h1 : Nat.ble Bn Bp with
    | false => rw [h1] at hne; exact absurd rfl hne
    | true =>
      simp only [h1] at hne ⊢
      cases h2 : Nat.ble (Nat.add (Nat.mul Ap (Nat.succ dU')) (Nat.mul Bp aU)) (Nat.add (Nat.mul An (Nat.succ dU')) (Nat.mul Bn aU)) with
      | false => rw [h2] at hne; exact absurd rfl hne
      | true =>
        simp only [h2] at hne ⊢; refine ⟨plzToOk_ne_emp, ?_⟩
        have h3 := ble_true_R (plzToOk_ne_fail hne)
        have hs1 := sub_cast_of_ble h1; have hs2 := sub_cast_of_ble h2
        have hw1 : (0 : ℝ) ≤ (Bp : ℝ) - (Bn : ℝ) := by linarith [ble_true_R h1]
        have hw2 : (0 : ℝ) ≤ ((An : ℝ) * ((Nat.succ dU' : Nat) : ℝ) + (Bn : ℝ) * (aU : ℝ)) -
            ((Ap : ℝ) * ((Nat.succ dU' : Nat) : ℝ) + (Bp : ℝ) * (aU : ℝ)) := by
          have := ble_true_R h2; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at this; linarith
        simp only [Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hs1 hs2 h3; rw [hs1, hs2] at h3; simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at *
        nlinarith

private theorem plzTag_0_6_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hne : plzTag_0_6 x0u aL dL bLp bLn Ap An Bp Bn Cp Cn ≠ .fail) :
    (plzTag_0_6 x0u aL dL bLp bLn Ap An Bp Bn Cp Cn = .emp → False) ∧
    ((Ap : ℝ) - (An : ℝ)) * X + ((Bp : ℝ) - (Bn : ℝ)) * Y ≤ (Cp : ℝ) - (Cn : ℝ) := by
  rcases h with ⟨hx0, _, _, _, _, _, hl, _⟩; simp only [Nat.cast_zero, sub_zero] at hx0
  unfold plzTag_0_6 at hne ⊢
  cases dL with
  | zero => exact absurd rfl hne
  | succ dL' =>
    have hdL_pos : (0 : ℝ) < ((Nat.succ dL' : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    cases h1 : Nat.ble Bp Bn with
    | false => rw [h1] at hne; exact absurd rfl hne
    | true =>
      simp only [h1] at hne ⊢
      cases h2 : Nat.ble (Nat.add (Nat.mul Ap (Nat.succ dL')) (Nat.mul Bp aL)) (Nat.add (Nat.mul An (Nat.succ dL')) (Nat.mul Bn aL)) with
      | false => rw [h2] at hne; exact absurd rfl hne
      | true =>
        simp only [h2] at hne ⊢; refine ⟨plzToOk_ne_emp, ?_⟩
        have h3 := ble_true_R (plzToOk_ne_fail hne)
        have hs1 := sub_cast_of_ble h2; have hs2 := sub_cast_of_ble h1
        have hw1 : (0 : ℝ) ≤ ((An : ℝ) * ((Nat.succ dL' : Nat) : ℝ) + (Bn : ℝ) * (aL : ℝ)) -
            ((Ap : ℝ) * ((Nat.succ dL' : Nat) : ℝ) + (Bp : ℝ) * (aL : ℝ)) := by
          have := ble_true_R h2; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at this; linarith
        have hw2 : (0 : ℝ) ≤ (Bn : ℝ) - (Bp : ℝ) := by linarith [ble_true_R h1]
        simp only [Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hs1 hs2 h3; rw [hs1, hs2] at h3; simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at *
        nlinarith

private theorem plzTag_6_1_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hne : plzTag_6_1 x1u aL dL bLp bLn Ap An Bp Bn Cp Cn ≠ .fail) :
    (plzTag_6_1 x1u aL dL bLp bLn Ap An Bp Bn Cp Cn = .emp → False) ∧
    ((Ap : ℝ) - (An : ℝ)) * X + ((Bp : ℝ) - (Bn : ℝ)) * Y ≤ (Cp : ℝ) - (Cn : ℝ) := by
  rcases h with ⟨_, hx1, _, _, _, _, hl, _⟩; simp only [Nat.cast_zero, sub_zero] at hx1
  unfold plzTag_6_1 at hne ⊢
  cases dL with
  | zero => exact absurd rfl hne
  | succ dL' =>
    have hdL_pos : (0 : ℝ) < ((Nat.succ dL' : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    cases h1 : Nat.ble Bp Bn with
    | false => rw [h1] at hne; exact absurd rfl hne
    | true =>
      simp only [h1] at hne ⊢
      cases h2 : Nat.ble (Nat.add (Nat.mul An (Nat.succ dL')) (Nat.mul Bn aL)) (Nat.add (Nat.mul Ap (Nat.succ dL')) (Nat.mul Bp aL)) with
      | false => rw [h2] at hne; exact absurd rfl hne
      | true =>
        simp only [h2] at hne ⊢; refine ⟨plzToOk_ne_emp, ?_⟩
        have h3 := ble_true_R (plzToOk_ne_fail hne)
        have hs1 := sub_cast_of_ble h1; have hs2 := sub_cast_of_ble h2
        have hw1 : (0 : ℝ) ≤ (Bn : ℝ) - (Bp : ℝ) := by linarith [ble_true_R h1]
        have hw2 : (0 : ℝ) ≤ ((Ap : ℝ) * ((Nat.succ dL' : Nat) : ℝ) + (Bp : ℝ) * (aL : ℝ)) -
            ((An : ℝ) * ((Nat.succ dL' : Nat) : ℝ) + (Bn : ℝ) * (aL : ℝ)) := by
          have := ble_true_R h2; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at this; linarith
        simp only [Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hs1 hs2 h3; rw [hs1, hs2] at h3; simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at *
        nlinarith

private theorem plzTag_5_2_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hne : plzTag_5_2 y0u z1p z1n Ap An Bp Bn Cp Cn ≠ .fail) :
    (plzTag_5_2 y0u z1p z1n Ap An Bp Bn Cp Cn = .emp → False) ∧
    ((Ap : ℝ) - (An : ℝ)) * X + ((Bp : ℝ) - (Bn : ℝ)) * Y ≤ (Cp : ℝ) - (Cn : ℝ) := by
  rcases h with ⟨_, _, hy0, _, _, hz1, _, _⟩; simp only [Nat.cast_zero, sub_zero] at hy0
  unfold plzTag_5_2 at hne ⊢
  cases h1 : Nat.ble Ap An with
  | false => rw [h1] at hne; exact absurd rfl hne
  | true =>
    simp only [h1] at hne ⊢
    cases h2 : Nat.ble (Nat.add Ap Bp) (Nat.add An Bn) with
    | false => rw [h2] at hne; exact absurd rfl hne
    | true =>
      simp only [h2] at hne ⊢; refine ⟨plzToOk_ne_emp, ?_⟩
      have h3 := ble_true_R (plzToOk_ne_fail hne)
      have hs1 := sub_cast_of_ble h1; have hs2 := sub_cast_of_ble h2
      have hw1 : (0 : ℝ) ≤ (An : ℝ) - (Ap : ℝ) := by linarith [ble_true_R h1]
      have hw2 : (0 : ℝ) ≤ ((An : ℝ) + (Bn : ℝ)) - ((Ap : ℝ) + (Bp : ℝ)) := by
        have := ble_true_R h2; simp only [Nat.add_eq, Nat.cast_add] at this; linarith
      simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at hs1 hs2 h3; rw [hs1, hs2] at h3
      nlinarith

private theorem plzTag_1_7_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hne : plzTag_1_7 x1u aU dU bUp bUn Ap An Bp Bn Cp Cn ≠ .fail) :
    (plzTag_1_7 x1u aU dU bUp bUn Ap An Bp Bn Cp Cn = .emp → False) ∧
    ((Ap : ℝ) - (An : ℝ)) * X + ((Bp : ℝ) - (Bn : ℝ)) * Y ≤ (Cp : ℝ) - (Cn : ℝ) := by
  rcases h with ⟨_, hx1, _, _, _, _, _, hu⟩; simp only [Nat.cast_zero, sub_zero] at hx1
  unfold plzTag_1_7 at hne ⊢
  cases dU with
  | zero => exact absurd rfl hne
  | succ dU' =>
    have hdU_pos : (0 : ℝ) < ((Nat.succ dU' : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    cases h1 : Nat.ble Bn Bp with
    | false => rw [h1] at hne; exact absurd rfl hne
    | true =>
      simp only [h1] at hne ⊢
      cases h2 : Nat.ble (Nat.add (Nat.mul An (Nat.succ dU')) (Nat.mul Bn aU)) (Nat.add (Nat.mul Ap (Nat.succ dU')) (Nat.mul Bp aU)) with
      | false => rw [h2] at hne; exact absurd rfl hne
      | true =>
        simp only [h2] at hne ⊢; refine ⟨plzToOk_ne_emp, ?_⟩
        have h3 := ble_true_R (plzToOk_ne_fail hne)
        have hs1 := sub_cast_of_ble h2; have hs2 := sub_cast_of_ble h1
        have hw1 : (0 : ℝ) ≤ ((Ap : ℝ) * ((Nat.succ dU' : Nat) : ℝ) + (Bp : ℝ) * (aU : ℝ)) -
            ((An : ℝ) * ((Nat.succ dU' : Nat) : ℝ) + (Bn : ℝ) * (aU : ℝ)) := by
          have := ble_true_R h2; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at this; linarith
        have hw2 : (0 : ℝ) ≤ (Bp : ℝ) - (Bn : ℝ) := by linarith [ble_true_R h1]
        simp only [Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hs1 hs2 h3; rw [hs1, hs2] at h3; simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at *
        nlinarith

private theorem plzTag_6_5_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hne : plzTag_6_5 z1p z1n aL dL bLp bLn Ap An Bp Bn Cp Cn ≠ .fail) :
    (plzTag_6_5 z1p z1n aL dL bLp bLn Ap An Bp Bn Cp Cn = .emp → False) ∧
    ((Ap : ℝ) - (An : ℝ)) * X + ((Bp : ℝ) - (Bn : ℝ)) * Y ≤ (Cp : ℝ) - (Cn : ℝ) := by
  rcases h with ⟨_, _, _, _, _, hz1, hl, _⟩
  unfold plzTag_6_5 at hne ⊢
  cases h0 : Nat.ble aL dL with
  | true => rw [h0] at hne; exact absurd rfl hne
  | false =>
    simp only [h0] at hne ⊢
    cases h1 : Nat.ble (Nat.add An Bn) (Nat.add Ap Bp) with
    | false => rw [h1] at hne; exact absurd rfl hne
    | true =>
      simp only [h1] at hne ⊢
      cases h2 : Nat.ble (Nat.add (Nat.mul dL An) (Nat.mul aL Bn)) (Nat.add (Nat.mul dL Ap) (Nat.mul aL Bp)) with
      | false => rw [h2] at hne; exact absurd rfl hne
      | true =>
        simp only [h2] at hne ⊢; refine ⟨plzToOk_ne_emp, ?_⟩
        have hlt : dL < aL := ble_false_lt h0
        have hdet : ((Nat.sub aL dL : Nat) : ℝ) = (aL : ℝ) - (dL : ℝ) := sub_cast_of_ble (Nat.ble_eq.mpr hlt.le)
        have hdet_pos : (0 : ℝ) < (aL : ℝ) - (dL : ℝ) := by
          have : (dL : ℝ) < (aL : ℝ) := by exact_mod_cast hlt
          linarith
        have h3 := ble_true_R (plzToOk_ne_fail hne)
        have hs1 := sub_cast_of_ble h1; have hs2 := sub_cast_of_ble h2
        have hw1 : (0 : ℝ) ≤ ((Ap : ℝ) + (Bp : ℝ)) - ((An : ℝ) + (Bn : ℝ)) := by
          have := ble_true_R h1; simp only [Nat.add_eq, Nat.cast_add] at this; linarith
        have hw2 : (0 : ℝ) ≤ ((dL : ℝ) * (Ap : ℝ) + (aL : ℝ) * (Bp : ℝ)) -
            ((dL : ℝ) * (An : ℝ) + (aL : ℝ) * (Bn : ℝ)) := by
          have := ble_true_R h2; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at this; linarith
        simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at hdet hs1 hs2 h3; rw [hdet, hs1, hs2] at h3
        nlinarith

private theorem plzTag_4_6_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hne : plzTag_4_6 cLoP cLoN aL dL bLp bLn Ap An Bp Bn Cp Cn ≠ .fail) :
    (plzTag_4_6 cLoP cLoN aL dL bLp bLn Ap An Bp Bn Cp Cn = .emp → False) ∧
    ((Ap : ℝ) - (An : ℝ)) * X + ((Bp : ℝ) - (Bn : ℝ)) * Y ≤ (Cp : ℝ) - (Cn : ℝ) := by
  rcases h with ⟨_, _, _, _, hcLo, _, hl, _⟩
  unfold plzTag_4_6 at hne ⊢
  cases h0 : Nat.ble aL dL with
  | true => rw [h0] at hne; exact absurd rfl hne
  | false =>
    simp only [h0] at hne ⊢
    cases h1 : Nat.ble (Nat.add An Bn) (Nat.add Ap Bp) with
    | false => rw [h1] at hne; exact absurd rfl hne
    | true =>
      simp only [h1] at hne ⊢
      cases h2 : Nat.ble (Nat.add (Nat.mul dL Ap) (Nat.mul aL Bp)) (Nat.add (Nat.mul dL An) (Nat.mul aL Bn)) with
      | false => rw [h2] at hne; exact absurd rfl hne
      | true =>
        simp only [h2] at hne ⊢; refine ⟨plzToOk_ne_emp, ?_⟩
        have hlt : dL < aL := ble_false_lt h0
        have hdet : ((Nat.sub aL dL : Nat) : ℝ) = (aL : ℝ) - (dL : ℝ) := sub_cast_of_ble (Nat.ble_eq.mpr hlt.le)
        have hdet_pos : (0 : ℝ) < (aL : ℝ) - (dL : ℝ) := by
          have : (dL : ℝ) < (aL : ℝ) := by exact_mod_cast hlt
          linarith
        have h3 := ble_true_R (plzToOk_ne_fail hne)
        have hs1 := sub_cast_of_ble h2; have hs2 := sub_cast_of_ble h1
        have hw1 : (0 : ℝ) ≤ ((dL : ℝ) * (An : ℝ) + (aL : ℝ) * (Bn : ℝ)) -
            ((dL : ℝ) * (Ap : ℝ) + (aL : ℝ) * (Bp : ℝ)) := by
          have := ble_true_R h2; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at this; linarith
        have hw2 : (0 : ℝ) ≤ ((Ap : ℝ) + (Bp : ℝ)) - ((An : ℝ) + (Bn : ℝ)) := by
          have := ble_true_R h1; simp only [Nat.add_eq, Nat.cast_add] at this; linarith
        simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at hdet hs1 hs2 h3; rw [hdet, hs1, hs2] at h3
        nlinarith

private theorem plzTag_5_0_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hne : plzTag_5_0 x0u z1p z1n Ap An Bp Bn Cp Cn ≠ .fail) :
    (plzTag_5_0 x0u z1p z1n Ap An Bp Bn Cp Cn = .emp → False) ∧
    ((Ap : ℝ) - (An : ℝ)) * X + ((Bp : ℝ) - (Bn : ℝ)) * Y ≤ (Cp : ℝ) - (Cn : ℝ) := by
  rcases h with ⟨hx0, _, _, _, _, hz1, _, _⟩
  simp only [Nat.cast_zero, sub_zero] at hx0
  unfold plzTag_5_0 at hne ⊢
  cases h1 : Nat.ble Bn Bp with
  | false => rw [h1] at hne; exact absurd rfl hne
  | true =>
    simp only [h1] at hne ⊢
    cases h2 : Nat.ble (Nat.add Ap Bp) (Nat.add An Bn) with
    | false => rw [h2] at hne; exact absurd rfl hne
    | true =>
      simp only [h2] at hne ⊢; refine ⟨plzToOk_ne_emp, ?_⟩
      have h3 := ble_true_R (plzToOk_ne_fail hne)
      have hs1 := sub_cast_of_ble h1; have hs2 := sub_cast_of_ble h2
      have hw1 : (0 : ℝ) ≤ (Bp : ℝ) - (Bn : ℝ) := by have := ble_true_R h1; linarith
      have hw2 : (0 : ℝ) ≤ ((An : ℝ) + (Bn : ℝ)) - ((Ap : ℝ) + (Bp : ℝ)) := by
        have := ble_true_R h2; simp only [Nat.add_eq, Nat.cast_add] at this; linarith
      simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at hs1 hs2 h3; rw [hs1, hs2] at h3
      nlinarith

private theorem plzTag_4_7_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hne : plzTag_4_7 cLoP cLoN aU dU bUp bUn Ap An Bp Bn Cp Cn ≠ .fail) :
    (plzTag_4_7 cLoP cLoN aU dU bUp bUn Ap An Bp Bn Cp Cn = .emp → False) ∧
    ((Ap : ℝ) - (An : ℝ)) * X + ((Bp : ℝ) - (Bn : ℝ)) * Y ≤ (Cp : ℝ) - (Cn : ℝ) := by
  rcases h with ⟨_, _, _, _, hcLo, _, _, hu⟩
  unfold plzTag_4_7 at hne ⊢
  cases h0 : Nat.ble dU aU with
  | true => rw [h0] at hne; exact absurd rfl hne
  | false =>
    simp only [h0] at hne ⊢
    cases h1 : Nat.ble (Nat.add An Bn) (Nat.add Ap Bp) with
    | false => rw [h1] at hne; exact absurd rfl hne
    | true =>
      simp only [h1] at hne ⊢
      cases h2 : Nat.ble (Nat.add (Nat.mul dU An) (Nat.mul aU Bn)) (Nat.add (Nat.mul dU Ap) (Nat.mul aU Bp)) with
      | false => rw [h2] at hne; exact absurd rfl hne
      | true =>
        simp only [h2] at hne ⊢; refine ⟨plzToOk_ne_emp, ?_⟩
        have hlt : aU < dU := ble_false_lt h0
        have hdet : ((Nat.sub dU aU : Nat) : ℝ) = (dU : ℝ) - (aU : ℝ) := sub_cast_of_ble (Nat.ble_eq.mpr hlt.le)
        have hdet_pos : (0 : ℝ) < (dU : ℝ) - (aU : ℝ) := by
          have : (aU : ℝ) < (dU : ℝ) := by exact_mod_cast hlt
          linarith
        have h3 := ble_true_R (plzToOk_ne_fail hne)
        have hs1 := sub_cast_of_ble h2; have hs2 := sub_cast_of_ble h1
        have hw1 : (0 : ℝ) ≤ ((dU : ℝ) * (Ap : ℝ) + (aU : ℝ) * (Bp : ℝ)) -
            ((dU : ℝ) * (An : ℝ) + (aU : ℝ) * (Bn : ℝ)) := by
          have := ble_true_R h2; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at this; linarith
        have hw2 : (0 : ℝ) ≤ ((Ap : ℝ) + (Bp : ℝ)) - ((An : ℝ) + (Bn : ℝ)) := by
          have := ble_true_R h1; simp only [Nat.add_eq, Nat.cast_add] at this; linarith
        simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at hdet hs1 hs2 h3; rw [hdet, hs1, hs2] at h3
        nlinarith

private theorem plzCheckTagCold_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn tag : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hne : plzCheckTagCold x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn tag ≠ .fail) :
    (plzCheckTagCold x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn tag = .emp → False) ∧
    ((Ap : ℝ) - (An : ℝ)) * X + ((Bp : ℝ) - (Bn : ℝ)) * Y ≤ (Cp : ℝ) - (Cn : ℝ) := by
  unfold plzCheckTagCold at hne ⊢
  cases h1 : Nat.beq tag 40 <;> simp only [h1] at hne ⊢
  · cases h2 : Nat.beq tag 15 <;> simp only [h2] at hne ⊢
    · cases h3 : Nat.beq tag 6 <;> simp only [h3] at hne ⊢
      · cases h4 : Nat.beq tag 49 <;> simp only [h4] at hne ⊢
        · cases h5 : Nat.beq tag 51 <;> simp only [h5] at hne ⊢
          · cases h6 : Nat.beq tag 42 <;> simp only [h6] at hne ⊢
            · cases h7 : Nat.beq tag 35 <;> simp only [h7] at hne ⊢
              · cases h8 : Nat.beq tag 39 <;> simp only [h8] at hne ⊢
                · cases h9 : Nat.beq tag 24 <;> simp only [h9] at hne ⊢
                  · cases h10 : Nat.beq tag 53 <;> simp only [h10] at hne ⊢
                    · cases h11 : Nat.beq tag 38 <;> simp only [h11] at hne ⊢
                      · exact checkTag8U_sound h hne
                      · exact plzTag_4_6_sound h hne
                    · exact plzTag_6_5_sound h hne
                  · exact plzTag_3_0_sound h hne
                · exact plzTag_4_7_sound h hne
              · exact plzTag_4_3_sound h hne
            · exact plzTag_5_2_sound h hne
          · exact plzTag_6_3_sound h hne
        · exact plzTag_6_1_sound h hne
      · exact plzTag_0_6_sound h hne
    · exact plzTag_1_7_sound h hne
  · exact plzTag_5_0_sound h hne

private theorem plzCheckTagHot_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn tag : Nat} {X Y : ℝ}
    (h : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn X Y)
    (hne : plzCheckTagHot x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn tag ≠ .fail) :
    (plzCheckTagHot x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp bLn aU dU bUp bUn Ap An Bp Bn Cp Cn tag = .emp → False) ∧
    ((Ap : ℝ) - (An : ℝ)) * X + ((Bp : ℝ) - (Bn : ℝ)) * Y ≤ (Cp : ℝ) - (Cn : ℝ) := by
  unfold plzCheckTagHot at hne ⊢
  cases h1 : Nat.beq tag 33 <;> simp only [h1] at hne ⊢
  · cases h2 : Nat.beq tag 13 <;> simp only [h2] at hne ⊢
    · cases h3 : Nat.beq tag 4 <;> simp only [h3] at hne ⊢
      · cases h4 : Nat.beq tag 56 <;> simp only [h4] at hne ⊢
        · exact plzCheckTagCold_sound h hne
        · exact plzTag_7_0_sound h hne
      · exact plzTag_0_4_sound h hne
    · exact plzTag_1_5_sound h hne
  · exact plzTag_4_1_sound h hne

private theorem plzPsi7Step_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 l tag : Nat} {X Y : ℝ}
    (hcon : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' X Y)
    (hne : plzPsi7Step x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
      baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 l tag ≠ .fail) :
    (plzPsi7Step x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
      baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 l tag = .emp → False) ∧
    (((Nat.add (Nat.mul (psi7Slope l) ldxdy) baseAp : Nat) : ℝ) - (An : ℝ)) * X +
      ((Bp : ℝ) - ((Nat.add (Nat.mul (psi7Slope l) ldxdy) baseBn : Nat) : ℝ)) * Y ≤
    ((Nat.add baseCp (Nat.mul (psi7Slope l) shN_ldxdy) : Nat) : ℝ) -
      ((Nat.add baseCn (Nat.add (Nat.mul (psi7Slope l) shP_ldxdy) (Nat.mul (psi7Q16 l) ldxdy64)) : Nat) : ℝ) := by
  cases l with
  | zero =>
    unfold plzPsi7Step at hne ⊢
    have ⟨hemp, hlin⟩ := plzCheckTagHot_sound hcon hne
    refine ⟨hemp, ?_⟩
    simpa [psi7Slope, psi7Q16, Nat.add_eq, Nat.mul_eq] using hlin
  | succ l' =>
    unfold plzPsi7Step at hne ⊢
    exact plzCheckTagHot_sound hcon hne

private theorem plzPsi7CPS_cont {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 : Nat}
    {k : Nat → Nat → List Nat → Bool} :
    ∀ n l w idx ws,
      plzPsi7CPS x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 k n l w idx ws = true →
      ∃ w' idx' ws', k w' idx' ws' = true := by
  intro n; induction n with
  | zero => intro _ w idx ws h; exact ⟨w, idx, ws, h⟩
  | succ r ih =>
    intro l w idx ws h
    unfold plzPsi7CPS at h
    cases idx with
    | zero =>
      cases ws with
      | nil =>
        dsimp only at h
        cases hr : plzPsi7Step x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
          baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 l 0 with
        | fail => rw [hr] at h; cases h
        | emp => rw [hr] at h; exact ⟨0, 0, [], h⟩
        | ok => rw [hr] at h; exact ih (Nat.add l 1) 0 0 [] h
      | cons w0 rest =>
        dsimp only at h
        cases hr : plzPsi7Step x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
          baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 l (Nat.mod w0 1024) with
        | fail => rw [hr] at h; cases h
        | emp => rw [hr] at h; exact ⟨Nat.div w0 1024, 5, rest, h⟩
        | ok => rw [hr] at h; exact ih (Nat.add l 1) (Nat.div w0 1024) 5 rest h
    | succ r' =>
      dsimp only at h
      cases hr : plzPsi7Step x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 l (Nat.mod w 1024) with
      | fail => rw [hr] at h; cases h
      | emp => rw [hr] at h; exact ⟨Nat.div w 1024, r', ws, h⟩
      | ok => rw [hr] at h; exact ih (Nat.add l 1) (Nat.div w 1024) r' ws h

private theorem plzPsi7CPS_sound {x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 : Nat}
    {k : Nat → Nat → List Nat → Bool} {X Y : ℝ}
    (hcon : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' X Y) :
    ∀ n l w idx ws,
      plzPsi7CPS x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 k n l w idx ws = true →
      ∀ j, l ≤ j → j < l + n →
        (((Nat.add (Nat.mul (psi7Slope j) ldxdy) baseAp : Nat) : ℝ) - (An : ℝ)) * X +
          ((Bp : ℝ) - ((Nat.add (Nat.mul (psi7Slope j) ldxdy) baseBn : Nat) : ℝ)) * Y ≤
        ((Nat.add baseCp (Nat.mul (psi7Slope j) shN_ldxdy) : Nat) : ℝ) -
          ((Nat.add baseCn (Nat.add (Nat.mul (psi7Slope j) shP_ldxdy) (Nat.mul (psi7Q16 j) ldxdy64)) : Nat) : ℝ) := by
  intro n; induction n with
  | zero => intro l _ _ _ _ j hj1 hj2; omega
  | succ r ih =>
    intro l w idx ws h j hj1 hj2
    unfold plzPsi7CPS at h
    have hstep : ∀ tag (w1 idx1 : Nat) (ws1 : List Nat),
        (match plzPsi7Step x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
            baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 l tag with
          | .fail => false
          | .emp => k w1 idx1 ws1
          | .ok => plzPsi7CPS x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
              baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 k r (Nat.add l 1) w1 idx1 ws1) = true →
        (((Nat.add (Nat.mul (psi7Slope j) ldxdy) baseAp : Nat) : ℝ) - (An : ℝ)) * X +
          ((Bp : ℝ) - ((Nat.add (Nat.mul (psi7Slope j) ldxdy) baseBn : Nat) : ℝ)) * Y ≤
        ((Nat.add baseCp (Nat.mul (psi7Slope j) shN_ldxdy) : Nat) : ℝ) -
          ((Nat.add baseCn (Nat.add (Nat.mul (psi7Slope j) shP_ldxdy) (Nat.mul (psi7Q16 j) ldxdy64)) : Nat) : ℝ) := by
      intro tag w1 idx1 ws1 hm
      cases hres : plzPsi7Step x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
          baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 l tag with
      | fail => rw [hres] at hm; cases hm
      | emp =>
        have hne : plzPsi7Step x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
            baseAp An Bp baseBn baseCp baseCn ldxdy shN_ldxdy shP_ldxdy ldxdy64 l tag ≠ .fail := by
          rw [hres]; intro hf; cases hf
        exact False.elim ((plzPsi7Step_sound hcon hne).1 hres)
      | ok =>
        rw [hres] at hm
        by_cases hjl : j = l
        · subst hjl; exact (plzPsi7Step_sound hcon (by rw [hres]; intro hf; cases hf)).2
        · exact ih (Nat.add l 1) w1 idx1 ws1 hm j (by simp [Nat.add_eq]; omega) (by simp [Nat.add_eq]; omega)
    cases idx with
    | zero =>
      cases ws with
      | nil => exact hstep 0 0 0 [] h
      | cons w0 rest => exact hstep (Nat.mod w0 1024) (Nat.div w0 1024) 5 rest h
    | succ r' => exact hstep (Nat.mod w 1024) (Nat.div w 1024) r' ws h

private theorem plzCheckCellFeasCPS_cont {x0u x1u dx c1x c2x cpX cnX y0u y1u dy yBp yBn yCp yCn
    cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row : Nat} {usePsi : Bool}
    {k : Nat → Nat → List Nat → Bool} {tag0 w1 idx1 : Nat} {ws1 : List Nat}
    (h : plzCheckCellFeasCPS x0u x1u dx c1x c2x cpX cnX y0u y1u dy yBp yBn yCp yCn
      cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
      shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi k tag0 w1 idx1 ws1 = true) :
    ∃ w' idx' ws', k w' idx' ws' = true := by
  unfold plzCheckCellFeasCPS at h; dsimp only at h
  cases usePsi with
  | false =>
    dsimp only at h
    cases hres : plzCheckTagHot x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' _ _ _ _ _ _ tag0 with
    | fail => rw [hres] at h; cases h
    | emp => rw [hres] at h; exact ⟨w1, idx1, ws1, h⟩
    | ok => rw [hres] at h; exact ⟨w1, idx1, ws1, h⟩
  | true =>
    dsimp only at h
    cases hres : plzPsi7Step x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' _ _ _ _ _ _ _ _ _ _ _ tag0 with
    | fail => rw [hres] at h; cases h
    | emp => rw [hres] at h; exact ⟨w1, idx1, ws1, h⟩
    | ok =>
      rw [hres] at h; dsimp only at h
      cases hle : Nat.ble _ _ with
      | false => rw [hle] at h; exact ⟨w1, idx1, ws1, h⟩
      | true =>
        rw [hle] at h; dsimp only at h
        cases hsub : Nat.sub _ _ with
        | zero => rw [hsub] at h; exact ⟨w1, idx1, ws1, h⟩
        | succ n' => rw [hsub] at h; exact plzPsi7CPS_cont _ _ _ _ _ h

private theorem plzCheckCellEntryCPS_cont {x0u x1u dx c1x c2x cpX cnX y0u y1u dy yBp yBn yCp yCn
    cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row : Nat} {usePsi : Bool}
    {k : Nat → Nat → List Nat → Bool} {w idx : Nat} {ws : List Nat}
    (h : plzCheckCellEntryCPS x0u x1u dx c1x c2x cpX cnX y0u y1u dy yBp yBn yCp yCn
      cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
      shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi k w idx ws = true) :
    ∃ w' idx' ws', k w' idx' ws' = true := by
  unfold plzCheckCellEntryCPS at h
  cases idx with
  | zero =>
    cases ws with
    | nil => exact plzCheckCellFeasCPS_cont h
    | cons w0 rest =>
      dsimp only at h
      cases hb : Nat.ble 64 (Nat.mod w0 1024) <;> rw [hb] at h
      · exact plzCheckCellFeasCPS_cont h
      · cases he : plzCheckEmpHot x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' (Nat.mod w0 1024) <;> rw [he] at h
        · cases h
        · exact ⟨Nat.div w0 1024, 5, rest, h⟩
  | succ r =>
    dsimp only at h
    cases hb : Nat.ble 64 (Nat.mod w 1024) <;> rw [hb] at h
    · exact plzCheckCellFeasCPS_cont h
    · cases he : plzCheckEmpHot x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' (Nat.mod w 1024) <;> rw [he] at h
      · cases h
      · exact ⟨Nat.div w 1024, r, ws, h⟩

private theorem plzCheckCellFeasCPS_sound
    {x0u x1u dx c1x c2x cpX cnX yc0u dycp dycn y0u y1u dy yn0u dynp dynn yBp yBn yCp yCn
     cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
     shP shN lamNp lamNn mPos mNeg lamD cAddP cAddN : Nat}
    {usePsi : Bool} {k : Nat → Nat → List Nat → Bool} {tag0 w1 idx1 : Nat} {ws1 : List Nat} {X' Y' : ℝ}
    (hcon : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' X' Y')
    (hdx : 0 < dx) (hdy : 0 < dy) (hlamD : 0 < lamD)
    (hc12 : (c1x : ℝ) - (c2x : ℝ) = -(64 * (lamD : ℝ) * ((dycp : ℝ) - (dycn : ℝ))))
    (hcpn : (cpX : ℝ) - (cnX : ℝ) = 64 * (lamD : ℝ) * ((yc0u : ℝ) * (dx : ℝ) - ((dycp : ℝ) - (dycn : ℝ)) * (x0u : ℝ)))
    (hyB : (yBp : ℝ) - (yBn : ℝ) = 64 * (lamD : ℝ) * ((dynp : ℝ) - (dynn : ℝ)))
    (hyC : (yCp : ℝ) - (yCn : ℝ) = 64 * (lamD : ℝ) * (((dynp : ℝ) - (dynn : ℝ)) * (y0u : ℝ) - (yn0u : ℝ) * (dy : ℝ)))
    (hchk : plzCheckCellFeasCPS x0u x1u dx c1x c2x cpX cnX y0u y1u dy yBp yBn yCp yCn
      cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
      shP shN (Nat.add (Nat.mul 64 lamNp) (Nat.mul mNeg lamD))
      (Nat.add (Nat.mul 64 lamNn) (Nat.mul mPos lamD))
      lamD cAddP cAddN
      (plzActiveLoBin (Nat.add shP z1n) (Nat.add shN z1p))
      (plzActiveHiBin (Nat.add shP cLoN) (Nat.add shN cLoP))
      usePsi k tag0 w1 idx1 ws1 = true) :
    let x := (X' - (BIAS : ℝ)) / (D16 : ℝ); let y := (Y' - (BIAS : ℝ)) / (D16 : ℝ)
    (if usePsi then psiHatR (((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + x - y) else 0) +
    (((lamNp : ℝ) - (lamNn : ℝ)) / (lamD : ℝ)) * (y - x) +
    (((mNeg : ℝ) - (mPos : ℝ)) / 64) * (y - x) +
    (((cAddN : ℝ) - (cAddP : ℝ)) / (64 * (D16 : ℝ))) +
    (((yn0u : ℝ) - (BIAS : ℝ)) + ((dynp : ℝ) - (dynn : ℝ)) * (Y' - (y0u : ℝ)) / (dy : ℝ)) / (D16 : ℝ) ≤
    (((yc0u : ℝ) - (BIAS : ℝ)) + ((dycp : ℝ) - (dycn : ℝ)) * (X' - (x0u : ℝ)) / (dx : ℝ)) / (D16 : ℝ) := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  have hdxR : (0 : ℝ) < (dx : ℝ) := by exact_mod_cast hdx
  have hdyR : (0 : ℝ) < (dy : ℝ) := by exact_mod_cast hdy
  have hlDR : (0 : ℝ) < (lamD : ℝ) := by exact_mod_cast hlamD
  have hscale : (0 : ℝ) < 64 * (lamD : ℝ) * (dx : ℝ) * (dy : ℝ) * (D16 : ℝ) := by positivity
  unfold plzCheckCellFeasCPS at hchk; dsimp only at hchk
  set dxdy := Nat.mul dx dy
  set ldxdy := Nat.mul lamD dxdy
  set lamNpEff := Nat.add (Nat.mul 64 lamNp) (Nat.mul mNeg lamD)
  set lamNnEff := Nat.add (Nat.mul 64 lamNn) (Nat.mul mPos lamD)
  set baseAp := Nat.add (Nat.mul lamNnEff dxdy) (Nat.mul c1x dy)
  set An     := Nat.add (Nat.mul lamNpEff dxdy) (Nat.mul c2x dy)
  set Bp     := Nat.add (Nat.mul lamNpEff dxdy) (Nat.mul yBp dx)
  set baseBn := Nat.add (Nat.mul lamNnEff dxdy) (Nat.mul yBn dx)
  set baseCp := Nat.add (Nat.add (Nat.mul cpX dy) (Nat.mul cAddP ldxdy)) (Nat.mul yCp dx)
  set baseCn := Nat.add (Nat.add (Nat.mul cnX dy) (Nat.mul cAddN ldxdy)) (Nat.mul yCn dx)
  have hbaseA : (baseAp : ℝ) - (An : ℝ) =
      -(64 * ((lamNp : ℝ) - (lamNn : ℝ)) + ((mNeg : ℝ) - (mPos : ℝ)) * (lamD : ℝ)) * (dx : ℝ) * (dy : ℝ) -
      64 * (lamD : ℝ) * ((dycp : ℝ) - (dycn : ℝ)) * (dy : ℝ) := by
    dsimp only [baseAp, An, dxdy, lamNpEff, lamNnEff]
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast
    linear_combination (dy : ℝ) * hc12
  have hbaseB : (Bp : ℝ) - (baseBn : ℝ) =
      (64 * ((lamNp : ℝ) - (lamNn : ℝ)) + ((mNeg : ℝ) - (mPos : ℝ)) * (lamD : ℝ)) * (dx : ℝ) * (dy : ℝ) +
      64 * (lamD : ℝ) * ((dynp : ℝ) - (dynn : ℝ)) * (dx : ℝ) := by
    dsimp only [Bp, baseBn, dxdy, lamNpEff, lamNnEff]
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast
    linear_combination (dx : ℝ) * hyB
  have hbaseC : (baseCp : ℝ) - (baseCn : ℝ) =
      64 * (lamD : ℝ) * ((yc0u : ℝ) * (dx : ℝ) - ((dycp : ℝ) - (dycn : ℝ)) * (x0u : ℝ)) * (dy : ℝ) -
      64 * (lamD : ℝ) * ((yn0u : ℝ) * (dy : ℝ) - ((dynp : ℝ) - (dynn : ℝ)) * (y0u : ℝ)) * (dx : ℝ) -
      ((cAddN : ℝ) - (cAddP : ℝ)) * (lamD : ℝ) * (dx : ℝ) * (dy : ℝ) := by
    dsimp only [baseCp, baseCn, ldxdy, dxdy]
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast
    linear_combination (dy : ℝ) * hcpn + (dx : ℝ) * hyC
  cases usePsi with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    have hne : plzCheckTagHot x0u x1u y0u y1u cLoP cLoN z1p z1n
        aL dL bLp' bLn' aU dU bUp' bUn' baseAp An Bp baseBn baseCp baseCn tag0 ≠ .fail := by
      intro hf; rw [hf] at hchk; cases hchk
    have hlin := (plzCheckTagHot_sound hcon hne).2
    have hdiff_id : (64 * (lamD : ℝ) * (dx : ℝ) * (dy : ℝ) * (D16 : ℝ)) *
        ((((lamNp : ℝ) - (lamNn : ℝ)) / (lamD : ℝ)) * ((Y' - (BIAS : ℝ)) / (D16 : ℝ) - (X' - (BIAS : ℝ)) / (D16 : ℝ)) +
         (((mNeg : ℝ) - (mPos : ℝ)) / 64) * ((Y' - (BIAS : ℝ)) / (D16 : ℝ) - (X' - (BIAS : ℝ)) / (D16 : ℝ)) +
         (((cAddN : ℝ) - (cAddP : ℝ)) / (64 * (D16 : ℝ))) +
         (((yn0u : ℝ) - (BIAS : ℝ)) + ((dynp : ℝ) - (dynn : ℝ)) * (Y' - (y0u : ℝ)) / (dy : ℝ)) / (D16 : ℝ) -
         (((yc0u : ℝ) - (BIAS : ℝ)) + ((dycp : ℝ) - (dycn : ℝ)) * (X' - (x0u : ℝ)) / (dx : ℝ)) / (D16 : ℝ)) =
        (((baseAp : ℝ) - (An : ℝ)) * X' + ((Bp : ℝ) - (baseBn : ℝ)) * Y') - ((baseCp : ℝ) - (baseCn : ℝ)) := by
      rw [hbaseA, hbaseB, hbaseC]
      set dLam := (lamNp : ℝ) - (lamNn : ℝ); set dM := (mNeg : ℝ) - (mPos : ℝ); set dC := (cAddN : ℝ) - (cAddP : ℝ)
      set dYc := (dycp : ℝ) - (dycn : ℝ); set dYn := (dynp : ℝ) - (dynn : ℝ)
      field_simp [hD16.ne', hdxR.ne', hdyR.ne', hlDR.ne']; ring
    have hle0 : (64 * (lamD : ℝ) * (dx : ℝ) * (dy : ℝ) * (D16 : ℝ)) *
        ((((lamNp : ℝ) - (lamNn : ℝ)) / (lamD : ℝ)) * ((Y' - (BIAS : ℝ)) / (D16 : ℝ) - (X' - (BIAS : ℝ)) / (D16 : ℝ)) +
         (((mNeg : ℝ) - (mPos : ℝ)) / 64) * ((Y' - (BIAS : ℝ)) / (D16 : ℝ) - (X' - (BIAS : ℝ)) / (D16 : ℝ)) +
         (((cAddN : ℝ) - (cAddP : ℝ)) / (64 * (D16 : ℝ))) +
         (((yn0u : ℝ) - (BIAS : ℝ)) + ((dynp : ℝ) - (dynn : ℝ)) * (Y' - (y0u : ℝ)) / (dy : ℝ)) / (D16 : ℝ) -
         (((yc0u : ℝ) - (BIAS : ℝ)) + ((dycp : ℝ) - (dycn : ℝ)) * (X' - (x0u : ℝ)) / (dx : ℝ)) / (D16 : ℝ)) ≤ 0 := by
      rw [hdiff_id]; linarith
    have hsub := nonpos_of_mul_nonpos_right hle0 hscale
    linarith
  | true =>
    simp only [↓reduceIte]
    rcases hcon with ⟨hx0, hx1, hy0, hy1, hcLo, hz1, hlS, huS⟩
    have hcon_full : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n
        aL dL bLp' bLn' aU dU bUp' bUn' X' Y' := ⟨hx0, hx1, hy0, hy1, hcLo, hz1, hlS, huS⟩
    simp only [Nat.cast_zero, sub_zero] at hx0 hx1 hy0 hy1
    set z1Cp := if Nat.ble (Nat.add y1u z1n) (Nat.add z1p x0u) then y1u else z1p
    set z1Cn := if Nat.ble (Nat.add y1u z1n) (Nat.add z1p x0u) then x0u else z1n
    set cLoCp := if Nat.ble (Nat.add cLoP x1u) (Nat.add y0u cLoN) then y0u else cLoP
    set cLoCn := if Nat.ble (Nat.add cLoP x1u) (Nat.add y0u cLoN) then x1u else cLoN
    have hz1C_ge : Y' - X' ≤ (z1Cp : ℝ) - (z1Cn : ℝ) := by
      dsimp only [z1Cp, z1Cn]; split_ifs with h <;> linarith
    have hcLoC_le : (cLoCp : ℝ) - (cLoCn : ℝ) ≤ Y' - X' := by
      dsimp only [cLoCp, cLoCn]; split_ifs with h <;> linarith
    have hlS_eq : (match Nat.ble (Nat.add y1u z1n) (Nat.add z1p x0u) with
        | true => plzActiveLoBin (Nat.add shP x0u) (Nat.add shN y1u)
        | false => plzActiveLoBin (Nat.add shP z1n) (Nat.add shN z1p)) =
        activePsi7Lo (Nat.add shP z1Cn) (Nat.add shN z1Cp) := by
      dsimp only [z1Cp, z1Cn]; cases Nat.ble (Nat.add y1u z1n) (Nat.add z1p x0u) <;>
        simp [plzActiveLoBin_eq]
    have hlE0_eq : (match Nat.ble (Nat.add cLoP x1u) (Nat.add y0u cLoN) with
        | true => plzActiveHiBin (Nat.add shP x1u) (Nat.add shN y0u)
        | false => plzActiveHiBin (Nat.add shP cLoN) (Nat.add shN cLoP)) =
        activePsi7Hi (Nat.add shP cLoCn) (Nat.add shN cLoCp) := by
      dsimp only [cLoCp, cLoCn]; cases Nat.ble (Nat.add cLoP x1u) (Nat.add y0u cLoN) <;>
        simp [plzActiveHiBin_eq]
    rw [hlS_eq, hlE0_eq] at hchk
    set lS := activePsi7Lo (Nat.add shP z1Cn) (Nat.add shN z1Cp)
    set lE0 := activePsi7Hi (Nat.add shP cLoCn) (Nat.add shN cLoCp)
    have hact_lin : ∀ l, lS ≤ l → l ≤ max lS lE0 →
        (((Nat.add (Nat.mul (psi7Slope l) ldxdy) baseAp : Nat) : ℝ) - (An : ℝ)) * X' +
          ((Bp : ℝ) - ((Nat.add (Nat.mul (psi7Slope l) ldxdy) baseBn : Nat) : ℝ)) * Y' ≤
        ((Nat.add baseCp (Nat.mul (psi7Slope l) (Nat.mul shN ldxdy)) : Nat) : ℝ) -
          ((Nat.add baseCn (Nat.add (Nat.mul (psi7Slope l) (Nat.mul shP ldxdy)) (Nat.mul (psi7Q16 l) (Nat.mul 64 ldxdy))) : Nat) : ℝ) := by
      intro l hl1 hl2
      cases hres0 : plzPsi7Step x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
          baseAp An Bp baseBn baseCp baseCn ldxdy (Nat.mul shN ldxdy) (Nat.mul shP ldxdy) (Nat.mul 64 ldxdy) lS tag0 with
      | fail => rw [hres0] at hchk; cases hchk
      | emp =>
        have hne : plzPsi7Step x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
            baseAp An Bp baseBn baseCp baseCn ldxdy (Nat.mul shN ldxdy) (Nat.mul shP ldxdy) (Nat.mul 64 ldxdy) lS tag0 ≠ .fail := by
          rw [hres0]; intro hf; cases hf
        exact False.elim ((plzPsi7Step_sound hcon_full hne).1 hres0)
      | ok =>
        rw [hres0] at hchk
        by_cases hllS : l = lS
        · subst hllS; exact (plzPsi7Step_sound hcon_full (by rw [hres0]; intro hf; cases hf)).2
        · have hlgt : lS < l := by omega
          have hlS_le_lE0 : lS ≤ lE0 := by omega
          have hble : Nat.ble lS lE0 = true := Nat.ble_eq.mpr hlS_le_lE0
          rw [hble] at hchk
          cases hsub : Nat.sub lE0 lS with
          | zero =>
            have : lE0 - lS = 0 := by simpa [Nat.sub_eq] using hsub
            omega
          | succ n' =>
            rw [hsub] at hchk
            have hsub_eq : lE0 - lS = n' + 1 := by simpa [Nat.sub_eq] using hsub
            exact plzPsi7CPS_sound hcon_full (n' + 1) (Nat.add lS 1) w1 idx1 ws1 hchk l
              (by simp [Nat.add_eq]; omega) (by simp [Nat.add_eq]; omega)
    set uArg := ((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + (X' - (BIAS : ℝ)) / (D16 : ℝ) - (Y' - (BIAS : ℝ)) / (D16 : ℝ)
    set R := (((yc0u : ℝ) - (BIAS : ℝ)) + ((dycp : ℝ) - (dycn : ℝ)) * (X' - (x0u : ℝ)) / (dx : ℝ)) / (D16 : ℝ) -
             ((((lamNp : ℝ) - (lamNn : ℝ)) / (lamD : ℝ)) * ((Y' - (BIAS : ℝ)) / (D16 : ℝ) - (X' - (BIAS : ℝ)) / (D16 : ℝ)) +
              (((mNeg : ℝ) - (mPos : ℝ)) / 64) * ((Y' - (BIAS : ℝ)) / (D16 : ℝ) - (X' - (BIAS : ℝ)) / (D16 : ℝ)) +
              (((cAddN : ℝ) - (cAddP : ℝ)) / (64 * (D16 : ℝ))) +
              (((yn0u : ℝ) - (BIAS : ℝ)) + ((dynp : ℝ) - (dynn : ℝ)) * (Y' - (y0u : ℝ)) / (dy : ℝ)) / (D16 : ℝ))
    have huLo : (((Nat.add shP z1Cn : Nat) : ℝ) - ((Nat.add shN z1Cp : Nat) : ℝ)) / (D16 : ℝ) ≤ uArg := by
      dsimp only [uArg]; simp only [Nat.add_eq, Nat.cast_add]
      have h1 : ((shP : ℝ) + (z1Cn : ℝ) - ((shN : ℝ) + (z1Cp : ℝ))) ≤ (shP : ℝ) - (shN : ℝ) + (X' - (BIAS : ℝ)) - (Y' - (BIAS : ℝ)) := by linarith
      have h2 := div_le_div_of_nonneg_right h1 hD16.le
      linarith [show ((shP : ℝ) - (shN : ℝ) + (X' - (BIAS : ℝ)) - (Y' - (BIAS : ℝ))) / (D16 : ℝ) =
        ((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + (X' - (BIAS : ℝ)) / (D16 : ℝ) - (Y' - (BIAS : ℝ)) / (D16 : ℝ) by ring]
    have huHi : uArg ≤ (((Nat.add shP cLoCn : Nat) : ℝ) - ((Nat.add shN cLoCp : Nat) : ℝ)) / (D16 : ℝ) := by
      dsimp only [uArg]; simp only [Nat.add_eq, Nat.cast_add]
      have h1 : (shP : ℝ) - (shN : ℝ) + (X' - (BIAS : ℝ)) - (Y' - (BIAS : ℝ)) ≤ ((shP : ℝ) + (cLoCn : ℝ) - ((shN : ℝ) + (cLoCp : ℝ))) := by linarith
      have h2 := div_le_div_of_nonneg_right h1 hD16.le
      linarith [show ((shP : ℝ) - (shN : ℝ) + (X' - (BIAS : ℝ)) - (Y' - (BIAS : ℝ))) / (D16 : ℝ) =
        ((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + (X' - (BIAS : ℝ)) / (D16 : ℝ) - (Y' - (BIAS : ℝ)) / (D16 : ℝ) by ring]
    have hpsi7 : psiHat7R uArg ≤ R := by
      refine psiHat7R_le_of_active huLo huHi fun l hl1 hl2 => ?_
      have hlin := hact_lin l hl1 hl2
      have hdiff_id : (64 * (lamD : ℝ) * (dx : ℝ) * (dy : ℝ) * (D16 : ℝ)) * (psi7LineR l uArg - R) =
          ((((Nat.add (Nat.mul (psi7Slope l) ldxdy) baseAp : Nat) : ℝ) - (An : ℝ)) * X' +
           ((Bp : ℝ) - ((Nat.add (Nat.mul (psi7Slope l) ldxdy) baseBn : Nat) : ℝ)) * Y') -
          (((Nat.add baseCp (Nat.mul (psi7Slope l) (Nat.mul shN ldxdy)) : Nat) : ℝ) -
           ((Nat.add baseCn (Nat.add (Nat.mul (psi7Slope l) (Nat.mul shP ldxdy)) (Nat.mul (psi7Q16 l) (Nat.mul 64 ldxdy))) : Nat) : ℝ)) := by
        dsimp only [psi7LineR, uArg, R]
        simp only [Nat.add_eq, Nat.mul_eq]; push_cast
        have hld : (ldxdy : ℝ) = (lamD : ℝ) * (dx : ℝ) * (dy : ℝ) := by
          dsimp only [ldxdy, dxdy]; simp only [Nat.mul_eq]; push_cast; ring
        rw [hld]
        have hA : ((psi7Slope l : ℝ) * ((lamD : ℝ) * (dx : ℝ) * (dy : ℝ)) + (baseAp : ℝ) - (An : ℝ)) =
            (psi7Slope l : ℝ) * ((lamD : ℝ) * (dx : ℝ) * (dy : ℝ)) + ((baseAp : ℝ) - (An : ℝ)) := by ring
        have hB : ((Bp : ℝ) - ((psi7Slope l : ℝ) * ((lamD : ℝ) * (dx : ℝ) * (dy : ℝ)) + (baseBn : ℝ))) =
            ((Bp : ℝ) - (baseBn : ℝ)) - (psi7Slope l : ℝ) * ((lamD : ℝ) * (dx : ℝ) * (dy : ℝ)) := by ring
        have hC : ((baseCp : ℝ) + (psi7Slope l : ℝ) * ((shN : ℝ) * ((lamD : ℝ) * (dx : ℝ) * (dy : ℝ))) -
            ((baseCn : ℝ) + ((psi7Slope l : ℝ) * ((shP : ℝ) * ((lamD : ℝ) * (dx : ℝ) * (dy : ℝ))) +
              (psi7Q16 l : ℝ) * (64 * ((lamD : ℝ) * (dx : ℝ) * (dy : ℝ)))))) =
            ((baseCp : ℝ) - (baseCn : ℝ)) + (psi7Slope l : ℝ) * ((shN : ℝ) - (shP : ℝ)) * ((lamD : ℝ) * (dx : ℝ) * (dy : ℝ)) -
            (psi7Q16 l : ℝ) * (64 * ((lamD : ℝ) * (dx : ℝ) * (dy : ℝ))) := by ring
        rw [hA, hB, hC, hbaseA, hbaseB, hbaseC]
        set dLam := (lamNp : ℝ) - (lamNn : ℝ); set dM := (mNeg : ℝ) - (mPos : ℝ); set dC := (cAddN : ℝ) - (cAddP : ℝ)
        set dYc := (dycp : ℝ) - (dycn : ℝ); set dYn := (dynp : ℝ) - (dynn : ℝ)
        field_simp [hD16.ne', hdxR.ne', hdyR.ne', hlDR.ne']; ring
      have hle0 : (64 * (lamD : ℝ) * (dx : ℝ) * (dy : ℝ) * (D16 : ℝ)) * (psi7LineR l uArg - R) ≤ 0 := by
        rw [hdiff_id]; linarith
      have hsub := nonpos_of_mul_nonpos_right hle0 hscale
      linarith
    have hpsi := (psiHatR_le_psiHat7R uArg).trans hpsi7
    dsimp only [uArg, R] at hpsi; linarith

private theorem plzCheckCellEntryCPS_sound
    {x0u x1u dx c1x c2x cpX cnX yc0u dycp dycn y0u y1u dy yn0u dynp dynn yBp yBn yCp yCn
     cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
     shP shN lamNp lamNn mPos mNeg lamD cAddP cAddN : Nat}
    {usePsi : Bool} {k : Nat → Nat → List Nat → Bool} {w idx : Nat} {ws : List Nat} {X' Y' : ℝ}
    (hcon : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' X' Y')
    (hdx : 0 < dx) (hdy : 0 < dy) (hlamD : 0 < lamD)
    (hc12 : (c1x : ℝ) - (c2x : ℝ) = -(64 * (lamD : ℝ) * ((dycp : ℝ) - (dycn : ℝ))))
    (hcpn : (cpX : ℝ) - (cnX : ℝ) = 64 * (lamD : ℝ) * ((yc0u : ℝ) * (dx : ℝ) - ((dycp : ℝ) - (dycn : ℝ)) * (x0u : ℝ)))
    (hyB : (yBp : ℝ) - (yBn : ℝ) = 64 * (lamD : ℝ) * ((dynp : ℝ) - (dynn : ℝ)))
    (hyC : (yCp : ℝ) - (yCn : ℝ) = 64 * (lamD : ℝ) * (((dynp : ℝ) - (dynn : ℝ)) * (y0u : ℝ) - (yn0u : ℝ) * (dy : ℝ)))
    (hchk : plzCheckCellEntryCPS x0u x1u dx c1x c2x cpX cnX y0u y1u dy yBp yBn yCp yCn
      cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
      shP shN (Nat.add (Nat.mul 64 lamNp) (Nat.mul mNeg lamD))
      (Nat.add (Nat.mul 64 lamNn) (Nat.mul mPos lamD))
      lamD cAddP cAddN
      (plzActiveLoBin (Nat.add shP z1n) (Nat.add shN z1p))
      (plzActiveHiBin (Nat.add shP cLoN) (Nat.add shN cLoP))
      usePsi k w idx ws = true) :
    let x := (X' - (BIAS : ℝ)) / (D16 : ℝ); let y := (Y' - (BIAS : ℝ)) / (D16 : ℝ)
    (if usePsi then psiHatR (((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + x - y) else 0) +
    (((lamNp : ℝ) - (lamNn : ℝ)) / (lamD : ℝ)) * (y - x) +
    (((mNeg : ℝ) - (mPos : ℝ)) / 64) * (y - x) +
    (((cAddN : ℝ) - (cAddP : ℝ)) / (64 * (D16 : ℝ))) +
    (((yn0u : ℝ) - (BIAS : ℝ)) + ((dynp : ℝ) - (dynn : ℝ)) * (Y' - (y0u : ℝ)) / (dy : ℝ)) / (D16 : ℝ) ≤
    (((yc0u : ℝ) - (BIAS : ℝ)) + ((dycp : ℝ) - (dycn : ℝ)) * (X' - (x0u : ℝ)) / (dx : ℝ)) / (D16 : ℝ) := by
  unfold plzCheckCellEntryCPS at hchk
  cases idx with
  | zero =>
    cases ws with
    | nil => exact plzCheckCellFeasCPS_sound hcon hdx hdy hlamD hc12 hcpn hyB hyC hchk
    | cons w0 rest =>
      dsimp only at hchk
      cases hb : Nat.ble 64 (Nat.mod w0 1024) <;> rw [hb] at hchk
      · exact plzCheckCellFeasCPS_sound hcon hdx hdy hlamD hc12 hcpn hyB hyC hchk
      · cases he : plzCheckEmpHot x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' (Nat.mod w0 1024) <;> rw [he] at hchk
        · cases hchk
        · exact False.elim (plzCheckEmpHot_sound hcon he)
  | succ r =>
    dsimp only at hchk
    cases hb : Nat.ble 64 (Nat.mod w 1024) <;> rw [hb] at hchk
    · exact plzCheckCellFeasCPS_sound hcon hdx hdy hlamD hc12 hcpn hyB hyC hchk
    · cases he : plzCheckEmpHot x0u x1u y0u y1u cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn' (Nat.mod w 1024) <;> rw [he] at hchk
      · cases hchk
      · exact False.elim (plzCheckEmpHot_sound hcon he)

-- Predicate characterizing a sorted PlzNxtCell list containing the bin covering y with exact values
private def PlzNxtCellOk (dL bLn' dU bUn' lamD : Nat) (y val : ℝ) (c : PlzNxtCell) : Prop :=
  match c with
  | .mk y0u y1u dy dLy1 dUy0 yBp yBn yCp yCn =>
    y0u < y1u ∧ dy = y1u - y0u ∧ dLy1 = dL * y1u + bLn' ∧ dUy0 = dU * y0u + bUn' ∧
    uReal y0u ≤ y ∧ y ≤ uReal y1u ∧
    ∃ yn0u dynp dynn : Nat,
      (yBp : ℝ) - (yBn : ℝ) = 64 * (lamD : ℝ) * ((dynp : ℝ) - (dynn : ℝ)) ∧
      (yCp : ℝ) - (yCn : ℝ) = 64 * (lamD : ℝ) * (((dynp : ℝ) - (dynn : ℝ)) * (y0u : ℝ) - (yn0u : ℝ) * (dy : ℝ)) ∧
      val ≤ (((yn0u : ℝ) - (BIAS : ℝ)) + ((dynp : ℝ) - (dynn : ℝ)) * (y * (D16 : ℝ) + (BIAS : ℝ) - (y0u : ℝ)) / (dy : ℝ)) / (D16 : ℝ)

private def PlzNxtCellsSorted (dL bLn' dU bUn' : Nat) : List PlzNxtCell → Prop
  | [] => True
  | .mk y0u y1u dy dLy1 dUy0 _ _ _ _ :: rest =>
    y0u < y1u ∧ dy = y1u - y0u ∧ dLy1 = dL * y1u + bLn' ∧ dUy0 = dU * y0u + bUn' ∧
    (∀ c ∈ rest, match c with | .mk y0u' _ _ _ _ _ _ _ _ => y1u ≤ y0u') ∧
    PlzNxtCellsSorted dL bLn' dU bUn' rest

private theorem plzBuildNxtCells_all_ge {dL bLn' dU bUn' t64l : Nat} :
    ∀ (xs : List Nat) (a0 b0 : Nat) (bs : List Nat),
      checkStrictSortedNat (a0 :: xs) = true →
      ∀ c ∈ plzBuildNxtCells t64l (plzBuildNxtX dL bLn' dU bUn' a0 xs) b0 bs,
        match c with | .mk z0 _ _ _ _ _ _ _ _ => a0 ≤ z0 := by
  intro xs; induction xs with
  | nil => intro a0 b0 bs _ c hc; unfold plzBuildNxtX plzBuildNxtCells at hc; cases hc
  | cons a1 xs' ih =>
    intro a0 b0 bs hsz c hc
    cases bs with
    | nil => unfold plzBuildNxtX plzBuildNxtCells at hc; cases hc
    | cons b1 bs' =>
      obtain ⟨_, _, _, heq, ha01, _⟩ := checkStrictSortedNat_head hsz
      injection heq with h1 h2; injection h2 with h3 _; subst h1; subst h3
      unfold plzBuildNxtX plzBuildNxtCells at hc
      cases hble : Nat.ble b0 b1 <;> rw [hble] at hc <;> simp only [List.mem_cons] at hc
      · rcases hc with rfl | hc'
        · exact le_rfl
        · cases xs' with
          | nil => unfold plzBuildNxtX plzBuildNxtCells at hc'; cases hc'
          | cons a2 xs'' =>
            have hge := ih a1 b1 bs' (checkStrictSortedNat_tail hsz) c hc'
            cases c; dsimp only at hge ⊢; omega
      · rcases hc with rfl | hc'
        · exact le_rfl
        · cases xs' with
          | nil => unfold plzBuildNxtX plzBuildNxtCells at hc'; cases hc'
          | cons a2 xs'' =>
            have hge := ih a1 b1 bs' (checkStrictSortedNat_tail hsz) c hc'
            cases c; dsimp only at hge ⊢; omega

private theorem plzBuildNxtCells_sorted {dL bLn' dU bUn' t64l : Nat} :
    ∀ (xs : List Nat) (y0u yn0u : Nat) (yr : List Nat),
      checkStrictSortedNat (y0u :: xs) = true →
      PlzNxtCellsSorted dL bLn' dU bUn' (plzBuildNxtCells t64l (plzBuildNxtX dL bLn' dU bUn' y0u xs) yn0u yr) := by
  intro xs; induction xs with
  | nil => intro y0u yn0u yr _; unfold plzBuildNxtX plzBuildNxtCells; trivial
  | cons y1u rX ih =>
    intro y0u yn0u yr hs
    cases yr with
    | nil => unfold plzBuildNxtX plzBuildNxtCells; trivial
    | cons yn1u rY =>
      obtain ⟨_, _, _, heq, hy01, _⟩ := checkStrictSortedNat_head hs
      injection heq with h1 h2; injection h2 with h3 _; subst h1; subst h3
      unfold plzBuildNxtX plzBuildNxtCells
      cases rX with
      | nil =>
        cases Nat.ble yn0u yn1u <;>
          exact ⟨hy01, rfl, rfl, rfl, fun c hc => by simp [plzBuildNxtX, plzBuildNxtCells] at hc, by simp [plzBuildNxtX, plzBuildNxtCells, PlzNxtCellsSorted]⟩
      | cons y2u rX' =>
        have htail_s := checkStrictSortedNat_tail hs
        have hsort_t := ih y1u yn1u rY htail_s
        have hge := plzBuildNxtCells_all_ge (dL := dL) (bLn' := bLn') (dU := dU) (bUn' := bUn') (t64l := t64l) (y2u :: rX') y1u yn1u rY htail_s
        cases Nat.ble yn0u yn1u <;> exact ⟨hy01, rfl, rfl, rfl, hge, hsort_t⟩

private theorem plzBuildNxtCells_mem {dL bLn' dU bUn' lamD : Nat} :
    ∀ (xs : List Nat) (y0u yn0u : Nat) (yr : List Nat) (y val : ℝ),
      checkStrictSortedNat (y0u :: xs) = true →
      yr.length = xs.length →
      uReal y0u ≤ y → y ≤ uReal (listLastNat (y0u :: xs)) →
      SegListNatHolds (y0u :: xs) (yn0u :: yr) y val →
      ∃ c ∈ plzBuildNxtCells (Nat.mul 64 lamD) (plzBuildNxtX dL bLn' dU bUn' y0u xs) yn0u yr,
        PlzNxtCellOk dL bLn' dU bUn' lamD y val c := by
  intro xs; induction xs with
  | nil => intro y0u _ _ _ _ hs; simp [checkStrictSortedNat] at hs
  | cons y1u rX ih =>
    intro y0u yn0u yr y val hs hlen hy0 hyhi hseg
    cases yr with
    | nil => simp at hlen
    | cons yn1u rY =>
      obtain ⟨_, _, _, heq, hy01, _⟩ := checkStrictSortedNat_head hs
      injection heq with h1 h2; injection h2 with h3 _; subst h1; subst h3
      have hdyR : ((y1u - y0u : Nat) : ℝ) = (y1u : ℝ) - (y0u : ℝ) := sub_cast_of_ble (Nat.ble_eq.mpr hy01.le)
      have hcell0 : uReal y0u ≤ y → y ≤ uReal y1u →
          ∃ c ∈ plzBuildNxtCells (Nat.mul 64 lamD) (plzBuildNxtX dL bLn' dU bUn' y0u (y1u :: rX)) yn0u (yn1u :: rY),
            PlzNxtCellOk dL bLn' dU bUn' lamD y val c := by
        intro hlo hhi
        have hev := hseg.1 hlo hhi
        unfold evalSegU at hev
        unfold plzBuildNxtX plzBuildNxtCells
        cases hyn : Nat.ble yn0u yn1u with
        | true =>
          refine ⟨_, List.mem_cons_self, hy01, rfl, rfl, rfl, hlo, hhi, yn0u, Nat.sub yn1u yn0u, 0, ?_, ?_, ?_⟩
          · simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_zero, sub_zero, Nat.cast_ofNat]
          · simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_zero, sub_zero, Nat.cast_ofNat]; ring
          · have hsub : ((Nat.sub yn1u yn0u : Nat) : ℝ) = (yn1u : ℝ) - (yn0u : ℝ) := sub_cast_of_ble hyn
            rw [hsub]; simp only [Nat.cast_zero, sub_zero, Nat.sub_eq, hdyR]; exact hev
        | false =>
          have hlt : yn1u < yn0u := ble_false_lt hyn
          have hsub : ((Nat.sub yn0u yn1u : Nat) : ℝ) = (yn0u : ℝ) - (yn1u : ℝ) := sub_cast_of_ble (Nat.ble_eq.mpr hlt.le)
          refine ⟨_, List.mem_cons_self, hy01, rfl, rfl, rfl, hlo, hhi, yn0u, 0, Nat.sub yn0u yn1u, ?_, ?_, ?_⟩
          · simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_zero, zero_sub, Nat.cast_ofNat]; ring
          · simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, zero_sub, Nat.cast_ofNat]; ring
          · rw [hsub]; simp only [Nat.cast_zero, zero_sub, Nat.sub_eq, hdyR]
            have hneg : -((yn0u : ℝ) - (yn1u : ℝ)) = (yn1u : ℝ) - (yn0u : ℝ) := by ring
            rw [hneg]; exact hev
      cases rX with
      | nil =>
        cases rY with
        | cons _ _ => simp at hlen
        | nil =>
          have hyhi' : y ≤ uReal y1u := by simpa [listLastNat, listLastNatGo] using hyhi
          exact hcell0 hy0 hyhi'
      | cons y2u rX' =>
        by_cases hy1 : y ≤ uReal y1u
        · exact hcell0 hy0 hy1
        · obtain ⟨c, hc_mem, hc_ok⟩ := ih y1u yn1u rY y val (checkStrictSortedNat_tail hs)
            (by simp at hlen ⊢; omega) (by linarith) (by simpa [listLastNat_cons_cons] using hyhi) hseg.2
          unfold plzBuildNxtX plzBuildNxtCells
          cases Nat.ble yn0u yn1u <;> exact ⟨c, List.mem_cons_of_mem _ hc_mem, hc_ok⟩

private theorem plzSkipJLeft_preserves {dL bLn' dU bUn' lamD x0u cLoP cLoN aL bLp' : Nat} {x y val : ℝ}
    (hx0 : uReal x0u ≤ x)
    (hcLo : ((cLoP : ℝ) - (cLoN : ℝ)) / (D16 : ℝ) ≤ y - x)
    (hlS : (aL : ℝ) * (x * (D16 : ℝ) + (BIAS : ℝ)) + ((bLp' : ℝ) - (bLn' : ℝ)) ≤
           (dL : ℝ) * (y * (D16 : ℝ) + (BIAS : ℝ))) :
    ∀ (l : List PlzNxtCell),
      PlzNxtCellsSorted dL bLn' dU bUn' l →
      (∃ c ∈ l, PlzNxtCellOk dL bLn' dU bUn' lamD y val c) →
      PlzNxtCellsSorted dL bLn' dU bUn' (plzSkipJLeft (Nat.add x0u cLoP) (Nat.add (Nat.mul aL x0u) bLp') cLoN l) ∧
      ∃ c ∈ plzSkipJLeft (Nat.add x0u cLoP) (Nat.add (Nat.mul aL x0u) bLp') cLoN l,
        PlzNxtCellOk dL bLn' dU bUn' lamD y val c := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  unfold uReal at hx0; rw [div_le_iff₀ hD16] at hx0
  rw [div_le_iff₀ hD16] at hcLo
  intro l; induction l with
  | nil => intro _ ⟨_, hc, _⟩; cases hc
  | cons hd rest ih =>
    rcases hd with ⟨y0u, y1u, dy, dLy1, dUy0, yBp, yBn, yCp, yCn⟩
    intro hsort ⟨c, hcmem, hcok⟩
    rcases hsort with ⟨hy01, hdy, hdLy1, hdUy0, hall, hsort_r⟩
    unfold plzSkipJLeft
    cases h1 : Nat.ble (Nat.add x0u cLoP) (Nat.add y1u cLoN) with
    | false =>
      have hne : c ≠ PlzNxtCell.mk y0u y1u dy dLy1 dUy0 yBp yBn yCp yCn := by
        rintro rfl
        rcases hcok with ⟨_, _, _, _, _, hy1, _⟩
        unfold uReal at hy1; rw [le_div_iff₀ hD16] at hy1
        have hlt := ble_false_R h1
        simp only [Nat.add_eq, Nat.cast_add] at hlt
        linarith
      have hcr : c ∈ rest := by
        simp only [List.mem_cons] at hcmem
        exact hcmem.resolve_left hne
      exact ih hsort_r ⟨c, hcr, hcok⟩
    | true =>
      cases h2 : Nat.ble (Nat.add (Nat.mul aL x0u) bLp') dLy1 with
      | false =>
        have hne : c ≠ PlzNxtCell.mk y0u y1u dy dLy1 dUy0 yBp yBn yCp yCn := by
          rintro rfl
          rcases hcok with ⟨_, _, _, _, _, hy1, _⟩
          unfold uReal at hy1; rw [le_div_iff₀ hD16] at hy1
          have hlt := ble_false_R h2
          rw [hdLy1] at hlt
          simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at hlt
          have haL0 : (0 : ℝ) ≤ (aL : ℝ) := Nat.cast_nonneg _
          have hdL0 : (0 : ℝ) ≤ (dL : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hcr : c ∈ rest := by
          simp only [List.mem_cons] at hcmem
          exact hcmem.resolve_left hne
        exact ih hsort_r ⟨c, hcr, hcok⟩
      | true =>
        exact ⟨⟨hy01, hdy, hdLy1, hdUy0, hall, hsort_r⟩, c, hcmem, hcok⟩

private theorem plzCheckJActiveCPS_unfold_entry {x0u x1u dx c1x c2x cpX cnX x1zP aUx1
    cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row : Nat} {usePsi : Bool}
    {k : Nat → Nat → List Nat → Bool}
    {y0u y1u dy dLy1 dUy0 yBp yBn yCp yCn : Nat} {rest : List PlzNxtCell}
    {w idx : Nat} {ws : List Nat}
    (h1 : Nat.ble (Nat.add y0u z1n) x1zP = true)
    (h2 : Nat.ble dUy0 aUx1 = true) :
    plzCheckJActiveCPS x0u x1u dx c1x c2x cpX cnX x1zP aUx1
      cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
      shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi k
      (PlzNxtCell.mk y0u y1u dy dLy1 dUy0 yBp yBn yCp yCn :: rest) w idx ws =
    plzCheckCellEntryCPS x0u x1u dx c1x c2x cpX cnX y0u y1u dy yBp yBn yCp yCn
      cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
      shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi
      (fun w1 idx1 ws1 =>
        plzCheckJActiveCPS x0u x1u dx c1x c2x cpX cnX x1zP aUx1
          cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
          shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi k rest w1 idx1 ws1)
      w idx ws := by
  conv_lhs => unfold plzCheckJActiveCPS
  conv_rhs => unfold plzCheckCellEntryCPS
  simp only [h1, h2]

private theorem plzCheckJActiveCPS_cont {x0u x1u dx c1x c2x cpX cnX x1zP aUx1
    cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row : Nat} {usePsi : Bool}
    {k : Nat → Nat → List Nat → Bool} :
    ∀ (cells : List PlzNxtCell) (w idx : Nat) (ws : List Nat),
      plzCheckJActiveCPS x0u x1u dx c1x c2x cpX cnX x1zP aUx1
        cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        shP shN lamNpEff lamNnEff lamD cAddP cAddN lSRow lE0Row usePsi k cells w idx ws = true →
      ∃ w' idx' ws', k w' idx' ws' = true := by
  intro cells; induction cells with
  | nil => intro w idx ws h; exact ⟨w, idx, ws, h⟩
  | cons hd rest ih =>
    rcases hd with ⟨y0u, y1u, dy, dLy1, dUy0, yBp, yBn, yCp, yCn⟩
    intro w idx ws h
    cases h1 : Nat.ble (Nat.add y0u z1n) x1zP with
    | false => unfold plzCheckJActiveCPS at h; rw [h1] at h; exact ⟨w, idx, ws, h⟩
    | true =>
      cases h2 : Nat.ble dUy0 aUx1 with
      | false => unfold plzCheckJActiveCPS at h; rw [h1, h2] at h; exact ⟨w, idx, ws, h⟩
      | true =>
        rw [plzCheckJActiveCPS_unfold_entry h1 h2] at h
        obtain ⟨w1, idx1, ws1, hk1⟩ := plzCheckCellEntryCPS_cont h
        exact ih w1 idx1 ws1 hk1

private theorem plzCheckJActiveCPS_sound {x0u x1u dx c1x c2x cpX cnX yc0u dycp dycn
    cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNp lamNn mPos mNeg lamD cAddP cAddN : Nat} {usePsi : Bool}
    {k : Nat → Nat → List Nat → Bool} {x y tailVal : ℝ}
    (hdx : 0 < dx) (hlamD : 0 < lamD)
    (hx0 : uReal x0u ≤ x) (hx1 : x ≤ uReal x1u)
    (hc12 : (c1x : ℝ) - (c2x : ℝ) = -(64 * (lamD : ℝ) * ((dycp : ℝ) - (dycn : ℝ))))
    (hcpn : (cpX : ℝ) - (cnX : ℝ) = 64 * (lamD : ℝ) * ((yc0u : ℝ) * (dx : ℝ) - ((dycp : ℝ) - (dycn : ℝ)) * (x0u : ℝ)))
    (hcLo : ((cLoP : ℝ) - (cLoN : ℝ)) / (D16 : ℝ) ≤ y - x)
    (hz1 : y - x ≤ ((z1p : ℝ) - (z1n : ℝ)) / (D16 : ℝ))
    (hlS : (aL : ℝ) * (x * (D16 : ℝ) + (BIAS : ℝ)) + ((bLp' : ℝ) - (bLn' : ℝ)) ≤
           (dL : ℝ) * (y * (D16 : ℝ) + (BIAS : ℝ)))
    (huS : (dU : ℝ) * (y * (D16 : ℝ) + (BIAS : ℝ)) ≤
           (aU : ℝ) * (x * (D16 : ℝ) + (BIAS : ℝ)) + ((bUp' : ℝ) - (bUn' : ℝ))) :
    ∀ (cells : List PlzNxtCell) (w idx : Nat) (ws : List Nat),
      PlzNxtCellsSorted dL bLn' dU bUn' cells →
      (∃ c ∈ cells, PlzNxtCellOk dL bLn' dU bUn' lamD y tailVal c) →
      plzCheckJActiveCPS x0u x1u dx c1x c2x cpX cnX (Nat.add x1u z1p) (Nat.add (Nat.mul aU x1u) bUp')
        cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        shP shN (Nat.add (Nat.mul 64 lamNp) (Nat.mul mNeg lamD))
        (Nat.add (Nat.mul 64 lamNn) (Nat.mul mPos lamD))
        lamD cAddP cAddN
        (plzActiveLoBin (Nat.add shP z1n) (Nat.add shN z1p))
        (plzActiveHiBin (Nat.add shP cLoN) (Nat.add shN cLoP))
        usePsi k cells w idx ws = true →
      (if usePsi then psiHatR (((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + x - y) else 0) +
      (((lamNp : ℝ) - (lamNn : ℝ)) / (lamD : ℝ)) * (y - x) +
      (((mNeg : ℝ) - (mPos : ℝ)) / 64) * (y - x) +
      (((cAddN : ℝ) - (cAddP : ℝ)) / (64 * (D16 : ℝ))) + tailVal ≤
      (((yc0u : ℝ) - (BIAS : ℝ)) + ((dycp : ℝ) - (dycn : ℝ)) * (x * (D16 : ℝ) + (BIAS : ℝ) - (x0u : ℝ)) / (dx : ℝ)) / (D16 : ℝ) := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  have hx0' := hx0; have hx1' := hx1; have hcLo' := hcLo; have hz1' := hz1
  unfold uReal at hx0' hx1'; rw [div_le_iff₀ hD16] at hx0'; rw [le_div_iff₀ hD16] at hx1'
  rw [div_le_iff₀ hD16] at hcLo'; rw [le_div_iff₀ hD16] at hz1'
  intro cells; induction cells with
  | nil => intro _ _ _ _ ⟨_, hc, _⟩; cases hc
  | cons hd rest ih =>
    rcases hd with ⟨y0u, y1u, dy, dLy1, dUy0, yBp, yBn, yCp, yCn⟩
    intro w idx ws hsort ⟨c, hcmem, hcok⟩ hchk
    rcases hsort with ⟨hy01, hdy, hdLy1, hdUy0, hall, hsort_r⟩
    have hy0_le_Y : (y0u : ℝ) ≤ y * (D16 : ℝ) + (BIAS : ℝ) := by
      simp only [List.mem_cons] at hcmem
      rcases hcmem with rfl | hcr
      · rcases hcok with ⟨_, _, _, _, hy0, _⟩
        unfold uReal at hy0; rw [div_le_iff₀ hD16] at hy0; linarith
      · have hle := hall c hcr
        rcases c with ⟨cy0, cy1, cdy, cdLy1, cdUy0, cyBp, cyBn, cyCp, cyCn⟩
        dsimp only at hle
        rcases hcok with ⟨_, _, _, _, hcy0, _⟩
        unfold uReal at hcy0; rw [div_le_iff₀ hD16] at hcy0
        have hlt : (y0u : ℝ) ≤ (cy0 : ℝ) := by exact_mod_cast (show y0u ≤ cy0 by omega)
        linarith
    cases h1 : Nat.ble (Nat.add y0u z1n) (Nat.add x1u z1p) with
    | false =>
      have hlt := ble_false_R h1
      simp only [Nat.add_eq, Nat.cast_add] at hlt
      linarith
    | true =>
      cases h2 : Nat.ble dUy0 (Nat.add (Nat.mul aU x1u) bUp') with
      | false =>
        have hlt := ble_false_R h2
        rw [hdUy0] at hlt
        simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at hlt
        have haU0 : (0 : ℝ) ≤ (aU : ℝ) := Nat.cast_nonneg _
        have hdU0 : (0 : ℝ) ≤ (dU : ℝ) := Nat.cast_nonneg _
        nlinarith
      | true =>
        rw [plzCheckJActiveCPS_unfold_entry h1 h2] at hchk
        simp only [List.mem_cons] at hcmem
        rcases hcmem with rfl | hcr
        · rcases hcok with ⟨hy01', hdy', _, _, hy0, hy1, yn0u, dynp, dynn, hyB, hyC, hval⟩
          have hdy_pos : 0 < dy := by omega
          unfold uReal at hy0 hy1; rw [div_le_iff₀ hD16] at hy0; rw [le_div_iff₀ hD16] at hy1
          have hcon : CellCon8Holds x0u 0 x1u 0 y0u 0 y1u 0 cLoP cLoN z1p z1n
              aL dL bLp' bLn' aU dU bUp' bUn' (x * (D16 : ℝ) + (BIAS : ℝ)) (y * (D16 : ℝ) + (BIAS : ℝ)) :=
            ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith,
             by linarith, by linarith, hlS, huS⟩
          have hent := plzCheckCellEntryCPS_sound hcon hdx hdy_pos hlamD hc12 hcpn hyB hyC hchk
          have hXeq : ((x * (D16 : ℝ) + (BIAS : ℝ)) - (BIAS : ℝ)) / (D16 : ℝ) = x := by field_simp [hD16.ne']; ring
          have hYeq : ((y * (D16 : ℝ) + (BIAS : ℝ)) - (BIAS : ℝ)) / (D16 : ℝ) = y := by field_simp [hD16.ne']; ring
          dsimp only at hent; rw [hXeq, hYeq] at hent
          linarith
        · obtain ⟨w1, idx1, ws1, hk1⟩ := plzCheckCellEntryCPS_cont hchk
          exact ih w1 idx1 ws1 hsort_r ⟨c, hcr, hcok⟩ hk1

private theorem segListNatHolds_of_lt_first :
    ∀ (xs ys : List Nat) (x0 : Nat) (x val : ℝ),
      checkStrictSortedNat (x0 :: xs) = true →
      x < uReal x0 →
      SegListNatHolds (x0 :: xs) ys x val := by
  intro xs; induction xs with
  | nil => intro ys _ _ _ _ _; cases ys <;> trivial
  | cons x1 rX ih =>
    intro ys x0 x val hs hlt
    cases ys with
    | nil => trivial
    | cons y0 ys' =>
      cases ys' with
      | nil => trivial
      | cons y1 rY =>
        obtain ⟨_, _, _, heq, hx01, _⟩ := checkStrictSortedNat_head hs
        injection heq with h1 h2; injection h2 with h3 _; subst h1; subst h3
        refine ⟨fun hge _ => by linarith, ?_⟩
        cases rX with
        | nil => cases rY <;> trivial
        | cons x2 rX' =>
          have hx01R : uReal x0 < uReal x1 := by
            unfold uReal; have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
            exact div_lt_div_of_pos_right (by have h' : (x0 : ℝ) < (x1 : ℝ) := (by exact_mod_cast hx01); linarith) hD16
          exact ih (y1 :: rY) x1 x val (checkStrictSortedNat_tail hs) (by linarith)

private theorem plzCheckICPS_cont {cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN lSRow lE0Row : Nat} {usePsi : Bool}
    {k : Nat → Nat → List Nat → Bool} :
    ∀ (cX : List PlzCurX) (nX : List PlzNxtCell) (yc0u : Nat) (rCY : List Nat) (w idx : Nat) (ws : List Nat),
      plzCheckICPS cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        shP shN lamNpEff lamNnEff lamD t64l cAddP cAddN lSRow lE0Row usePsi k nX cX yc0u rCY w idx ws = true →
      ∃ w' idx' ws', k w' idx' ws' = true := by
  intro cX; induction cX with
  | nil => intro _ _ _ w idx ws h; exact ⟨w, idx, ws, h⟩
  | cons hd rest ih =>
    rcases hd with ⟨x0u, x1u, dx, aLx0, aUx1⟩
    intro nX yc0u rCY w idx ws h
    cases rCY with
    | nil => exact ⟨w, idx, ws, h⟩
    | cons yc1u rCY' =>
      unfold plzCheckICPS at h; dsimp only at h
      cases hb : Nat.ble yc0u yc1u <;> rw [hb] at h
      · obtain ⟨w1, idx1, ws1, hk1⟩ := plzCheckJActiveCPS_cont _ _ _ _ h
        exact ih _ yc1u rCY' w1 idx1 ws1 hk1
      · obtain ⟨w1, idx1, ws1, hk1⟩ := plzCheckJActiveCPS_cont _ _ _ _ h
        exact ih _ yc1u rCY' w1 idx1 ws1 hk1

private theorem plzCheckICPS_sound {cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
    shP shN lamNp lamNn mPos mNeg lamD cAddP cAddN : Nat} {usePsi : Bool}
    {k : Nat → Nat → List Nat → Bool} {x y tailVal : ℝ}
    (hlamD : 0 < lamD)
    (hcLo : ((cLoP : ℝ) - (cLoN : ℝ)) / (D16 : ℝ) ≤ y - x)
    (hz1 : y - x ≤ ((z1p : ℝ) - (z1n : ℝ)) / (D16 : ℝ))
    (hlS : (aL : ℝ) * (x * (D16 : ℝ) + (BIAS : ℝ)) + ((bLp' : ℝ) - (bLn' : ℝ)) ≤
           (dL : ℝ) * (y * (D16 : ℝ) + (BIAS : ℝ)))
    (huS : (dU : ℝ) * (y * (D16 : ℝ) + (BIAS : ℝ)) ≤
           (aU : ℝ) * (x * (D16 : ℝ) + (BIAS : ℝ)) + ((bUp' : ℝ) - (bUn' : ℝ))) :
    ∀ (rX rY : List Nat) (x0u yc0u : Nat) (nX : List PlzNxtCell) (w idx : Nat) (ws : List Nat),
      checkStrictSortedNat (x0u :: rX) = true →
      rY.length = rX.length →
      PlzNxtCellsSorted dL bLn' dU bUn' nX →
      (∃ c ∈ nX, PlzNxtCellOk dL bLn' dU bUn' lamD y tailVal c) →
      plzCheckICPS cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
        shP shN (Nat.add (Nat.mul 64 lamNp) (Nat.mul mNeg lamD))
        (Nat.add (Nat.mul 64 lamNn) (Nat.mul mPos lamD))
        lamD (Nat.mul 64 lamD) cAddP cAddN
        (plzActiveLoBin (Nat.add shP z1n) (Nat.add shN z1p))
        (plzActiveHiBin (Nat.add shP cLoN) (Nat.add shN cLoP))
        usePsi k nX (plzBuildCurX aL bLp' aU bUp' x0u rX) yc0u rY w idx ws = true →
      SegListNatHolds (x0u :: rX) (yc0u :: rY) x
        ((if usePsi then psiHatR (((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + x - y) else 0) +
         (((lamNp : ℝ) - (lamNn : ℝ)) / (lamD : ℝ)) * (y - x) +
         (((mNeg : ℝ) - (mPos : ℝ)) / 64) * (y - x) +
         (((cAddN : ℝ) - (cAddP : ℝ)) / (64 * (D16 : ℝ))) + tailVal) := by
  intro rX; induction rX with
  | nil => intro rY _ _ _ _ _ _ _ _ _ _ _; cases rY <;> trivial
  | cons x1u rX' ih =>
    intro rY x0u yc0u nX w idx ws hxs hxlen hnsort hnmem hchk
    cases rY with
    | nil => simp at hxlen
    | cons yc1u rY' =>
      obtain ⟨_, _, _, heq, hx01, _⟩ := checkStrictSortedNat_head hxs
      injection heq with h1 h2; injection h2 with h3 _; subst h1; subst h3
      have hdx : 0 < Nat.sub x1u x0u := by simp only [Nat.sub_eq]; omega
      have hdxR : ((Nat.sub x1u x0u : Nat) : ℝ) = (x1u : ℝ) - (x0u : ℝ) :=
        sub_cast_of_ble (Nat.ble_eq.mpr hx01.le)
      unfold plzBuildCurX plzCheckICPS at hchk; dsimp only at hchk
      set snX := plzSkipJLeft (Nat.add x0u cLoP) (Nat.add (Nat.mul aL x0u) bLp') cLoN nX
      have htail_ok : ∀ (w1 idx1 : Nat) (ws1 : List Nat),
          plzCheckICPS cLoP cLoN z1p z1n aL dL bLp' bLn' aU dU bUp' bUn'
            shP shN (Nat.add (Nat.mul 64 lamNp) (Nat.mul mNeg lamD))
            (Nat.add (Nat.mul 64 lamNn) (Nat.mul mPos lamD))
            lamD (Nat.mul 64 lamD) cAddP cAddN
            (plzActiveLoBin (Nat.add shP z1n) (Nat.add shN z1p))
            (plzActiveHiBin (Nat.add shP cLoN) (Nat.add shN cLoP))
            usePsi k snX (plzBuildCurX aL bLp' aU bUp' x1u rX') yc1u rY' w1 idx1 ws1 = true →
          SegListNatHolds (x1u :: rX') (yc1u :: rY') x
            ((if usePsi then psiHatR (((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + x - y) else 0) +
             (((lamNp : ℝ) - (lamNn : ℝ)) / (lamD : ℝ)) * (y - x) +
             (((mNeg : ℝ) - (mPos : ℝ)) / 64) * (y - x) +
             (((cAddN : ℝ) - (cAddP : ℝ)) / (64 * (D16 : ℝ))) + tailVal) := by
        intro w1 idx1 ws1 hk1
        cases rX' with
        | nil => cases rY' <;> trivial
        | cons x2u rX'' =>
          by_cases hx1_le : uReal x1u ≤ x
          · have hx0_le : uReal x0u ≤ x := by
              have hle : uReal x0u ≤ uReal x1u := by
                unfold uReal; have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
                exact div_le_div_of_nonneg_right (by have h' : (x0u : ℝ) ≤ (x1u : ℝ) := (by exact_mod_cast hx01.le); linarith) hD16.le
              linarith
            have ⟨hsn_sort, hsn_mem⟩ := plzSkipJLeft_preserves hx0_le hcLo hlS nX hnsort hnmem
            exact ih rY' x1u yc1u snX w1 idx1 ws1 (checkStrictSortedNat_tail hxs)
              (by simp at hxlen ⊢; omega) hsn_sort hsn_mem hk1
          · exact segListNatHolds_of_lt_first (x2u :: rX'') (yc1u :: rY') x1u x _ (checkStrictSortedNat_tail hxs) (by linarith)
      cases hb : Nat.ble yc0u yc1u with
      | true =>
        rw [hb] at hchk
        have hd : ((Nat.sub yc1u yc0u : Nat) : ℝ) - (0 : Nat) = (yc1u : ℝ) - (yc0u : ℝ) := by
          simp only [Nat.cast_zero, sub_zero]; exact sub_cast_of_ble hb
        refine ⟨fun hx0' hx1' => ?_, ?_⟩
        · have ⟨hsn_sort, hsn_mem⟩ := plzSkipJLeft_preserves hx0' hcLo hlS nX hnsort hnmem
          have hju := plzCheckJActiveCPS_sound (yc0u := yc0u) (dycp := Nat.sub yc1u yc0u) (dycn := 0)
            (lamNp := lamNp) (lamNn := lamNn) (mPos := mPos) (mNeg := mNeg)
            hdx hlamD hx0' hx1'
            (by simp only [Nat.mul_eq, Nat.cast_zero]; push_cast; ring)
            (by simp only [Nat.mul_eq, Nat.cast_zero]; push_cast; ring)
            hcLo hz1 hlS huS snX w idx ws hsn_sort hsn_mem hchk
          unfold evalSegU; rw [hd, hdxR] at hju; exact hju
        · obtain ⟨w1, idx1, ws1, hk1⟩ := plzCheckJActiveCPS_cont _ _ _ _ hchk
          exact htail_ok w1 idx1 ws1 hk1
      | false =>
        rw [hb] at hchk
        have hlt : yc1u < yc0u := ble_false_lt hb
        have hd : (0 : Nat) - ((Nat.sub yc0u yc1u : Nat) : ℝ) = (yc1u : ℝ) - (yc0u : ℝ) := by
          simp only [Nat.cast_zero, zero_sub]
          have := sub_cast_of_ble (Nat.ble_eq.mpr hlt.le); linarith
        refine ⟨fun hx0' hx1' => ?_, ?_⟩
        · have ⟨hsn_sort, hsn_mem⟩ := plzSkipJLeft_preserves hx0' hcLo hlS nX hnsort hnmem
          have hju := plzCheckJActiveCPS_sound (yc0u := yc0u) (dycp := 0) (dycn := Nat.sub yc0u yc1u)
            (lamNp := lamNp) (lamNn := lamNn) (mPos := mPos) (mNeg := mNeg)
            hdx hlamD hx0' hx1'
            (by simp only [Nat.mul_eq, Nat.cast_zero]; push_cast; ring)
            (by simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_zero]; push_cast; ring)
            hcLo hz1 hlS huS snX w idx ws hsn_sort hsn_mem hchk
          unfold evalSegU; rw [hd, hdxR] at hju; exact hju
        · obtain ⟨w1, idx1, ws1, hk1⟩ := plzCheckJActiveCPS_cont _ _ _ _ hchk
          exact htail_ok w1 idx1 ws1 hk1

private theorem plzRunRowCPS_cont {usePsi : Bool} {shP shN lamD t64l aL dL bLp' bLn' aU dU bUp' bUn' : Nat}
    {curX : List PlzCurX} {nxtCells : List PlzNxtCell} {yc0u : Nat} {yrR : List Nat}
    {loU hiU lamNpEff lamNnEff cAddP cAddN : Nat}
    {k : Nat → Nat → List Nat → Bool} {w idx : Nat} {ws : List Nat}
    (h : plzRunRowCPS usePsi shP shN lamD t64l aL dL bLp' bLn' aU dU bUp' bUn' curX nxtCells yc0u yrR
      loU hiU lamNpEff lamNnEff cAddP cAddN k w idx ws = true) :
    ∃ w' idx' ws', k w' idx' ws' = true := by
  unfold plzRunRowCPS at h; exact plzCheckICPS_cont _ _ _ _ _ _ _ h

private theorem plzRunRowCPS_sound {usePsi : Bool} {shP shN lamNp lamNn mPos mNeg lamD aL dL bLp' bLn' aU dU bUp' bUn' : Nat}
    {x0u yc0u : Nat} {rX rY : List Nat} {nxtCells : List PlzNxtCell}
    {loU hiU cAddP cAddN : Nat} {k : Nat → Nat → List Nat → Bool} {w idx : Nat} {ws : List Nat} {x y tailVal : ℝ}
    (hlamD : 0 < lamD)
    (hxs : checkStrictSortedNat (x0u :: rX) = true) (hxlen : rY.length = rX.length)
    (hnsort : PlzNxtCellsSorted dL bLn' dU bUn' nxtCells)
    (hnmem : ∃ c ∈ nxtCells, PlzNxtCellOk dL bLn' dU bUn' lamD y tailVal c)
    (hlo : uReal loU ≤ y - x) (hhi : y - x ≤ uReal hiU)
    (hlS : (aL : ℝ) * (x * (D16 : ℝ) + (BIAS : ℝ)) + ((bLp' : ℝ) - (bLn' : ℝ)) ≤
           (dL : ℝ) * (y * (D16 : ℝ) + (BIAS : ℝ)))
    (huS : (dU : ℝ) * (y * (D16 : ℝ) + (BIAS : ℝ)) ≤
           (aU : ℝ) * (x * (D16 : ℝ) + (BIAS : ℝ)) + ((bUp' : ℝ) - (bUn' : ℝ)))
    (hchk : plzRunRowCPS usePsi shP shN lamD (Nat.mul 64 lamD) aL dL bLp' bLn' aU dU bUp' bUn'
      (plzBuildCurX aL bLp' aU bUp' x0u rX) nxtCells yc0u rY loU hiU
      (Nat.add (Nat.mul 64 lamNp) (Nat.mul mNeg lamD))
      (Nat.add (Nat.mul 64 lamNn) (Nat.mul mPos lamD))
      cAddP cAddN k w idx ws = true) :
    SegListNatHolds (x0u :: rX) (yc0u :: rY) x
      ((if usePsi then psiHatR (((shP : ℝ) - (shN : ℝ)) / (D16 : ℝ) + x - y) else 0) +
       (((lamNp : ℝ) - (lamNn : ℝ)) / (lamD : ℝ)) * (y - x) +
       (((mNeg : ℝ) - (mPos : ℝ)) / 64) * (y - x) +
       (((cAddN : ℝ) - (cAddP : ℝ)) / (64 * (D16 : ℝ))) + tailVal) := by
  dsimp only [plzRunRowCPS] at hchk
  exact plzCheckICPS_sound hlamD (by rw [splitU_div_eq]; exact hlo) (by rw [splitU_div_eq]; exact hhi)
    hlS huS rX rY x0u yc0u nxtCells w idx ws hxs hxlen hnsort hnmem hchk

private theorem plzCheckRpsPairCPS_cont {enforceLov usePsi : Bool}
    {shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn' : Nat}
    {curX : List PlzCurX} {nxtX : List PlzNxtX}
    {lovLbU splitUVal dzc mzc yc0u : Nat} {yrR : List Nat}
    {nz0u nz1u yn0u : Nat} {ynR : List Nat} {mzn : Nat}
    {k : Nat → Nat → List Nat → Bool} {w idx : Nat} {ws : List Nat}
    (h : plzCheckRpsPairCPS enforceLov usePsi shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn'
      curX nxtX lovLbU splitUVal dzc mzc yc0u yrR nz0u nz1u yn0u ynR mzn k w idx ws = true) :
    ∃ w' idx' ws', k w' idx' ws' = true := by
  unfold plzCheckRpsPairCPS at h; dsimp only at h
  cases enforceLov with
  | false => dsimp only at h; exact plzRunRowCPS_cont h
  | true =>
    cases mzc with
    | zero => dsimp only at h; exact plzRunRowCPS_cont h
    | succ mzc' =>
      dsimp only at h
      cases hble2 : Nat.ble splitUVal (match Nat.ble lovLbU nz0u with | true => nz0u | false => lovLbU) with
      | true => rw [hble2] at h; dsimp only at h; exact plzRunRowCPS_cont h
      | false =>
        rw [hble2] at h; dsimp only at h
        obtain ⟨w1, idx1, ws1, hk1⟩ := plzRunRowCPS_cont h
        cases hble1 : Nat.ble nz1u splitUVal with
        | true => rw [hble1] at hk1; dsimp only at hk1; exact ⟨w1, idx1, ws1, hk1⟩
        | false => rw [hble1] at hk1; dsimp only at hk1; exact plzRunRowCPS_cont hk1

private theorem plzMatchZeroAdd (m a b : Nat) :
    (match m with | 0 => a | _ => Nat.add a (Nat.mul m b)) = Nat.add a (Nat.mul m b) := by
  cases m <;> simp [Nat.add_eq, Nat.mul_eq]

private theorem plzMatchZeroMul (m a : Nat) :
    (match m with | 0 => 0 | _ => Nat.mul m a) = Nat.mul m a := by
  cases m <;> simp [Nat.mul_eq]

private theorem plzCheckRpsPairCPS_sound {sh16 : Int} {spec : BellmanStepSpec}
    {x0u y0u z0c z1c lovLbU splitUVal mzc yc0u nz0u nz1u yn0u mzn : Nat}
    {curXr nxtXr yrR ynR : List Nat}
    {k : Nat → Nat → List Nat → Bool} {w idx : Nat} {ws : List Nat} {x y zc tailVal : ℝ}
    (hcurXs : checkStrictSortedNat (x0u :: curXr) = true)
    (hnxtXs : checkStrictSortedNat (y0u :: nxtXr) = true)
    (hlenR : yrR.length = curXr.length) (hynR : ynR.length = nxtXr.length)
    (hylo : uReal y0u ≤ y) (hyhi : y ≤ uReal (listLastNat (y0u :: nxtXr)))
    (haL0 : 0 ≤ spec.lStep.aN) (hdL0 : 0 < spec.lStep.aD)
    (haU0 : 0 ≤ spec.uStep.aN) (hdU0 : 0 < spec.uStep.aD) (hlamD : 0 < spec.lamD)
    (hz01c : z0c ≤ z1c) (hzc0 : uReal z0c ≤ zc) (hzc1 : zc ≤ uReal z1c)
    (hlovEq : spec.enforceLov = true → uReal lovLbU = uReal z0c - (spec.lov16 : ℝ) / (D16 : ℝ))
    (hl_xy : spec.lStep.evalR x ≤ y) (hu_xy : y ≤ spec.uStep.evalR x)
    (hlov : spec.enforceLov = true → zc - (spec.lov16 : ℝ) / (D16 : ℝ) ≤ y - x)
    (hzx0 : uReal nz0u ≤ y - x) (hzx1 : y - x ≤ uReal nz1u)
    (hsegN : SegListNatHolds (y0u :: nxtXr) (yn0u :: ynR) y (tailVal + ((mzn : ℝ) / 64) * ((y - x) - uReal nz0u)))
    (hchk : plzCheckRpsPairCPS spec.enforceLov spec.usePsi (splitI sh16).1 (splitI sh16).2
      (Nat.mul 64 (splitI spec.lamN).1) (Nat.mul 64 (splitI spec.lamN).2)
      spec.lamD.toNat (Nat.mul 64 spec.lamD.toNat)
      spec.lStep.aN.toNat spec.lStep.aD.toNat
      (Nat.add (Nat.mul spec.lStep.aD.toNat BIAS) (splitI spec.lStep.bN).1)
      (Nat.add (Nat.mul spec.lStep.aN.toNat BIAS) (splitI spec.lStep.bN).2)
      spec.uStep.aN.toNat spec.uStep.aD.toNat
      (Nat.add (Nat.mul spec.uStep.aD.toNat BIAS) (splitI spec.uStep.bN).1)
      (Nat.add (Nat.mul spec.uStep.aN.toNat BIAS) (splitI spec.uStep.bN).2)
      (plzBuildCurX spec.lStep.aN.toNat (Nat.add (Nat.mul spec.lStep.aD.toNat BIAS) (splitI spec.lStep.bN).1)
        spec.uStep.aN.toNat (Nat.add (Nat.mul spec.uStep.aD.toNat BIAS) (splitI spec.uStep.bN).1) x0u curXr)
      (plzBuildNxtX spec.lStep.aD.toNat (Nat.add (Nat.mul spec.lStep.aN.toNat BIAS) (splitI spec.lStep.bN).2)
        spec.uStep.aD.toNat (Nat.add (Nat.mul spec.uStep.aN.toNat BIAS) (splitI spec.uStep.bN).2) y0u nxtXr)
      lovLbU splitUVal (Nat.sub z1c z0c) mzc yc0u yrR nz0u nz1u yn0u ynR mzn k w idx ws = true) :
    SegListNatHolds (x0u :: curXr) (yc0u :: yrR) x
      ((if spec.usePsi then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + x - y) else 0) +
       ((spec.lamN : ℝ) / (spec.lamD : ℝ)) * (y - x) + tailVal +
       ((mzc : ℝ) / 64) * (zc - uReal z0c)) := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  have hlamD_pos : 0 < spec.lamD.toNat := by omega
  have hlamDR : (spec.lamD.toNat : ℝ) = (spec.lamD : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hsh : ((splitI sh16).1 : ℝ) - ((splitI sh16).2 : ℝ) = (sh16 : ℝ) := splitI_eq sh16
  have hlamN : ((splitI spec.lamN).1 : ℝ) - ((splitI spec.lamN).2 : ℝ) = (spec.lamN : ℝ) := splitI_eq spec.lamN
  have hlS := shifted_lStep_ineq haL0 hdL0 hl_xy
  have huS := shifted_uStep_ineq haU0 hdU0 hu_xy
  have hdzcR : ((Nat.sub z1c z0c : Nat) : ℝ) = (z1c : ℝ) - (z0c : ℝ) := sub_cast_of_ble (Nat.ble_eq.mpr hz01c)
  set nxtCells := plzBuildNxtCells (Nat.mul 64 spec.lamD.toNat)
    (plzBuildNxtX spec.lStep.aD.toNat (Nat.add (Nat.mul spec.lStep.aN.toNat BIAS) (splitI spec.lStep.bN).2)
      spec.uStep.aD.toNat (Nat.add (Nat.mul spec.uStep.aN.toNat BIAS) (splitI spec.uStep.bN).2) y0u nxtXr) yn0u ynR
  have hnsort := plzBuildNxtCells_sorted (dL := spec.lStep.aD.toNat)
    (bLn' := Nat.add (Nat.mul spec.lStep.aN.toNat BIAS) (splitI spec.lStep.bN).2)
    (dU := spec.uStep.aD.toNat)
    (bUn' := Nat.add (Nat.mul spec.uStep.aN.toNat BIAS) (splitI spec.uStep.bN).2)
    (t64l := Nat.mul 64 spec.lamD.toNat) nxtXr y0u yn0u ynR hnxtXs
  have hnmem := plzBuildNxtCells_mem (dL := spec.lStep.aD.toNat)
    (bLn' := Nat.add (Nat.mul spec.lStep.aN.toNat BIAS) (splitI spec.lStep.bN).2)
    (dU := spec.uStep.aD.toNat)
    (bUn' := Nat.add (Nat.mul spec.uStep.aN.toNat BIAS) (splitI spec.uStep.bN).2)
    (lamD := spec.lamD.toNat) nxtXr y0u yn0u ynR y (tailVal + ((mzn : ℝ) / 64) * ((y - x) - uReal nz0u))
    hnxtXs hynR hylo hyhi hsegN
  unfold plzCheckRpsPairCPS at hchk; dsimp only at hchk
  rw [plzMatchZeroAdd mzn, plzMatchZeroMul mzn, plzMatchZeroMul mzn] at hchk
  have hlov_lb : spec.enforceLov = true → uReal lovLbU ≤ y - x := fun he => by
    rw [hlovEq he]; linarith [hlov he]
  set cLoU := match spec.enforceLov with
    | true => match Nat.ble lovLbU nz0u with | true => nz0u | false => lovLbU
    | false => nz0u
  have hcLoU_le : uReal cLoU ≤ y - x := by
    dsimp only [cLoU]; cases he : spec.enforceLov
    · exact hzx0
    · cases Nat.ble lovLbU nz0u
      · exact hlov_lb he
      · exact hzx0
  have case1_ok : ∀ (loU hiU : Nat) (k1 : Nat → Nat → List Nat → Bool) (w0 idx0 : Nat) (ws0 : List Nat),
      uReal loU ≤ y - x → y - x ≤ uReal hiU →
      plzRunRowCPS spec.usePsi (splitI sh16).1 (splitI sh16).2 spec.lamD.toNat (Nat.mul 64 spec.lamD.toNat)
        spec.lStep.aN.toNat spec.lStep.aD.toNat
        (Nat.add (Nat.mul spec.lStep.aD.toNat BIAS) (splitI spec.lStep.bN).1)
        (Nat.add (Nat.mul spec.lStep.aN.toNat BIAS) (splitI spec.lStep.bN).2)
        spec.uStep.aN.toNat spec.uStep.aD.toNat
        (Nat.add (Nat.mul spec.uStep.aD.toNat BIAS) (splitI spec.uStep.bN).1)
        (Nat.add (Nat.mul spec.uStep.aN.toNat BIAS) (splitI spec.uStep.bN).2)
        (plzBuildCurX spec.lStep.aN.toNat (Nat.add (Nat.mul spec.lStep.aD.toNat BIAS) (splitI spec.lStep.bN).1)
          spec.uStep.aN.toNat (Nat.add (Nat.mul spec.uStep.aD.toNat BIAS) (splitI spec.uStep.bN).1) x0u curXr)
        nxtCells yc0u yrR loU hiU
        (Nat.mul 64 (splitI spec.lamN).1)
        (Nat.add (Nat.mul 64 (splitI spec.lamN).2) (Nat.mul mzn spec.lamD.toNat))
        (Nat.mul mzn (splitU nz0u).2)
        (Nat.add (Nat.mul mzn (splitU nz0u).1) (Nat.mul mzc (Nat.sub z1c z0c))) k1 w0 idx0 ws0 = true →
      SegListNatHolds (x0u :: curXr) (yc0u :: yrR) x
        ((if spec.usePsi then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + x - y) else 0) +
         ((spec.lamN : ℝ) / (spec.lamD : ℝ)) * (y - x) + tailVal +
         ((mzc : ℝ) / 64) * (zc - uReal z0c)) := by
    intro loU hiU k1 w0 idx0 ws0 hlo' hhi' hc1
    have hmn0 : Nat.add (Nat.mul 64 (splitI spec.lamN).1) (Nat.mul 0 spec.lamD.toNat) = Nat.mul 64 (splitI spec.lamN).1 := by
      simp only [Nat.add_eq, Nat.mul_eq, Nat.zero_mul, Nat.add_zero]
    have hiu := plzRunRowCPS_sound (lamNp := (splitI spec.lamN).1) (lamNn := (splitI spec.lamN).2)
      (mPos := mzn) (mNeg := 0) hlamD_pos hcurXs hlenR hnsort hnmem hlo' hhi' hlS huS (by rw [hmn0]; exact hc1)
    rw [hsh, hlamN, hlamDR] at hiu
    refine segListNatHolds_of_le ?_ hiu
    have hcn : ((((Nat.add (Nat.mul mzn (splitU nz0u).1) (Nat.mul mzc (Nat.sub z1c z0c)) : Nat) : ℝ) -
        ((Nat.mul mzn (splitU nz0u).2 : Nat) : ℝ)) / (64 * (D16 : ℝ))) =
        ((mzn : ℝ) / 64) * uReal nz0u + ((mzc : ℝ) / 64) * (uReal z1c - uReal z0c) := by
      simp only [Nat.add_eq, Nat.mul_eq]; push_cast
      rw [hdzcR]
      have hsu := splitU_eq nz0u
      unfold uReal; field_simp [hD16.ne']; nlinarith
    rw [hcn]
    have hm : (0 : ℝ) ≤ (mzc : ℝ) / 64 := by positivity
    have hz_le : ((mzc : ℝ) / 64) * (zc - uReal z0c) ≤ ((mzc : ℝ) / 64) * (uReal z1c - uReal z0c) :=
      mul_le_mul_of_nonneg_left (by linarith) hm
    have hms : ((mzn : ℝ) / 64) * (y - x - uReal nz0u) =
        ((mzn : ℝ) / 64) * (y - x) - ((mzn : ℝ) / 64) * uReal nz0u := mul_sub _ _ _
    have hzn : (((0 : ℝ) - (mzn : ℝ)) / 64) * (y - x) = -(((mzn : ℝ) / 64) * (y - x)) := by ring
    simp only [Nat.cast_zero] at hiu ⊢; linarith
  have case2_ok : spec.enforceLov = true →
      ∀ (loU hiU : Nat) (k2 : Nat → Nat → List Nat → Bool) (w0 idx0 : Nat) (ws0 : List Nat),
      uReal loU ≤ y - x → y - x ≤ uReal hiU →
      plzRunRowCPS spec.usePsi (splitI sh16).1 (splitI sh16).2 spec.lamD.toNat (Nat.mul 64 spec.lamD.toNat)
        spec.lStep.aN.toNat spec.lStep.aD.toNat
        (Nat.add (Nat.mul spec.lStep.aD.toNat BIAS) (splitI spec.lStep.bN).1)
        (Nat.add (Nat.mul spec.lStep.aN.toNat BIAS) (splitI spec.lStep.bN).2)
        spec.uStep.aN.toNat spec.uStep.aD.toNat
        (Nat.add (Nat.mul spec.uStep.aD.toNat BIAS) (splitI spec.uStep.bN).1)
        (Nat.add (Nat.mul spec.uStep.aN.toNat BIAS) (splitI spec.uStep.bN).2)
        (plzBuildCurX spec.lStep.aN.toNat (Nat.add (Nat.mul spec.lStep.aD.toNat BIAS) (splitI spec.lStep.bN).1)
          spec.uStep.aN.toNat (Nat.add (Nat.mul spec.uStep.aD.toNat BIAS) (splitI spec.uStep.bN).1) x0u curXr)
        nxtCells yc0u yrR loU hiU
        (Nat.add (Nat.mul 64 (splitI spec.lamN).1) (Nat.mul mzc spec.lamD.toNat))
        (Nat.add (Nat.mul 64 (splitI spec.lamN).2) (Nat.mul mzn spec.lamD.toNat))
        (Nat.add (Nat.mul mzn (splitU nz0u).2) (Nat.mul mzc (splitU lovLbU).1))
        (Nat.add (Nat.mul mzn (splitU nz0u).1) (Nat.mul mzc (splitU lovLbU).2)) k2 w0 idx0 ws0 = true →
      SegListNatHolds (x0u :: curXr) (yc0u :: yrR) x
        ((if spec.usePsi then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + x - y) else 0) +
         ((spec.lamN : ℝ) / (spec.lamD : ℝ)) * (y - x) + tailVal +
         ((mzc : ℝ) / 64) * (zc - uReal z0c)) := by
    intro he loU hiU k2 w0 idx0 ws0 hlo' hhi' hc2
    have hiu := plzRunRowCPS_sound (lamNp := (splitI spec.lamN).1) (lamNn := (splitI spec.lamN).2)
      (mPos := mzn) (mNeg := mzc) hlamD_pos hcurXs hlenR hnsort hnmem hlo' hhi' hlS huS hc2
    rw [hsh, hlamN, hlamDR] at hiu
    refine segListNatHolds_of_le ?_ hiu
    have hcn : ((((Nat.add (Nat.mul mzn (splitU nz0u).1) (Nat.mul mzc (splitU lovLbU).2) : Nat) : ℝ) -
        ((Nat.add (Nat.mul mzn (splitU nz0u).2) (Nat.mul mzc (splitU lovLbU).1) : Nat) : ℝ)) / (64 * (D16 : ℝ))) =
        ((mzn : ℝ) / 64) * uReal nz0u - ((mzc : ℝ) / 64) * uReal lovLbU := by
      simp only [Nat.add_eq, Nat.mul_eq]; push_cast
      have hsu1 := splitU_eq nz0u; have hsu2 := splitU_eq lovLbU
      unfold uReal; field_simp [hD16.ne']; nlinarith
    rw [hcn]
    have hm : (0 : ℝ) ≤ (mzc : ℝ) / 64 := by positivity
    have hzc_le : zc - uReal z0c ≤ (y - x) - uReal lovLbU := by
      rw [hlovEq he]; linarith [hlov he]
    have hmul := mul_le_mul_of_nonneg_left hzc_le hm
    rw [mul_sub] at hmul
    have hms : ((mzn : ℝ) / 64) * (y - x - uReal nz0u) =
        ((mzn : ℝ) / 64) * (y - x) - ((mzn : ℝ) / 64) * uReal nz0u := mul_sub _ _ _
    have hsub : (((mzc : ℝ) - (mzn : ℝ)) / 64) * (y - x) =
        ((mzc : ℝ) / 64) * (y - x) - ((mzn : ℝ) / 64) * (y - x) := by ring
    linarith
  cases hds : (match spec.enforceLov with | true => (match mzc with | 0 => false | Nat.succ _ => true) | false => false) with
  | false =>
    rw [hds] at hchk; dsimp only at hchk
    rw [plzMatchZeroAdd mzc] at hchk
    exact case1_ok cLoU nz1u k w idx ws hcLoU_le hzx1 hchk
  | true =>
    rw [hds] at hchk; dsimp only at hchk
    have he : spec.enforceLov = true := by
      cases h' : spec.enforceLov; rw [h'] at hds; cases hds; rfl
    cases hc2 : Nat.ble splitUVal cLoU with
    | false =>
      rw [hc2] at hchk; dsimp only at hchk
      have hlt2 : cLoU < splitUVal := ble_false_lt hc2
      cases hc1 : Nat.ble nz1u splitUVal with
      | false =>
        rw [hc1] at hchk; dsimp only at hchk
        have hlo1 : Nat.ble cLoU splitUVal = true := Nat.ble_eq.mpr hlt2.le
        rw [hlo1] at hchk; dsimp only at hchk
        by_cases hysp : y - x ≤ uReal splitUVal
        · exact case2_ok he cLoU splitUVal _ w idx ws hcLoU_le hysp hchk
        · obtain ⟨w1, idx1, ws1, hk1⟩ := plzRunRowCPS_cont hchk
          exact case1_ok splitUVal nz1u k w1 idx1 ws1 (by linarith) hzx1 hk1
      | true =>
        rw [hc1] at hchk; dsimp only at hchk
        exact case2_ok he cLoU nz1u k w idx ws hcLoU_le hzx1 hchk
    | true =>
      rw [hc2] at hchk; dsimp only at hchk
      have hle2 : splitUVal ≤ cLoU := Nat.ble_eq.mp hc2
      have hlo1 : (match Nat.ble cLoU splitUVal with | true => splitUVal | false => cLoU) = cLoU := by
        cases h' : Nat.ble cLoU splitUVal with
        | false => rfl
        | true => have hle2' := Nat.ble_eq.mp h'; exact (show splitUVal = cLoU by omega)
      cases hc1 : Nat.ble nz1u splitUVal with
      | false =>
        rw [hc1, hlo1] at hchk
        exact case1_ok cLoU nz1u k w idx ws hcLoU_le hzx1 hchk
      | true =>
        rw [hc1] at hchk; dsimp only at hchk
        exact case1_ok cLoU nz1u k w idx ws hcLoU_le hzx1 hchk

private def PlzNxtZDesc : List PlzNxtZ → Prop
  | [] => True
  | .mk nz0u nz1u _ _ _ _ :: rest =>
    nz0u < nz1u ∧
    (∀ nz ∈ rest, match nz with | .mk _ nz1u' _ _ _ _ => nz1u' ≤ nz0u) ∧
    PlzNxtZDesc rest

private theorem plzBuildNxtZTopDown_spec {nxtXLen : Nat} :
    ∀ (nzRest : List Nat) (rY : List (Option (List Nat))) (rMZ : List Nat) (z0u : Nat)
      (acc res : List PlzNxtZ),
      (nzRest = [] ∨ checkStrictSortedNat (z0u :: nzRest) = true) →
      PlzNxtZDesc acc →
      (∀ nz ∈ acc, match nz with | .mk _ nz1u' _ _ _ _ => nz1u' ≤ z0u) →
      plzBuildNxtZTopDown nxtXLen z0u nzRest rY rMZ acc = some res →
      PlzNxtZDesc res ∧
      (∀ nz ∈ acc, nz ∈ res) ∧
      (∀ rp z0n z1n ynp mzn,
        (z0u :: nzRest)[rp]? = some z0n →
        (z0u :: nzRest)[rp + 1]? = some z1n →
        rY[rp]? = some (some ynp) →
        rMZ[rp]? = some mzn →
        ∃ yn0u ynR, ynp = yn0u :: ynR ∧ ynR.length + 1 = nxtXLen ∧
          PlzNxtZ.mk z0n z1n (decide (rp + 2 = (z0u :: nzRest).length)) yn0u ynR mzn ∈ res) := by
  intro nzRest; induction nzRest with
  | nil =>
    intro rY rMZ z0u acc res _ hdesc _ hbuild
    cases rY with
    | cons _ _ => simp [plzBuildNxtZTopDown] at hbuild
    | nil =>
      cases rMZ with
      | cons _ _ => simp [plzBuildNxtZTopDown] at hbuild
      | nil =>
        simp [plzBuildNxtZTopDown] at hbuild; subst hbuild
        refine ⟨hdesc, fun _ h => h, fun rp _ _ _ _ _ hz1 _ _ => ?_⟩
        simp at hz1
  | cons z1u restZ ih =>
    intro rY rMZ z0u acc res hss0 hdesc hall hbuild
    have hss : checkStrictSortedNat (z0u :: z1u :: restZ) = true := hss0.resolve_left (by simp)
    cases rY with
    | nil => simp [plzBuildNxtZTopDown] at hbuild
    | cons yOpt restY =>
      cases rMZ with
      | nil => simp [plzBuildNxtZTopDown] at hbuild
      | cons mzn0 restMZ =>
        obtain ⟨_, _, _, heq, hz01, _⟩ := checkStrictSortedNat_head hss
        injection heq with h1 h2; injection h2 with h3 _; subst h1; subst h3
        have hall1 : ∀ nz ∈ acc, match nz with | .mk _ nz1u' _ _ _ _ => nz1u' ≤ z1u := by
          intro nz hnz; have := hall nz hnz; cases nz; dsimp only at this ⊢; omega
        have htail_s : restZ = [] ∨ checkStrictSortedNat (z1u :: restZ) = true := by
          cases restZ with
          | nil => exact Or.inl rfl
          | cons z2u restZ' => exact Or.inr (checkStrictSortedNat_tail hss)
        cases yOpt with
        | none =>
          unfold plzBuildNxtZTopDown at hbuild
          have ⟨hd, hsub, hmem⟩ := ih restY restMZ z1u acc res htail_s hdesc hall1 hbuild
          refine ⟨hd, hsub, fun rp z0n z1n ynp mzn hz0 hz1 hy hm => ?_⟩
          cases rp with
          | zero => simp at hy
          | succ rp' =>
            simp only [List.getElem?_cons_succ] at hz0 hz1 hy hm
            have ⟨yn0u, ynR, hyp, hlen, hIn⟩ := hmem rp' z0n z1n ynp mzn hz0 hz1 hy hm
            have hdec : decide (rp' + 2 = (z1u :: restZ).length) = decide (rp' + 1 + 2 = (z0u :: z1u :: restZ).length) := by
              simp
            rw [hdec] at hIn
            exact ⟨yn0u, ynR, hyp, hlen, hIn⟩
        | some ynp0 =>
          unfold plzBuildNxtZTopDown at hbuild
          cases hlen : Nat.beq ynp0.length nxtXLen with
          | false => rw [hlen] at hbuild; cases hbuild
          | true =>
            rw [hlen] at hbuild
            have hlen_eq : ynp0.length = nxtXLen := Nat.eq_of_beq_eq_true hlen
            cases ynp0 with
            | nil => cases hbuild
            | cons yn0u0 ynR0 =>
              dsimp only at hbuild
              set isL0 := match restZ with | [] => true | _ :: _ => false
              set e0 := PlzNxtZ.mk z0u z1u isL0 yn0u0 ynR0 mzn0
              have hdesc1 : PlzNxtZDesc (e0 :: acc) := ⟨hz01, hall, hdesc⟩
              have hall1' : ∀ nz ∈ (e0 :: acc), match nz with | .mk _ nz1u' _ _ _ _ => nz1u' ≤ z1u := by
                intro nz hnz; simp only [List.mem_cons] at hnz
                rcases hnz with rfl | hnz'
                · exact le_rfl
                · exact hall1 nz hnz'
              have ⟨hd, hsub, hmem⟩ := ih restY restMZ z1u (e0 :: acc) res htail_s hdesc1 hall1' hbuild
              refine ⟨hd, fun nz hnz => hsub nz (List.mem_cons_of_mem _ hnz), fun rp z0n z1n ynp mzn hz0 hz1 hy hm => ?_⟩
              cases rp with
              | zero =>
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hz0 hz1 hy hm
                rcases hz0 with rfl; rcases hz1 with rfl; rcases hy with rfl; rcases hm with rfl
                have hisL : isL0 = decide (0 + 2 = (z0u :: z1u :: restZ).length) := by
                  cases restZ <;> rfl
                refine ⟨yn0u0, ynR0, rfl, by simp at hlen_eq; omega, ?_⟩
                rw [← hisL]
                exact hsub e0 List.mem_cons_self
              | succ rp' =>
                simp only [List.getElem?_cons_succ] at hz0 hz1 hy hm
                have ⟨yn0u, ynR, hyp, hlen', hIn⟩ := hmem rp' z0n z1n ynp mzn hz0 hz1 hy hm
                have hdec : decide (rp' + 2 = (z1u :: restZ).length) = decide (rp' + 1 + 2 = (z0u :: z1u :: restZ).length) := by
                  simp
                rw [hdec] at hIn
                exact ⟨yn0u, ynR, hyp, hlen', hIn⟩

private theorem plzDropAboveTopDown_spec (enforceLov hasAbove : Bool) (prevLovLb : Nat) :
    ∀ (l : List PlzNxtZ),
      PlzNxtZDesc l →
      PlzNxtZDesc (plzDropAboveTopDown enforceLov hasAbove prevLovLb l) ∧
      (∀ nz ∈ l, nz ∈ plzDropAboveTopDown enforceLov hasAbove prevLovLb l ∨
        (hasAbove = true ∧ (enforceLov = true → match nz with | .mk nz0u _ _ _ _ _ => prevLovLb ≤ nz0u))) := by
  intro l; induction l with
  | nil => intro _; exact ⟨trivial, fun _ h => by cases h⟩
  | cons hd rest ih =>
    rcases hd with ⟨nz0u, nz1u, isL, yn0u, ynR, mzn⟩
    intro hdesc
    rcases hdesc with ⟨h01, hall, hdesc_r⟩
    unfold plzDropAboveTopDown; dsimp only
    cases hasAbove with
    | false =>
      dsimp only
      exact ⟨⟨h01, hall, hdesc_r⟩, fun nz hnz => Or.inl hnz⟩
    | true =>
      cases enforceLov with
      | false =>
        dsimp only
        have ⟨hd_r, hmem_r⟩ := ih hdesc_r
        refine ⟨hd_r, fun nz hnz => ?_⟩
        simp only [List.mem_cons] at hnz
        rcases hnz with rfl | hnz'
        · exact Or.inr ⟨rfl, fun h => by cases h⟩
        · exact hmem_r nz hnz'
      | true =>
        dsimp only
        cases hble : Nat.ble prevLovLb nz0u with
        | false =>
          dsimp only
          exact ⟨⟨h01, hall, hdesc_r⟩, fun nz hnz => Or.inl hnz⟩
        | true =>
          dsimp only
          have ⟨hd_r, hmem_r⟩ := ih hdesc_r
          refine ⟨hd_r, fun nz hnz => ?_⟩
          simp only [List.mem_cons] at hnz
          rcases hnz with rfl | hnz'
          · exact Or.inr ⟨rfl, fun _ => Nat.ble_eq.mp hble⟩
          · exact hmem_r nz hnz'

private theorem plzCollectActiveTopDown_acc_sub (enforceLov : Bool) (lovLbU : Nat) :
    ∀ (l acc : List PlzNxtZ) (nz : PlzNxtZ),
      nz ∈ acc → nz ∈ plzCollectActiveTopDown enforceLov lovLbU l acc := by
  intro l; induction l with
  | nil => intro acc nz h; exact h
  | cons hd rest ih =>
    rcases hd with ⟨nz0u, nz1u, isL, yn0u, ynR, mzn⟩
    intro acc nz h
    unfold plzCollectActiveTopDown; dsimp only
    cases enforceLov with
    | false => dsimp only; exact ih _ nz (List.mem_cons_of_mem _ h)
    | true =>
      cases isL with
      | false =>
        dsimp only
        cases Nat.ble nz1u lovLbU <;> dsimp only
        · exact ih _ nz (List.mem_cons_of_mem _ h)
        · exact h
      | true =>
        dsimp only
        cases Nat.ble lovLbU nz1u <;> dsimp only
        · exact h
        · exact ih _ nz (List.mem_cons_of_mem _ h)

private theorem plzCollectActiveTopDown_mem {enforceLov : Bool} {lovLbU : Nat} {dx : ℝ}
    (hlov : enforceLov = true → uReal lovLbU ≤ dx) :
    ∀ (l acc : List PlzNxtZ) (nz : PlzNxtZ),
      PlzNxtZDesc l →
      nz ∈ l →
      (match nz with | .mk _ nz1u isL _ _ _ => dx ≤ uReal nz1u ∧ (dx < uReal nz1u ∨ isL = true)) →
      nz ∈ plzCollectActiveTopDown enforceLov lovLbU l acc := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  intro l; induction l with
  | nil => intro _ _ _ h; cases h
  | cons hd rest ih =>
    rcases hd with ⟨nz0u, nz1u, isL, yn0u, ynR, mzn⟩
    intro acc nz hdesc hmem hdx
    rcases hdesc with ⟨h01, hall, hdesc_r⟩
    unfold plzCollectActiveTopDown; dsimp only
    have hcont : nz ∈ plzCollectActiveTopDown enforceLov lovLbU rest (PlzNxtZ.mk nz0u nz1u isL yn0u ynR mzn :: acc) := by
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact plzCollectActiveTopDown_acc_sub enforceLov lovLbU rest _ _ List.mem_cons_self
      · exact ih _ nz hdesc_r hmem' hdx
    have hrest_contra : enforceLov = true → nz1u ≤ lovLbU → nz ∈ rest → False := by
      intro he hle_hd hmem'
      have hlb := hlov he
      have hnz_le := hall nz hmem'
      rcases nz with ⟨nz0u', nz1u', isL', yn0u', ynR', mzn'⟩
      dsimp only at hnz_le hdx
      have hltR : (nz1u' : ℝ) < (lovLbU : ℝ) := by exact_mod_cast (show nz1u' < lovLbU by omega)
      have : uReal nz1u' < uReal lovLbU := div_lt_div_of_pos_right (by linarith) hD16
      linarith
    cases he : enforceLov with
    | false => dsimp only; rw [he] at hcont; exact hcont
    | true =>
      have hlb := hlov he
      cases isL with
      | false =>
        dsimp only
        cases hble : Nat.ble nz1u lovLbU with
        | false => dsimp only; rw [he] at hcont; exact hcont
        | true =>
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · rcases hdx with ⟨_, hdx1s⟩
            have hle : (nz1u : ℝ) ≤ (lovLbU : ℝ) := ble_true_R hble
            have : uReal nz1u ≤ uReal lovLbU := div_le_div_of_nonneg_right (by linarith) hD16.le
            rcases hdx1s with hlt | hf
            · linarith
            · cases hf
          · exact False.elim (hrest_contra he (Nat.ble_eq.mp hble) hmem')
      | true =>
        dsimp only
        cases hble : Nat.ble lovLbU nz1u with
        | true => dsimp only; rw [he] at hcont; exact hcont
        | false =>
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · rcases hdx with ⟨hdx1, _⟩
            have hlt : (nz1u : ℝ) < (lovLbU : ℝ) := ble_false_R hble
            have : uReal nz1u < uReal lovLbU := div_lt_div_of_pos_right (by linarith) hD16
            linarith
          · exact False.elim (hrest_contra he (by have := ble_false_lt hble; omega) hmem')

private theorem plzRunActiveListCPS_cont {enforceLov usePsi : Bool}
    {shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn' : Nat}
    {curX : List PlzCurX} {nxtX : List PlzNxtX}
    {lovLbU splitUVal dzc mzc yc0u : Nat} {yrR : List Nat}
    {k : Nat → Nat → List Nat → Bool} :
    ∀ (act : List PlzNxtZ) (w idx : Nat) (ws : List Nat),
      plzRunActiveListCPS enforceLov usePsi shP shN lamNp64 lamNn64 lamD t64l aL dL bLp' bLn' aU dU bUp' bUn'
        curX nxtX lovLbU splitUVal dzc mzc yc0u yrR k act w idx ws = true →
      ∃ w' idx' ws', k w' idx' ws' = true := by
  intro act; induction act with
  | nil => intro w idx ws h; exact ⟨w, idx, ws, h⟩
  | cons hd rest ih =>
    rcases hd with ⟨nz0u, nz1u, isL, yn0u, ynR, mzn⟩
    intro w idx ws h
    unfold plzRunActiveListCPS at h
    obtain ⟨w1, idx1, ws1, hk1⟩ := plzCheckRpsPairCPS_cont h
    exact ih w1 idx1 ws1 hk1

private theorem plzRunActiveListCPS_sound {sh16 : Int} {spec : BellmanStepSpec}
    {x0u y0u z0c z1c lovLbU splitUVal mzc yc0u nz0u nz1u yn0u mzn : Nat} {isL : Bool}
    {curXr nxtXr yrR ynR : List Nat}
    {k : Nat → Nat → List Nat → Bool} {x y zc tailVal : ℝ}
    (hcurXs : checkStrictSortedNat (x0u :: curXr) = true)
    (hnxtXs : checkStrictSortedNat (y0u :: nxtXr) = true)
    (hlenR : yrR.length = curXr.length) (hynR : ynR.length = nxtXr.length)
    (hylo : uReal y0u ≤ y) (hyhi : y ≤ uReal (listLastNat (y0u :: nxtXr)))
    (haL0 : 0 ≤ spec.lStep.aN) (hdL0 : 0 < spec.lStep.aD)
    (haU0 : 0 ≤ spec.uStep.aN) (hdU0 : 0 < spec.uStep.aD) (hlamD : 0 < spec.lamD)
    (hz01c : z0c ≤ z1c) (hzc0 : uReal z0c ≤ zc) (hzc1 : zc ≤ uReal z1c)
    (hlovEq : spec.enforceLov = true → uReal lovLbU = uReal z0c - (spec.lov16 : ℝ) / (D16 : ℝ))
    (hl_xy : spec.lStep.evalR x ≤ y) (hu_xy : y ≤ spec.uStep.evalR x)
    (hlov : spec.enforceLov = true → zc - (spec.lov16 : ℝ) / (D16 : ℝ) ≤ y - x)
    (hzx0 : uReal nz0u ≤ y - x) (hzx1 : y - x ≤ uReal nz1u)
    (hsegN : SegListNatHolds (y0u :: nxtXr) (yn0u :: ynR) y (tailVal + ((mzn : ℝ) / 64) * ((y - x) - uReal nz0u))) :
    ∀ (act : List PlzNxtZ) (w idx : Nat) (ws : List Nat),
      PlzNxtZ.mk nz0u nz1u isL yn0u ynR mzn ∈ act →
      plzRunActiveListCPS spec.enforceLov spec.usePsi (splitI sh16).1 (splitI sh16).2
        (Nat.mul 64 (splitI spec.lamN).1) (Nat.mul 64 (splitI spec.lamN).2)
        spec.lamD.toNat (Nat.mul 64 spec.lamD.toNat)
        spec.lStep.aN.toNat spec.lStep.aD.toNat
        (Nat.add (Nat.mul spec.lStep.aD.toNat BIAS) (splitI spec.lStep.bN).1)
        (Nat.add (Nat.mul spec.lStep.aN.toNat BIAS) (splitI spec.lStep.bN).2)
        spec.uStep.aN.toNat spec.uStep.aD.toNat
        (Nat.add (Nat.mul spec.uStep.aD.toNat BIAS) (splitI spec.uStep.bN).1)
        (Nat.add (Nat.mul spec.uStep.aN.toNat BIAS) (splitI spec.uStep.bN).2)
        (plzBuildCurX spec.lStep.aN.toNat (Nat.add (Nat.mul spec.lStep.aD.toNat BIAS) (splitI spec.lStep.bN).1)
          spec.uStep.aN.toNat (Nat.add (Nat.mul spec.uStep.aD.toNat BIAS) (splitI spec.uStep.bN).1) x0u curXr)
        (plzBuildNxtX spec.lStep.aD.toNat (Nat.add (Nat.mul spec.lStep.aN.toNat BIAS) (splitI spec.lStep.bN).2)
          spec.uStep.aD.toNat (Nat.add (Nat.mul spec.uStep.aN.toNat BIAS) (splitI spec.uStep.bN).2) y0u nxtXr)
        lovLbU splitUVal (Nat.sub z1c z0c) mzc yc0u yrR k act w idx ws = true →
      SegListNatHolds (x0u :: curXr) (yc0u :: yrR) x
        ((if spec.usePsi then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + x - y) else 0) +
         ((spec.lamN : ℝ) / (spec.lamD : ℝ)) * (y - x) + tailVal +
         ((mzc : ℝ) / 64) * (zc - uReal z0c)) := by
  intro act; induction act with
  | nil => intro _ _ _ h; cases h
  | cons hd rest ih =>
    rcases hd with ⟨nz0u', nz1u', isL', yn0u', ynR', mzn'⟩
    intro w idx ws hmem hchk
    unfold plzRunActiveListCPS at hchk
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | hmem'
    · cases heq
      exact plzCheckRpsPairCPS_sound hcurXs hnxtXs hlenR hynR hylo hyhi haL0 hdL0 haU0 hdU0 hlamD
        hz01c hzc0 hzc1 hlovEq hl_xy hu_xy hlov hzx0 hzx1 hsegN hchk
    · obtain ⟨w1, idx1, ws1, hk1⟩ := plzCheckRpsPairCPS_cont hchk
      exact ih w1 idx1 ws1 hmem' hk1

private theorem plzRunEmptyListCPS_cont {enforceLov : Bool} {aL dL bLp' bLn' aU dU bUp' bUn' x0u : Nat}
    {curXr : List Nat} {y0u : Nat} {nxtXr : List Nat} {lovLbU : Nat} {k : Nat → Nat → List Nat → Bool} :
    ∀ (act : List PlzNxtZ) (w idx : Nat) (ws : List Nat),
      plzRunEmptyListCPS enforceLov aL dL bLp' bLn' aU dU bUp' bUn' x0u curXr y0u nxtXr lovLbU k act w idx ws = true →
      ∃ w' idx' ws', k w' idx' ws' = true := by
  intro act; induction act with
  | nil => intro w idx ws h; exact ⟨w, idx, ws, h⟩
  | cons hd rest ih =>
    rcases hd with ⟨nz0u, nz1u, isL, yn0u, ynR, mzn⟩
    intro w idx ws h
    unfold plzRunEmptyListCPS at h; dsimp only at h
    obtain ⟨w1, idx1, ws1, hk1⟩ := checkEmptyIU_cont curXr x0u w idx ws h
    exact ih w1 idx1 ws1 hk1

private theorem plzRunEmptyListCPS_sound {spec : BellmanStepSpec}
    {x0u y0u lovLbU nz0u nz1u yn0u mzn : Nat} {isL : Bool} {curXr nxtXr ynR : List Nat}
    {k : Nat → Nat → List Nat → Bool} {x y : ℝ}
    (hcurXs : checkStrictSortedNat (x0u :: curXr) = true)
    (hnxtXs : checkStrictSortedNat (y0u :: nxtXr) = true)
    (hxlo : uReal x0u ≤ x) (hxhi : x ≤ uReal (listLastNat (x0u :: curXr)))
    (hylo : uReal y0u ≤ y) (hyhi : y ≤ uReal (listLastNat (y0u :: nxtXr)))
    (haL0 : 0 ≤ spec.lStep.aN) (hdL0 : 0 < spec.lStep.aD)
    (haU0 : 0 ≤ spec.uStep.aN) (hdU0 : 0 < spec.uStep.aD)
    (hl_xy : spec.lStep.evalR x ≤ y) (hu_xy : y ≤ spec.uStep.evalR x)
    (hlov : spec.enforceLov = true → uReal lovLbU ≤ y - x)
    (hzx0 : uReal nz0u ≤ y - x) (hzx1 : y - x ≤ uReal nz1u) :
    ∀ (act : List PlzNxtZ) (w idx : Nat) (ws : List Nat),
      PlzNxtZ.mk nz0u nz1u isL yn0u ynR mzn ∈ act →
      plzRunEmptyListCPS spec.enforceLov
        spec.lStep.aN.toNat spec.lStep.aD.toNat
        (Nat.add (Nat.mul spec.lStep.aD.toNat BIAS) (splitI spec.lStep.bN).1)
        (Nat.add (Nat.mul spec.lStep.aN.toNat BIAS) (splitI spec.lStep.bN).2)
        spec.uStep.aN.toNat spec.uStep.aD.toNat
        (Nat.add (Nat.mul spec.uStep.aD.toNat BIAS) (splitI spec.uStep.bN).1)
        (Nat.add (Nat.mul spec.uStep.aN.toNat BIAS) (splitI spec.uStep.bN).2)
        x0u curXr y0u nxtXr lovLbU k act w idx ws = true →
      False := by
  have hlS := shifted_lStep_ineq haL0 hdL0 hl_xy
  have huS := shifted_uStep_ineq haU0 hdU0 hu_xy
  intro act; induction act with
  | nil => intro _ _ _ h; cases h
  | cons hd rest ih =>
    rcases hd with ⟨nz0u', nz1u', isL', yn0u', ynR', mzn'⟩
    intro w idx ws hmem hchk
    unfold plzRunEmptyListCPS at hchk; dsimp only at hchk
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | hmem'
    · cases heq
      set cLoU := match spec.enforceLov with
        | true => match Nat.ble lovLbU nz0u with | true => nz0u | false => lovLbU
        | false => nz0u
      have hcLoU_le : uReal cLoU ≤ y - x := by
        dsimp only [cLoU]; cases he : spec.enforceLov
        · exact hzx0
        · cases Nat.ble lovLbU nz0u
          · exact hlov he
          · exact hzx0
      exact checkEmptyIU_sound hnxtXs hylo hyhi
        (by rw [splitU_div_eq]; exact hcLoU_le) (by rw [splitU_div_eq]; exact hzx1)
        hlS huS curXr x0u w idx ws hcurXs hxlo hxhi hchk
    · obtain ⟨w1, idx1, ws1, hk1⟩ := checkEmptyIU_cont curXr x0u w idx ws hchk
      exact ih w1 idx1 ws1 hmem' hk1

private def PairListDesc : List (Nat × Nat) → Prop
  | [] => True
  | (a, _) :: rest => (∀ p ∈ rest, p.1 ≤ a) ∧ PairListDesc rest

private theorem zipAdjNat_fst_ge : ∀ (xs : List Nat) (a : Nat),
    checkStrictSortedNat (a :: xs) = true →
    ∀ p ∈ zipAdjNat (a :: xs), a ≤ p.1 := by
  intro xs; induction xs with
  | nil => intro a _ p hp; simp [zipAdjNat] at hp
  | cons b rX ih =>
    intro a hs p hp
    obtain ⟨_, _, _, heq, hab, _⟩ := checkStrictSortedNat_head hs
    injection heq with h1 h2; injection h2 with h3 _; subst h1; subst h3
    simp only [zipAdjNat, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact le_rfl
    · cases rX with
      | nil => simp [zipAdjNat] at hp'
      | cons c rX' =>
        have hge := ih b (checkStrictSortedNat_tail hs) p hp'
        omega

private theorem pairListDesc_append_singleton (l : List (Nat × Nat)) (x : Nat × Nat)
    (hl : PairListDesc l) (hle : ∀ p ∈ l, x.1 ≤ p.1) :
    PairListDesc (l ++ [x]) := by
  induction l with
  | nil => exact ⟨fun _ h => (by cases h), trivial⟩
  | cons hd rest ih =>
    rcases hd with ⟨a, b⟩
    rcases hl with ⟨ha, hr⟩
    refine ⟨fun p hp => ?_, ih hr (fun p hp => hle p (List.mem_cons_of_mem _ hp))⟩
    change p ∈ rest ++ [x] at hp; rw [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp' | rfl
    · exact ha p hp'
    · exact hle (a, b) List.mem_cons_self

private theorem zipAdjNat_reverse_desc : ∀ (xs : List Nat),
    checkStrictSortedNat xs = true → PairListDesc (zipAdjNat xs).reverse := by
  intro xs; induction xs with
  | nil => intro _; simp [zipAdjNat, PairListDesc]
  | cons a rX ih =>
    intro hs
    cases rX with
    | nil => simp [zipAdjNat, PairListDesc]
    | cons b rX' =>
      obtain ⟨_, _, _, heq, hab, _⟩ := checkStrictSortedNat_head hs
      injection heq with h1 h2; injection h2 with h3 _; subst h1; subst h3
      simp only [zipAdjNat, List.reverse_cons]
      cases rX' with
      | nil => simp [zipAdjNat, PairListDesc]
      | cons c rX'' =>
        have htail_s := checkStrictSortedNat_tail hs
        refine pairListDesc_append_singleton _ _ (ih htail_s) (fun p hp => ?_)
        rw [List.mem_reverse] at hp
        have hge := zipAdjNat_fst_ge (c :: rX'') b htail_s p hp
        omega

theorem checkTransPLZU_sound {sh16 : Int} {spec : BellmanStepSpec} {cur nxt : W13PLZLayer}
    {k : Nat → Nat → List Nat → Bool} {w idx : Nat} {ws : List Nat} {x y zc tailVal : ℝ}
    (hxlo : uReal (listFirstNat cur.X) ≤ x) (hxhi : x ≤ uReal (listLastNat cur.X))
    (hylo : uReal (listFirstNat nxt.X) ≤ y) (hyhi : y ≤ uReal (listLastNat nxt.X))
    (hl_xy : spec.lStep.evalR x ≤ y) (hu_xy : y ≤ spec.uStep.evalR x)
    {rp z0n z1n : Nat} (hz0 : nxt.Z[rp]? = some z0n) (hz1 : nxt.Z[rp + 1]? = some z1n)
    (hzx0 : uReal z0n ≤ y - x) (hzx1 : y - x ≤ uReal z1n) (hzx1s : y - x < uReal z1n ∨ rp + 2 = nxt.Z.length)
    (hnxt : PLZLayerHolds nxt rp y (y - x) tailVal)
    (hchk : checkTransPLZU sh16 spec cur nxt k w idx ws = true)
    {r z0c z1c : Nat} (hr : r < cur.Z.length - 1)
    (hz0c : cur.Z[r]? = some z0c) (hz1c : cur.Z[r + 1]? = some z1c)
    (hzc0 : uReal z0c ≤ zc) (hzc1 : zc ≤ uReal z1c)
    (hlov : spec.enforceLov = true → zc - (spec.lov16 : ℝ) / (D16 : ℝ) ≤ y - x) :
    PLZLayerHolds cur r x zc
      ((if spec.usePsi then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + x - y) else 0) +
       ((spec.lamN : ℝ) / (spec.lamD : ℝ)) * (y - x) + tailVal) := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  unfold checkTransPLZU at hchk
  by_cases hss : (checkStrictSortedNat cur.X && checkStrictSortedNat cur.Z &&
      checkStrictSortedNat nxt.X && checkStrictSortedNat nxt.Z) = false
  · simp [hss] at hchk
  have hss_t := Bool.eq_true_of_ne_false hss
  simp only [hss_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.and_eq_true] at hss_t
  obtain ⟨⟨⟨hcurXs, hcurZs⟩, hnxtXs⟩, hnxtZs⟩ := hss_t
  by_cases hsz : (Nat.beq cur.Y.length (cur.Z.length - 1) && Nat.beq cur.MZ.length (cur.Z.length - 1) &&
      Nat.beq nxt.Y.length (nxt.Z.length - 1) && Nat.beq nxt.MZ.length (nxt.Z.length - 1)) = false
  · simp [hsz] at hchk
  have hsz_t := Bool.eq_true_of_ne_false hsz
  simp only [hsz_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hsz_t
  obtain ⟨⟨⟨hcurYL, hcurMZL⟩, hnxtYL⟩, hnxtMZL⟩ := hsz_t
  by_cases hsp : (decide (0 ≤ spec.lStep.aN) && decide (0 < spec.lStep.aD) &&
      decide (0 ≤ spec.uStep.aN) && decide (0 < spec.uStep.aD) &&
      decide (0 < spec.lamD) && decide (0 ≤ spec.lov16)) = false
  · simp [hsp] at hchk
  have hsp_t := Bool.eq_true_of_ne_false hsp
  simp only [hsp_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp_t
  obtain ⟨⟨⟨⟨⟨haL0, hdL0⟩, haU0⟩, hdU0⟩, hlamD⟩, hlov0⟩ := hsp_t
  cases hCX : cur.X with
  | nil => simp [hCX] at hchk
  | cons x0u curXr =>
    cases hNX : nxt.X with
    | nil => simp [hCX, hNX] at hchk
    | cons y0u nxtXr =>
      cases hNZ : nxt.Z with
      | nil => simp [hCX, hNX, hNZ] at hchk
      | cons nz0u nzRest =>
        simp only [hCX, hNX, hNZ] at hchk hcurXs hnxtXs hnxtZs hxlo hxhi hylo hyhi hz0 hz1
        cases hbuild : plzBuildNxtZTopDown (Nat.add nxtXr.length 1) nz0u nzRest nxt.Y nxt.MZ [] with
        | none => rw [hbuild] at hchk; cases hchk
        | some nxtZAll =>
          rw [hbuild] at hchk
          rcases hnxt with ⟨ynp, z0n', mzn, hynp_get, hz0n', hmzn_get, _, hsegN⟩
          rw [hNZ] at hz0n'; rw [hz0] at hz0n'; injection hz0n' with hz0n'; subst hz0n'
          rw [hNX] at hsegN
          have ⟨hdescAll, _, hmemAll⟩ := plzBuildNxtZTopDown_spec nzRest nxt.Y nxt.MZ nz0u [] nxtZAll
            (Or.inr hnxtZs) trivial (fun _ h => by cases h) hbuild
          obtain ⟨yn0u, ynR, hyp_eq, hynR_len1, htarget_all⟩ := hmemAll rp z0n z1n ynp mzn hz0 hz1 hynp_get hmzn_get
          subst hyp_eq
          have hynR_len : ynR.length = nxtXr.length := by simp only [Nat.add_eq] at hynR_len1; omega
          set target := PlzNxtZ.mk z0n z1n (decide (rp + 2 = (nz0u :: nzRest).length)) yn0u ynR mzn
          have htarget_dx : (match target with | .mk _ nz1u isL _ _ _ => y - x ≤ uReal nz1u ∧ (y - x < uReal nz1u ∨ isL = true)) := by
            refine ⟨hzx1, hzx1s.imp id (fun h => ?_)⟩
            rw [hNZ] at h; exact decide_eq_true h
          set stepVal := (if spec.usePsi then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + x - y) else 0) +
            ((spec.lamN : ℝ) / (spec.lamD : ℝ)) * (y - x) + tailVal
          have hlov_cast : ((spec.lov16.toNat : Nat) : ℝ) = (spec.lov16 : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hlov0
          suffices hloop : ∀ (rZ : List (Nat × Nat)) (rY : List (Option (List Nat))) (rMZ : List Nat)
              (nzTD : List PlzNxtZ) (hasAbove : Bool) (prevLovLb : Nat) (prevYa : List Nat) (w' idx' : Nat) (ws' : List Nat),
              PlzNxtZDesc nzTD →
              (target ∈ nzTD ∨ (hasAbove = true ∧ (spec.enforceLov = true → prevLovLb ≤ z0n))) →
              PairListDesc rZ →
              (hasAbove = true → ∀ p ∈ rZ, Nat.sub p.1 spec.lov16.toNat ≤ prevLovLb) →
              rY.length = rZ.length → rMZ.length = rZ.length →
              (hasAbove = true →
                prevYa.length = curXr.length + 1 ∧
                (spec.enforceLov = true → uReal prevLovLb ≤ y - x → SegListNatHolds (x0u :: curXr) prevYa x stepVal) ∧
                (spec.enforceLov = false → SegListNatHolds (x0u :: curXr) prevYa x stepVal)) →
              plzCheckLoopRFast spec.enforceLov spec.usePsi spec.lov16.toNat (splitI sh16).1 (splitI sh16).2
                (Nat.mul 64 (splitI spec.lamN).1) (Nat.mul 64 (splitI spec.lamN).2)
                spec.lamD.toNat (Nat.mul 64 spec.lamD.toNat)
                spec.lStep.aN.toNat spec.lStep.aD.toNat
                (Nat.add (Nat.mul spec.lStep.aD.toNat BIAS) (splitI spec.lStep.bN).1)
                (Nat.add (Nat.mul spec.lStep.aN.toNat BIAS) (splitI spec.lStep.bN).2)
                spec.uStep.aN.toNat spec.uStep.aD.toNat
                (Nat.add (Nat.mul spec.uStep.aD.toNat BIAS) (splitI spec.uStep.bN).1)
                (Nat.add (Nat.mul spec.uStep.aN.toNat BIAS) (splitI spec.uStep.bN).2)
                (Nat.add curXr.length 1) x0u curXr y0u nxtXr
                (plzBuildCurX spec.lStep.aN.toNat (Nat.add (Nat.mul spec.lStep.aD.toNat BIAS) (splitI spec.lStep.bN).1)
                  spec.uStep.aN.toNat (Nat.add (Nat.mul spec.uStep.aD.toNat BIAS) (splitI spec.uStep.bN).1) x0u curXr)
                (plzBuildNxtX spec.lStep.aD.toNat (Nat.add (Nat.mul spec.lStep.aN.toNat BIAS) (splitI spec.lStep.bN).2)
                  spec.uStep.aD.toNat (Nat.add (Nat.mul spec.uStep.aN.toNat BIAS) (splitI spec.uStep.bN).2) y0u nxtXr)
                nxtZAll k nzTD rZ rY rMZ hasAbove prevLovLb prevYa w' idx' ws' = true →
              ∀ j z0j z1j, j < rZ.length → rZ[j]? = some (z0j, z1j) →
                uReal z0j ≤ zc → zc ≤ uReal z1j →
                (spec.enforceLov = true → zc - (spec.lov16 : ℝ) / (D16 : ℝ) ≤ y - x) →
                ∃ yr mzj, rY[j]? = some (some yr) ∧ rMZ[j]? = some mzj ∧
                  yr.length = curXr.length + 1 ∧
                  SegListNatHolds (x0u :: curXr) yr x (stepVal + ((mzj : ℝ) / 64) * (zc - uReal z0j)) by
            have hzipL : (zipAdjNat cur.Z).length = cur.Z.length - 1 := zipAdjNat_length cur.Z
            set jRev := cur.Z.length - 1 - 1 - r
            have hj_lt : jRev < (zipAdjNat cur.Z).reverse.length := by simp [hzipL]; omega
            have hz_rev : (zipAdjNat cur.Z).reverse[jRev]? = some (z0c, z1c) := by
              rw [getElem?_reverse_of_lt _ (by simp [hzipL]; omega)]
              have hidx : (zipAdjNat cur.Z).length - 1 - jRev = r := by omega
              rw [hidx]; exact zipAdjNat_getElem? cur.Z r hr z0c z1c hz0c hz1c
            obtain ⟨yr, mzj, hyr_rev, hmz_rev, hyr_len, hseg_yr⟩ :=
              hloop (zipAdjNat cur.Z).reverse cur.Y.reverse cur.MZ.reverse nxtZAll false 0 [] w idx ws
                hdescAll (Or.inl htarget_all) (zipAdjNat_reverse_desc cur.Z hcurZs)
                (fun h => by cases h)
                (by simp [hzipL, hcurYL]) (by simp [hzipL, hcurMZL])
                (fun h => by cases h) hchk jRev z0c z1c hj_lt hz_rev hzc0 hzc1 hlov
            rw [getElem?_reverse_of_lt _ (by omega)] at hyr_rev
            rw [getElem?_reverse_of_lt _ (by omega)] at hmz_rev
            have hidxY : cur.Y.length - 1 - jRev = r := by omega
            have hidxM : cur.MZ.length - 1 - jRev = r := by omega
            rw [hidxY] at hyr_rev; rw [hidxM] at hmz_rev
            exact ⟨yr, z0c, mzj, hyr_rev, hz0c, hmz_rev, by rw [hCX]; simpa using hyr_len, by rw [hCX]; exact hseg_yr⟩
          intro rZ
          induction rZ with
          | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj; simp at hj
          | cons zp rZ' ih =>
            rcases zp with ⟨z0u, z1u⟩
            intro rY rMZ nzTD hasAbove prevLovLb prevYa w' idx' ws' hdescTD hsubTD hdec hprev_ge hlenY hlenM habove hchk' j z0j z1j hj hzj hzc0' hzc1' hlov'
            cases rY with
            | nil => simp at hlenY
            | cons yrOpt rY' =>
              cases rMZ with
              | nil => simp at hlenM
              | cons mzc rMZ' =>
                unfold plzCheckLoopRFast at hchk'; dsimp only at hchk'
                cases hlv1 : Nat.ble spec.lov16.toNat z0u with
                | false => rw [hlv1] at hchk'; cases hchk'
                | true =>
                  rw [hlv1] at hchk'; dsimp only at hchk'
                  cases hlv2 : Nat.ble z0u z1u with
                  | false => rw [hlv2] at hchk'; cases hchk'
                  | true =>
                    rw [hlv2] at hchk'; dsimp only at hchk'
                    have hlv0 : spec.lov16.toNat ≤ z0u := Nat.ble_eq.mp hlv1
                    have hz01 : z0u ≤ z1u := Nat.ble_eq.mp hlv2
                    have hlovLb_eq : uReal (Nat.sub z0u spec.lov16.toNat) = uReal z0u - (spec.lov16 : ℝ) / (D16 : ℝ) := by
                      unfold uReal
                      have hsub : ((Nat.sub z0u spec.lov16.toNat : Nat) : ℝ) = (z0u : ℝ) - (spec.lov16 : ℝ) := by
                        have h1 := sub_cast_of_ble hlv1; linarith
                      rw [hsub]; ring
                    cases yrOpt with
                    | none =>
                      cases j with
                      | zero =>
                        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hzj
                        rcases hzj with ⟨rfl, rfl⟩
                        have hlov_lb : spec.enforceLov = true → uReal (Nat.sub z0u spec.lov16.toNat) ≤ y - x := fun he => by
                          rw [hlovLb_eq]; linarith [hlov' he]
                        have hin_act := plzCollectActiveTopDown_mem hlov_lb nxtZAll [] target hdescAll htarget_all htarget_dx
                        exact False.elim (plzRunEmptyListCPS_sound hcurXs hnxtXs hxlo hxhi hylo hyhi haL0 hdL0 haU0 hdU0 hl_xy hu_xy hlov_lb hzx0 hzx1 _ w' idx' ws' hin_act hchk')
                      | succ j' =>
                        obtain ⟨w1, idx1, ws1, hk⟩ := plzRunEmptyListCPS_cont _ w' idx' ws' hchk'
                        exact ih rY' rMZ' nzTD hasAbove prevLovLb prevYa w1 idx1 ws1 hdescTD hsubTD hdec.2
                          (fun hha p hp => hprev_ge hha p (List.mem_cons_of_mem _ hp))
                          (by simp at hlenY ⊢; omega) (by simp at hlenM ⊢; omega)
                          habove hk j' z0j z1j (by simp at hj ⊢; omega) hzj hzc0' hzc1' hlov'
                    | some yr =>
                      dsimp only at hchk'
                      cases hlen : Nat.beq yr.length (Nat.add curXr.length 1) with
                      | false => rw [hlen] at hchk'; cases hchk'
                      | true =>
                        rw [hlen] at hchk'; dsimp only at hchk'
                        have hlen_t : yr.length = curXr.length + 1 := by
                          have := Nat.eq_of_beq_eq_true hlen; simp only [Nat.add_eq] at this; exact this
                        cases hmono : (match (generalizing := false) hasAbove with
                          | false => true
                          | true => match (generalizing := false) mzc with
                            | 0 => plzListNatLe prevYa yr
                            | _ => checkListNatPLZMono (Nat.mul mzc (Nat.sub z1u z0u)) prevYa yr) with
                        | false => rw [hmono] at hchk'; cases hchk'
                        | true =>
                          rw [hmono] at hchk'; dsimp only at hchk'
                          have hmono_plz : hasAbove = true → checkListNatPLZMono (Nat.mul mzc (Nat.sub z1u z0u)) prevYa yr = true := by
                            intro hha; rw [hha] at hmono; dsimp only at hmono
                            cases hmzc0 : mzc with
                            | zero =>
                              rw [hmzc0] at hmono
                              have h0 : Nat.mul 0 (Nat.sub z1u z0u) = 0 := by simp [Nat.mul_eq]
                              rw [h0]; exact plzListNatLe_mono prevYa yr hmono
                            | succ k' =>
                              rw [hmzc0] at hmono; exact hmono
                          cases yr with
                          | nil => simp at hlen_t
                          | cons yc0u yrR =>
                            dsimp only at hchk'
                            set nzTrim := plzDropAboveTopDown spec.enforceLov hasAbove prevLovLb nzTD
                            have ⟨hdescTrim, hdrop_mem⟩ := plzDropAboveTopDown_spec spec.enforceLov hasAbove prevLovLb nzTD hdescTD
                            have htarget_trim : target ∈ nzTrim ∨ (hasAbove = true ∧ (spec.enforceLov = true → prevLovLb ≤ z0n)) := by
                              rcases hsubTD with hin | hskip
                              · exact hdrop_mem target hin
                              · exact Or.inr hskip
                            have hyr_holds : ∀ (zArg : ℝ), uReal z0u ≤ zArg → zArg ≤ uReal z1u →
                                (spec.enforceLov = true → zArg - (spec.lov16 : ℝ) / (D16 : ℝ) ≤ y - x) →
                                SegListNatHolds (x0u :: curXr) (yc0u :: yrR) x
                                  (stepVal + ((mzc : ℝ) / 64) * (zArg - uReal z0u)) := by
                              intro zArg hzA0 hzA1 hlovA
                              rcases htarget_trim with hin_trim | ⟨hha, hprev_le⟩
                              · have hlov_lb : spec.enforceLov = true → uReal (Nat.sub z0u spec.lov16.toNat) ≤ y - x := fun he => by
                                  rw [hlovLb_eq]; linarith [hlovA he]
                                have hin_act := plzCollectActiveTopDown_mem hlov_lb nzTrim [] target hdescTrim hin_trim htarget_dx
                                exact plzRunActiveListCPS_sound hcurXs hnxtXs (by simp at hlen_t; omega) hynR_len
                                  hylo hyhi haL0 hdL0 haU0 hdU0 hlamD hz01 hzA0 hzA1 (fun _ => hlovLb_eq)
                                  hl_xy hu_xy hlovA hzx0 hzx1 hsegN _ w' idx' ws' hin_act hchk'
                              · have ⟨hya_len, ha1, ha2⟩ := habove hha
                                have hprev_holds : SegListNatHolds (x0u :: curXr) prevYa x stepVal := by
                                  cases he : spec.enforceLov with
                                  | false => exact ha2 he
                                  | true =>
                                    have hle_nat := hprev_le he
                                    have hle_R : uReal prevLovLb ≤ uReal z0n := by
                                      unfold uReal
                                      have : (prevLovLb : ℝ) ≤ (z0n : ℝ) := by exact_mod_cast hle_nat
                                      exact div_le_div_of_nonneg_right (by linarith) hD16.le
                                    exact ha1 he (by linarith)
                                exact segListNatHolds_plz_mono (x0u :: curXr) prevYa (yc0u :: yrR) mzc z0u z1u x zArg stepVal
                                  hcurXs (by simp [hya_len]) (by simp [hlen_t]) hz01 hzA1 (hmono_plz hha) hprev_holds
                            cases j with
                            | zero =>
                              simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hzj ⊢
                              rcases hzj with ⟨rfl, rfl⟩
                              exact ⟨yc0u :: yrR, mzc, rfl, rfl, hlen_t, hyr_holds zc hzc0' hzc1' hlov'⟩
                            | succ j' =>
                              obtain ⟨w1, idx1, ws1, hk⟩ := plzRunActiveListCPS_cont _ w' idx' ws' hchk'
                              have hsub_next : target ∈ nzTrim ∨ (true = true ∧ (spec.enforceLov = true → Nat.sub z0u spec.lov16.toNat ≤ z0n)) := by
                                rcases htarget_trim with hin | ⟨hha, hle⟩
                                · exact Or.inl hin
                                · refine Or.inr ⟨rfl, fun he => ?_⟩
                                  have h1 := hprev_ge hha (z0u, z1u) List.mem_cons_self
                                  exact le_trans h1 (hle he)
                              exact ih rY' rMZ' nzTrim true (Nat.sub z0u spec.lov16.toNat) (yc0u :: yrR) w1 idx1 ws1
                                hdescTrim hsub_next hdec.2
                                (fun _ p hp => by
                                  have hle := hdec.1 p hp
                                  simp only [Nat.sub_eq]; omega)
                                (by simp at hlenY ⊢; omega) (by simp at hlenM ⊢; omega)
                                (fun _ => by
                                  refine ⟨hlen_t, fun he hlv' => ?_, fun he => ?_⟩
                                  · have hzA := hyr_holds (uReal z0u) le_rfl
                                      (by unfold uReal; gcongr)
                                      (fun _ => by rw [← hlovLb_eq]; exact hlv')
                                    simpa only [sub_self, mul_zero, add_zero] using hzA
                                  · have hzA := hyr_holds (uReal z0u) le_rfl
                                      (by unfold uReal; gcongr)
                                      (fun h' => by rw [he] at h'; cases h')
                                    simpa only [sub_self, mul_zero, add_zero] using hzA)
                                hk j' z0j z1j (by simp at hj ⊢; omega) hzj hzc0' hzc1' hlov'

theorem checkBaseLayerPLZU_sound {sh16 pEndLo pEndHi : Int} {spec : BellmanStepSpec} {base : W13PLZLayer}
    {w idx : Nat} {ws : List Nat} {x y zc : ℝ}
    (hxlo : uReal (listFirstNat base.X) ≤ x) (hxhi : x ≤ uReal (listLastNat base.X))
    (hylo : (pEndLo : ℝ) / (D16 : ℝ) ≤ y) (hyhi : y ≤ (pEndHi : ℝ) / (D16 : ℝ))
    (hl_xy : spec.lStep.evalR x ≤ y) (hu_xy : y ≤ spec.uStep.evalR x)
    (hchk : checkBaseLayerPLZU sh16 pEndLo pEndHi spec base w idx ws = true)
    {r z0c z1c : Nat} (hr : r < base.Z.length - 1)
    (hz0c : base.Z[r]? = some z0c) (hz1c : base.Z[r + 1]? = some z1c)
    (hzc0 : uReal z0c ≤ zc) (hzc1 : zc ≤ uReal z1c)
    (hlov : spec.enforceLov = true → zc - (spec.lov16 : ℝ) / (D16 : ℝ) ≤ y - x) :
    PLZLayerHolds base r x zc
      ((if spec.usePsi then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + x - y) else 0) +
       ((spec.lamN : ℝ) / (spec.lamD : ℝ)) * (y - x)) := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  unfold checkBaseLayerPLZU at hchk
  by_cases hss : (checkStrictSortedNat base.X && checkStrictSortedNat base.Z) = false
  · simp [hss] at hchk
  have hss_t := Bool.eq_true_of_ne_false hss
  simp only [hss_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.and_eq_true] at hss_t
  obtain ⟨hbaseXs, hbaseZs⟩ := hss_t
  by_cases hsz : (Nat.beq base.Y.length (base.Z.length - 1) && Nat.beq base.MZ.length (base.Z.length - 1)) = false
  · simp [hsz] at hchk
  have hsz_t := Bool.eq_true_of_ne_false hsz
  simp only [hsz_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hsz_t
  obtain ⟨hbYL, hbMZL⟩ := hsz_t
  by_cases hsp : (decide (0 ≤ spec.lStep.aN) && decide (0 < spec.lStep.aD) &&
      decide (0 ≤ spec.uStep.aN) && decide (0 < spec.uStep.aD) &&
      decide (0 < spec.lamD) && decide (0 ≤ spec.lov16) &&
      decide (0 ≤ pEndLo + (BIAS : Int)) && decide (pEndLo ≤ pEndHi)) = false
  · simp [hsp] at hchk
  have hsp_t := Bool.eq_true_of_ne_false hsp
  simp only [hsp_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp_t
  obtain ⟨⟨⟨⟨⟨⟨⟨haL0, hdL0⟩, haU0⟩, hdU0⟩, hlamD⟩, hlov0⟩, hpeB⟩, hpeLH⟩ := hsp_t
  have hy0u_eq : uReal (pEndLo + (BIAS : Int)).toNat = (pEndLo : ℝ) / (D16 : ℝ) := by
    unfold uReal
    have h1 : (((pEndLo + (BIAS : Int)).toNat : Nat) : ℝ) = (pEndLo : ℝ) + (BIAS : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hpeB
    rw [h1]; ring
  have hy1u_eq : uReal (pEndHi + (BIAS : Int)).toNat = (pEndHi : ℝ) / (D16 : ℝ) := by
    unfold uReal
    have h1 : (((pEndHi + (BIAS : Int)).toNat : Nat) : ℝ) = (pEndHi : ℝ) + (BIAS : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ pEndHi + (BIAS : Int))
    rw [h1]; ring
  have hylo' : uReal (pEndLo + (BIAS : Int)).toNat ≤ y := by rw [hy0u_eq]; exact hylo
  have hyhi' : y ≤ uReal (pEndHi + (BIAS : Int)).toNat := by rw [hy1u_eq]; exact hyhi
  have hlS := shifted_lStep_ineq haL0 hdL0 hl_xy
  have huS := shifted_uStep_ineq haU0 hdU0 hu_xy
  have hsh := splitI_eq sh16
  have hlamN := splitI_eq spec.lamN
  have hlamDR : ((spec.lamD.toNat : Nat) : ℝ) = (spec.lamD : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ spec.lamD)
  have hlamD_pos : 0 < spec.lamD.toNat := by omega
  have hlov_cast : ((spec.lov16.toNat : Nat) : ℝ) = (spec.lov16 : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hlov0
  cases hBX : base.X with
  | nil => simp [hBX] at hchk
  | cons x0u baseXr =>
    simp only [hBX] at hchk hbaseXs hxlo hxhi
    suffices hbl : ∀ (rZ : List (Nat × Nat)) (rY : List (Option (List Nat))) (rMZ : List Nat)
        (w' idx' : Nat) (ws' : List Nat) (r' z0' z1' : Nat),
        rY.length = rZ.length → rMZ.length = rZ.length → r' < rZ.length →
        rZ[r']? = some (z0', z1') → uReal z0' ≤ zc → zc ≤ uReal z1' →
        (spec.enforceLov = true → zc - (spec.lov16 : ℝ) / (D16 : ℝ) ≤ y - x) →
        checkBaseLoopRPLZU spec spec.lov16.toNat (pEndLo + (BIAS : Int)).toNat (pEndHi + (BIAS : Int)).toNat
          (splitI sh16).1 (splitI sh16).2
          (Nat.mul 64 (splitI spec.lamN).1) (Nat.mul 64 (splitI spec.lamN).2)
          spec.lamD.toNat (Nat.mul 64 spec.lamD.toNat)
          spec.lStep.aN.toNat spec.lStep.aD.toNat
          (Nat.add (Nat.mul spec.lStep.aD.toNat BIAS) (splitI spec.lStep.bN).1)
          (Nat.add (Nat.mul spec.lStep.aN.toNat BIAS) (splitI spec.lStep.bN).2)
          spec.uStep.aN.toNat spec.uStep.aD.toNat
          (Nat.add (Nat.mul spec.uStep.aD.toNat BIAS) (splitI spec.uStep.bN).1)
          (Nat.add (Nat.mul spec.uStep.aN.toNat BIAS) (splitI spec.uStep.bN).2)
          x0u baseXr rZ rY rMZ w' idx' ws' = true →
        ∃ yr mzr, rY[r']? = some (some yr) ∧ rMZ[r']? = some mzr ∧ yr.length = baseXr.length + 1 ∧
          SegListNatHolds (x0u :: baseXr) yr x
            ((if spec.usePsi then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + x - y) else 0) +
             ((spec.lamN : ℝ) / (spec.lamD : ℝ)) * (y - x) + ((mzr : ℝ) / 64) * (zc - uReal z0')) by
      have hzipL : (zipAdjNat base.Z).length = base.Z.length - 1 := zipAdjNat_length base.Z
      obtain ⟨yr, mzr, hyr, hmzr, hlen, hseg⟩ := hbl (zipAdjNat base.Z) base.Y base.MZ w idx ws r z0c z1c
        (by omega) (by omega) (by omega) (zipAdjNat_getElem? base.Z r hr z0c z1c hz0c hz1c) hzc0 hzc1 hlov hchk
      exact ⟨yr, z0c, mzr, hyr, hz0c, hmzr, by rw [hBX]; simpa using hlen, by rw [hBX]; exact hseg⟩
    intro rZ
    induction rZ with
    | nil => intro _ _ _ _ _ _ _ _ _ _ hr'; simp at hr'
    | cons zp rZ' ih =>
      rcases zp with ⟨z0u, z1u⟩
      intro rY rMZ w' idx' ws' r' z0' z1' hblenY hblenM hr' hz0' hzc0' hzc1' hlov' hchk'
      cases rY with
      | nil => simp at hblenY
      | cons yrOpt rY' =>
        cases rMZ with
        | nil => simp at hblenM
        | cons mzc rMZ' =>
          unfold checkBaseLoopRPLZU at hchk'; dsimp only at hchk'
          cases hlv : (Nat.ble spec.lov16.toNat z0u && Nat.ble z0u z1u) with
          | false => rw [hlv] at hchk'; cases hchk'
          | true =>
            rw [hlv] at hchk'
            simp only [Bool.and_eq_true] at hlv
            have hlv0 : spec.lov16.toNat ≤ z0u := Nat.ble_eq.mp hlv.1
            have hz01 : z0u ≤ z1u := Nat.ble_eq.mp hlv.2
            have hlv1 : spec.lov16.toNat ≤ z1u := le_trans hlv0 hz01
            have hlovLb_eq : uReal (Nat.sub z0u spec.lov16.toNat) = uReal z0u - (spec.lov16 : ℝ) / (D16 : ℝ) := by
              unfold uReal
              have hsub : ((Nat.sub z0u spec.lov16.toNat : Nat) : ℝ) = (z0u : ℝ) - (spec.lov16 : ℝ) := by
                have h1 := sub_cast_of_ble hlv.1; linarith
              rw [hsub]; ring
            have hsplit_eq : uReal (Nat.sub z1u spec.lov16.toNat) = uReal z1u - (spec.lov16 : ℝ) / (D16 : ℝ) := by
              unfold uReal
              have hsub : ((Nat.sub z1u spec.lov16.toNat : Nat) : ℝ) = (z1u : ℝ) - (spec.lov16 : ℝ) := by
                have h1 := sub_cast_of_ble (Nat.ble_eq.mpr hlv1); linarith
              rw [hsub]; ring
            have hdzcR : ((Nat.sub z1u z0u : Nat) : ℝ) = (z1u : ℝ) - (z0u : ℝ) :=
              sub_cast_of_ble (Nat.ble_eq.mpr hz01)
            cases r' with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hz0' ⊢
              rcases hz0' with ⟨rfl, rfl⟩
              have hlov_lb : spec.enforceLov = true → (((splitU (Nat.sub z0u spec.lov16.toNat)).1 : ℝ) -
                  ((splitU (Nat.sub z0u spec.lov16.toNat)).2 : ℝ)) / (D16 : ℝ) ≤ y - x := fun he => by
                rw [splitU_div_eq, hlovLb_eq]; linarith [hlov' he]
              cases yrOpt with
              | none =>
                exact False.elim (checkEmptyBaseIU_sound hylo' hyhi' hlov_lb hlS huS
                  baseXr x0u w' idx' ws' hbaseXs hxlo hxhi hchk')
              | some yr =>
                cases hlen : Nat.beq yr.length (Nat.add baseXr.length 1) with
                | false => simp only [hlen] at hchk'; cases hchk'
                | true =>
                  simp only [hlen] at hchk'
                  have hlen_t : yr.length = baseXr.length + 1 := by
                    have := Nat.eq_of_beq_eq_true hlen; simp only [Nat.add_eq] at this; exact this
                  cases yr with
                  | nil => simp at hlen_t
                  | cons yc0u yrR =>
                    refine ⟨yc0u :: yrR, mzc, rfl, rfl, hlen_t, ?_⟩
                    cases hsp : (match spec.enforceLov with | true => Nat.blt 0 mzc | false => false) with
                    | false =>
                      rw [hsp] at hchk'; dsimp only at hchk'
                      have hmn0 : Nat.add (Nat.mul 64 (splitI spec.lamN).1) (Nat.mul 0 spec.lamD.toNat) =
                          Nat.mul 64 (splitI spec.lamN).1 := by
                        simp only [Nat.add_eq, Nat.mul_eq, Nat.zero_mul, Nat.add_zero]
                      rw [← hmn0] at hchk'
                      have hb := checkBaseIUPLZ_sound (lamNp := (splitI spec.lamN).1) (lamNn := (splitI spec.lamN).2)
                        (mNeg := 0) hlamD_pos hylo' hyhi'
                        hlov_lb (fun h => by cases h) hlS huS
                        baseXr yrR x0u yc0u w' idx' ws' hbaseXs (by simp at hlen_t; omega) hchk'
                      rw [hsh, hlamN, hlamDR] at hb
                      refine segListNatHolds_of_le ?_ hb
                      have hcn : (((Nat.mul mzc (Nat.sub z1u z0u) : Nat) : ℝ) - ((0 : Nat) : ℝ)) / (64 * (D16 : ℝ)) =
                          ((mzc : ℝ) / 64) * (uReal z1u - uReal z0u) := by
                        simp only [Nat.mul_eq, Nat.cast_zero, sub_zero]; push_cast; rw [hdzcR]
                        unfold uReal; field_simp [hD16.ne']; ring
                      rw [hcn]; simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
                      have hm : (0 : ℝ) ≤ (mzc : ℝ) / 64 := by positivity
                      linarith [mul_le_mul_of_nonneg_left (show zc - uReal z0u ≤ uReal z1u - uReal z0u by linarith) hm]
                    | true =>
                      rw [hsp] at hchk'; dsimp only at hchk'
                      have he : spec.enforceLov = true := by
                        cases h' : spec.enforceLov; rw [h'] at hsp; cases hsp; rfl
                      by_cases hysp : y - x ≤ uReal (Nat.sub z1u spec.lov16.toNat)
                      · have hb := checkBaseIUPLZ_sound (lamNp := (splitI spec.lamN).1) (lamNn := (splitI spec.lamN).2)
                          (mNeg := mzc) hlamD_pos hylo' hyhi'
                          (fun _ => hlov_lb he) (fun _ => by rw [splitU_div_eq]; exact hysp) hlS huS
                          baseXr yrR x0u yc0u w' idx' ws' hbaseXs (by simp at hlen_t; omega) hchk'
                        rw [hsh, hlamN, hlamDR] at hb
                        refine segListNatHolds_of_le ?_ hb
                        have hcn : (((Nat.mul mzc (splitU (Nat.sub z0u spec.lov16.toNat)).2 : Nat) : ℝ) -
                            ((Nat.mul mzc (splitU (Nat.sub z0u spec.lov16.toNat)).1 : Nat) : ℝ)) / (64 * (D16 : ℝ)) =
                            -(((mzc : ℝ) / 64) * uReal (Nat.sub z0u spec.lov16.toNat)) := by
                          simp only [Nat.mul_eq]; push_cast
                          have hsu := splitU_eq (Nat.sub z0u spec.lov16.toNat)
                          unfold uReal; field_simp [hD16.ne']; nlinarith
                        rw [hcn]
                        have hm : (0 : ℝ) ≤ (mzc : ℝ) / 64 := by positivity
                        have hzle : zc - uReal z0u ≤ (y - x) - uReal (Nat.sub z0u spec.lov16.toNat) := by
                          rw [hlovLb_eq]; linarith [hlov' he]
                        have hmul := mul_le_mul_of_nonneg_left hzle hm
                        rw [mul_sub] at hmul
                        linarith
                      · obtain ⟨w1, idx1, ws1, hk1⟩ := checkBaseIUPLZ_cont baseXr yrR x0u yc0u w' idx' ws' hchk'
                        have hmn0 : Nat.add (Nat.mul 64 (splitI spec.lamN).1) (Nat.mul 0 spec.lamD.toNat) =
                            Nat.mul 64 (splitI spec.lamN).1 := by
                          simp only [Nat.add_eq, Nat.mul_eq, Nat.zero_mul, Nat.add_zero]
                        rw [← hmn0] at hk1
                        have hb := checkBaseIUPLZ_sound (lamNp := (splitI spec.lamN).1) (lamNn := (splitI spec.lamN).2)
                          (mNeg := 0) hlamD_pos hylo' hyhi'
                          (fun _ => by rw [splitU_div_eq]; exact le_of_not_ge hysp) (fun h => by cases h) hlS huS
                          baseXr yrR x0u yc0u w1 idx1 ws1 hbaseXs (by simp at hlen_t; omega) hk1
                        rw [hsh, hlamN, hlamDR] at hb
                        refine segListNatHolds_of_le ?_ hb
                        have hcn : (((Nat.mul mzc (Nat.sub z1u z0u) : Nat) : ℝ) - ((0 : Nat) : ℝ)) / (64 * (D16 : ℝ)) =
                            ((mzc : ℝ) / 64) * (uReal z1u - uReal z0u) := by
                          simp only [Nat.mul_eq, Nat.cast_zero, sub_zero]; push_cast; rw [hdzcR]
                          unfold uReal; field_simp [hD16.ne']; ring
                        rw [hcn]; simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
                        have hm : (0 : ℝ) ≤ (mzc : ℝ) / 64 := by positivity
                        linarith [mul_le_mul_of_nonneg_left (show zc - uReal z0u ≤ uReal z1u - uReal z0u by linarith) hm]
            | succ r'' =>
              simp only [List.getElem?_cons_succ] at hz0' ⊢
              cases yrOpt with
              | none =>
                obtain ⟨w1, idx1, ws1, hk⟩ := checkEmptyBaseIU_cont baseXr x0u w' idx' ws' hchk'
                exact ih rY' rMZ' w1 idx1 ws1 r'' z0' z1'
                  (by simp at hblenY ⊢; omega) (by simp at hblenM ⊢; omega) (by simp at hr' ⊢; omega) hz0' hzc0' hzc1' hlov' hk
              | some yr =>
                cases hlen : Nat.beq yr.length (Nat.add baseXr.length 1) with
                | false => simp only [hlen] at hchk'; cases hchk'
                | true =>
                  simp only [hlen] at hchk'
                  cases yr with
                  | nil => simp at hlen
                  | cons yc0u yrR =>
                    cases hsp : (match spec.enforceLov with | true => Nat.blt 0 mzc | false => false) with
                    | false =>
                      rw [hsp] at hchk'; dsimp only at hchk'
                      obtain ⟨w1, idx1, ws1, hk⟩ := checkBaseIUPLZ_cont baseXr yrR x0u yc0u w' idx' ws' hchk'
                      exact ih rY' rMZ' w1 idx1 ws1 r'' z0' z1'
                        (by simp at hblenY ⊢; omega) (by simp at hblenM ⊢; omega) (by simp at hr' ⊢; omega) hz0' hzc0' hzc1' hlov' hk
                    | true =>
                      rw [hsp] at hchk'; dsimp only at hchk'
                      obtain ⟨w1, idx1, ws1, hk1⟩ := checkBaseIUPLZ_cont baseXr yrR x0u yc0u w' idx' ws' hchk'
                      obtain ⟨w2, idx2, ws2, hk2⟩ := checkBaseIUPLZ_cont baseXr yrR x0u yc0u w1 idx1 ws1 hk1
                      exact ih rY' rMZ' w2 idx2 ws2 r'' z0' z1'
                        (by simp at hblenY ⊢; omega) (by simp at hblenM ⊢; omega) (by simp at hr' ⊢; omega) hz0' hzc0' hzc1' hlov' hk2

/-! ## Section 6: Master Half-Block & Drop-In `w13PLZBinValid_of_split` Soundness -/

private theorem list_find_z_bin_nat_strict : ∀ (zs : List Nat) (zVal : ℝ),
    checkStrictSortedNat zs = true →
    uReal (listFirstNat zs) ≤ zVal →
    zVal ≤ uReal (listLastNat zs) →
    ∃ r z0 z1, r < zs.length - 1 ∧ zs[r]? = some z0 ∧ zs[r + 1]? = some z1 ∧
      uReal z0 ≤ zVal ∧ zVal ≤ uReal z1 ∧ (zVal < uReal z1 ∨ r + 2 = zs.length) := by
  intro zs
  induction zs with
  | nil => intro _ hs; simp [checkStrictSortedNat] at hs
  | cons a rest ih =>
    intro zVal hs hlo hhi
    cases rest with
    | nil => simp [checkStrictSortedNat] at hs
    | cons b rest' =>
      cases rest' with
      | nil =>
        simp only [listFirstNat, listLastNat, listLastNatGo] at hlo hhi
        exact ⟨0, a, b, by simp, rfl, rfl, hlo, hhi, Or.inr rfl⟩
      | cons c rest'' =>
        by_cases hzb : zVal < uReal b
        · simp only [listFirstNat] at hlo
          exact ⟨0, a, b, by simp, rfl, rfl, hlo, hzb.le, Or.inl hzb⟩
        · have hlo' : uReal (listFirstNat (b :: c :: rest'')) ≤ zVal := by simp only [listFirstNat]; linarith
          have hhi' : zVal ≤ uReal (listLastNat (b :: c :: rest'')) := by simpa [listLastNat_cons_cons] using hhi
          obtain ⟨r, z0, z1, hr, hz0, hz1, h1, h2, h3⟩ := ih zVal (checkStrictSortedNat_tail hs) hlo' hhi'
          exact ⟨r + 1, z0, z1, by simp at hr ⊢; omega, hz0, hz1, h1, h2, h3.imp id (fun h => by simp at h ⊢; omega)⟩

theorem checkHalfPLZSplit_sound {sh16 : Int} {hs : HalfSpecFast} {val16 : Int}
    {lay0 : W13PLZLayer} {t0 : List Nat} {restLT : List (W13PLZLayer × List Nat)} {P : Nat → ℝ}
    (hV : HalfSpecFastValid hs P)
    (hhead : checkHalfPLZSplitHead hs val16 (lay0 :: restLT.map Prod.fst) = true)
    (hlayers : checkLayersPLZSplit sh16 hs.pEndLo hs.pEndHi hs.specs lay0 t0 restLT = true) :
    ∑ t ∈ Finset.range hs.len, stepTermFastR sh16 hs P t ≤ (val16 : ℝ) / (D16 : ℝ) := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  have ⟨hNotEmpty, hFwdBox, hzLoL, hzHiL, hzBox⟩ := computeHalfBoxFast_sound hV
  set layRest := restLT.map Prod.fst
  unfold checkHalfPLZSplitHead at hhead
  simp only [hNotEmpty, Bool.false_eq_true, ↓reduceIte] at hhead
  by_cases hsz : (decide (1 ≤ hs.len) && Nat.beq hs.specs.length hs.len &&
      Nat.beq (lay0 :: layRest).length hs.len && decide (0 ≤ val16 + (BIAS : Int))) = false
  · rw [hsz] at hhead; simp at hhead
  have hsz_t := Bool.eq_true_of_ne_false hsz
  simp only [hsz_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hhead
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hsz_t hhead
  obtain ⟨⟨⟨hlen1, hspLen⟩, hlayLen⟩, hvalB⟩ := hsz_t
  obtain ⟨htopOk, hcov⟩ := hhead
  rcases hFwdBox with ⟨hloL, hhiL, hPbox⟩
  have hcov_all : ∀ t < hs.len, ∀ L, (lay0 :: layRest)[t]? = some L →
      uReal (listFirstNat L.X) ≤ P t ∧ P t ≤ uReal (listLastNat L.X) ∧
      (0 < t → uReal (listFirstNat L.Z) ≤ P t - P (t - 1) ∧ P t - P (t - 1) ≤ uReal (listLastNat L.Z)) := by
    unfold checkPLZCov at hcov
    cases hpl : (computeHalfBoxFast hs).pLo with
    | nil => rw [hpl] at hloL; simp at hloL
    | cons pl0 rPl =>
      cases hph : (computeHalfBoxFast hs).pHi with
      | nil => rw [hph] at hhiL; simp at hhiL
      | cons ph0 rPh =>
        rw [hpl] at hcov hloL hPbox
        rw [hph] at hcov hhiL hPbox
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcov
        rcases hcov with ⟨⟨hx0L, hx0H⟩, hcovT⟩
        have htail_cov : ∀ (ls : List W13PLZLayer) (pls phs zls zhs : List Int) (base : Nat),
            (∀ k < ls.length, ∀ pl ph, pls[k]? = some pl → phs[k]? = some ph →
              (pl : ℝ) / (D16 : ℝ) ≤ P (base + k) ∧ P (base + k) ≤ (ph : ℝ) / (D16 : ℝ)) →
            (∀ k < ls.length, ∀ zl zh, zls[k]? = some zl → zhs[k]? = some zh →
              (zl : ℝ) / (D16 : ℝ) ≤ P (base + k) - P (base + k - 1) ∧ P (base + k) - P (base + k - 1) ≤ (zh : ℝ) / (D16 : ℝ)) →
            pls.length ≥ ls.length → phs.length ≥ ls.length → zls.length ≥ ls.length → zhs.length ≥ ls.length →
            checkPLZCovTail ls pls phs zls zhs = true →
            ∀ k < ls.length, ∀ L, ls[k]? = some L →
              uReal (listFirstNat L.X) ≤ P (base + k) ∧ P (base + k) ≤ uReal (listLastNat L.X) ∧
              uReal (listFirstNat L.Z) ≤ P (base + k) - P (base + k - 1) ∧ P (base + k) - P (base + k - 1) ≤ uReal (listLastNat L.Z) := by
          intro ls
          induction ls with
          | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ k hk; simp at hk
          | cons L rL ih =>
            intro pls phs zls zhs base hP' hZ' h1 h2 h3 h4 hc k hk L' hget
            cases pls with | nil => simp at h1 | cons pl rPl' =>
            cases phs with | nil => simp at h2 | cons ph rPh' =>
            cases zls with | nil => simp at h3 | cons zl rZl' =>
            cases zhs with | nil => simp at h4 | cons zh rZh' =>
            unfold checkPLZCovTail at hc; dsimp only at hc
            by_cases hok : ((decide ((listFirstNat L.X : Int) - (BIAS : Int) ≤ pl) &&
                decide (ph ≤ (listLastNat L.X : Int) - (BIAS : Int))) &&
                (decide ((listFirstNat L.Z : Int) - (BIAS : Int) ≤ zl) &&
                 decide (zh ≤ (listLastNat L.Z : Int) - (BIAS : Int)))) = false
            · rw [hok] at hc; simp at hc
            have hok_t := Bool.eq_true_of_ne_false hok
            simp only [hok_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_t
            cases k with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
              have ⟨hplR, hphR⟩ := hP' 0 (by simp) pl ph rfl rfl
              have ⟨hzlR, hzhR⟩ := hZ' 0 (by simp) zl zh rfl rfl
              refine ⟨?_, ?_, ?_, ?_⟩
              · have : uReal (listFirstNat L.X) ≤ (pl : ℝ) / (D16 : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hok_t.1.1) hD16.le
                linarith
              · have : (ph : ℝ) / (D16 : ℝ) ≤ uReal (listLastNat L.X) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hok_t.1.2) hD16.le
                linarith
              · have : uReal (listFirstNat L.Z) ≤ (zl : ℝ) / (D16 : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hok_t.2.1) hD16.le
                linarith
              · have : (zh : ℝ) / (D16 : ℝ) ≤ uReal (listLastNat L.Z) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hok_t.2.2) hD16.le
                linarith
            | succ k' =>
              simp only [List.getElem?_cons_succ] at hget
              have hres := ih rPl' rPh' rZl' rZh' (base + 1)
                (fun j hj a b ha hb => by simpa [show base + 1 + j = base + (j + 1) by omega] using hP' (j + 1) (by simp; omega) a b ha hb)
                (fun j hj a b ha hb => by simpa [show base + 1 + j = base + (j + 1) by omega] using hZ' (j + 1) (by simp; omega) a b ha hb)
                (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega) (by simp at h3 ⊢; omega) (by simp at h4 ⊢; omega) hc
                k' (by simp at hk ⊢; omega) L' hget
              simpa [show base + 1 + k' = base + (k' + 1) by omega] using hres
        intro t ht L hget
        cases t with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          have ⟨hpl0, hph0⟩ := hPbox 0 (Nat.zero_le _) pl0 ph0 rfl rfl
          refine ⟨?_, ?_, fun h => by omega⟩
          · have : uReal (listFirstNat lay0.X) ≤ (pl0 : ℝ) / (D16 : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hx0L) hD16.le
            linarith
          · have : (ph0 : ℝ) / (D16 : ℝ) ≤ uReal (listLastNat lay0.X) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hx0H) hD16.le
            linarith
        | succ t' =>
          simp only [List.getElem?_cons_succ] at hget
          have hres := htail_cov layRest rPl rPh (computeHalfBoxFast hs).zLo (computeHalfBoxFast hs).zHi 1
            (fun k hk a b ha hb => by simpa [show 1 + k = k + 1 by omega] using hPbox (k + 1) (by simp [layRest] at hlayLen hk ⊢; omega) a b ha hb)
            (fun k hk a b ha hb => by simpa [show 1 + k = k + 1 by omega] using hzBox k (by simp [layRest] at hlayLen hk ⊢; omega) a b ha hb)
            (by simp [layRest] at hloL hlayLen ⊢; omega) (by simp [layRest] at hhiL hlayLen ⊢; omega)
            (by simp [layRest] at hzLoL hlayLen ⊢; omega) (by simp [layRest] at hzHiL hlayLen ⊢; omega)
            hcovT t' (by simp [layRest] at hlayLen ⊢; omega) L hget
          exact ⟨by simpa [show 1 + t' = t' + 1 by omega] using hres.1,
                 by simpa [show 1 + t' = t' + 1 by omega] using hres.2.1,
                 fun _ => ⟨by simpa [show 1 + t' = t' + 1 by omega] using hres.2.2.1,
                           by simpa [show 1 + t' = t' + 1 by omega] using hres.2.2.2⟩⟩
  have hbwd : ∀ (rest : List (W13PLZLayer × List Nat)) (sps : List BellmanStepSpec)
      (cur : W13PLZLayer) (tCur : List Nat) (t : Nat),
      t + rest.length + 1 = hs.len →
      sps.length = rest.length + 1 →
      (∀ k < sps.length, hs.specs[t + k]? = sps[k]?) →
      (∀ k ≤ rest.length, (lay0 :: layRest)[t + k]? = (cur :: rest.map Prod.fst)[k]?) →
      checkLayersPLZSplit sh16 hs.pEndLo hs.pEndHi sps cur tCur rest = true →
      checkStrictSortedNat cur.X = true ∧
      ∀ r z0c z1c, r < cur.Z.length - 1 → cur.Z[r]? = some z0c → cur.Z[r + 1]? = some z1c →
        (0 < t → uReal z0c ≤ P t - P (t - 1) ∧ P t - P (t - 1) ≤ uReal z1c) →
        PLZLayerHolds cur r (P t) (if 0 < t then P t - P (t - 1) else uReal z0c)
          (∑ u ∈ Finset.Ico t hs.len, stepTermFastR sh16 hs P u) := by
    intro rest
    induction rest with
    | nil =>
      intro sps cur tCur t ht hspsLen hspsEq hlayEq hchk
      cases sps with
      | nil => simp at hspsLen
      | cons sp rSp =>
        cases rSp with
        | cons _ _ => simp at hspsLen
        | nil =>
          unfold checkLayersPLZSplit at hchk
          have hcurXs : checkStrictSortedNat cur.X = true := by
            unfold checkBaseLayerPLZU at hchk
            cases h : checkStrictSortedNat cur.X; simp [h] at hchk; rfl
          have ht_eq : t + 1 = hs.len := by simp at ht; omega
          have hsp_eq : hs.specs[t]? = some sp := by
            have := hspsEq 0 (by simp); simpa using this
          have hspV := hV.2.2.2.2.2.2.2.2 t (by omega) sp hsp_eq
          have hcov_t := hcov_all t (by omega) cur (by simpa using hlayEq 0 (Nat.zero_le _))
          refine ⟨hcurXs, fun r z0c z1c hr hz0c hz1c hzcur => ?_⟩
          set zcArg : ℝ := if 0 < t then P t - P (t - 1) else uReal z0c
          have hzc_rng : uReal z0c ≤ zcArg ∧ zcArg ≤ uReal z1c := by
            dsimp only [zcArg]; split_ifs with ht0
            · exact hzcur ht0
            · have hcurZs : checkStrictSortedNat cur.Z = true := by
                unfold checkBaseLayerPLZU at hchk
                cases h : checkStrictSortedNat cur.Z; simp [h] at hchk; rfl
              have hlt : z0c < z1c := by
                have hzip : (zipAdjNat cur.Z)[r]? = some (z0c, z1c) := zipAdjNat_getElem? cur.Z r hr z0c z1c hz0c hz1c
                -- use strict sortedness directly
                have : ∀ (l : List Nat) (i a b : Nat), checkStrictSortedNat l = true →
                    l[i]? = some a → l[i + 1]? = some b → a < b := by
                  intro l
                  induction l with
                  | nil => intro _ _ _ h; simp [checkStrictSortedNat] at h
                  | cons x xs ih' =>
                    intro i a b h ha hb
                    cases xs with
                    | nil => simp [checkStrictSortedNat] at h
                    | cons y xs' =>
                      cases i with
                      | zero =>
                        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha hb
                        subst ha; subst hb
                        obtain ⟨_, _, _, heq, hxy, _⟩ := checkStrictSortedNat_head h
                        injection heq with h1 h2; injection h2 with h3 _; subst h1; subst h3; exact hxy
                      | succ i' =>
                        simp only [List.getElem?_cons_succ] at ha hb
                        cases xs' with
                        | nil => simp at hb
                        | cons z xs'' => exact ih' i' a b (checkStrictSortedNat_tail h) ha hb
                exact this cur.Z r z0c z1c hcurZs hz0c hz1c
              exact ⟨le_rfl, by unfold uReal; gcongr⟩
          have hres := checkBaseLayerPLZU_sound (x := P t) (y := P (t + 1)) (zc := zcArg)
            hcov_t.1 hcov_t.2.1 (ht_eq ▸ hV.2.2.2.2.2.1) (ht_eq ▸ hV.2.2.2.2.2.2.1)
            hspV.2.2.1 hspV.2.2.2.2.2.1 hchk hr hz0c hz1c hzc_rng.1 hzc_rng.2
            (fun he => by
              cases t with
              | zero => exact absurd he (by rw [hspV.2.2.2.2.2.2.2.1 rfl]; decide)
              | succ t' =>
                dsimp only [zcArg]; simp only [Nat.succ_pos, ↓reduceIte]
                have hlov_t := hspV.2.2.2.2.2.2.2.2 (Nat.succ_pos t') he
                linarith)
          have hico : Finset.Ico t hs.len = {t} := by ext u; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
          have hgetD : hs.specs.getD t defaultStepSpec = sp := by
            simp [List.getD_eq_getElem?_getD, hsp_eq]
          rw [hico, Finset.sum_singleton]
          simpa only [stepTermFastR, hgetD] using hres
    | cons p rest' ih =>
      rcases p with ⟨nxt, tNxt⟩
      intro sps cur tCur t ht hspsLen hspsEq hlayEq hchk
      cases sps with
      | nil => simp at hspsLen
      | cons sp rSp =>
        unfold checkLayersPLZSplit at hchk
        simp only [Bool.and_eq_true] at hchk
        rcases hchk with ⟨htrans, hrest⟩
        have hcurXs : checkStrictSortedNat cur.X = true := by
          unfold checkTransPLZU at htrans
          cases h : checkStrictSortedNat cur.X; simp [h] at htrans; rfl
        have hnxtZs : checkStrictSortedNat nxt.Z = true := by
          unfold checkTransPLZU at htrans
          cases h : checkStrictSortedNat nxt.Z; simp [h] at htrans; rfl
        have ⟨_, hnxt_fn⟩ := ih rSp nxt tNxt (t + 1)
          (by simp at ht ⊢; omega) (by simp at hspsLen ⊢; omega)
          (fun k hk => by simpa [show t + 1 + k = t + (k + 1) by omega] using hspsEq (k + 1) (by simp; omega))
          (fun k hk => by simpa [show t + 1 + k = t + (k + 1) by omega] using hlayEq (k + 1) (by simp; omega))
          hrest
        have hsp_eq : hs.specs[t]? = some sp := by
          have := hspsEq 0 (by simp); simpa using this
        have hspV := hV.2.2.2.2.2.2.2.2 t (by omega) sp hsp_eq
        have hcov_t := hcov_all t (by omega) cur (by simpa using hlayEq 0 (Nat.zero_le _))
        have hcov_n := hcov_all (t + 1) (by simp at ht; omega) nxt (by simpa using hlayEq 1 (by simp))
        have ⟨hzLoN, hzHiN⟩ := hcov_n.2.2 (Nat.succ_pos t)
        simp only [Nat.add_sub_cancel] at hzLoN hzHiN
        obtain ⟨rp, z0n, z1n, hrp, hz0n, hz1n, hzx0, hzx1, hzx1s⟩ := list_find_z_bin_nat_strict nxt.Z (P (t + 1) - P t) hnxtZs hzLoN hzHiN
        have hnxtH := hnxt_fn rp z0n z1n hrp hz0n hz1n (fun _ => ⟨hzx0, hzx1⟩)
        simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel] at hnxtH
        refine ⟨hcurXs, fun r z0c z1c hr hz0c hz1c hzcur => ?_⟩
        set zcArg : ℝ := if 0 < t then P t - P (t - 1) else uReal z0c
        have hzc_rng : uReal z0c ≤ zcArg ∧ zcArg ≤ uReal z1c := by
          dsimp only [zcArg]; split_ifs with ht0
          · exact hzcur ht0
          · have hcurZs : checkStrictSortedNat cur.Z = true := by
              unfold checkTransPLZU at htrans
              cases h : checkStrictSortedNat cur.Z; simp [h] at htrans; rfl
            have hlt : z0c < z1c := by
              have : ∀ (l : List Nat) (i a b : Nat), checkStrictSortedNat l = true →
                  l[i]? = some a → l[i + 1]? = some b → a < b := by
                intro l
                induction l with
                | nil => intro _ _ _ h; simp [checkStrictSortedNat] at h
                | cons x xs ih' =>
                  intro i a b h ha hb
                  cases xs with
                  | nil => simp [checkStrictSortedNat] at h
                  | cons y xs' =>
                    cases i with
                    | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha hb
                      subst ha; subst hb
                      obtain ⟨_, _, _, heq, hxy, _⟩ := checkStrictSortedNat_head h
                      injection heq with h1 h2; injection h2 with h3 _; subst h1; subst h3; exact hxy
                    | succ i' =>
                      simp only [List.getElem?_cons_succ] at ha hb
                      cases xs' with
                      | nil => simp at hb
                      | cons z xs'' => exact ih' i' a b (checkStrictSortedNat_tail h) ha hb
              exact this cur.Z r z0c z1c hcurZs hz0c hz1c
            exact ⟨le_rfl, by unfold uReal; gcongr⟩
        have hres := checkTransPLZU_sound (x := P t) (y := P (t + 1)) (zc := zcArg)
          hcov_t.1 hcov_t.2.1 hcov_n.1 hcov_n.2.1 hspV.2.2.1 hspV.2.2.2.2.2.1
          hz0n hz1n hzx0 hzx1 hzx1s hnxtH htrans hr hz0c hz1c hzc_rng.1 hzc_rng.2
          (fun he => by
            cases t with
            | zero => exact absurd he (by rw [hspV.2.2.2.2.2.2.2.1 rfl]; decide)
            | succ t' =>
              dsimp only [zcArg]; simp only [Nat.succ_pos, ↓reduceIte]
              have hlov_t := hspV.2.2.2.2.2.2.2.2 (Nat.succ_pos t') he
              linarith)
        have hsplit : ∑ u ∈ Finset.Ico t hs.len, stepTermFastR sh16 hs P u =
            stepTermFastR sh16 hs P t + ∑ u ∈ Finset.Ico (t + 1) hs.len, stepTermFastR sh16 hs P u := by
          have hico : Finset.Ico t hs.len = insert t (Finset.Ico (t + 1) hs.len) := by
            ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hico, Finset.sum_insert (by simp)]
        have hgetD : hs.specs.getD t defaultStepSpec = sp := by
          simp [List.getD_eq_getElem?_getD, hsp_eq]
        rw [hsplit]
        simpa only [stepTermFastR, hgetD, add_assoc] using hres
  have ⟨hX0s, h0_fn⟩ := hbwd restLT hs.specs lay0 t0 0
    (by simp [layRest] at hlayLen; omega) (by simp [layRest] at hlayLen; omega)
    (fun _ _ => by simp) (fun _ _ => by simp [layRest]) hlayers
  have hZ0s : checkStrictSortedNat lay0.Z = true := by
    cases restLT with
    | nil =>
      cases hsp : hs.specs with
      | nil => simp [hsp] at hspLen; omega
      | cons sp rSp =>
        cases rSp with
        | cons _ _ => simp [hsp, layRest] at hspLen hlayLen; omega
        | nil =>
          rw [hsp] at hlayers; unfold checkLayersPLZSplit checkBaseLayerPLZU at hlayers
          cases h : checkStrictSortedNat lay0.Z; simp [h] at hlayers; rfl
    | cons pN restL' =>
      cases hsp : hs.specs with
      | nil => simp [hsp] at hspLen; omega
      | cons sp rSp =>
        rw [hsp] at hlayers; unfold checkLayersPLZSplit at hlayers
        simp only [Bool.and_eq_true] at hlayers
        have h1 := hlayers.1; unfold checkTransPLZU at h1
        cases h : checkStrictSortedNat lay0.Z; simp [h] at h1; rfl
  obtain ⟨z00, z01, z0r, hz0eq, _, _⟩ := checkStrictSortedNat_head hZ0s
  have hFL0 := h0_fn 0 z00 z01 (by rw [hz0eq]; simp) (by rw [hz0eq]; rfl) (by rw [hz0eq]; rfl) (fun h => by omega)
  simp only [Nat.lt_irrefl, ↓reduceIte] at hFL0
  cases hY0 : lay0.Y with
  | nil => simp [hY0] at htopOk
  | cons y0Opt y0Rest =>
    cases y0Opt with
    | none => simp [hY0] at htopOk
    | some y0 =>
      cases hM0 : lay0.MZ with
      | nil => simp [hY0, hM0] at htopOk
      | cons mz0 mzRest =>
        cases mz0 with
        | succ _ => simp [hY0, hM0] at htopOk
        | zero =>
          simp only [hY0, hM0, Bool.and_eq_true, Nat.beq_eq] at htopOk
          rcases hFL0 with ⟨yr0, z0', mz0', hyr0_eq, hz0'_eq, hmz0'_eq, _, hseg0⟩
          rw [hY0] at hyr0_eq; simp only [List.getElem?_cons_zero, Option.some.injEq] at hyr0_eq
          rw [hM0] at hmz0'_eq; simp only [List.getElem?_cons_zero, Option.some.injEq] at hmz0'_eq
          subst hyr0_eq; subst hmz0'_eq
          simp only [Nat.cast_zero, zero_div, zero_mul, add_zero] at hseg0
          have hrange : Finset.Ico 0 hs.len = Finset.range hs.len := by ext u; simp [Finset.mem_range]
          rw [hrange] at hseg0
          have hcov0 := hcov_all 0 (by omega) lay0 rfl
          obtain ⟨x0, x1, y0a, y1a, hxlt, hxlo, hxhi, hval_le, hcap_fn⟩ :=
            segListNat_exists_bracket lay0.X y0 (P 0) hX0s htopOk.1 hcov0.1 hcov0.2.1 _ hseg0
          have ⟨hc0, hc1⟩ := hcap_fn (val16 + (BIAS : Int)).toNat htopOk.2
          have hcapEq : ((val16 + (BIAS : Int)).toNat : Int) = val16 + (BIAS : Int) := Int.toNat_of_nonneg hvalB
          exact hval_le.trans (evalSegU_le_const hxlt hxlo hxhi (by omega) (by omega))

/-- Drop-in `W8BinValid` constructor using `W8BellmanFast` for `h1` and `W13PLZBellman` for `h2`! -/
theorem w13PLZBinValid_of_split {lnGbHi lnGbLo : Nat → Nat} {s m jStart cMin boundQ24 cInt lnCLo lnCHi : Nat}
    {lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 splitUQ24 lgsRHiQ24 pmLo16 pmHi16 lamN lamD h1Val16 h2Val16 : Int}
    {lay10 : W8NatLayer} {t10 : List Nat} {rest1 : List (W8NatLayer × List Nat)}
    {lay20 : W13PLZLayer} {t20 : List Nat} {rest2 : List (W13PLZLayer × List Nat)}
    (hm1 : 1 ≤ m) (hms : m < s)
    (hcMin : cMin ≤ cInt)
    (hpre : (decide (0 ≤ lamN) && decide (0 < lamD) && decide (pmLo16 ≤ pmHi16) &&
             lnCDivPiFast cInt lnCLo lnCHi &&
             decide ((S24 : Int) * ((cInt : Int) * (D16 : Int) + ceilDiv (lamN * q24ToQ16Ceil lnBdryQ24) lamD + h1Val16 + h2Val16) ≤ (boundQ24 : Int))) = true)
    (h1Head : checkHalfSplitHead (mkHalf1Fast lnGbHi lnGbLo s m jStart lnLovQ24 pTotLoQ24 pmLo16 pmHi16 lamN lamD) h1Val16 (lay10 :: rest1.map Prod.fst) = true)
    (h1Lay  : checkLayersSplit (q24ToQ16Ceil (lgsRHiQ24 - (lnCLo : Int))) pmLo16 pmHi16
                (mkHalf1Fast lnGbHi lnGbLo s m jStart lnLovQ24 pTotLoQ24 pmLo16 pmHi16 lamN lamD).specs lay10 t10 rest1 = true)
    (h2Head : checkHalfPLZSplitHead (mkHalf2Fast lnGbHi lnGbLo s m jStart lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD) h2Val16 (lay20 :: rest2.map Prod.fst) = true)
    (h2Lay  : checkLayersPLZSplit (q24ToQ16Ceil (lgsRHiQ24 - (lnCLo : Int))) (q24ToQ16Floor pTotLoQ24) (q24ToQ16Ceil pTotHiQ24)
                (mkHalf2Fast lnGbHi lnGbLo s m jStart lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD).specs lay20 t20 rest2 = true) :
    W8BinValid lnGbHi lnGbLo s m jStart cMin boundQ24 lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 splitUQ24 lgsRHiQ24 pmLo16 pmHi16 := by
  intro z lgsR hyp hlgsHi hpmLo hpmHi
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨hlamN_nn, hlamD_pos⟩, _⟩, hlnCF⟩, hbd_t⟩ := hpre
  set sh16 := q24ToQ16Ceil (lgsRHiQ24 - (lnCLo : Int))
  set bdry16 := q24ToQ16Ceil lnBdryQ24
  set tot16 := (cInt : Int) * (D16 : Int) + ceilDiv (lamN * bdry16) lamD + h1Val16 + h2Val16
  have h1Eq := mkHalf1Fast_eq_spec lnGbHi lnGbLo s m jStart hm1 lnLovQ24 pTotLoQ24 pmLo16 pmHi16 lamN lamD
  have h2Eq := mkHalf2Fast_eq_spec lnGbHi lnGbLo s m jStart hms lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD
  have h1V := halfSpecFastValid_of_spec (mkHalf1Spec_valid hyp hlamD_pos hpmLo hpmHi (jStart := jStart) (lamN := lamN)) h1Eq
  have h2V := halfSpecFastValid_of_spec (mkHalf2Spec_valid hyp hlamD_pos hpmLo hpmHi (jStart := jStart) (lamN := lamN)) h2Eq
  have hH1 := checkHalfSplit_sound h1V h1Head h1Lay
  have hH2 := checkHalfPLZSplit_sound h2V h2Head h2Lay
  have hsum1 : ∑ t ∈ Finset.range m,
      stepTermFastR sh16 (mkHalf1Fast lnGbHi lnGbLo s m jStart lnLovQ24 pTotLoQ24 pmLo16 pmHi16 lamN lamD)
        (fun k => ∑ j ∈ Finset.Ico 0 k, z j) t =
      (∑ u ∈ Finset.Ico jStart m, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u)) -
      ((lamN : ℝ) / (lamD : ℝ)) * z (m - 1) := by
    have hterm : ∀ t ∈ Finset.range m,
        stepTermFastR sh16 (mkHalf1Fast lnGbHi lnGbLo s m jStart lnLovQ24 pTotLoQ24 pmLo16 pmHi16 lamN lamD)
          (fun k => ∑ j ∈ Finset.Ico 0 k, z j) t =
        (if jStart ≤ t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z t) else 0) +
        (if t = m - 1 then -((lamN : ℝ) / (lamD : ℝ)) * z (m - 1) else 0) := by
      intro t ht
      have ht_lt : t < m := Finset.mem_range.mp ht
      have hdiff : (∑ j ∈ Finset.Ico 0 (t + 1), z j) - (∑ j ∈ Finset.Ico 0 t, z j) = z t := by
        rw [sum_ico_succ z 0 t (Nat.zero_le _)]; ring
      unfold stepTermFastR
      rw [List.getD_eq_getElem?_getD, h1Eq.2.2.2.2.2.2.2.2 t ht_lt, Option.getD_some]
      unfold mkHalf1Spec; dsimp only
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [ht_lt]), Array.getElem_ofFn, Option.getD_some]
      simp only [decide_eq_true_eq]
      have harg : (sh16 : ℝ) / (D16 : ℝ) + ∑ j ∈ Finset.Ico 0 t, z j - ∑ j ∈ Finset.Ico 0 (t + 1), z j =
          (sh16 : ℝ) / (D16 : ℝ) - z t := by linarith
      rw [harg, hdiff]
      by_cases hm1' : t + 1 = m
      · have hte : t = m - 1 := by omega
        simp only [hm1', ↓reduceIte]; simp only [hte, ↓reduceIte]; push_cast; ring
      · have hne : t ≠ m - 1 := by omega
        simp [hm1', hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hA : ∑ t ∈ Finset.range m, (if jStart ≤ t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z t) else 0) =
        ∑ u ∈ Finset.Ico jStart m, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u) := by
      rw [← Finset.sum_filter]; congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    have hB : ∑ t ∈ Finset.range m, (if t = m - 1 then -((lamN : ℝ) / (lamD : ℝ)) * z (m - 1) else 0) =
        -((lamN : ℝ) / (lamD : ℝ)) * z (m - 1) := by
      rw [Finset.sum_ite_eq' (Finset.range m) (m - 1)]
      simp [Finset.mem_range, show m - 1 < m by omega]
    rw [hA, hB]; ring
  have hsum2 : ∑ t ∈ Finset.range (s - m),
      stepTermFastR sh16 (mkHalf2Fast lnGbHi lnGbLo s m jStart lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD)
        (fun k => ∑ j ∈ Finset.Ico 0 (m + k), z j) t =
      (∑ u ∈ Finset.Ico (max jStart m) s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u)) +
      ((lamN : ℝ) / (lamD : ℝ)) * z m := by
    have hterm : ∀ t ∈ Finset.range (s - m),
        stepTermFastR sh16 (mkHalf2Fast lnGbHi lnGbLo s m jStart lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD)
          (fun k => ∑ j ∈ Finset.Ico 0 (m + k), z j) t =
        (if jStart ≤ m + t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z (m + t)) else 0) +
        (if t = 0 then ((lamN : ℝ) / (lamD : ℝ)) * z m else 0) := by
      intro t ht
      have ht_lt : t < s - m := Finset.mem_range.mp ht
      have hdiff : (∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j) - (∑ j ∈ Finset.Ico 0 (m + t), z j) = z (m + t) := by
        rw [show m + (t + 1) = (m + t) + 1 by omega, sum_ico_succ z 0 (m + t) (Nat.zero_le _)]; ring
      unfold stepTermFastR
      rw [List.getD_eq_getElem?_getD, h2Eq.2.2.2.2.2.2.2.2 t ht_lt, Option.getD_some]
      unfold mkHalf2Spec; dsimp only
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [ht_lt]), Array.getElem_ofFn, Option.getD_some]
      simp only [decide_eq_true_eq]
      have harg : (sh16 : ℝ) / (D16 : ℝ) + ∑ j ∈ Finset.Ico 0 (m + t), z j - ∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j =
          (sh16 : ℝ) / (D16 : ℝ) - z (m + t) := by linarith
      rw [harg, hdiff]
      by_cases ht0 : t = 0
      · subst ht0; simp
      · simp [ht0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hA : ∑ t ∈ Finset.range (s - m), (if jStart ≤ m + t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z (m + t)) else 0) =
        ∑ u ∈ Finset.Ico (max jStart m) s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_bij (fun t _ => m + t)
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht; simp only [Finset.mem_Ico]; omega
      · intro _ _ _ _ h; omega
      · intro u hu; simp only [Finset.mem_Ico] at hu; refine ⟨u - m, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro _ _; rfl
    have hB : ∑ t ∈ Finset.range (s - m), (if t = 0 then ((lamN : ℝ) / (lamD : ℝ)) * z m else 0) =
        ((lamN : ℝ) / (lamD : ℝ)) * z m := by
      rw [Finset.sum_ite_eq' (Finset.range (s - m)) 0]; simp [Finset.mem_range, show 0 < s - m by omega]
    rw [hA, hB]
  have hsum_all : ∑ u ∈ Finset.Ico jStart s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u) =
      (∑ u ∈ Finset.Ico jStart m, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u)) +
      (∑ u ∈ Finset.Ico (max jStart m) s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u)) := by
    by_cases hj : jStart ≤ m
    · rw [max_eq_right hj]; exact sum_ico_split _ jStart m s hj (by omega)
    · rw [max_eq_left (by omega)]
      have hemp : Finset.Ico jStart m = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, zero_add]
  have hlam_bdry : ((lamN : ℝ) / (lamD : ℝ)) * (z (m - 1) - z m) ≤
      (ceilDiv (lamN * bdry16) lamD : ℝ) / (D16 : ℝ) := by
    have h1 : z (m - 1) - z m ≤ (bdry16 : ℝ) / (D16 : ℝ) := hyp.hbdry.trans (le_q24ToQ16Ceil lnBdryQ24)
    have hlam_nn : (0 : ℝ) ≤ (lamN : ℝ) / (lamD : ℝ) :=
      div_nonneg (by exact_mod_cast hlamN_nn) (by exact_mod_cast hlamD_pos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hlam_nn
    have h3 := div_le_div_of_nonneg_right (real_le_ceilDiv (a := lamN * bdry16) hlamD_pos) hD16.le
    have h4 : ((lamN : ℝ) / (lamD : ℝ)) * ((bdry16 : ℝ) / (D16 : ℝ)) =
        ((lamN * bdry16 : Int) : ℝ) / (lamD : ℝ) / (D16 : ℝ) := by
      push_cast; field_simp [(by exact_mod_cast hlamD_pos : (0 : ℝ) < (lamD : ℝ)).ne', hD16.ne']
    linarith
  have hc_pos : 0 < cInt := (log_theta3_le_psiHatR_of_lnCDivPi (zu := 0) hlnCF hlgsHi).1
  have htheta_sum : ∑ u ∈ Finset.Ico jStart s,
      Real.log (theta3 ((cInt : ℝ) * Real.exp (-(lgsR - z u)))) ≤
      ∑ u ∈ Finset.Ico jStart s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u) :=
    Finset.sum_le_sum fun u _ => (log_theta3_le_psiHatR_of_lnCDivPi (zu := z u) hlnCF hlgsHi).2
  have htot_le : (tot16 : ℝ) / (D16 : ℝ) ≤ (boundQ24 : ℝ) / (D24 : ℝ) := by
    have hR : ((S24 : Int) : ℝ) * (tot16 : ℝ) ≤ (boundQ24 : ℝ) := by exact_mod_cast hbd_t
    unfold S24 at hR; unfold D16 D24; norm_num at hR ⊢; linarith
  have htot_eq : (tot16 : ℝ) / (D16 : ℝ) =
      (cInt : ℝ) + (ceilDiv (lamN * bdry16) lamD : ℝ) / (D16 : ℝ) +
      (h1Val16 : ℝ) / (D16 : ℝ) + (h2Val16 : ℝ) / (D16 : ℝ) := by
    dsimp only [tot16]; push_cast; field_simp [hD16.ne']
  rw [show (mkHalf1Fast lnGbHi lnGbLo s m jStart lnLovQ24 pTotLoQ24 pmLo16 pmHi16 lamN lamD).len = m from rfl] at hH1
  rw [show (mkHalf2Fast lnGbHi lnGbLo s m jStart lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD).len = s - m from rfl] at hH2
  exact ⟨cInt, hc_pos, hcMin, by linarith [htheta_sum, hsum_all, hsum1, hsum2, hH1, hH2, hlam_bdry, htot_eq, htot_le]⟩

#print axioms w13PLZBinValid_of_split

end HermiteSVP.W13.PLZBellman
