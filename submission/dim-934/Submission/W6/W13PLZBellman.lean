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
      checkLoopRPLZU spec spec.lov16.toNat shP shN lamNp64 lamNn64 lamD t64l
        aL dL bLp' bLn' aU dU bUp' bUn' x0u curXr y0u nxtXr nz0u nzRest nxt.Y nxt.MZ k
        (zipAdjNat cur.Z).reverse cur.Y.reverse cur.MZ.reverse none w idx ws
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
        simp only [hCX, hNX, hNZ] at hchk hcurXs hnxtXs hxlo hxhi hylo hyhi hz0 hz1
        rcases hnxt with ⟨ynp, z0n', mzn, hynp_get, hz0n', hmzn_get, _, hsegN⟩
        rw [hNZ] at hz0n'; rw [hz0] at hz0n'; injection hz0n' with hz0n'; subst hz0n'
        rw [hNX] at hsegN
        set stepVal := (if spec.usePsi then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + x - y) else 0) +
          ((spec.lamN : ℝ) / (spec.lamD : ℝ)) * (y - x) + tailVal
        have hlov_cast : ((spec.lov16.toNat : Nat) : ℝ) = (spec.lov16 : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hlov0
        suffices hloop : ∀ (rZ : List (Nat × Nat)) (rY : List (Option (List Nat))) (rMZ : List Nat)
            (aboveOpt : Option (Nat × List Nat)) (w' idx' : Nat) (ws' : List Nat),
            rY.length = rZ.length → rMZ.length = rZ.length →
            (∀ lnU ya, aboveOpt = some (lnU, ya) →
              ya.length = curXr.length + 1 ∧
              (spec.enforceLov = true → uReal lnU ≤ y - x → SegListNatHolds (x0u :: curXr) ya x stepVal) ∧
              (spec.enforceLov = false → SegListNatHolds (x0u :: curXr) ya x stepVal)) →
            checkLoopRPLZU spec spec.lov16.toNat (splitI sh16).1 (splitI sh16).2
              (Nat.mul 64 (splitI spec.lamN).1) (Nat.mul 64 (splitI spec.lamN).2)
              spec.lamD.toNat (Nat.mul 64 spec.lamD.toNat)
              spec.lStep.aN.toNat spec.lStep.aD.toNat
              (Nat.add (Nat.mul spec.lStep.aD.toNat BIAS) (splitI spec.lStep.bN).1)
              (Nat.add (Nat.mul spec.lStep.aN.toNat BIAS) (splitI spec.lStep.bN).2)
              spec.uStep.aN.toNat spec.uStep.aD.toNat
              (Nat.add (Nat.mul spec.uStep.aD.toNat BIAS) (splitI spec.uStep.bN).1)
              (Nat.add (Nat.mul spec.uStep.aN.toNat BIAS) (splitI spec.uStep.bN).2)
              x0u curXr y0u nxtXr nz0u nzRest nxt.Y nxt.MZ k rZ rY rMZ aboveOpt w' idx' ws' = true →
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
            hloop (zipAdjNat cur.Z).reverse cur.Y.reverse cur.MZ.reverse none w idx ws
              (by simp [hzipL, hcurYL]) (by simp [hzipL, hcurMZL])
              (fun _ _ h => by cases h) hchk jRev z0c z1c hj_lt hz_rev hzc0 hzc1 hlov
          rw [getElem?_reverse_of_lt _ (by omega)] at hyr_rev
          rw [getElem?_reverse_of_lt _ (by omega)] at hmz_rev
          have hidxY : cur.Y.length - 1 - jRev = r := by omega
          have hidxM : cur.MZ.length - 1 - jRev = r := by omega
          rw [hidxY] at hyr_rev; rw [hidxM] at hmz_rev
          exact ⟨yr, z0c, mzj, hyr_rev, hz0c, hmz_rev, by rw [hCX]; simpa using hyr_len, by rw [hCX]; exact hseg_yr⟩
        intro rZ
        induction rZ with
        | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hj; simp at hj
        | cons zp rZ' ih =>
          rcases zp with ⟨z0u, z1u⟩
          intro rY rMZ aboveOpt w' idx' ws' hlenY hlenM habove hchk' j z0j z1j hj hzj hzc0' hzc1' hlov'
          cases rY with
          | nil => simp at hlenY
          | cons yrOpt rY' =>
            cases rMZ with
            | nil => simp at hlenM
            | cons mzc rMZ' =>
              unfold checkLoopRPLZU at hchk'; dsimp only at hchk'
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
                cases yrOpt with
                | none =>
                  cases j with
                  | zero =>
                    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hzj
                    rcases hzj with ⟨rfl, rfl⟩
                    have ⟨_, hemp⟩ := checkRpsPLZU_sound (yrOpt := none) (lovNextOpt := none)
                      (z0c := z0u) (z1c := z1u) (lovLbU := Nat.sub z0u spec.lov16.toNat)
                      (splitUVal := Nat.sub z1u spec.lov16.toNat) (mzc := 0)
                      hcurXs hnxtXs hxlo hxhi hylo hyhi haL0 hdL0 haU0 hdU0 hlamD
                      hz01 hzc0' hzc1' (fun _ => hlovLb_eq) (fun _ => hsplit_eq) hl_xy hu_xy
                      hlov' (fun _ h => by cases h)
                      nzRest nxt.Y nxt.MZ nz0u rp z0n z1n mzn ynp w' idx' ws' hz0 hz1 hynp_get hmzn_get hzx0 hzx1 (hzx1s.imp id (fun h => by simp [hNZ] at h; omega)) hsegN hchk'
                    exact False.elim (hemp rfl)
                  | succ j' =>
                    obtain ⟨w1, idx1, ws1, hk⟩ := checkRpsPLZU_cont nzRest nxt.Y nxt.MZ nz0u w' idx' ws' hchk'
                    exact ih rY' rMZ' aboveOpt w1 idx1 ws1 (by simp at hlenY ⊢; omega) (by simp at hlenM ⊢; omega)
                      habove hk j' z0j z1j (by simp at hj ⊢; omega) hzj hzc0' hzc1' hlov'
                | some yr =>
                  cases hlen : Nat.beq yr.length (Nat.add curXr.length 1) with
                  | false => simp only [hlen] at hchk'; cases hchk'
                  | true =>
                    simp only [hlen] at hchk'
                    have hlen_t : yr.length = curXr.length + 1 := by
                      have := Nat.eq_of_beq_eq_true hlen; simp only [Nat.add_eq] at this; exact this
                    cases hmono : (match aboveOpt with | none => true | some (_, ya) => checkListNatPLZMono (Nat.mul mzc (Nat.sub z1u z0u)) ya yr) with
                    | false => simp only [hmono] at hchk'; cases hchk'
                    | true =>
                      simp only [hmono] at hchk'
                      cases yr with
                      | nil => simp at hlen_t
                      | cons yc0u yrR =>
                        have hyr_holds : ∀ (zArg : ℝ), uReal z0u ≤ zArg → zArg ≤ uReal z1u →
                            (spec.enforceLov = true → zArg - (spec.lov16 : ℝ) / (D16 : ℝ) ≤ y - x) →
                            SegListNatHolds (x0u :: curXr) (yc0u :: yrR) x
                              (stepVal + ((mzc : ℝ) / 64) * (zArg - uReal z0u)) := by
                          intro zArg hzA0 hzA1 hlovA
                          have ⟨hmain, _⟩ := checkRpsPLZU_sound (yrOpt := some (yc0u, yrR))
                            (lovNextOpt := aboveOpt.map Prod.fst)
                            (z0c := z0u) (z1c := z1u) (lovLbU := Nat.sub z0u spec.lov16.toNat)
                            (splitUVal := Nat.sub z1u spec.lov16.toNat) (mzc := mzc) (zc := zArg)
                            hcurXs hnxtXs hxlo hxhi hylo hyhi haL0 hdL0 haU0 hdU0 hlamD
                            hz01 hzA0 hzA1 (fun _ => hlovLb_eq) (fun _ => hsplit_eq) hl_xy hu_xy hlovA
                            (fun lnU hln => by
                              cases aboveOpt with
                              | none => simp at hln
                              | some p =>
                                simp only [Option.map_some, Option.some.injEq] at hln; subst hln
                                have ⟨hya_len, ha1, ha2⟩ := habove p.1 p.2 rfl
                                refine ⟨fun he hlnR yc' yr' hp hlen' => ?_, fun he yc' yr' hp hlen' => ?_⟩
                                · injection hp with hp; injection hp with h1 h2; subst h1; subst h2
                                  exact segListNatHolds_plz_mono (x0u :: curXr) p.2 (yc0u :: yrR) mzc z0u z1u x zArg stepVal
                                    hcurXs (by simp [hya_len]) (by simp [hlen']) hz01 hzA1 hmono (ha1 he hlnR)
                                · injection hp with hp; injection hp with h1 h2; subst h1; subst h2
                                  exact segListNatHolds_plz_mono (x0u :: curXr) p.2 (yc0u :: yrR) mzc z0u z1u x zArg stepVal
                                    hcurXs (by simp [hya_len]) (by simp [hlen']) hz01 hzA1 hmono (ha2 he))
                            nzRest nxt.Y nxt.MZ nz0u rp z0n z1n mzn ynp w' idx' ws' hz0 hz1 hynp_get hmzn_get hzx0 hzx1 (hzx1s.imp id (fun h => by simp [hNZ] at h; omega)) hsegN hchk'
                          exact hmain yc0u yrR rfl (by simp at hlen_t; omega)
                        cases j with
                        | zero =>
                          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hzj ⊢
                          rcases hzj with ⟨rfl, rfl⟩
                          exact ⟨yc0u :: yrR, mzc, rfl, rfl, hlen_t, hyr_holds zc hzc0' hzc1' hlov'⟩
                        | succ j' =>
                          obtain ⟨w1, idx1, ws1, hk⟩ := checkRpsPLZU_cont nzRest nxt.Y nxt.MZ nz0u w' idx' ws' hchk'
                          exact ih rY' rMZ' (some (Nat.sub z0u spec.lov16.toNat, yc0u :: yrR)) w1 idx1 ws1
                            (by simp at hlenY ⊢; omega) (by simp at hlenM ⊢; omega)
                            (fun lnU ya h => by
                              injection h with h; injection h with h1 h2; subst h1; subst h2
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
