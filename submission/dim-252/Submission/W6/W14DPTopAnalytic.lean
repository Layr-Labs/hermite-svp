import Submission.W6.W12Helpers
import Submission.W6.W13PLZBellman
import Submission.W6.W13PLZDualPrimal
import Submission.W6.W14DPConsts

/-!
# Zero-Tag `O(s)` Analytic Abel-Summation + Chord Certificates (`W14DPTopAnalytic`)

Proves `DW5LogBoundsCap` directly from `W14DpHkzHyp` using pure `O(s)` `List` zip-walks
and `Int.ble` (ZERO Bellman grids, ZERO 2D PLZ tags, ZERO `W8NatLayer` tags, ZERO `O(s²)` `getD`).
Strictly standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W14.DPTopAnalytic

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase
open HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast HermiteSVP.W8.Poly180
open HermiteSVP.W12.Helpers
open HermiteSVP.W13.PLZBellman
open HermiteSVP.W14.DualPrimal
open HermiteSVP.W14.L2Helpers

/-! ## Section 1: Pure `O(s)` List-Zip Checkers (Zero `getD`, `Int.ble`) -/

@[inline] def intBle : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.ble m n
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc m, .negSucc n => Nat.ble n m

def pLoVal16 (s r : Nat) : Int :=
  prefLo16Of lnGbHiLit180 lnGbLoLit180 s 0 r

/-- Concrete precomputed `[hkzTailRhs16Eps 1, ..., hkzTailRhs16Eps 130]` for `EPS_FP_Q24`. -/
def hkzTail130List : List Int :=
  [0, 19212, 55090, 105990, 170613, 247900, 336979, 437111, 547662, 668080, 797854, 936572, 1083847, 1239336, 1402722, 1573718, 1752062, 1937513, 2129790, 2328732, 2534145, 2745851, 2963682, 3187481, 3417099, 3652397, 3893243, 4139513, 4390991, 4647661, 4909397, 5176107, 5447694, 5724066, 6005149, 6290844, 6581057, 6875724, 7174764, 7478066, 7785712, 8097410, 8413301, 8733147, 9057052, 9384869, 9716495, 10052089, 10391395, 10734299, 11080887, 11431110, 11784922, 12142191, 12502961, 12867188, 13234833, 13605854, 13980131, 14357707, 14738546, 15122611, 15509867, 15900203, 16293436, 16689760, 17089067, 17491401, 17896731, 18304956, 18716117, 19130187, 19547137, 19966873, 20389435, 20814798, 21242934, 21673820, 22107430, 22543741, 22982358, 23423628, 23867528, 24313978, 24763013, 25214614, 25668701, 26125311, 26583737, 27044244, 27507158, 27972459, 28440130, 28910151, 29382505, 29857203, 30334199, 30813477, 31295020, 31778813, 32264838, 32753080, 33243524, 33736180, 34231007, 34727990, 35227115, 35728368, 36231758, 36737247, 37244822, 37754469, 38266175, 38779927, 39295734, 39813561, 40333395, 40855224, 41379036, 41904818, 42432559, 42962247, 43494194, 44027722, 44563183, 45100567, 45639904, 46181121, 46724165, 47269067]

private theorem hkzTail130List_check :
    (List.range' 1 130).all (fun L =>
      decide (hkzTail130List.getD (L - 1) 0 = hkzTailRhs16Eps lnGbHiLit180 EPS_FP_Q24 L)) = true := by
  decide

private theorem hkzTail130List_getD {L : Nat} (hL1 : 1 ≤ L) (hL2 : L ≤ 130) :
    hkzTail130List.getD (L - 1) 0 = hkzTailRhs16Eps lnGbHiLit180 EPS_FP_Q24 L := by
  have hmem : L ∈ List.range' 1 130 := List.mem_range'.mpr ⟨L - 1, by omega, by omega⟩
  exact of_decide_eq_true (List.all_eq_true.mp hkzTail130List_check L hmem)

/-- `O(s)` check that `pLo[r] ≤ pLoVal16 s r` for all `r < pLo.length`. -/
def checkPLoZip (s : Nat) : Nat → List Int → Bool
  | _, [] => true
  | r, pl :: rest => intBle pl (pLoVal16 s r) && checkPLoZip s (r + 1) rest

/-- `O(s - m)` forward `hce_hi` check along `pHi[m+1..s-1]` (stops before `r = s`). -/
def checkPHiFwdZip (s : Nat) : Nat → Int → List Int → Bool
  | _, _, [] => true
  | _, _, [_] => true
  | i, prev, cur :: rest =>
    let L := Nat.sub s i
    let c16 := q24ToQ16Ceil (Int.add (lnGbHiLit180 L : Int) EPS_FP_Q24)
    intBle (Int.add (Int.mul ((Nat.sub L 1 : Nat) : Int) prev) (Int.mul (L : Int) c16)) (Int.mul (L : Int) cur) &&
    checkPHiFwdZip s (i + 1) cur rest

/-- `O(m)` backward `hce_dual_lo` check walking `pHi[1..m]` left-to-right (`prev = pHi[j-1], cur = pHi[j]`). -/
def checkPHiBwdZip : Nat → Nat → Int → List Int → Bool
  | 0, _, _, _ => true
  | _ + 1, _, _, [] => false
  | rem + 1, j, prev, cur :: rest =>
    let c16 := q24ToQ16Ceil (Int.add (lnGbHiLit180 j : Int) EPS_DUAL_W14_Q24)
    intBle (Int.add (Int.mul ((Nat.sub j 1 : Nat) : Int) cur) (Int.mul (j : Int) c16)) (Int.mul (j : Int) prev) &&
    checkPHiBwdZip rem (j + 1) cur rest

def checkPHiZip (s m : Nat) (splitU : Int) (pHi : List Int) : Bool :=
  Nat.beq pHi.length (s + 1) &&
  Nat.ble 1 m && Nat.blt m s &&
  match pHi with
  | [] => false
  | p0 :: p1Rest =>
    intBle 0 p0 &&
    intBle 0 (pHi.getLastD 0) &&
    match pHi.drop m with
    | [] => false
    | pm :: pmRest =>
      intBle (q24ToQ16Ceil splitU) pm &&
      checkPHiFwdZip s m pm pmRest &&
      match p1Rest with
      | [] => false
      | p1 :: p2Rest => checkPHiBwdZip (m - 1) 2 p1 p2Rest

/-- `O(s)` zip check for `zHi[0..s-1]`, given `pLo[0..s]`, `pHi[1..s]`, `zHi[0..s-1]`. -/
def checkZHiZip (s m : Nat) (lov16 bdry16 : Int) : Nat → List Int → List Int → List Int → Bool
  | _, _, _, [] => true
  | u, pl :: plRest, ph1 :: ph1Rest, zh :: zhRest =>
    let okDiff := intBle (Int.sub ph1 pl) zh
    let okTail :=
      if Nat.ble m u && Nat.ble 2 (Nat.sub s u) then
        let L := Nat.sub s u
        let c16 := q24ToQ16Ceil (Int.add (lnGbHiLit180 L : Int) EPS_FP_Q24)
        intBle (Int.add (Int.neg pl) (Int.mul (L : Int) c16)) (Int.mul (L : Int) zh)
      else false
    let okLov :=
      if Nat.blt u m then
        match zhRest with
        | [] => false
        | znxt :: _ =>
          let step := if Nat.beq (u + 1) m then bdry16 else lov16
          intBle (Int.add znxt step) zh
      else false
    (okDiff || okTail || okLov) && checkZHiZip s m lov16 bdry16 (u + 1) plRest ph1Rest zhRest
  | _, _, _, _ :: _ => false

/-- `O(s)` zip check for `zLo[0..s-1]`, given `pLo[0..s]`, `pHi[0..s]`, `zLo[0..s-1]`, `tail = hkzTail130List.drop 1` (`L=2..130`). -/
def checkZLoZip (s m : Nat) (lov16 bdry16 pmHi : Int) :
    Nat → Int → List Int → List Int → List Int → List Int → Bool
  | _, _, _, _, [], _ => true
  | u, prevZ, pl :: pl1 :: plRest, ph :: phRest, zl :: zlRest, tList =>
    let okDiff := intBle zl (Int.sub pl1 ph)
    let okDual :=
      if Nat.ble 1 u && Nat.blt u m then
        let j := u + 1
        let c16 := q24ToQ16Ceil (Int.add (lnGbHiLit180 j : Int) EPS_DUAL_W14_Q24)
        intBle (Int.mul (u : Int) zl) (Int.sub pl (Int.mul (j : Int) c16))
      else false
    let (okHkz, tNext) :=
      if Nat.blt m u then
        match tList with
        | [] => (false, [])
        | tv :: tRest =>
          (intBle (Int.mul ((Nat.sub u m : Nat) : Int) zl) (Int.sub (Int.sub pl pmHi) tv), tRest)
      else (false, tList)
    let okLov :=
      if Nat.blt 0 u then
        let step := if Nat.beq u m then bdry16 else lov16
        intBle zl (Int.sub prevZ step)
      else false
    (okDiff || okDual || okHkz || okLov) &&
    checkZLoZip s m lov16 bdry16 pmHi (u + 1) zl (pl1 :: plRest) phRest zlRest tNext
  | _, _, _, _, _ :: _, _ => false

/-- Exact 1-line dominant-leaf lookup for `PSI_LINES_16` on `uOff = shN + 75072 - zP` (`1 ≤ uOff ≤ 150143`),
    returning `(mN, 64 * q16 * 65536)`. Checks ONLY 1 line instead of all 16! -/
@[inline] def psiDomMidNat (uOff : Nat) : Nat × Nat :=
  match Nat.ble uOff 75072 with
  | true =>
    match Nat.ble uOff 40115 with
    | true =>
      match Nat.ble uOff 5504 with
      | true => (1, 5028970496)
      | false => (2, 9588178944)
    | false =>
      match Nat.ble uOff 47722 with
      | true => (7, 21042823168)
      | false =>
        match Nat.ble uOff 73817 with
        | true => (10, 26419920896)
        | false => (15, 26830962688)
  | false =>
    match Nat.ble uOff 110028 with
    | true =>
      match Nat.ble uOff 76326 with
      | true => (17, 26830962688)
      | false =>
        match Nat.ble uOff 102421 with
        | true => (22, 26419920896)
        | false => (25, 21042823168)
    | false =>
      match Nat.ble uOff 144639 with
      | true => (30, 9588178944)
      | false => (31, 5028970496)

@[inline] def psiDomPosNat (shN zP : Nat) : Nat × Nat :=
  let shB := Nat.add shN 75072
  match Nat.ble shB zP with
  | true => (0, 109051904)
  | false =>
    let uOff := Nat.sub shB zP
    match Nat.ble 150144 uOff with
    | true => (32, 109051904)
    | false => psiDomMidNat uOff

/-- Exact 1-line dominant-leaf lookup for `u16 = tN ≥ 1` (`z16 < 0`, `shN ≥ 0`). -/
@[inline] def psiDomNegNat (tN : Nat) : Nat × Nat :=
  match Nat.ble 75072 tN with
  | true => (32, 109051904)
  | false =>
    match Nat.ble tN 34956 with
    | true =>
      match Nat.ble tN 1254 with
      | true => (17, 26830962688)
      | false =>
        match Nat.ble tN 27349 with
        | true => (22, 26419920896)
        | false => (25, 21042823168)
    | false =>
      match Nat.ble tN 69567 with
      | true => (30, 9588178944)
      | false => (31, 5028970496)

/-- Ultra-fast 1-line Pure-`Nat` GMP endpoint check (`~9×` faster than 16-line loop!). -/
def checkPsiPtFast (sh16 z16 a16 b16 : Int) : Bool :=
  match sh16, b16 with
  | .ofNat shN, .ofNat bN =>
    match a16 with
    | .ofNat 0 =>
      let rhsPos := Nat.mul 4194304 bN
      match z16 with
      | .ofNat zP =>
        let (mN, qC) := psiDomPosNat shN zP
        Nat.ble (Nat.add (Nat.mul mN (Nat.mul shN 65536)) qC) (Nat.add (Nat.mul mN (Nat.mul zP 65536)) rhsPos)
      | .negSucc k =>
        let tN := Nat.add shN (Nat.add k 1)
        let (mN, qC) := psiDomNegNat tN
        Nat.ble (Nat.add (Nat.mul mN (Nat.mul tN 65536)) qC) rhsPos
    | .negSucc ak =>
      let aN := Nat.add ak 1
      let bD16 := Nat.mul bN 65536
      match z16 with
      | .ofNat zP =>
        let az := Nat.mul aN zP
        Nat.ble az bD16 &&
        let (mN, qC) := psiDomPosNat shN zP
        Nat.ble (Nat.add (Nat.add (Nat.mul mN (Nat.mul shN 65536)) qC) (Nat.mul 64 az))
                (Nat.add (Nat.mul mN (Nat.mul zP 65536)) (Nat.mul 64 bD16))
      | .negSucc k =>
        let zM := Nat.add k 1
        let tN := Nat.add shN zM
        let (mN, qC) := psiDomNegNat tN
        Nat.ble (Nat.add (Nat.mul mN (Nat.mul tN 65536)) qC)
                (Nat.mul 64 (Nat.add bD16 (Nat.mul aN zM)))
    | .ofNat (_ + 1) => false
  | _, _ => false

/-- Raw `Nat.add/mul/sub/div` copy of `W6PolyConstrs.gsIterUQ24` (eliminates typeclass dispatch in kernel!). -/
def gsInitRawGo (s : Nat) : Nat → List Nat → List Nat
  | 0, acc => 0 :: acc
  | r + 1, acc =>
    let r1 := Nat.add r 1
    let val := Nat.div (Nat.add (Nat.mul (Nat.mul r1 (Nat.sub s r1)) LN_LLL_NAT) 1) 2
    gsInitRawGo s r (val :: acc)

def gsTourRaw (s b_prev : Nat) : Nat → Nat → Nat → List Nat → List Nat → List Nat
  | 0, _, _, _, acc => (0 :: acc).reverse
  | rem + 1, i, prev, tail, acc =>
    let L := fastMin b_prev (Nat.sub s i)
    let cond := Nat.blt (Nat.add i b_prev) s
    let sTail := match cond with | true => tail.headD 0 | false => 0
    let val := Nat.add (Nat.add (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub L 1) prev) sTail) L) 1) L) (lnGbHiLit L)) EPS_TOP_NAT
    let tail' := match cond with | true => tail.drop 1 | false => tail
    gsTourRaw s b_prev rem (Nat.add i 1) val tail' (val :: acc)

def gsIterUQ24AuxRaw (s b_prev : Nat) : Nat → List Nat → List Nat
  | 0, S => S
  | t + 1, S => gsIterUQ24AuxRaw s b_prev t (gsTourRaw s b_prev (Nat.sub s 1) 0 0 (S.drop b_prev) [0])

def gsIterUQ24Raw (s b_prev T_inner : Nat) : List Nat :=
  gsIterUQ24AuxRaw s b_prev T_inner (gsInitRawGo s s [])

/-- Pointwise `≤` check on two `List Nat`s of equal length. -/
def listNatLe : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.ble a b && listNatLe as bs
  | _, _ => false

/-- `T³` monotone upper-bound check for `(gsIterUQ24 s b 25).getD m 0 ≤ splitU3` (`8.4×` faster than 25 tours!). -/
def gsSplitU3Check (s b m splitU3 : Nat) : Bool :=
  let s0 := gsInitRawGo s s []
  let s1 := gsTourRaw s b (Nat.sub s 1) 0 0 (s0.drop b) [0]
  let s2 := gsTourRaw s b (Nat.sub s 1) 0 0 (s1.drop b) [0]
  let s3 := gsTourRaw s b (Nat.sub s 1) 0 0 (s2.drop b) [0]
  listNatLe s1 s0 && Nat.ble (s3.getD m 0) splitU3

/-- `O(s)` single-pass zip check for chord endpoints + Abel summation! -/
def checkSufZip (sh16 : Int) :
    Int → Int → Int → List Int → List Int → List Int → List Int → List Int → List Int → Option (Int × Int)
  | linAcc, bAcc, _, _, _, [], [], _, _ => some (linAcc, bAcc)
  | linAcc, bAcc, prevA, zl :: zlRest, zh :: zhRest, a :: aRest, b :: bRest, pl :: plRest, ph :: phRest =>
    if intBle zl zh && checkPsiPtFast sh16 zl a b && checkPsiPtFast sh16 zh a b then
      let d := Int.sub prevA a
      let p1 := Int.mul d ph
      let p2 := Int.mul d pl
      let mx := if intBle p1 p2 then p2 else p1
      checkSufZip sh16 (Int.add linAcc mx) (Int.add bAcc b) a zlRest zhRest aRest bRest plRest phRest
    else none
  | _, _, _, _, _, _, _, _, _ => none

def checkSuffixAbelFast (s j0 cInt lnCLo lnCHi : Nat) (pLo pHi zLo zHi aList bList : List Int) (N_cap : Nat) : Bool :=
  Nat.blt j0 s &&
  Nat.beq aList.length (s - j0) &&
  Nat.beq bList.length (s - j0) &&
  Nat.ble 1 cInt &&
  lnCDivPiFast cInt lnCLo lnCHi &&
  let sh16 := q24ToQ16Ceil (Int.sub ((lnGbHiLit180 s + EPS_TOP_172 : Nat) : Int) (lnCLo : Int))
  match zLo.drop j0, zHi.drop j0, aList, bList, pLo.drop j0, pHi.drop j0 with
  | zl0 :: zlRest, zh0 :: zhRest, a0 :: aRest, b0 :: bRest, pl0 :: plRest, ph0 :: phRest =>
    if intBle zl0 zh0 && checkPsiPtFast sh16 zl0 a0 b0 && checkPsiPtFast sh16 zh0 a0 b0 then
      let d0 := Int.neg a0
      let p1 := Int.mul d0 ph0
      let p2 := Int.mul d0 pl0
      let lin0 := if intBle p1 p2 then p2 else p1
      match checkSufZip sh16 lin0 b0 a0 zlRest zhRest aRest bRest plRest phRest with
      | none => false
      | some (linTot, bSum) =>
        let tot32 : Int := Int.add (Int.add (Int.mul (Int.mul (cInt : Int) (D16 : Int)) (D16 : Int)) linTot) (Int.mul bSum (D16 : Int))
        let boundQ24Int := ceilDiv tot32 256
        intBle 0 boundQ24Int && expMulCheckNat 1 boundQ24Int.toNat D24 N_cap 1
    else false
  | _, _, _, _, _, _ => false

/-! ## Section 2: Soundness Proofs -/

private theorem d16_pos_r : (0 : ℝ) < (D16 : ℝ) := by unfold D16; norm_num

private theorem int_le_of_ble {a b : Int} (h : intBle a b = true) : a ≤ b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact Int.ofNat_le.mpr (Nat.le_of_ble_eq_true h)
    | negSucc n => simp [intBle] at h
  | negSucc m =>
    cases b with
    | ofNat n => exact le_trans (Int.le_of_lt (Int.negSucc_lt_zero m)) (Int.natCast_nonneg n)
    | negSucc n =>
      have hnm : n ≤ m := Nat.le_of_ble_eq_true h
      omega

private theorem int_le_of_ble_not_true {a b : Int} (h : ¬ intBle a b = true) : b ≤ a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have hnot : ¬ m ≤ n := fun hle => h (Nat.ble_eq.mpr hle)
      exact Int.ofNat_le.mpr (by omega)
    | negSucc n => exact le_trans (Int.le_of_lt (Int.negSucc_lt_zero n)) (Int.natCast_nonneg m)
  | negSucc m =>
    cases b with
    | ofNat n => exact absurd rfl h
    | negSucc n =>
      have hnot : ¬ n ≤ m := fun hle => h (Nat.ble_eq.mpr hle)
      omega

private theorem list_getD_drop {α : Type} (d : α) (l : List α) (k i : Nat) :
    (l.drop k).getD i d = l.getD (k + i) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem list_getLastD_eq_getD {α : Type} (d : α) :
    ∀ (l : List α) (n : Nat), l.length = n + 1 → l.getLastD d = l.getD n d
  | [], _, h => by simp at h
  | [x], n, h => by
    have hn : n = 0 := by simp at h; omega
    subst hn; simp
  | x :: y :: rest, n, h => by
    have hn : ∃ n', n = n' + 1 := ⟨n - 1, by simp at h; omega⟩
    rcases hn with ⟨n', rfl⟩
    change (y :: rest).getLastD d = (y :: rest).getD n' d
    exact list_getLastD_eq_getD d (y :: rest) n' (by simp at h ⊢; omega)

private theorem prefLo16Of_le_an {s m : Nat} {splitUQ24 : Int} {z : Nat → ℝ}
    (hyp : W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 s m LN_BDRY34_Q24 LN_LOVASZ_Q24 EPS_DUAL_W14_Q24 0 0 splitUQ24 z)
    {r : Nat} (hr : r ≤ s) :
    (pLoVal16 s r : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 r, z j := by
  unfold pLoVal16 prefLo16Of
  by_cases hr0 : r = 0
  · subst hr0; simp
  · simp only [hr0, ↓reduceIte]
    by_cases hrs : r < s
    · simp only [hrs, ↓reduceIte]
      have hp := hyp.hprefix r (by omega) hrs
      have hfl := q24ToQ16Floor_le ((r : Int) * (((lnGbLoLit180 s : Int) + EPS_TOP_LO_Q24) - ((lnGbHiLit180 r : Int) + EPS_TOP_Q24)))
      have hneg : (((r : Int) * (((lnGbLoLit180 s : Int) + EPS_TOP_LO_Q24) - ((lnGbHiLit180 r : Int) + EPS_TOP_Q24)) : Int) : ℝ) / (D24 : ℝ) =
          -(((r : Int) * ((lnGbHiLit180 r : Int) + EPS_TOP_Q24 - ((lnGbLoLit180 s : Int) + EPS_TOP_LO_Q24)) : ℝ) / (D24 : ℝ)) := by
        push_cast; ring
      linarith
    · have hrs_eq : r = s := by omega
      subst hrs_eq; simp only [lt_irrefl, ↓reduceIte]
      exact (q24ToQ16Floor_le 0).trans hyp.htot_lo

private theorem p_sum_split {z : Nat → ℝ} {a b : Nat} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico 0 b, z j = (∑ j ∈ Finset.Ico 0 a, z j) + ∑ j ∈ Finset.Ico a b, z j := by
  rw [Finset.sum_Ico_consecutive z (Nat.zero_le a) hab]

private theorem p_step {z : Nat → ℝ} (u : Nat) :
    ∑ j ∈ Finset.Ico 0 (u + 1), z j = (∑ j ∈ Finset.Ico 0 u, z j) + z u := by
  rw [Finset.sum_Ico_succ_top (Nat.zero_le u)]

private theorem checkPLoZip_sound {s : Nat} :
    ∀ (r : Nat) (ls : List Int), checkPLoZip s r ls = true →
      ∀ k < ls.length, ls.getD k 0 ≤ pLoVal16 s (r + k)
  | _, [], _, k, hk => by simp at hk
  | r, pl :: rest, hchk, k, hk => by
    unfold checkPLoZip at hchk
    simp only [Bool.and_eq_true] at hchk
    cases k with
    | zero => simpa using int_le_of_ble hchk.1
    | succ k' =>
      have hih := checkPLoZip_sound (r + 1) rest hchk.2 k' (by simp at hk; omega)
      simpa [show r + (k' + 1) = (r + 1) + k' by omega] using hih

private theorem checkPHiFwdZip_step {s : Nat} :
    ∀ (i : Nat) (prev : Int) (rest : List Int),
      checkPHiFwdZip s i prev rest = true →
      ∀ d, d + 1 < rest.length →
        let L := s - (i + d)
        ((L - 1 : Nat) : Int) * (prev :: rest).getD d 0 +
          (L : Int) * q24ToQ16Ceil ((lnGbHiLit180 L : Int) + EPS_FP_Q24) ≤
          (L : Int) * (prev :: rest).getD (d + 1) 0
  | _, _, [], _, d, hd => by simp at hd
  | _, _, [_], _, d, hd => by simp at hd
  | i, prev, cur :: nxt :: tail, hchk, d, hd => by
    unfold checkPHiFwdZip at hchk
    simp only [Bool.and_eq_true] at hchk
    cases d with
    | zero =>
      simpa using int_le_of_ble hchk.1
    | succ d' =>
      have hih := checkPHiFwdZip_step (i + 1) cur (nxt :: tail) hchk.2 d' (by simp at hd ⊢; omega)
      simpa [show i + (d' + 1) = i + 1 + d' by omega] using hih

private theorem checkPHiBwdZip_step :
    ∀ (rem j : Nat) (prev : Int) (rest : List Int),
      checkPHiBwdZip rem j prev rest = true →
      ∀ d < rem,
        let jj := j + d
        ((jj - 1 : Nat) : Int) * (prev :: rest).getD (d + 1) 0 +
          (jj : Int) * q24ToQ16Ceil ((lnGbHiLit180 jj : Int) + EPS_DUAL_W14_Q24) ≤
          (jj : Int) * (prev :: rest).getD d 0
  | 0, _, _, _, _, d, hd => by omega
  | _ + 1, _, _, [], hchk, _, _ => by simp [checkPHiBwdZip] at hchk
  | rem' + 1, j, prev, cur :: rest, hchk, d, hd => by
    unfold checkPHiBwdZip at hchk
    simp only [Bool.and_eq_true] at hchk
    cases d with
    | zero =>
      simpa using int_le_of_ble hchk.1
    | succ d' =>
      have hih := checkPHiBwdZip_step rem' (j + 1) cur rest hchk.2 d' (by omega)
      simpa [show j + (d' + 1) = j + 1 + d' by omega] using hih

private theorem checkPHiZip_sound {s m : Nat} {splitU : Int} {z : Nat → ℝ} {pHi : List Int}
    (hyp : W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 s m LN_BDRY34_Q24 LN_LOVASZ_Q24 EPS_DUAL_W14_Q24 0 0 splitU z)
    (hchk : checkPHiZip s m splitU pHi = true) :
    ∀ r ≤ s, ∑ j ∈ Finset.Ico 0 r, z j ≤ (pHi.getD r 0 : ℝ) / (D16 : ℝ) := by
  unfold checkPHiZip at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hlen_b, hm1_b⟩, hms_b⟩, hmatch⟩ := hchk
  have hlen : pHi.length = s + 1 := Nat.eq_of_beq_eq_true hlen_b
  have hm1 : 1 ≤ m := Nat.le_of_ble_eq_true hm1_b
  have hms : m < s := Nat.blt_eq.mp hms_b
  cases hpHi : pHi with
  | nil => rw [hpHi] at hlen; simp at hlen
  | cons p0 p1Rest =>
    rw [hpHi] at hmatch hlen
    simp only [Bool.and_eq_true] at hmatch
    obtain ⟨⟨h0_b, hs_b⟩, hdrop_m⟩ := hmatch
    have h0 : 0 ≤ p0 := int_le_of_ble h0_b
    have hs0 : 0 ≤ (p0 :: p1Rest).getD s 0 := by
      have hgl := list_getLastD_eq_getD 0 (p0 :: p1Rest) s hlen
      rw [← hgl]; exact int_le_of_ble hs_b
    cases hdm : (p0 :: p1Rest).drop m with
    | nil => rw [hdm] at hdrop_m; simp at hdrop_m
    | cons pm pmRest =>
      rw [hdm] at hdrop_m
      simp only [Bool.and_eq_true] at hdrop_m
      obtain ⟨⟨hpm_b, hfwd_b⟩, hbwd_m⟩ := hdrop_m
      have hpm_eq : (p0 :: p1Rest).getD m 0 = pm := by
        have := list_getD_drop 0 (p0 :: p1Rest) m 0
        rw [hdm, Nat.add_zero] at this; exact this.symm
      have hpm : q24ToQ16Ceil splitU ≤ (p0 :: p1Rest).getD m 0 := by
        rw [hpm_eq]; exact int_le_of_ble hpm_b
      have hpmRest_len : pmRest.length = s - m := by
        have hdlen : ((p0 :: p1Rest).drop m).length = s + 1 - m := by simp [List.length_drop, hlen]
        rw [hdm] at hdlen; simp at hdlen; omega
      have hfwd_step : ∀ off < s - m - 1,
          let i := m + off
          let L := s - i
          ((L - 1 : Nat) : Int) * (p0 :: p1Rest).getD i 0 +
            (L : Int) * q24ToQ16Ceil ((lnGbHiLit180 L : Int) + EPS_FP_Q24) ≤
            (L : Int) * (p0 :: p1Rest).getD (i + 1) 0 := by
        intro off hoff
        have h := checkPHiFwdZip_step m pm pmRest hfwd_b off (by omega)
        have hget1 : (pm :: pmRest).getD off 0 = (p0 :: p1Rest).getD (m + off) 0 := by
          rw [← hdm, list_getD_drop]
        have hget2 : (pm :: pmRest).getD (off + 1) 0 = (p0 :: p1Rest).getD (m + off + 1) 0 := by
          rw [← hdm, list_getD_drop, show m + (off + 1) = m + off + 1 by omega]
        rw [hget1, hget2] at h; exact h
      cases hp1 : p1Rest with
      | nil => rw [hp1] at hlen; simp at hlen; omega
      | cons p1 p2Rest =>
        rw [hp1] at hbwd_m
        have hbwd_step : ∀ off < m - 1,
            let j := off + 2
            ((j - 1 : Nat) : Int) * (p0 :: p1 :: p2Rest).getD j 0 +
              (j : Int) * q24ToQ16Ceil ((lnGbHiLit180 j : Int) + EPS_DUAL_W14_Q24) ≤
              (j : Int) * (p0 :: p1 :: p2Rest).getD (j - 1) 0 := by
          intro off hoff
          have h := checkPHiBwdZip_step (m - 1) 2 p1 p2Rest hbwd_m off hoff
          simpa [show 2 + off = off + 2 by omega, show off + 2 - 1 = off + 1 by omega] using h
        rw [hp1] at hs0 hpm hfwd_step
        -- Now run the exact inductions from checkPHi_sound!
        have hD16 := d16_pos_r
        set Lst := p0 :: p1 :: p2Rest
        have hPs_le : ∑ j ∈ Finset.Ico 0 s, z j ≤ 0 := by
          have h := hyp.htot_hi; simp only [Int.cast_zero, zero_div] at h; exact h
        have hPm_le : ∑ j ∈ Finset.Ico 0 m, z j ≤ (Lst.getD m 0 : ℝ) / (D16 : ℝ) := by
          have hsp := hyp.hsplit_U
          rw [p_sum_split (le_of_lt hms)] at hPs_le
          have hsm : ((s - m : Nat) : ℝ) + (m : ℝ) = (s : ℝ) := by exact_mod_cast Nat.sub_add_cancel (le_of_lt hms)
          have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
          have hlin : (s : ℝ) * ∑ j ∈ Finset.Ico 0 m, z j ≤ ((s : Int) * splitU : ℝ) / (D24 : ℝ) := by
            have hmul : (m : ℝ) * (∑ j ∈ Finset.Ico 0 m, z j + ∑ j ∈ Finset.Ico m s, z j) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hPs_le
            have heq : (s : ℝ) * ∑ j ∈ Finset.Ico 0 m, z j =
                (((s - m : Nat) : ℝ) * ∑ j ∈ Finset.Ico 0 m, z j - (m : ℝ) * ∑ j ∈ Finset.Ico m s, z j) +
                  (m : ℝ) * (∑ j ∈ Finset.Ico 0 m, z j + ∑ j ∈ Finset.Ico m s, z j) := by
              rw [← hsm]; ring
            linarith
          have hdiv : ∑ j ∈ Finset.Ico 0 m, z j ≤ (splitU : ℝ) / (D24 : ℝ) := by
            have hrew : ((s : Int) * splitU : ℝ) / (D24 : ℝ) = (s : ℝ) * ((splitU : ℝ) / (D24 : ℝ)) := by
              push_cast; ring
            rw [hrew] at hlin
            exact le_of_mul_le_mul_left hlin hs_pos
          have hq := le_q24ToQ16Ceil splitU
          have hpmR : (q24ToQ16Ceil splitU : ℝ) / (D16 : ℝ) ≤ (Lst.getD m 0 : ℝ) / (D16 : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hpm) hD16.le
          exact hdiv.trans (hq.trans hpmR)
        have hge_m : ∀ d, m + d < s → ∑ j ∈ Finset.Ico 0 (m + d), z j ≤ (Lst.getD (m + d) 0 : ℝ) / (D16 : ℝ) := by
          intro d
          induction d with
          | zero => intro _; simpa using hPm_le
          | succ d' ih =>
            intro hlt
            have hi_le := ih (by omega)
            set i := m + d'
            have hce := hyp.hce_hi i (by omega) (by omega) (s - i) (by omega) (by omega)
            have htail : ∑ j ∈ Finset.Ico (i + 1) (i + (s - i)), z j =
                (∑ j ∈ Finset.Ico 0 s, z j) - ∑ j ∈ Finset.Ico 0 (i + 1), z j := by
              rw [show i + (s - i) = s by omega, p_sum_split (a := i + 1) (b := s) (by omega)]; ring
            rw [htail] at hce
            have hstep := p_step (z := z) i
            have hL_pos : (0 : ℝ) < ((s - i : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hLm1 : ((s - i - 1 : Nat) : ℝ) = ((s - i : Nat) : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ s - i)]; simp
            have hce2 : ((s - i : Nat) : ℝ) * ∑ j ∈ Finset.Ico 0 (i + 1), z j ≤
                ((s - i - 1 : Nat) : ℝ) * ∑ j ∈ Finset.Ico 0 i, z j +
                  ((s - i : Nat) : ℝ) * (((lnGbHiLit180 (s - i) : Int) + EPS_FP_Q24 : ℝ) / (D24 : ℝ)) := by
              have hcast : (((s - i : Nat) : Int) * ((lnGbHiLit180 (s - i) : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ) =
                  ((s - i : Nat) : ℝ) * (((lnGbHiLit180 (s - i) : Int) + EPS_FP_Q24 : ℝ) / (D24 : ℝ)) := by
                push_cast; ring
              rw [hcast, hLm1] at hce; rw [hLm1]
              have hPs : ∑ j ∈ Finset.Ico 0 s, z j ≤ 0 := hPs_le
              nlinarith
            have hq := le_q24ToQ16Ceil ((lnGbHiLit180 (s - i) : Int) + EPS_FP_Q24)
            have hstep_chk := hfwd_step d' (by omega)
            have hstep_r : (((s - i - 1 : Nat) : Int) * Lst.getD i 0 + ((s - i : Nat) : Int) * q24ToQ16Ceil ((lnGbHiLit180 (s - i) : Int) + EPS_FP_Q24) : ℝ) ≤
                ((s - i : Nat) : Int) * (Lst.getD (i + 1) 0 : ℝ) := by exact_mod_cast hstep_chk
            have hmul1 : ((s - i - 1 : Nat) : ℝ) * ∑ j ∈ Finset.Ico 0 i, z j ≤
                ((s - i - 1 : Nat) : ℝ) * ((Lst.getD i 0 : ℝ) / (D16 : ℝ)) :=
              mul_le_mul_of_nonneg_left hi_le (Nat.cast_nonneg _)
            have hmul2 : ((s - i : Nat) : ℝ) * (((lnGbHiLit180 (s - i) : Int) + EPS_FP_Q24 : ℝ) / (D24 : ℝ)) ≤
                ((s - i : Nat) : ℝ) * ((q24ToQ16Ceil ((lnGbHiLit180 (s - i) : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ)) := by
              have hq' : (((lnGbHiLit180 (s - i) : Int) + EPS_FP_Q24 : ℝ) / (D24 : ℝ)) ≤
                  (q24ToQ16Ceil ((lnGbHiLit180 (s - i) : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ) := by
                push_cast at hq ⊢; exact hq
              exact mul_le_mul_of_nonneg_left hq' hL_pos.le
            have hdiv_step : ((s - i - 1 : Nat) : ℝ) * ((Lst.getD i 0 : ℝ) / (D16 : ℝ)) +
                ((s - i : Nat) : ℝ) * ((q24ToQ16Ceil ((lnGbHiLit180 (s - i) : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ)) ≤
                ((s - i : Nat) : ℝ) * ((Lst.getD (i + 1) 0 : ℝ) / (D16 : ℝ)) := by
              have hrew : ((s - i - 1 : Nat) : ℝ) * ((Lst.getD i 0 : ℝ) / (D16 : ℝ)) +
                  ((s - i : Nat) : ℝ) * ((q24ToQ16Ceil ((lnGbHiLit180 (s - i) : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ)) =
                  ((((s - i - 1 : Nat) : Int) * Lst.getD i 0 + ((s - i : Nat) : Int) * q24ToQ16Ceil ((lnGbHiLit180 (s - i) : Int) + EPS_FP_Q24) : ℝ)) / (D16 : ℝ) := by
                push_cast; ring
              have hrew2 : ((s - i : Nat) : ℝ) * ((Lst.getD (i + 1) 0 : ℝ) / (D16 : ℝ)) =
                  (((s - i : Nat) : Int) * (Lst.getD (i + 1) 0 : ℝ)) / (D16 : ℝ) := by push_cast; ring
              rw [hrew, hrew2]; exact div_le_div_of_nonneg_right hstep_r hD16.le
            have hcomb : ((s - i : Nat) : ℝ) * ∑ j ∈ Finset.Ico 0 (i + 1), z j ≤
                ((s - i : Nat) : ℝ) * ((Lst.getD (i + 1) 0 : ℝ) / (D16 : ℝ)) := by linarith
            simpa only [show m + (d' + 1) = i + 1 by omega] using le_of_mul_le_mul_left hcomb hL_pos
        have hle_m : ∀ d, d < m → ∑ j ∈ Finset.Ico 0 (m - d), z j ≤ (Lst.getD (m - d) 0 : ℝ) / (D16 : ℝ) := by
          intro d
          induction d with
          | zero => intro _; simpa using hPm_le
          | succ d' ih =>
            intro hd
            have hj_le := ih (by omega)
            set j := m - d'
            have hcd := hyp.hce_dual_lo j (by omega) (by omega) j (by omega) (le_refl j)
            rw [Nat.sub_self] at hcd
            have hstep := p_step (z := z) (j - 1)
            rw [show j - 1 + 1 = j by omega] at hstep
            have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
            have hjm1 : ((j - 1 : Nat) : ℝ) = (j : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ j)]; simp
            have hcd2 : (j : ℝ) * ∑ u ∈ Finset.Ico 0 (j - 1), z u ≤
                ((j - 1 : Nat) : ℝ) * ∑ u ∈ Finset.Ico 0 j, z u +
                  (j : ℝ) * (((lnGbHiLit180 j : Int) + EPS_DUAL_W14_Q24 : ℝ) / (D24 : ℝ)) := by
              have hcast : ((j : Int) * ((lnGbHiLit180 j : Int) + EPS_DUAL_W14_Q24) : ℝ) / (D24 : ℝ) =
                  (j : ℝ) * (((lnGbHiLit180 j : Int) + EPS_DUAL_W14_Q24 : ℝ) / (D24 : ℝ)) := by
                push_cast; ring
              rw [hcast, hjm1] at hcd; rw [hjm1]; nlinarith
            have hq := le_q24ToQ16Ceil ((lnGbHiLit180 j : Int) + EPS_DUAL_W14_Q24)
            have hstep_chk := hbwd_step (j - 2) (by omega)
            rw [show j - 2 + 2 = j by omega] at hstep_chk
            have hstep_r : (((j - 1 : Nat) : Int) * Lst.getD j 0 + (j : Int) * q24ToQ16Ceil ((lnGbHiLit180 j : Int) + EPS_DUAL_W14_Q24) : ℝ) ≤
                (j : Int) * (Lst.getD (j - 1) 0 : ℝ) := by exact_mod_cast hstep_chk
            have hmul1 : ((j - 1 : Nat) : ℝ) * ∑ u ∈ Finset.Ico 0 j, z u ≤
                ((j - 1 : Nat) : ℝ) * ((Lst.getD j 0 : ℝ) / (D16 : ℝ)) :=
              mul_le_mul_of_nonneg_left hj_le (Nat.cast_nonneg _)
            have hmul2 : (j : ℝ) * (((lnGbHiLit180 j : Int) + EPS_DUAL_W14_Q24 : ℝ) / (D24 : ℝ)) ≤
                (j : ℝ) * ((q24ToQ16Ceil ((lnGbHiLit180 j : Int) + EPS_DUAL_W14_Q24) : ℝ) / (D16 : ℝ)) := by
              have hq' : (((lnGbHiLit180 j : Int) + EPS_DUAL_W14_Q24 : ℝ) / (D24 : ℝ)) ≤
                  (q24ToQ16Ceil ((lnGbHiLit180 j : Int) + EPS_DUAL_W14_Q24) : ℝ) / (D16 : ℝ) := by
                push_cast at hq ⊢; exact hq
              exact mul_le_mul_of_nonneg_left hq' hj_pos.le
            have hdiv_step : ((j - 1 : Nat) : ℝ) * ((Lst.getD j 0 : ℝ) / (D16 : ℝ)) +
                (j : ℝ) * ((q24ToQ16Ceil ((lnGbHiLit180 j : Int) + EPS_DUAL_W14_Q24) : ℝ) / (D16 : ℝ)) ≤
                (j : ℝ) * ((Lst.getD (j - 1) 0 : ℝ) / (D16 : ℝ)) := by
              have hrew : ((j - 1 : Nat) : ℝ) * ((Lst.getD j 0 : ℝ) / (D16 : ℝ)) +
                  (j : ℝ) * ((q24ToQ16Ceil ((lnGbHiLit180 j : Int) + EPS_DUAL_W14_Q24) : ℝ) / (D16 : ℝ)) =
                  ((((j - 1 : Nat) : Int) * Lst.getD j 0 + (j : Int) * q24ToQ16Ceil ((lnGbHiLit180 j : Int) + EPS_DUAL_W14_Q24) : ℝ)) / (D16 : ℝ) := by
                push_cast; ring
              have hrew2 : (j : ℝ) * ((Lst.getD (j - 1) 0 : ℝ) / (D16 : ℝ)) =
                  ((j : Int) * (Lst.getD (j - 1) 0 : ℝ)) / (D16 : ℝ) := by push_cast; ring
              rw [hrew, hrew2]; exact div_le_div_of_nonneg_right hstep_r hD16.le
            have hcomb : (j : ℝ) * ∑ u ∈ Finset.Ico 0 (j - 1), z u ≤
                (j : ℝ) * ((Lst.getD (j - 1) 0 : ℝ) / (D16 : ℝ)) := by linarith
            simpa only [show m - (d' + 1) = j - 1 by omega] using le_of_mul_le_mul_left hcomb hj_pos
        intro r hr
        by_cases hr0 : r = 0
        · subst hr0; simp only [Finset.Ico_self, Finset.sum_empty, Lst, List.getD_cons_zero]
          exact div_nonneg (by exact_mod_cast h0) hD16.le
        · by_cases hrs : r = s
          · subst hrs; exact hPs_le.trans (div_nonneg (by exact_mod_cast hs0) hD16.le)
          · by_cases hrm : r ≤ m
            · simpa only [show m - (m - r) = r by omega] using hle_m (m - r) (by omega)
            · simpa only [show m + (r - m) = r by omega] using hge_m (r - m) (by omega)

private theorem checkZHiZip_sound {s m : Nat} {splitU : Int} {z : Nat → ℝ}
    (hyp : W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 s m LN_BDRY34_Q24 LN_LOVASZ_Q24 EPS_DUAL_W14_Q24 0 0 splitU z) :
    ∀ (u : Nat) (pLo pHi1 zHi : List Int),
      u + zHi.length = s →
      (∀ k < zHi.length, (pLo.getD k 0 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 (u + k), z j) →
      (∀ k < zHi.length, ∑ j ∈ Finset.Ico 0 (u + k + 1), z j ≤ (pHi1.getD k 0 : ℝ) / (D16 : ℝ)) →
      checkZHiZip s m (q24ToQ16Ceil LN_LOVASZ_Q24) (q24ToQ16Ceil LN_BDRY34_Q24) u pLo pHi1 zHi = true →
      ∀ k < zHi.length, z (u + k) ≤ (zHi.getD k 0 : ℝ) / (D16 : ℝ) := by
  intro u pLo pHi1 zHi
  induction zHi generalizing u pLo pHi1 with
  | nil => intro _ _ _ _ k hk; simp at hk
  | cons zh zhRest ih =>
    intro hlen hpLo hpHi1 hchk
    cases pLo with
    | nil => simp [checkZHiZip] at hchk
    | cons pl plRest =>
      cases pHi1 with
      | nil => simp [checkZHiZip] at hchk
      | cons ph1 ph1Rest =>
        unfold checkZHiZip at hchk
        simp only [Bool.and_eq_true] at hchk
        have htail_res := ih (u + 1) plRest ph1Rest (by simp at hlen; omega)
          (fun k hk => by simpa [show u + 1 + k = u + (k + 1) by omega] using hpLo (k + 1) (by simp; omega))
          (fun k hk => by simpa [show u + 1 + k + 1 = u + (k + 1) + 1 by omega] using hpHi1 (k + 1) (by simp; omega))
          hchk.2
        have hu_res : z u ≤ (zh : ℝ) / (D16 : ℝ) := by
          have hD16 := d16_pos_r
          have hPs_le : ∑ j ∈ Finset.Ico 0 s, z j ≤ 0 := by
            have h := hyp.htot_hi; simp only [Int.cast_zero, zero_div] at h; exact h
          have h1 := hchk.1
          simp only [Bool.or_eq_true] at h1
          rcases h1 with (hdiff | htail) | hlov
          · have hd := int_le_of_ble hdiff
            have hstep := p_step (z := z) u
            have ha := hpHi1 0 (by simp)
            have hb := hpLo 0 (by simp)
            simp only [Nat.add_zero, List.getD_cons_zero] at ha hb
            have h3 : ((ph1 - pl : Int) : ℝ) / (D16 : ℝ) ≤ (zh : ℝ) / (D16 : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hd) hD16.le
            push_cast at h3; rw [sub_div] at h3; linarith
          · split_ifs at htail with hcond
            ·
              have hmu : m ≤ u := Nat.le_of_ble_eq_true hcond.1
              have h2su : 2 ≤ s - u := Nat.le_of_ble_eq_true hcond.2
              have hd := int_le_of_ble htail
              have hce := hyp.hce_hi u hmu (by omega) (s - u) h2su (by omega)
              have hsum : ∑ j ∈ Finset.Ico (u + 1) (u + (s - u)), z j =
                  (∑ j ∈ Finset.Ico 0 s, z j) - (∑ j ∈ Finset.Ico 0 u, z j) - z u := by
                rw [show u + (s - u) = s by omega, p_sum_split (a := u + 1) (b := s) (by omega), p_step u]; ring
              rw [hsum] at hce
              have hLm1 : ((s - u - 1 : Nat) : ℝ) = ((s - u : Nat) : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ s - u)]; simp
              have hLpos : (0 : ℝ) < ((s - u : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
              have hq := le_q24ToQ16Ceil ((lnGbHiLit180 (s - u) : Int) + EPS_FP_Q24)
              have hlo := hpLo 0 (by simp)
              simp only [Nat.add_zero, List.getD_cons_zero] at hlo
              have hce2 : ((s - u : Nat) : ℝ) * z u ≤
                  -(pl : ℝ) / (D16 : ℝ) +
                    ((s - u : Nat) : ℝ) * ((q24ToQ16Ceil ((lnGbHiLit180 (s - u) : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ)) := by
                have hcast : (((s - u : Nat) : Int) * ((lnGbHiLit180 (s - u) : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ) =
                    ((s - u : Nat) : ℝ) * (((lnGbHiLit180 (s - u) : Int) + EPS_FP_Q24 : ℝ) / (D24 : ℝ)) := by
                  push_cast; ring
                rw [hcast, hLm1] at hce
                have hq' : (((lnGbHiLit180 (s - u) : Int) + EPS_FP_Q24 : ℝ) / (D24 : ℝ)) ≤
                    (q24ToQ16Ceil ((lnGbHiLit180 (s - u) : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ) := by
                  push_cast at hq ⊢; exact hq
                have hmul := mul_le_mul_of_nonneg_left hq' hLpos.le
                have hident : (((s - u : Nat) : ℝ) - 1) * z u - (∑ j ∈ Finset.Ico 0 s, z j - ∑ j ∈ Finset.Ico 0 u, z j - z u) =
                    ((s - u : Nat) : ℝ) * z u - ∑ j ∈ Finset.Ico 0 s, z j + ∑ j ∈ Finset.Ico 0 u, z j := by ring
                have hneg : -(pl : ℝ) / (D16 : ℝ) = -((pl : ℝ) / (D16 : ℝ)) := neg_div _ _
                linarith
              have hchk_r : (-(pl : ℝ) + ((s - u : Nat) : ℝ) * (q24ToQ16Ceil ((lnGbHiLit180 (s - u) : Int) + EPS_FP_Q24) : ℝ)) / (D16 : ℝ) ≤
                  ((s - u : Nat) : ℝ) * ((zh : ℝ) / (D16 : ℝ)) := by
                have h1r : ((-pl + ((s - u : Nat) : Int) * q24ToQ16Ceil ((lnGbHiLit180 (s - u) : Int) + EPS_FP_Q24) : Int) : ℝ) ≤
                    ((((s - u : Nat) : Int) * zh : Int) : ℝ) := by exact_mod_cast hd
                have h2r := div_le_div_of_nonneg_right h1r hD16.le
                push_cast at h2r
                have hr : ((s - u : Nat) : ℝ) * (zh : ℝ) / (D16 : ℝ) = ((s - u : Nat) : ℝ) * ((zh : ℝ) / (D16 : ℝ)) := by ring
                linarith
              have hcomb : ((s - u : Nat) : ℝ) * z u ≤ ((s - u : Nat) : ℝ) * ((zh : ℝ) / (D16 : ℝ)) := by
                have : -(pl : ℝ) / (D16 : ℝ) +
                    ((s - u : Nat) : ℝ) * ((q24ToQ16Ceil ((lnGbHiLit180 (s - u) : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ)) =
                    (-(pl : ℝ) + ((s - u : Nat) : ℝ) * (q24ToQ16Ceil ((lnGbHiLit180 (s - u) : Int) + EPS_FP_Q24) : ℝ)) / (D16 : ℝ) := by ring
                linarith
              exact le_of_mul_le_mul_left hcomb hLpos
          · split_ifs at hlov with hltm hbd
            · have hum : u < m := Nat.blt_eq.mp hltm
              have hbeq : u + 1 = m := Nat.eq_of_beq_eq_true hbd
              cases hzr : zhRest with
              | nil => rw [hzr] at hlov; simp at hlov
              | cons znxt ztail =>
                rw [hzr] at hlov; dsimp only at hlov
                have hnxt : z (u + 1) ≤ (znxt : ℝ) / (D16 : ℝ) := by
                  have h := htail_res 0 (by rw [hzr]; simp)
                  simpa [hzr] using h
                have hd := int_le_of_ble hlov
                have hb := hyp.hbdry
                rw [show m - 1 = u by omega, show m = u + 1 by omega] at hb
                have hq := le_q24ToQ16Ceil LN_BDRY34_Q24
                have hl : ((znxt + q24ToQ16Ceil LN_BDRY34_Q24 : Int) : ℝ) / (D16 : ℝ) ≤ (zh : ℝ) / (D16 : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hd) hD16.le
                push_cast at hl; rw [add_div] at hl; linarith
            · have hum : u < m := Nat.blt_eq.mp hltm
              have hbne : u + 1 ≠ m := fun he => hbd (by simp [he])
              cases hzr : zhRest with
              | nil => rw [hzr] at hlov; simp at hlov
              | cons znxt ztail =>
                rw [hzr] at hlov; dsimp only at hlov
                have hnxt : z (u + 1) ≤ (znxt : ℝ) / (D16 : ℝ) := by
                  have h := htail_res 0 (by rw [hzr]; simp)
                  simpa [hzr] using h
                have hd := int_le_of_ble hlov
                have hb := hyp.hlov_lo u (by omega)
                have hq := le_q24ToQ16Ceil LN_LOVASZ_Q24
                have hl : ((znxt + q24ToQ16Ceil LN_LOVASZ_Q24 : Int) : ℝ) / (D16 : ℝ) ≤ (zh : ℝ) / (D16 : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hd) hD16.le
                push_cast at hl; rw [add_div] at hl; linarith
        intro k hk
        cases k with
        | zero => simpa using hu_res
        | succ k' =>
          have h := htail_res k' (by simp at hk; omega)
          simpa [show u + (k' + 1) = u + 1 + k' by omega] using h

private theorem checkZLoZip_sound {s m : Nat} {splitU pmHi : Int} {z : Nat → ℝ}
    (hyp : W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 s m LN_BDRY34_Q24 LN_LOVASZ_Q24 EPS_DUAL_W14_Q24 0 0 splitU z)
    (hsm130 : s - m ≤ 130)
    (hpmHi : ∑ j ∈ Finset.Ico 0 m, z j ≤ (pmHi : ℝ) / (D16 : ℝ)) :
    ∀ (u : Nat) (prevZ : Int) (pLo pHi zLo tList : List Int),
      u + zLo.length = s →
      (0 < u → (prevZ : ℝ) / (D16 : ℝ) ≤ z (u - 1)) →
      (∀ k ≤ zLo.length, (pLo.getD k 0 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 (u + k), z j) →
      (∀ k < zLo.length, ∑ j ∈ Finset.Ico 0 (u + k), z j ≤ (pHi.getD k 0 : ℝ) / (D16 : ℝ)) →
      (∀ k, m < u + k → u + k < s → tList = hkzTail130List.drop (if m < u then u - m else 1)) →
      checkZLoZip s m (q24ToQ16Ceil LN_LOVASZ_Q24) (q24ToQ16Ceil LN_BDRY34_Q24) pmHi u prevZ pLo pHi zLo tList = true →
      ∀ k < zLo.length, (zLo.getD k 0 : ℝ) / (D16 : ℝ) ≤ z (u + k) := by
  intro u prevZ pLo pHi zLo tList
  induction zLo generalizing u prevZ pLo pHi tList with
  | nil => intro _ _ _ _ _ _ k hk; simp at hk
  | cons zl zlRest ih =>
    intro hlen hprev hpLo hpHi htList hchk
    cases pLo with
    | nil => simp [checkZLoZip] at hchk
    | cons pl pLo1 =>
      cases pLo1 with
      | nil => simp [checkZLoZip] at hchk
      | cons pl1 plRest =>
        cases pHi with
        | nil => simp [checkZLoZip] at hchk
        | cons ph phRest =>
          unfold checkZLoZip at hchk
          simp only [Bool.and_eq_true] at hchk
          have hD16 := d16_pos_r
          have hu_res : (zl : ℝ) / (D16 : ℝ) ≤ z u := by
            have h1 := hchk.1
            simp only [Bool.or_eq_true] at h1
            rcases h1 with ((hdiff | hdual) | hhkz) | hlov
            · have hd := int_le_of_ble hdiff
              have hstep := p_step (z := z) u
              have ha := hpLo 1 (by simp)
              have hb := hpHi 0 (by simp)
              simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] at ha hb
              have h3 : (zl : ℝ) / (D16 : ℝ) ≤ ((pl1 - ph : Int) : ℝ) / (D16 : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hd) hD16.le
              push_cast at h3; rw [sub_div] at h3; linarith
            · split_ifs at hdual with hcond
              ·
                have hu1 : 1 ≤ u := Nat.le_of_ble_eq_true hcond.1
                have hum : u < m := Nat.blt_eq.mp hcond.2
                have hd := int_le_of_ble hdual
                have hcd := hyp.hce_dual_lo (u + 1) (by omega) (by omega) (u + 1) (by omega) (le_refl _)
                rw [Nat.sub_self, show u + 1 - 1 = u by omega] at hcd
                have hq := le_q24ToQ16Ceil ((lnGbHiLit180 (u + 1) : Int) + EPS_DUAL_W14_Q24)
                have hlo := hpLo 0 (by simp)
                simp only [Nat.add_zero, List.getD_cons_zero] at hlo
                have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
                have hj_pos : (0 : ℝ) < ((u + 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
                have hcast : (((u + 1 : Nat) : Int) * ((lnGbHiLit180 (u + 1) : Int) + EPS_DUAL_W14_Q24) : ℝ) / (D24 : ℝ) =
                    ((u + 1 : Nat) : ℝ) * (((lnGbHiLit180 (u + 1) : Int) + EPS_DUAL_W14_Q24 : ℝ) / (D24 : ℝ)) := by
                  push_cast; ring
                rw [hcast] at hcd
                have hq' : (((lnGbHiLit180 (u + 1) : Int) + EPS_DUAL_W14_Q24 : ℝ) / (D24 : ℝ)) ≤
                    (q24ToQ16Ceil ((lnGbHiLit180 (u + 1) : Int) + EPS_DUAL_W14_Q24) : ℝ) / (D16 : ℝ) := by
                  push_cast at hq ⊢; exact hq
                have hmul := mul_le_mul_of_nonneg_left hq' hj_pos.le
                have hchk_r : ((u : Int) * zl : ℝ) / (D16 : ℝ) ≤
                    ((pl - ((u + 1 : Nat) : Int) * q24ToQ16Ceil ((lnGbHiLit180 (u + 1) : Int) + EPS_DUAL_W14_Q24) : Int) : ℝ) / (D16 : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hd) hD16.le
                push_cast at hchk_r
                have hcomb : (u : ℝ) * ((zl : ℝ) / (D16 : ℝ)) ≤ (u : ℝ) * z u := by
                  have : (pl : ℝ) / (D16 : ℝ) -
                      ((u + 1 : Nat) : ℝ) * ((q24ToQ16Ceil ((lnGbHiLit180 (u + 1) : Int) + EPS_DUAL_W14_Q24) : ℝ) / (D16 : ℝ)) =
                      ((pl : ℝ) - ((u : ℝ) + 1) * (q24ToQ16Ceil ((lnGbHiLit180 (u + 1) : Int) + EPS_DUAL_W14_Q24) : ℝ)) / (D16 : ℝ) := by
                    push_cast; ring
                  have : (u : ℝ) * ((zl : ℝ) / (D16 : ℝ)) = (u : ℝ) * (zl : ℝ) / (D16 : ℝ) := by ring
                  linarith
                exact le_of_mul_le_mul_left hcomb hu_pos
            · split_ifs at hhkz with hmu_b
              · have hmu : m < u := Nat.blt_eq.mp hmu_b
                cases ht : tList with
                | nil => rw [ht] at hhkz; simp at hhkz
                | cons tv tRest =>
                  rw [ht] at hhkz
                  dsimp only at hhkz
                  have hd := int_le_of_ble hhkz
                  have hteq : tList = hkzTail130List.drop (u - m) := by
                    have h := htList 0 (by omega) (by simp at hlen; omega)
                    simpa [hmu] using h
                  have htv : tv = hkzTailRhs16Eps lnGbHiLit180 EPS_FP_Q24 (u - m + 1) := by
                    have hget : tList.getD 0 0 = hkzTail130List.getD (u - m) 0 := by
                      rw [hteq, list_getD_drop, Nat.add_zero]
                    rw [ht, List.getD_cons_zero] at hget
                    rw [hget]
                    have hg := hkzTail130List_getD (L := u - m + 1) (by omega) (by simp at hlen; omega)
                    simpa using hg
                  rw [htv] at hd
                  set L := u - m + 1
                  have htail := hkz_tail_ineq_gen_eps lnGbHiLit180 EPS_FP_Q24 (z := z) (a := m) (L := L) (by omega)
                    (fun i hi1 hi2 k hk1 hk2 => hyp.hce_hi i hi1 (by simp at hlen; omega) k hk1 (by simp at hlen; omega))
                  rw [show m + L = u + 1 by omega, show u + 1 - 1 = u by omega] at htail
                  have hsum : ∑ j ∈ Finset.Ico m (u + 1), z j =
                      (∑ j ∈ Finset.Ico 0 u, z j) - (∑ j ∈ Finset.Ico 0 m, z j) + z u := by
                    have hsp := p_sum_split (z := z) (a := m) (b := u + 1) (by omega)
                    have hst := p_step (z := z) u
                    linarith
                  rw [hsum] at htail
                  have hL_eq : (L : ℝ) = ((u - m : Nat) : ℝ) + 1 := by
                    have : L = (u - m) + 1 := rfl; exact_mod_cast this
                  have hlo := hpLo 0 (by simp)
                  simp only [Nat.add_zero, List.getD_cons_zero] at hlo
                  have hchk_r : (((u - m : Nat) : Int) * zl : ℝ) / (D16 : ℝ) ≤
                      ((pl - pmHi - hkzTailRhs16Eps lnGbHiLit180 EPS_FP_Q24 L : Int) : ℝ) / (D16 : ℝ) :=
                    div_le_div_of_nonneg_right (by exact_mod_cast hd) hD16.le
                  push_cast at hchk_r
                  have hum_pos : (0 : ℝ) < ((u - m : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
                  have hcomb : ((u - m : Nat) : ℝ) * ((zl : ℝ) / (D16 : ℝ)) ≤ ((u - m : Nat) : ℝ) * z u := by
                    rw [hL_eq] at htail
                    have h1 : ((pl : ℝ) - (pmHi : ℝ) - (hkzTailRhs16Eps lnGbHiLit180 EPS_FP_Q24 L : ℝ)) / (D16 : ℝ) =
                        (pl : ℝ) / (D16 : ℝ) - (pmHi : ℝ) / (D16 : ℝ) - (hkzTailRhs16Eps lnGbHiLit180 EPS_FP_Q24 L : ℝ) / (D16 : ℝ) := by ring
                    have h2 : ((u - m : Nat) : ℝ) * ((zl : ℝ) / (D16 : ℝ)) = ((u - m : Nat) : ℝ) * (zl : ℝ) / (D16 : ℝ) := by ring
                    linarith
                  exact le_of_mul_le_mul_left hcomb hum_pos
            · split_ifs at hlov with h0u_b hbd_b
              · have h0u : 0 < u := Nat.blt_eq.mp h0u_b
                have hum : u = m := Nat.eq_of_beq_eq_true hbd_b
                have hd := int_le_of_ble hlov
                have hpr := hprev h0u
                have hb := hyp.hbdry
                rw [← hum] at hb
                have hq := le_q24ToQ16Ceil LN_BDRY34_Q24
                have hl : (zl : ℝ) / (D16 : ℝ) ≤ ((prevZ - q24ToQ16Ceil LN_BDRY34_Q24 : Int) : ℝ) / (D16 : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hd) hD16.le
                push_cast at hl; rw [sub_div] at hl; linarith
              · have h0u : 0 < u := Nat.blt_eq.mp h0u_b
                have hune : u ≠ m := fun he => hbd_b (by simp [he])
                have hd := int_le_of_ble hlov
                have hpr := hprev h0u
                have hb : z (u - 1) - z u ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ) := by
                  by_cases hltm : u - 1 < m - 1
                  · simpa [show u - 1 + 1 = u by omega] using hyp.hlov_lo (u - 1) hltm
                  · simpa [show u - 1 + 1 = u by omega] using hyp.hlov_hi (u - 1) (by omega) (by simp at hlen; omega)
                have hq := le_q24ToQ16Ceil LN_LOVASZ_Q24
                have hl : (zl : ℝ) / (D16 : ℝ) ≤ ((prevZ - q24ToQ16Ceil LN_LOVASZ_Q24 : Int) : ℝ) / (D16 : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hd) hD16.le
                push_cast at hl; rw [sub_div] at hl; linarith
          -- Advance tail list
          have htail_res : ∀ k < zlRest.length, (zlRest.getD k 0 : ℝ) / (D16 : ℝ) ≤ z (u + 1 + k) := by
            refine ih (u + 1) zl (pl1 :: plRest) phRest _ (by simp at hlen; omega)
              (fun _ => by simpa using hu_res)
              (fun k hk => by simpa [show u + 1 + k = u + (k + 1) by omega] using hpLo (k + 1) (by simp; omega))
              (fun k hk => by simpa [show u + 1 + k = u + (k + 1) by omega] using hpHi (k + 1) (by simp; omega))
              ?_ hchk.2
            intro k hmk hks
            by_cases hmu : m < u
            · have hmu_b : Nat.blt m u = true := by rw [Nat.blt_eq]; exact hmu
              have hteq : tList = hkzTail130List.drop (u - m) := by
                have h := htList 0 (by omega) (by simp at hlen; omega)
                simpa [hmu] using h
              cases ht : tList with
              | nil =>
                have hlen_t : (hkzTail130List.drop (u - m)).length = 0 := by rw [← hteq, ht]; rfl
                simp [List.length_drop, hkzTail130List] at hlen_t
                simp at hlen; omega
              | cons tv tRest =>
                simp only [hmu_b, ↓reduceIte, ht]
                have hdrop_eq : (hkzTail130List.drop (u - m)).drop 1 = hkzTail130List.drop (u + 1 - m) := by
                  rw [List.drop_drop, show u - m + 1 = u + 1 - m by omega]
                have htRest : tRest = (hkzTail130List.drop (u - m)).drop 1 := by
                  rw [← hteq, ht]; rfl
                rw [htRest, hdrop_eq, if_pos (by omega)]
            · have hmu_b : Nat.blt m u = false := by
                cases hb : Nat.blt m u with | false => rfl | true => rw [Nat.blt_eq] at hb; omega
              simp only [hmu_b, Bool.false_eq_true, ↓reduceIte]
              have h := htList (k + 1) (by omega) (by omega)
              rw [if_neg hmu] at h
              by_cases hmu1 : m < u + 1
              · rw [if_pos hmu1, show u + 1 - m = 1 by omega]; exact h
              · rw [if_neg hmu1]; exact h
          intro k hk
          cases k with
          | zero => simpa using hu_res
          | succ k' =>
            have h := htail_res k' (by simp at hk; omega)
            simpa [show u + (k' + 1) = u + 1 + k' by omega] using h

private theorem dom_interval_all {lo hi m q : Int}
    (hlo : PSI_LINES_16.all (fun p => decide ((p.1 * lo + 64 * p.2) ≤ m * lo + 64 * q)) = true)
    (hhi : PSI_LINES_16.all (fun p => decide ((p.1 * hi + 64 * p.2) ≤ m * hi + 64 * q)) = true)
    {u : Int} (hu1 : lo ≤ u) (hu2 : u ≤ hi) :
    ∀ p ∈ PSI_LINES_16, (p.1 * u + 64 * p.2) * 65536 ≤ m * u * 65536 + 64 * q * 65536 := by
  intro p hp
  have h1 : p.1 * lo + 64 * p.2 ≤ m * lo + 64 * q := of_decide_eq_true (List.all_eq_true.mp hlo p hp)
  have h2 : p.1 * hi + 64 * p.2 ≤ m * hi + 64 * q := of_decide_eq_true (List.all_eq_true.mp hhi p hp)
  by_cases hpm : p.1 ≤ m
  · have : (p.1 - m) * u ≤ (p.1 - m) * lo := mul_le_mul_of_nonpos_left hu1 (by omega)
    nlinarith
  · have : (p.1 - m) * u ≤ (p.1 - m) * hi := mul_le_mul_of_nonneg_left hu2 (by omega)
    nlinarith

private theorem dom_ray_lo_all {hi m q : Int}
    (hhi : PSI_LINES_16.all (fun p => decide (m ≤ p.1 ∧ (p.1 * hi + 64 * p.2) ≤ m * hi + 64 * q)) = true)
    {u : Int} (hu : u ≤ hi) :
    ∀ p ∈ PSI_LINES_16, (p.1 * u + 64 * p.2) * 65536 ≤ m * u * 65536 + 64 * q * 65536 := by
  intro p hp
  obtain ⟨hsl, h2⟩ := of_decide_eq_true (List.all_eq_true.mp hhi p hp)
  have : (p.1 - m) * u ≤ (p.1 - m) * hi := mul_le_mul_of_nonneg_left hu (by omega)
  nlinarith

private theorem dom_ray_hi_all {lo m q : Int}
    (hlo : PSI_LINES_16.all (fun p => decide (p.1 ≤ m ∧ (p.1 * lo + 64 * p.2) ≤ m * lo + 64 * q)) = true)
    {u : Int} (hu : lo ≤ u) :
    ∀ p ∈ PSI_LINES_16, (p.1 * u + 64 * p.2) * 65536 ≤ m * u * 65536 + 64 * q * 65536 := by
  intro p hp
  obtain ⟨hsl, h1⟩ := of_decide_eq_true (List.all_eq_true.mp hlo p hp)
  have : (p.1 - m) * u ≤ (p.1 - m) * lo := mul_le_mul_of_nonpos_left hu (by omega)
  nlinarith

private theorem psiDomMidNat_ge_all {uOff : Nat} (h1 : 1 ≤ uOff) (h2 : uOff ≤ 150143) :
    let u : Int := (uOff : Int) - 75072
    let (mN, qC) := psiDomMidNat uOff
    ∀ p ∈ PSI_LINES_16, (p.1 * u + 64 * p.2) * 65536 ≤ (mN : Int) * u * 65536 + (qC : Int) := by
  unfold psiDomMidNat
  have hble : ∀ a b : Nat, Nat.ble a b = false → b < a := by
    intro a b h; by_contra hc
    have ht : Nat.ble a b = true := Nat.ble_eq.mpr (by omega)
    rw [h] at ht; cases ht
  cases c0 : Nat.ble uOff 75072 with
  | true =>
    have hc0 := Nat.le_of_ble_eq_true c0
    cases c1 : Nat.ble uOff 40115 with
    | true =>
      have hc1 := Nat.le_of_ble_eq_true c1
      cases c2 : Nat.ble uOff 5504 with
      | true =>
        have hc2 := Nat.le_of_ble_eq_true c2
        exact dom_interval_all (lo := -75071) (hi := -69568) (m := 1) (q := 1199) (by decide) (by decide) (by omega) (by omega)
      | false =>
        have hc2 := hble _ _ c2
        exact dom_interval_all (lo := -69567) (hi := -34957) (m := 2) (q := 2286) (by decide) (by decide) (by omega) (by omega)
    | false =>
      have hc1 := hble _ _ c1
      cases c2 : Nat.ble uOff 47722 with
      | true =>
        have hc2 := Nat.le_of_ble_eq_true c2
        exact dom_interval_all (lo := -34956) (hi := -27350) (m := 7) (q := 5017) (by decide) (by decide) (by omega) (by omega)
      | false =>
        have hc2 := hble _ _ c2
        cases c3 : Nat.ble uOff 73817 with
        | true =>
          have hc3 := Nat.le_of_ble_eq_true c3
          exact dom_interval_all (lo := -27349) (hi := -1255) (m := 10) (q := 6299) (by decide) (by decide) (by omega) (by omega)
        | false =>
          have hc3 := hble _ _ c3
          exact dom_interval_all (lo := -1254) (hi := 0) (m := 15) (q := 6397) (by decide) (by decide) (by omega) (by omega)
  | false =>
    have hc0 := hble _ _ c0
    cases c1 : Nat.ble uOff 110028 with
    | true =>
      have hc1 := Nat.le_of_ble_eq_true c1
      cases c2 : Nat.ble uOff 76326 with
      | true =>
        have hc2 := Nat.le_of_ble_eq_true c2
        exact dom_interval_all (lo := 1) (hi := 1254) (m := 17) (q := 6397) (by decide) (by decide) (by omega) (by omega)
      | false =>
        have hc2 := hble _ _ c2
        cases c3 : Nat.ble uOff 102421 with
        | true =>
          have hc3 := Nat.le_of_ble_eq_true c3
          exact dom_interval_all (lo := 1255) (hi := 27349) (m := 22) (q := 6299) (by decide) (by decide) (by omega) (by omega)
        | false =>
          have hc3 := hble _ _ c3
          exact dom_interval_all (lo := 27350) (hi := 34956) (m := 25) (q := 5017) (by decide) (by decide) (by omega) (by omega)
    | false =>
      have hc1 := hble _ _ c1
      cases c2 : Nat.ble uOff 144639 with
      | true =>
        have hc2 := Nat.le_of_ble_eq_true c2
        exact dom_interval_all (lo := 34957) (hi := 69567) (m := 30) (q := 2286) (by decide) (by decide) (by omega) (by omega)
      | false =>
        have hc2 := hble _ _ c2
        exact dom_interval_all (lo := 69568) (hi := 75071) (m := 31) (q := 1199) (by decide) (by decide) (by omega) (by omega)

private theorem psiDomPosNat_ge_all (shN zP : Nat) :
    let u : Int := (shN : Int) - (zP : Int)
    let (mN, qC) := psiDomPosNat shN zP
    ∀ p ∈ PSI_LINES_16, (p.1 * u + 64 * p.2) * 65536 ≤ (mN : Int) * u * 65536 + (qC : Int) := by
  unfold psiDomPosNat
  dsimp only
  have hble : ∀ a b : Nat, Nat.ble a b = false → b < a := by
    intro a b h; by_contra hc
    have ht : Nat.ble a b = true := Nat.ble_eq.mpr (by omega)
    rw [h] at ht; cases ht
  have hadd : Nat.add shN 75072 = shN + 75072 := rfl
  have hsub : Nat.sub (Nat.add shN 75072) zP = shN + 75072 - zP := rfl
  cases c0 : Nat.ble (Nat.add shN 75072) zP with
  | true =>
    have hc0 : shN + 75072 ≤ zP := hadd ▸ Nat.le_of_ble_eq_true c0
    exact dom_ray_lo_all (hi := -75072) (m := 0) (q := 26) (u := (shN : Int) - (zP : Int)) (by decide) (by omega)
  | false =>
    have hc0 : zP < shN + 75072 := hadd ▸ hble _ _ c0
    cases c1 : Nat.ble 150144 (Nat.sub (Nat.add shN 75072) zP) with
    | true =>
      have hc1 : 150144 ≤ shN + 75072 - zP := hsub ▸ Nat.le_of_ble_eq_true c1
      exact dom_ray_hi_all (lo := 75072) (m := 32) (q := 26) (u := (shN : Int) - (zP : Int)) (by decide) (by omega)
    | false =>
      have hc1 : shN + 75072 - zP < 150144 := hsub ▸ hble _ _ c1
      have h := psiDomMidNat_ge_all (uOff := Nat.sub (Nat.add shN 75072) zP) (by rw [hsub]; omega) (by rw [hsub]; omega)
      have hu : (((Nat.sub (Nat.add shN 75072) zP : Nat) : Int) - 75072) = (shN : Int) - (zP : Int) := by
        rw [hsub]; omega
      dsimp only at h ⊢
      rw [hu] at h
      exact h

private theorem psiDomNegNat_ge_all {tN : Nat} (ht : 1 ≤ tN) :
    let (mN, qC) := psiDomNegNat tN
    ∀ p ∈ PSI_LINES_16, (p.1 * (tN : Int) + 64 * p.2) * 65536 ≤ (mN : Int) * (tN : Int) * 65536 + (qC : Int) := by
  unfold psiDomNegNat
  have hble : ∀ a b : Nat, Nat.ble a b = false → b < a := by
    intro a b h; by_contra hc
    have ht : Nat.ble a b = true := Nat.ble_eq.mpr (by omega)
    rw [h] at ht; cases ht
  cases c0 : Nat.ble 75072 tN with
  | true =>
    have hc0 := Nat.le_of_ble_eq_true c0
    exact dom_ray_hi_all (lo := 75072) (m := 32) (q := 26) (by decide) (by omega)
  | false =>
    have hc0 := hble _ _ c0
    cases c1 : Nat.ble tN 34956 with
    | true =>
      have hc1 := Nat.le_of_ble_eq_true c1
      cases c2 : Nat.ble tN 1254 with
      | true =>
        have hc2 := Nat.le_of_ble_eq_true c2
        exact dom_interval_all (lo := 1) (hi := 1254) (m := 17) (q := 6397) (by decide) (by decide) (by omega) (by omega)
      | false =>
        have hc2 := hble _ _ c2
        cases c3 : Nat.ble tN 27349 with
        | true =>
          have hc3 := Nat.le_of_ble_eq_true c3
          exact dom_interval_all (lo := 1255) (hi := 27349) (m := 22) (q := 6299) (by decide) (by decide) (by omega) (by omega)
        | false =>
          have hc3 := hble _ _ c3
          exact dom_interval_all (lo := 27350) (hi := 34956) (m := 25) (q := 5017) (by decide) (by decide) (by omega) (by omega)
    | false =>
      have hc1 := hble _ _ c1
      cases c2 : Nat.ble tN 69567 with
      | true =>
        have hc2 := Nat.le_of_ble_eq_true c2
        exact dom_interval_all (lo := 34957) (hi := 69567) (m := 30) (q := 2286) (by decide) (by decide) (by omega) (by omega)
      | false =>
        have hc2 := hble _ _ c2
        exact dom_interval_all (lo := 69568) (hi := 75071) (m := 31) (q := 1199) (by decide) (by decide) (by omega) (by omega)

private theorem checkPsiPtFast_int_bounds {sh16 z16 a16 b16 : Int}
    (h : checkPsiPtFast sh16 z16 a16 b16 = true) :
    0 ≤ a16 * z16 + b16 * (D16 : Int) ∧
    ∀ p ∈ PSI_LINES_16, (p.1 * (sh16 - z16) + 64 * p.2) * (D16 : Int) ≤ 64 * (a16 * z16 + b16 * (D16 : Int)) := by
  have hD16_val : (D16 : Int) = 65536 := rfl
  unfold checkPsiPtFast at h
  cases sh16 with
  | negSucc _ => simp at h
  | ofNat shN =>
    cases b16 with
    | negSucc _ => simp at h
    | ofNat bN =>
      cases a16 with
      | ofNat aN =>
        cases aN with
        | succ _ => simp at h
        | zero =>
          cases z16 with
          | ofNat zP =>
            have hdom := psiDomPosNat_ge_all shN zP
            dsimp only at h hdom
            have hle := Nat.le_of_ble_eq_true h
            simp only [Int.ofNat_eq_natCast, hD16_val]
            refine ⟨by positivity, fun p hp => ?_⟩
            have hp1 := hdom p hp
            have hle_i : (((psiDomPosNat shN zP).1 * (shN * 65536) + (psiDomPosNat shN zP).2 : Nat) : Int) ≤
                (((psiDomPosNat shN zP).1 * (zP * 65536) + 4194304 * bN : Nat) : Int) := by exact_mod_cast hle
            push_cast at hle_i ⊢; linarith
          | negSucc k =>
            have hdom := psiDomNegNat_ge_all (tN := shN + (k + 1)) (by omega)
            dsimp only at h hdom
            have hle := Nat.le_of_ble_eq_true h
            have hz : (Int.negSucc k : Int) = -((k + 1 : Nat) : Int) := by omega
            simp only [Int.ofNat_eq_natCast, hD16_val, hz]
            refine ⟨by simp, fun p hp => ?_⟩
            have hp1 := hdom p hp
            have hle_i : (((psiDomNegNat (shN + (k + 1))).1 * ((shN + (k + 1)) * 65536) + (psiDomNegNat (shN + (k + 1))).2 : Nat) : Int) ≤
                ((4194304 * bN : Nat) : Int) := by exact_mod_cast hle
            push_cast at hp1 hle_i ⊢; linarith
      | negSucc ak =>
        dsimp only at h
        cases z16 with
        | ofNat zP =>
          simp only [Bool.and_eq_true] at h
          have haz : (ak + 1) * zP ≤ bN * 65536 := Nat.le_of_ble_eq_true h.1
          have haz_i : (((ak + 1) * zP : Nat) : Int) ≤ ((bN * 65536 : Nat) : Int) := by exact_mod_cast haz
          have hdom := psiDomPosNat_ge_all shN zP
          dsimp only at hdom
          have hle := Nat.le_of_ble_eq_true h.2
          have ha : (Int.negSucc ak : Int) = -((ak + 1 : Nat) : Int) := by omega
          simp only [Int.ofNat_eq_natCast, hD16_val, ha]
          refine ⟨by push_cast at haz_i ⊢; linarith, fun p hp => ?_⟩
          have hp1 := hdom p hp
          have hle_i : (((psiDomPosNat shN zP).1 * (shN * 65536) + (psiDomPosNat shN zP).2 + 64 * ((ak + 1) * zP) : Nat) : Int) ≤
              (((psiDomPosNat shN zP).1 * (zP * 65536) + 64 * (bN * 65536) : Nat) : Int) := by exact_mod_cast hle
          push_cast at hle_i ⊢; linarith
        | negSucc k =>
          have hdom := psiDomNegNat_ge_all (tN := shN + (k + 1)) (by omega)
          dsimp only at h hdom
          have hle := Nat.le_of_ble_eq_true h
          have ha : (Int.negSucc ak : Int) = -((ak + 1 : Nat) : Int) := by omega
          have hz : (Int.negSucc k : Int) = -((k + 1 : Nat) : Int) := by omega
          simp only [Int.ofNat_eq_natCast, hD16_val, ha, hz]
          refine ⟨by push_cast; nlinarith, fun p hp => ?_⟩
          have hp1 := hdom p hp
          have hle_i : (((psiDomNegNat (shN + (k + 1))).1 * ((shN + (k + 1)) * 65536) + (psiDomNegNat (shN + (k + 1))).2 : Nat) : Int) ≤
              ((64 * (bN * 65536 + (ak + 1) * (k + 1)) : Nat) : Int) := by exact_mod_cast hle
          push_cast at hp1 hle_i ⊢; linarith

private theorem checkPsiPtFast_sound {sh16 z16 a16 b16 : Int}
    (h : checkPsiPtFast sh16 z16 a16 b16 = true) :
    psiHatR ((sh16 : ℝ) / (D16 : ℝ) - (z16 : ℝ) / (D16 : ℝ)) ≤
      (a16 : ℝ) / (D16 : ℝ) * ((z16 : ℝ) / (D16 : ℝ)) + (b16 : ℝ) / (D16 : ℝ) := by
  obtain ⟨hnn, hall⟩ := checkPsiPtFast_int_bounds h
  have hD16 := d16_pos_r
  have hD16sq : (0 : ℝ) < (D16 : ℝ) * (D16 : ℝ) := mul_pos hD16 hD16
  have hrhs : (a16 : ℝ) / (D16 : ℝ) * ((z16 : ℝ) / (D16 : ℝ)) + (b16 : ℝ) / (D16 : ℝ) =
      ((a16 * z16 + b16 * (D16 : Int) : Int) : ℝ) / ((D16 : ℝ) * (D16 : ℝ)) := by
    push_cast; field_simp [hD16.ne']
  rw [hrhs, psiHatR_le_iff]
  refine ⟨div_nonneg (by exact_mod_cast hnn) hD16sq.le, fun p hp => ?_⟩
  have hle_r : ((p.1 * (sh16 - z16) + 64 * p.2) * (D16 : Int) : ℝ) ≤
      64 * ((a16 * z16 + b16 * (D16 : Int) : Int) : ℝ) := by exact_mod_cast hall p hp
  unfold psiHatLineR
  have hlhs : (p.1 : ℝ) / 64 * ((sh16 : ℝ) / (D16 : ℝ) - (z16 : ℝ) / (D16 : ℝ)) + (p.2 : ℝ) / (D16 : ℝ) =
      ((p.1 * (sh16 - z16) + 64 * p.2) * (D16 : Int) : ℝ) / (64 * ((D16 : ℝ) * (D16 : ℝ))) := by
    push_cast; field_simp [hD16.ne']
  rw [hlhs]
  have hdiv := div_le_div_of_nonneg_right hle_r (show (0 : ℝ) ≤ 64 * ((D16 : ℝ) * (D16 : ℝ)) by positivity)
  have hrhs2 : 64 * ((a16 * z16 + b16 * (D16 : Int) : Int) : ℝ) / (64 * ((D16 : ℝ) * (D16 : ℝ))) =
      ((a16 * z16 + b16 * (D16 : Int) : Int) : ℝ) / ((D16 : ℝ) * (D16 : ℝ)) := by ring
  linarith

private theorem gsInitRawGo_eq (s : Nat) :
    ∀ k acc, gsInitRawGo s k acc =
      ((List.range (k + 1)).map fun r => (r * (s - r) * LN_LLL_NAT + 1) / 2) ++ acc
  | 0, acc => by simp [gsInitRawGo]
  | r + 1, acc => by
    unfold gsInitRawGo
    rw [gsInitRawGo_eq s r]
    rw [List.range_succ (n := r + 1), List.map_append]
    simp only [List.append_assoc, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rfl

private theorem gsTourRaw_eq (s b_prev : Nat) :
    ∀ rem i prev tail acc, gsTourFastAux s b_prev rem i prev tail acc = gsTourRaw s b_prev rem i prev tail acc
  | 0, _, _, _, _ => rfl
  | rem + 1, i, prev, tail, acc => by
    unfold gsTourFastAux gsTourRaw
    exact gsTourRaw_eq s b_prev rem _ _ _ _

private theorem gsIterUQ24AuxRaw_eq (s b_prev : Nat) :
    ∀ T S, gsIterUQ24Aux s b_prev T S = gsIterUQ24AuxRaw s b_prev T S
  | 0, _ => rfl
  | t + 1, S => by
    unfold gsIterUQ24Aux gsIterUQ24AuxRaw
    rw [gsTourRaw_eq]
    exact gsIterUQ24AuxRaw_eq s b_prev t _

theorem gsIterUQ24_eq_raw (s b_prev T : Nat) :
    gsIterUQ24 s b_prev T = gsIterUQ24Raw s b_prev T := by
  unfold gsIterUQ24 gsIterUQ24Raw
  rw [gsInitRawGo_eq s s [], List.append_nil, gsIterUQ24AuxRaw_eq]

private theorem listNatLe_sound :
    ∀ l1 l2, listNatLe l1 l2 = true → l1.length = l2.length ∧ ∀ r, l1.getD r 0 ≤ l2.getD r 0
  | [], [], _ => ⟨rfl, fun r => by simp⟩
  | [], _ :: _, h => by simp [listNatLe] at h
  | _ :: _, [], h => by simp [listNatLe] at h
  | a :: as, b :: bs, h => by
    unfold listNatLe at h
    simp only [Bool.and_eq_true] at h
    have ⟨hlen, hall⟩ := listNatLe_sound as bs h.2
    refine ⟨by simp [hlen], fun r => ?_⟩
    cases r with
    | zero => simpa using Nat.le_of_ble_eq_true h.1
    | succ r' => simpa using hall r'

private theorem list_getD_reverse_le {l1 l2 : List Nat}
    (hlen : l1.length = l2.length) (hle : ∀ r, l1.getD r 0 ≤ l2.getD r 0) :
    ∀ r, l1.reverse.getD r 0 ≤ l2.reverse.getD r 0 := by
  intro r
  by_cases hr : r < l1.length
  · have hr2 : r < l2.length := hlen ▸ hr
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
    simp only [Option.getD_some, List.getElem_reverse]
    have h := hle (l1.length - 1 - r)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
    simpa [hlen] using h
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem gsTourRaw_mono (s b_prev : Nat) :
    ∀ rem i prev1 prev2 tail1 tail2 acc1 acc2,
      prev1 ≤ prev2 →
      (∀ r, tail1.getD r 0 ≤ tail2.getD r 0) →
      acc1.length = acc2.length →
      (∀ r, acc1.getD r 0 ≤ acc2.getD r 0) →
      (gsTourRaw s b_prev rem i prev1 tail1 acc1).length = (gsTourRaw s b_prev rem i prev2 tail2 acc2).length ∧
      ∀ r, (gsTourRaw s b_prev rem i prev1 tail1 acc1).getD r 0 ≤ (gsTourRaw s b_prev rem i prev2 tail2 acc2).getD r 0
  | 0, _, _, _, _, _, acc1, acc2, _, _, hlen, hacc => by
    unfold gsTourRaw
    refine ⟨by simp [hlen], list_getD_reverse_le (by simp [hlen]) fun r => ?_⟩
    cases r with
    | zero => exact le_refl 0
    | succ r' => simpa using hacc r'
  | rem + 1, i, prev1, prev2, tail1, tail2, acc1, acc2, hprev, htail, hlen, hacc => by
    unfold gsTourRaw
    dsimp only
    have hsTail :
        (match Nat.blt (Nat.add i b_prev) s with | true => tail1.headD 0 | false => 0) ≤
        (match Nat.blt (Nat.add i b_prev) s with | true => tail2.headD 0 | false => 0) := by
      cases Nat.blt (Nat.add i b_prev) s with
      | false => exact le_refl 0
      | true =>
        have h0 := htail 0
        cases tail1 <;> cases tail2 <;> simpa using h0
    have hval :
        Nat.add (Nat.add (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub (fastMin b_prev (Nat.sub s i)) 1) prev1)
          (match Nat.blt (Nat.add i b_prev) s with | true => tail1.headD 0 | false => 0)) (fastMin b_prev (Nat.sub s i))) 1)
          (fastMin b_prev (Nat.sub s i))) (lnGbHiLit (fastMin b_prev (Nat.sub s i)))) EPS_TOP_NAT ≤
        Nat.add (Nat.add (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub (fastMin b_prev (Nat.sub s i)) 1) prev2)
          (match Nat.blt (Nat.add i b_prev) s with | true => tail2.headD 0 | false => 0)) (fastMin b_prev (Nat.sub s i))) 1)
          (fastMin b_prev (Nat.sub s i))) (lnGbHiLit (fastMin b_prev (Nat.sub s i)))) EPS_TOP_NAT := by
      change (((fastMin b_prev (Nat.sub s i) - 1) * prev1 +
        (match Nat.blt (Nat.add i b_prev) s with | true => tail1.headD 0 | false => 0) +
        fastMin b_prev (Nat.sub s i) - 1) / fastMin b_prev (Nat.sub s i) +
        lnGbHiLit (fastMin b_prev (Nat.sub s i)) + EPS_TOP_NAT) ≤ _
      apply Nat.add_le_add_right
      apply Nat.add_le_add_right
      apply Nat.div_le_div_right
      apply Nat.sub_le_sub_right
      apply Nat.add_le_add_right
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hprev) hsTail
    have htail' : ∀ r,
        (match Nat.blt (Nat.add i b_prev) s with | true => tail1.drop 1 | false => tail1).getD r 0 ≤
        (match Nat.blt (Nat.add i b_prev) s with | true => tail2.drop 1 | false => tail2).getD r 0 := by
      intro r
      cases Nat.blt (Nat.add i b_prev) s with
      | false => exact htail r
      | true => rw [list_getD_drop, list_getD_drop]; exact htail (1 + r)
    exact gsTourRaw_mono s b_prev rem (Nat.add i 1) _ _ _ _ _ _ hval htail' (by simp [hlen]) fun r => by
      cases r with
      | zero => simpa using hval
      | succ r' => simpa using hacc r'

private theorem gsIterUQ24AuxRaw_mono (s b_prev : Nat) :
    ∀ T S1 S2, S1.length = S2.length → (∀ r, S1.getD r 0 ≤ S2.getD r 0) →
      (gsIterUQ24AuxRaw s b_prev T S1).length = (gsIterUQ24AuxRaw s b_prev T S2).length ∧
      ∀ r, (gsIterUQ24AuxRaw s b_prev T S1).getD r 0 ≤ (gsIterUQ24AuxRaw s b_prev T S2).getD r 0
  | 0, _, _, hlen, hle => ⟨hlen, hle⟩
  | t + 1, S1, S2, hlen, hle => by
    unfold gsIterUQ24AuxRaw
    have ⟨hl1, hm1⟩ := gsTourRaw_mono s b_prev (Nat.sub s 1) 0 0 0 (S1.drop b_prev) (S2.drop b_prev) [0] [0]
      (le_refl 0) (fun r => by rw [list_getD_drop, list_getD_drop]; exact hle (b_prev + r)) rfl (fun _ => le_refl _)
    exact gsIterUQ24AuxRaw_mono s b_prev t _ _ hl1 hm1

private theorem gsIterUQ24AuxRaw_antitone (s b_prev : Nat) :
    ∀ T S,
      let S1 := gsTourRaw s b_prev (Nat.sub s 1) 0 0 (S.drop b_prev) [0]
      S1.length = S.length → (∀ r, S1.getD r 0 ≤ S.getD r 0) →
      ∀ r, (gsIterUQ24AuxRaw s b_prev T S).getD r 0 ≤ S.getD r 0
  | 0, _, _, _, r => le_refl _
  | t + 1, S, hlen, hle, r => by
    unfold gsIterUQ24AuxRaw
    have ⟨_, hmono⟩ := gsIterUQ24AuxRaw_mono s b_prev t _ S hlen hle
    exact (hmono r).trans (gsIterUQ24AuxRaw_antitone s b_prev t S hlen hle r)

theorem gsSplitU3Check_sound {s b m splitU3 T : Nat} (hT : 3 ≤ T)
    (hchk : gsSplitU3Check s b m splitU3 = true) :
    (gsIterUQ24 s b T).getD m 0 ≤ splitU3 := by
  rw [gsIterUQ24_eq_raw]
  unfold gsSplitU3Check at hchk
  simp only [Bool.and_eq_true] at hchk
  have ⟨hl10, hle10⟩ := listNatLe_sound _ _ hchk.1
  have hs3_le : (gsIterUQ24Raw s b 3).getD m 0 ≤ splitU3 := Nat.le_of_ble_eq_true hchk.2
  have hTsplit : T = (T - 3) + 3 := by omega
  have haux_add : ∀ a c S, gsIterUQ24AuxRaw s b (a + c) S = gsIterUQ24AuxRaw s b a (gsIterUQ24AuxRaw s b c S) := by
    intro a c
    induction c with
    | zero => intro S; rfl
    | succ c' ih =>
      intro S
      rw [show a + (c' + 1) = (a + c') + 1 by omega]
      change gsIterUQ24AuxRaw s b (a + c') (gsTourRaw s b (Nat.sub s 1) 0 0 (S.drop b) [0]) =
        gsIterUQ24AuxRaw s b a (gsIterUQ24AuxRaw s b c' (gsTourRaw s b (Nat.sub s 1) 0 0 (S.drop b) [0]))
      exact ih _
  have hstep3 : ∀ S,
      (gsTourRaw s b (Nat.sub s 1) 0 0 (S.drop b) [0]).length = S.length →
      (∀ r, (gsTourRaw s b (Nat.sub s 1) 0 0 (S.drop b) [0]).getD r 0 ≤ S.getD r 0) →
      (gsTourRaw s b (Nat.sub s 1) 0 0 ((gsIterUQ24AuxRaw s b 3 S).drop b) [0]).length = (gsIterUQ24AuxRaw s b 3 S).length ∧
      ∀ r, (gsTourRaw s b (Nat.sub s 1) 0 0 ((gsIterUQ24AuxRaw s b 3 S).drop b) [0]).getD r 0 ≤ (gsIterUQ24AuxRaw s b 3 S).getD r 0 := by
    intro S hl hle
    have := gsIterUQ24AuxRaw_mono s b 3 (gsTourRaw s b (Nat.sub s 1) 0 0 (S.drop b) [0]) S hl hle
    have h4 : gsTourRaw s b (Nat.sub s 1) 0 0 ((gsIterUQ24AuxRaw s b 3 S).drop b) [0] =
        gsIterUQ24AuxRaw s b 3 (gsTourRaw s b (Nat.sub s 1) 0 0 (S.drop b) [0]) := by
      have h1 := haux_add 1 3 S
      have h2 := haux_add 3 1 S
      rw [show (1 + 3 : Nat) = 3 + 1 from rfl] at h1
      exact h1.symm.trans h2
    rw [h4]; exact this
  have ⟨hl43, hle43⟩ := hstep3 (gsInitRawGo s s []) hl10 hle10
  have hanti := gsIterUQ24AuxRaw_antitone s b (T - 3) (gsIterUQ24Raw s b 3) hl43 hle43 m
  have hrew : gsIterUQ24Raw s b T = gsIterUQ24AuxRaw s b (T - 3) (gsIterUQ24Raw s b 3) := by
    unfold gsIterUQ24Raw; conv_lhs => rw [hTsplit]
    rw [haux_add]
  rw [hrew]; exact hanti.trans hs3_le

private theorem hyp_weaken_splitU {s m : Nat} {u1 u2 : Int} {z : Nat → ℝ}
    (hyp : W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 s m LN_BDRY34_Q24 LN_LOVASZ_Q24 EPS_DUAL_W14_Q24 0 0 u1 z)
    (hle : u1 ≤ u2) :
    W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 s m LN_BDRY34_Q24 LN_LOVASZ_Q24 EPS_DUAL_W14_Q24 0 0 u2 z :=
  { hyp with
    hsplit_U := by
      have h1 := hyp.hsplit_U
      have h2 : (((s : Int) * u1 : Int) : ℝ) / (D24 : ℝ) ≤ (((s : Int) * u2 : Int) : ℝ) / (D24 : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by unfold D24; positivity)
        push_cast
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (Nat.cast_nonneg s)
      push_cast at h2
      exact h1.trans h2 }

private theorem psiHatR_chord_le {sh16 zl zh a16 b16 : Int} {zu : ℝ}
    (hzlzh : zl ≤ zh)
    (hlo : (zl : ℝ) / (D16 : ℝ) ≤ zu) (hhi : zu ≤ (zh : ℝ) / (D16 : ℝ))
    (hptL : checkPsiPtFast sh16 zl a16 b16 = true) (hptH : checkPsiPtFast sh16 zh a16 b16 = true) :
    psiHatR ((sh16 : ℝ) / (D16 : ℝ) - zu) ≤ (a16 : ℝ) / (D16 : ℝ) * zu + (b16 : ℝ) / (D16 : ℝ) := by
  have hL := checkPsiPtFast_sound hptL
  have hH := checkPsiPtFast_sound hptH
  by_cases heq : zl = zh
  · subst heq
    have hzu : zu = (zl : ℝ) / (D16 : ℝ) := le_antisymm hhi hlo
    rw [hzu]; exact hL
  · set aR : ℝ := (zl : ℝ) / (D16 : ℝ)
    set bR : ℝ := (zh : ℝ) / (D16 : ℝ)
    have hlt : aR < bR := div_lt_div_of_pos_right (by exact_mod_cast (show zl < zh by omega)) d16_pos_r
    set t : ℝ := (zu - aR) / (bR - aR)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hne : bR - aR ≠ 0 := by linarith
    have hzu_eq : zu = (1 - t) * aR + t * bR := by
      have ht_def : t = (zu - aR) / (bR - aR) := rfl
      rw [ht_def]; field_simp [hne]; ring
    have harg : (sh16 : ℝ) / (D16 : ℝ) - zu =
        (1 - t) * ((sh16 : ℝ) / (D16 : ℝ) - aR) + t * ((sh16 : ℝ) / (D16 : ℝ) - bR) := by
      rw [hzu_eq]; ring
    rw [harg]
    have hconv := psiHatR_convex_comb (u1 := (sh16 : ℝ) / (D16 : ℝ) - aR)
      (u2 := (sh16 : ℝ) / (D16 : ℝ) - bR) ht0 ht1
    have hlin : (1 - t) * ((a16 : ℝ) / (D16 : ℝ) * aR + (b16 : ℝ) / (D16 : ℝ)) +
        t * ((a16 : ℝ) / (D16 : ℝ) * bR + (b16 : ℝ) / (D16 : ℝ)) =
        (a16 : ℝ) / (D16 : ℝ) * zu + (b16 : ℝ) / (D16 : ℝ) := by
      rw [hzu_eq]; ring
    nlinarith

private theorem mul_le_max_prod {d pl ph : Int} {P : ℝ}
    (hlo : (pl : ℝ) / (D16 : ℝ) ≤ P) (hhi : P ≤ (ph : ℝ) / (D16 : ℝ)) :
    (d : ℝ) / (D16 : ℝ) * P ≤
      ((if intBle (Int.mul d ph) (Int.mul d pl) then Int.mul d pl else Int.mul d ph : Int) : ℝ) /
        ((D16 : ℝ) * (D16 : ℝ)) := by
  have hD16 := d16_pos_r
  have hD16sq : (0 : ℝ) < (D16 : ℝ) * (D16 : ℝ) := mul_pos hD16 hD16
  have hmx_l : Int.mul d ph ≤ if intBle (Int.mul d ph) (Int.mul d pl) then Int.mul d pl else Int.mul d ph := by
    split_ifs with hb
    · exact int_le_of_ble hb
    · exact le_refl _
  have hmx_r : Int.mul d pl ≤ if intBle (Int.mul d ph) (Int.mul d pl) then Int.mul d pl else Int.mul d ph := by
    split_ifs with hb
    · exact le_refl _
    · exact int_le_of_ble_not_true hb
  by_cases hd : 0 ≤ d
  · have hdR : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h1 := mul_le_mul_of_nonneg_left hhi (div_nonneg hdR hD16.le)
    have h2 : (d : ℝ) / (D16 : ℝ) * ((ph : ℝ) / (D16 : ℝ)) = ((Int.mul d ph : Int) : ℝ) / ((D16 : ℝ) * (D16 : ℝ)) := by
      change (d : ℝ) / (D16 : ℝ) * ((ph : ℝ) / (D16 : ℝ)) = ((d * ph : Int) : ℝ) / ((D16 : ℝ) * (D16 : ℝ)); push_cast; ring
    exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right (by exact_mod_cast hmx_l) hD16sq.le))
  · have hdR : (d : ℝ) ≤ 0 := by exact_mod_cast (show d ≤ 0 by omega)
    have h1 := mul_le_mul_of_nonpos_left hlo (div_nonpos_of_nonpos_of_nonneg hdR hD16.le)
    have h2 : (d : ℝ) / (D16 : ℝ) * ((pl : ℝ) / (D16 : ℝ)) = ((Int.mul d pl : Int) : ℝ) / ((D16 : ℝ) * (D16 : ℝ)) := by
      change (d : ℝ) / (D16 : ℝ) * ((pl : ℝ) / (D16 : ℝ)) = ((d * pl : Int) : ℝ) / ((D16 : ℝ) * (D16 : ℝ)); push_cast; ring
    exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right (by exact_mod_cast hmx_r) hD16sq.le))

/-- Direct inductive soundness of `checkSufZip` (eliminates `Finset` Abel rewrite completely!). -/
private theorem checkSufZip_sound {sh16 : Int} {z : Nat → ℝ} :
    ∀ (u : Nat) (linAcc bAcc prevA : Int) (zLo zHi aL bL pLo pHi : List Int) (linTot bSum : Int),
      checkSufZip sh16 linAcc bAcc prevA zLo zHi aL bL pLo pHi = some (linTot, bSum) →
      (∀ k < aL.length, (zLo.getD k 0 : ℝ) / (D16 : ℝ) ≤ z (u + k) ∧ z (u + k) ≤ (zHi.getD k 0 : ℝ) / (D16 : ℝ)) →
      (∀ k < aL.length, (pLo.getD k 0 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 (u + k), z j ∧
                        ∑ j ∈ Finset.Ico 0 (u + k), z j ≤ (pHi.getD k 0 : ℝ) / (D16 : ℝ)) →
      ∑ j ∈ Finset.Ico 0 (u + aL.length), z j = 0 →
      (prevA : ℝ) / (D16 : ℝ) * (∑ j ∈ Finset.Ico 0 u, z j) +
        (∑ idx ∈ Finset.range aL.length, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z (u + idx))) ≤
        ((linTot - linAcc : Int) : ℝ) / ((D16 : ℝ) * (D16 : ℝ)) + ((bSum - bAcc : Int) : ℝ) / (D16 : ℝ) := by
  intro u linAcc bAcc prevA zLo zHi aL bL pLo pHi linTot bSum
  induction aL generalizing u linAcc bAcc prevA zLo zHi bL pLo pHi with
  | nil =>
    intro hchk _ _ hPs0
    cases bL with
    | nil =>
      simp only [checkSufZip, Option.some.injEq, Prod.mk.injEq] at hchk
      obtain ⟨rfl, rfl⟩ := hchk
      simp only [List.length_nil, Nat.add_zero] at hPs0
      simp only [List.length_nil, Finset.range_zero, Finset.sum_empty, hPs0, mul_zero, add_zero,
        sub_self, Int.cast_zero, zero_div, le_refl]
    | cons _ _ => simp [checkSufZip] at hchk
  | cons a aRest ih =>
    intro hchk hzB hpB hPs0
    cases zLo with | nil => simp [checkSufZip] at hchk | cons zl zlRest =>
    cases zHi with | nil => simp [checkSufZip] at hchk | cons zh zhRest =>
    cases bL with | nil => simp [checkSufZip] at hchk | cons b bRest =>
    cases pLo with | nil => simp [checkSufZip] at hchk | cons pl plRest =>
    cases pHi with | nil => simp [checkSufZip] at hchk | cons ph phRest =>
    unfold checkSufZip at hchk
    split_ifs at hchk with hpt
    simp only [Bool.and_eq_true] at hpt
    have hzlzh := int_le_of_ble hpt.1.1
    have hhz0 := hzB 0 (by simp)
    have hhp0 := hpB 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at hhz0 hhp0
    have hpsi0 := psiHatR_chord_le hzlzh hhz0.1 hhz0.2 hpt.1.2 hpt.2
    have hmx0 := mul_le_max_prod (d := Int.sub prevA a) hhp0.1 hhp0.2
    have hih := ih (u + 1) _ _ a zlRest zhRest bRest plRest phRest hchk
      (fun k hk => by simpa [show u + 1 + k = u + (k + 1) by omega] using hzB (k + 1) (by simp; omega))
      (fun k hk => by simpa [show u + 1 + k = u + (k + 1) by omega] using hpB (k + 1) (by simp; omega))
      (by simpa [show u + 1 + aRest.length = u + (aRest.length + 1) by omega] using hPs0)
    -- Combine head term + IH!
    have hsum_split : ∑ idx ∈ Finset.range (a :: aRest).length, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z (u + idx)) =
        psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u) +
          ∑ idx ∈ Finset.range aRest.length, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z (u + 1 + idx)) := by
      simp only [List.length_cons, Finset.sum_range_succ']
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun idx _ => by rw [show u + (idx + 1) = u + 1 + idx by omega]
    rw [hsum_split]
    have hst := p_step (z := z) u
    have hdiff_id : (prevA : ℝ) / (D16 : ℝ) * (∑ j ∈ Finset.Ico 0 u, z j) + (a : ℝ) / (D16 : ℝ) * z u =
        ((Int.sub prevA a : Int) : ℝ) / (D16 : ℝ) * (∑ j ∈ Finset.Ico 0 u, z j) +
          (a : ℝ) / (D16 : ℝ) * (∑ j ∈ Finset.Ico 0 (u + 1), z j) := by
      rw [hst]; change _ = ((prevA - a : Int) : ℝ) / (D16 : ℝ) * _ + _; push_cast; ring
    set mx : Int := if intBle (Int.mul (Int.sub prevA a) ph) (Int.mul (Int.sub prevA a) pl)
                    then Int.mul (Int.sub prevA a) pl else Int.mul (Int.sub prevA a) ph
    have hlin_add : ((linTot - Int.add linAcc mx : Int) : ℝ) / ((D16 : ℝ) * (D16 : ℝ)) +
        (mx : ℝ) / ((D16 : ℝ) * (D16 : ℝ)) =
        ((linTot - linAcc : Int) : ℝ) / ((D16 : ℝ) * (D16 : ℝ)) := by
      change ((linTot - (linAcc + mx) : Int) : ℝ) / _ + _ = _; push_cast; ring
    have hb_add : ((bSum - Int.add bAcc b : Int) : ℝ) / (D16 : ℝ) + (b : ℝ) / (D16 : ℝ) =
        ((bSum - bAcc : Int) : ℝ) / (D16 : ℝ) := by
      change ((bSum - (bAcc + b) : Int) : ℝ) / _ + _ = _; push_cast; ring
    linarith

private theorem checkSuffixAbelFast_sound {s m j0 cInt lnCLo lnCHi N_cap : Nat} {splitU : Int}
    {z : Nat → ℝ} {lgsR : ℝ} {pLo pHi zLo zHi aList bList : List Int}
    (hyp : W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 s m LN_BDRY34_Q24 LN_LOVASZ_Q24 EPS_DUAL_W14_Q24 0 0 splitU z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 s + EPS_TOP_172 : Nat) : ℝ) / (D24 : ℝ))
    (hpLo : ∀ r ≤ s, (pLo.getD r 0 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 r, z j)
    (hpHi : ∀ r ≤ s, ∑ j ∈ Finset.Ico 0 r, z j ≤ (pHi.getD r 0 : ℝ) / (D16 : ℝ))
    (hzLo : ∀ u < s, (zLo.getD u 0 : ℝ) / (D16 : ℝ) ≤ z u)
    (hzHi : ∀ u < s, z u ≤ (zHi.getD u 0 : ℝ) / (D16 : ℝ))
    (hchk : checkSuffixAbelFast s j0 cInt lnCLo lnCHi pLo pHi zLo zHi aList bList N_cap = true) :
    ∃ c : Nat, ∃ b : ℝ, 1 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.Ico j0 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ b ∧
      Real.exp b ≤ (N_cap : ℝ) := by
  unfold checkSuffixAbelFast at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, and_assoc] at hchk
  obtain ⟨hjs_b, haLen_b, hbLen_b, hc1_b, hln, hbody⟩ := hchk
  have hjs : j0 < s := Nat.blt_eq.mp hjs_b
  have haLen : aList.length = s - j0 := Nat.eq_of_beq_eq_true haLen_b
  have hc1 : 1 ≤ cInt := Nat.le_of_ble_eq_true hc1_b
  have hD16 := d16_pos_r
  have hlgsHi' : lgsR ≤ (((lnGbHiLit180 s + EPS_TOP_172 : Nat) : Int) : ℝ) / (D24 : ℝ) := by
    rw [lnGbHiLit180_eq_all s]; simpa only [Int.cast_natCast] using hlgsHi
  set sh16 := q24ToQ16Ceil (Int.sub ((lnGbHiLit180 s + EPS_TOP_172 : Nat) : Int) (lnCLo : Int))
  cases hdzL : zLo.drop j0 with | nil => rw [hdzL] at hbody; simp at hbody | cons zl0 zlRest =>
  cases hdzH : zHi.drop j0 with | nil => rw [hdzL, hdzH] at hbody; simp at hbody | cons zh0 zhRest =>
  cases haL : aList with | nil => rw [haL] at haLen; simp at haLen; omega | cons a0 aRest =>
  cases hbL : bList with | nil => rw [hdzL, hdzH, haL, hbL] at hbody; simp at hbody | cons b0 bRest =>
  cases hdpL : pLo.drop j0 with | nil => rw [hdzL, hdzH, haL, hbL, hdpL] at hbody; simp at hbody | cons pl0 plRest =>
  cases hdpH : pHi.drop j0 with | nil => rw [hdzL, hdzH, haL, hbL, hdpL, hdpH] at hbody; simp at hbody | cons ph0 phRest =>
  rw [hdzL, hdzH, haL, hbL, hdpL, hdpH] at hbody
  dsimp only at hbody
  by_cases hpt0 : intBle zl0 zh0 = true ∧ checkPsiPtFast sh16 zl0 a0 b0 = true ∧ checkPsiPtFast sh16 zh0 a0 b0 = true
  swap
  · simp only [hpt0, ↓reduceIte, Bool.false_eq_true] at hbody
  simp only [hpt0, ↓reduceIte] at hbody
  obtain ⟨hzl0_b, hpt0_l, hpt0_h⟩ := hpt0
  set d0 := Int.neg a0
  set lin0 := if intBle (Int.mul d0 ph0) (Int.mul d0 pl0) then Int.mul d0 pl0 else Int.mul d0 ph0
  cases hzip : checkSufZip sh16 lin0 b0 a0 zlRest zhRest aRest bRest plRest phRest with
  | none => rw [hzip] at hbody; simp at hbody
  | some pr =>
    rcases pr with ⟨linTot, bSum⟩
    rw [hzip] at hbody
    set tot32 : Int := Int.add (Int.add (Int.mul (Int.mul (cInt : Int) (D16 : Int)) (D16 : Int)) linTot) (Int.mul bSum (D16 : Int))
    set boundQ24Int := ceilDiv tot32 256
    have hpair : intBle 0 boundQ24Int = true ∧ expMulCheckNat 1 boundQ24Int.toNat D24 N_cap 1 = true := by
      dsimp only at hbody
      revert hbody
      generalize intBle 0 boundQ24Int = b1
      generalize expMulCheckNat 1 boundQ24Int.toNat D24 N_cap 1 = b2
      cases b1 <;> cases b2 <;> intro hb <;> first | exact ⟨rfl, rfl⟩ | cases hb
    obtain ⟨hnn_b, hexp⟩ := hpair
    have hnn : 0 ≤ boundQ24Int := int_le_of_ble hnn_b
    -- Bound log(theta3) ≤ psiHatR on [j0, s)
    have hsum_eq : ∑ u ∈ Finset.Ico j0 s, Real.log (theta3 ((cInt : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        ∑ idx ∈ Finset.range (s - j0), psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z (j0 + idx)) := by
      have hnb : ∑ u ∈ Finset.Ico j0 s, Real.log (theta3 ((cInt : ℝ) * Real.exp (-(lgsR - z u)))) =
          ∑ idx ∈ Finset.range (s - j0), Real.log (theta3 ((cInt : ℝ) * Real.exp (-(lgsR - z (j0 + idx))))) := by
        refine Finset.sum_nbij' (fun u => u - j0) (fun idx => j0 + idx) ?_ ?_ ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_Ico] at hu; simp only [Finset.mem_range]; omega
        · intro idx hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Ico]; omega
        · intro u hu; simp only [Finset.mem_Ico] at hu; omega
        · intro idx _; omega
        · intro u hu; simp only [Finset.mem_Ico] at hu; rw [show j0 + (u - j0) = u by omega]
      rw [hnb]
      refine Finset.sum_le_sum fun idx _ => ?_
      have h1 : Real.log (theta3 ((cInt : ℝ) * Real.exp (-(lgsR - z (j0 + idx))))) ≤
          psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z (j0 + idx)) :=
        (log_theta3_le_psiHatR_of_lnCDivPi (c := cInt) (Llo := lnCLo) (Lhi := lnCHi) (zu := z (j0 + idx)) hln hlgsHi').2
      exact h1
    -- Head coordinate j0 + tail checkSufZip_sound
    have hPs0 : ∑ j ∈ Finset.Ico 0 s, z j = 0 := by
      have h1 := hyp.htot_lo; have h2 := hyp.htot_hi; simp only [Int.cast_zero, zero_div] at h1 h2; linarith
    have haRest_len : aRest.length = s - j0 - 1 := by rw [haL] at haLen; simp at haLen; omega
    have hzl0_eq : zl0 = zLo.getD j0 0 := by
      have h := list_getD_drop 0 zLo j0 0; rw [hdzL, Nat.add_zero] at h; exact h
    have hzh0_eq : zh0 = zHi.getD j0 0 := by
      have h := list_getD_drop 0 zHi j0 0; rw [hdzH, Nat.add_zero] at h; exact h
    have hpl0_eq : pl0 = pLo.getD j0 0 := by
      have h := list_getD_drop 0 pLo j0 0; rw [hdpL, Nat.add_zero] at h; exact h
    have hph0_eq : ph0 = pHi.getD j0 0 := by
      have h := list_getD_drop 0 pHi j0 0; rw [hdpH, Nat.add_zero] at h; exact h
    have hzl0_le : (zl0 : ℝ) / (D16 : ℝ) ≤ z j0 := by rw [hzl0_eq]; exact hzLo j0 hjs
    have hzh0_le : z j0 ≤ (zh0 : ℝ) / (D16 : ℝ) := by rw [hzh0_eq]; exact hzHi j0 hjs
    have hpl0_le : (pl0 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 j0, z j := by rw [hpl0_eq]; exact hpLo j0 (by omega)
    have hph0_le : ∑ j ∈ Finset.Ico 0 j0, z j ≤ (ph0 : ℝ) / (D16 : ℝ) := by rw [hph0_eq]; exact hpHi j0 (by omega)
    have hpsi0 := psiHatR_chord_le (int_le_of_ble hzl0_b) hzl0_le hzh0_le hpt0_l hpt0_h
    have hmx0 := mul_le_max_prod (d := d0) hpl0_le hph0_le
    have htail := checkSufZip_sound (z := z) (j0 + 1) lin0 b0 a0 zlRest zhRest aRest bRest plRest phRest linTot bSum hzip
      (fun k hk => by
        have hgl : zlRest.getD k 0 = zLo.getD (j0 + 1 + k) 0 := by
          have h := list_getD_drop 0 zLo j0 (k + 1); rw [hdzL] at h
          simpa [show j0 + (k + 1) = j0 + 1 + k by omega] using h
        have hgh : zhRest.getD k 0 = zHi.getD (j0 + 1 + k) 0 := by
          have h := list_getD_drop 0 zHi j0 (k + 1); rw [hdzH] at h
          simpa [show j0 + (k + 1) = j0 + 1 + k by omega] using h
        rw [hgl, hgh]; exact ⟨hzLo _ (by omega), hzHi _ (by omega)⟩)
      (fun k hk => by
        have hgl : plRest.getD k 0 = pLo.getD (j0 + 1 + k) 0 := by
          have h := list_getD_drop 0 pLo j0 (k + 1); rw [hdpL] at h
          simpa [show j0 + (k + 1) = j0 + 1 + k by omega] using h
        have hgh : phRest.getD k 0 = pHi.getD (j0 + 1 + k) 0 := by
          have h := list_getD_drop 0 pHi j0 (k + 1); rw [hdpH] at h
          simpa [show j0 + (k + 1) = j0 + 1 + k by omega] using h
        rw [hgl, hgh]; exact ⟨hpLo _ (by omega), hpHi _ (by omega)⟩)
      (by simpa [show j0 + 1 + aRest.length = s by omega] using hPs0)
    have hsum_split : ∑ idx ∈ Finset.range (s - j0), psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z (j0 + idx)) =
        psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z j0) +
          ∑ idx ∈ Finset.range aRest.length, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z (j0 + 1 + idx)) := by
      rw [show s - j0 = aRest.length + 1 by omega, Finset.sum_range_succ', add_comm]
      congr 1
      refine Finset.sum_congr rfl fun idx _ => by rw [show j0 + (idx + 1) = j0 + 1 + idx by omega]
    have hst := p_step (z := z) j0
    have h0_id : (a0 : ℝ) / (D16 : ℝ) * z j0 =
        ((d0 : Int) : ℝ) / (D16 : ℝ) * (∑ j ∈ Finset.Ico 0 j0, z j) +
          (a0 : ℝ) / (D16 : ℝ) * (∑ j ∈ Finset.Ico 0 (j0 + 1), z j) := by
      rw [hst]; dsimp only [d0]; change _ = ((-a0 : Int) : ℝ) / (D16 : ℝ) * _ + _; push_cast; ring
    have htot_eq : (cInt : ℝ) + ((linTot : Int) : ℝ) / ((D16 : ℝ) * (D16 : ℝ)) + ((bSum : Int) : ℝ) / (D16 : ℝ) =
        (tot32 : ℝ) / ((D16 : ℝ) * (D16 : ℝ)) := by
      dsimp only [tot32]
      change _ = (((((cInt : Int) * (D16 : Int) * (D16 : Int)) + linTot) + bSum * (D16 : Int) : Int) : ℝ) / ((D16 : ℝ) * (D16 : ℝ))
      push_cast; field_simp [hD16.ne']
    have hlin_comb : ((linTot - lin0 : Int) : ℝ) / ((D16 : ℝ) * (D16 : ℝ)) + (lin0 : ℝ) / ((D16 : ℝ) * (D16 : ℝ)) =
        (linTot : ℝ) / ((D16 : ℝ) * (D16 : ℝ)) := by push_cast; ring
    have hb_comb : ((bSum - b0 : Int) : ℝ) / (D16 : ℝ) + (b0 : ℝ) / (D16 : ℝ) = (bSum : ℝ) / (D16 : ℝ) := by
      push_cast; ring
    have htot_le : (cInt : ℝ) + ∑ u ∈ Finset.Ico j0 s, Real.log (theta3 ((cInt : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (tot32 : ℝ) / ((D16 : ℝ) * (D16 : ℝ)) := by linarith
    have hceil : (tot32 : ℝ) / ((D16 : ℝ) * (D16 : ℝ)) ≤ ((boundQ24Int.toNat : Nat) : ℝ) / (D24 : ℝ) := by
      have hcd : tot32 ≤ boundQ24Int * 256 := by
        have h := le_ceilDiv_mul (a := tot32) (b := 256) (by decide); dsimp only [boundQ24Int]; omega
      have htoNat : ((boundQ24Int.toNat : Nat) : ℝ) = (boundQ24Int : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
      rw [htoNat]
      have h256 : (D16 : ℝ) * (D16 : ℝ) = 256 * (D24 : ℝ) := by unfold D16 D24; norm_num
      rw [h256]
      have hcd_r : (tot32 : ℝ) ≤ (boundQ24Int : ℝ) * 256 := by exact_mod_cast hcd
      have hdiv := div_le_div_of_nonneg_right hcd_r (show (0 : ℝ) ≤ 256 * (D24 : ℝ) by unfold D24; positivity)
      have hr : (boundQ24Int : ℝ) * 256 / (256 * (D24 : ℝ)) = (boundQ24Int : ℝ) / (D24 : ℝ) := by ring
      linarith
    have hexp_r := (expMulCheckNat_sound hexp).2.2
    simp only [Nat.cast_one, one_mul, div_one] at hexp_r
    exact ⟨cInt, ((boundQ24Int.toNat : Nat) : ℝ) / (D24 : ℝ), hc1, htot_le.trans hceil, hexp_r⟩

/-! ## Section 3: Master 1-Line Dimension Constructors (`O(s)` List-Zip!) -/

theorem w14_dp_top_analytic_unif {s m cInt lnCLo lnCHi N_cap cap : Nat} {splitU : Int}
    {pLo pHi zLo zHi a0 b0 : List Int} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 s m LN_BDRY34_Q24 LN_LOVASZ_Q24 EPS_DUAL_W14_Q24 0 0 splitU z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 s + EPS_TOP_172 : Nat) : ℝ) / (D24 : ℝ))
    (hsm130 : s - m ≤ 130)
    (hchk :
      let lov16 := q24ToQ16Ceil LN_LOVASZ_Q24
      let bdry16 := q24ToQ16Ceil LN_BDRY34_Q24
      Nat.beq pLo.length (s + 1) &&
      Nat.beq zLo.length s &&
      Nat.beq zHi.length s &&
      checkPLoZip s 0 pLo &&
      checkPHiZip s m splitU pHi &&
      checkZHiZip s m lov16 bdry16 0 pLo (pHi.drop 1) zHi &&
      checkZLoZip s m lov16 bdry16 (pHi.getD m 0) 0 0 pLo pHi zLo (hkzTail130List.drop 1) &&
      checkSuffixAbelFast s 0 cInt lnCLo lnCHi pLo pHi zLo zHi a0 b0 N_cap &&
      Nat.ble (w6EnumCyFn s (DW5Caps.unif N_cap).toFn) cap = true) :
    ∃ caps : DW5Caps, DW5LogBoundsCap s 1 z lgsR caps ∧ w6EnumCyFn s caps.toFn ≤ cap := by
  dsimp only at hchk
  simp only [Bool.and_eq_true, and_assoc] at hchk
  obtain ⟨hpLoLen_b, hzLoLen_b, hzHiLen_b, hPLo, hPHi, hZHi, hZLo, hSuf, hCy_b⟩ := hchk
  have hpLoLen : pLo.length = s + 1 := Nat.eq_of_beq_eq_true hpLoLen_b
  have hzLoLen : zLo.length = s := Nat.eq_of_beq_eq_true hzLoLen_b
  have hzHiLen : zHi.length = s := Nat.eq_of_beq_eq_true hzHiLen_b
  have hCy : w6EnumCyFn s (DW5Caps.unif N_cap).toFn ≤ cap := Nat.le_of_ble_eq_true hCy_b
  have hpLo : ∀ r ≤ s, (pLo.getD r 0 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 r, z j := by
    intro r hr
    have h1 := checkPLoZip_sound 0 pLo hPLo r (by omega)
    simp only [Nat.zero_add] at h1
    exact (div_le_div_of_nonneg_right (by exact_mod_cast h1) d16_pos_r.le).trans (prefLo16Of_le_an hyp hr)
  have hpHi := checkPHiZip_sound hyp hPHi
  have hzHi : ∀ u < s, z u ≤ (zHi.getD u 0 : ℝ) / (D16 : ℝ) := by
    have h := checkZHiZip_sound hyp 0 pLo (pHi.drop 1) zHi (by omega)
      (fun k hk => by simpa using hpLo k (by omega))
      (fun k hk => by rw [list_getD_drop]; simpa [show 1 + k = k + 1 by omega] using hpHi (k + 1) (by omega))
      hZHi
    intro u hu; simpa using h u (by omega)
  have hzLo : ∀ u < s, (zLo.getD u 0 : ℝ) / (D16 : ℝ) ≤ z u := by
    have h := checkZLoZip_sound hyp hsm130 (hpHi m (le_of_lt hyp.hm_lt)) 0 0 pLo pHi zLo (hkzTail130List.drop 1)
      (by omega) (fun h0 => by omega)
      (fun k hk => by simpa using hpLo k (by omega))
      (fun k hk => by simpa using hpHi k (by omega))
      (fun k _ _ => by simp)
      hZLo
    intro u hu; simpa using h u (by omega)
  obtain ⟨c, b, hc1, hlog0, hexp⟩ := checkSuffixAbelFast_sound hyp hlgsHi hpLo hpHi hzLo hzHi hSuf
  have hsub : ∀ j0 : Nat, (c : ℝ) + ∑ u ∈ Finset.Ico j0 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ b := by
    intro j0
    have hnn : ∀ u, 0 ≤ Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) := fun u =>
      Real.log_nonneg (HermiteSVP.W6.MathBase.theta3_ge_one (mul_pos (Nat.cast_pos.mpr (by omega)) (Real.exp_pos _)))
    have hle : ∑ u ∈ Finset.Ico j0 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        ∑ u ∈ Finset.Ico 0 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => by simp only [Finset.mem_Ico] at hu ⊢; omega)
        (fun u _ _ => hnn u)
    linarith
  exact ⟨DW5Caps.unif N_cap,
    ⟨⟨c, b, hc1, hsub 0, hexp⟩, ⟨c, b, hc1, hsub 16, hexp⟩, ⟨c, b, hc1, hsub 24, hexp⟩,
     ⟨c, b, hc1, hsub 32, hexp⟩, ⟨c, b, hc1, hsub 44, hexp⟩⟩,
    hCy⟩

theorem w14_dp_top_analytic_dw5
    {s m c0 l0 h0 n0 c16 l16 h16 n16 c24 l24 h24 n24 c32 l32 h32 n32 c44 l44 h44 n44 cap : Nat}
    {splitU : Int}
    {pLo pHi zLo zHi a0 b0 a16 b16 a24 b24 a32 b32 a44 b44 : List Int} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 s m LN_BDRY34_Q24 LN_LOVASZ_Q24 EPS_DUAL_W14_Q24 0 0 splitU z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 s + EPS_TOP_172 : Nat) : ℝ) / (D24 : ℝ))
    (hsm130 : s - m ≤ 130)
    (hchk :
      let lov16 := q24ToQ16Ceil LN_LOVASZ_Q24
      let bdry16 := q24ToQ16Ceil LN_BDRY34_Q24
      Nat.beq pLo.length (s + 1) &&
      Nat.beq zLo.length s &&
      Nat.beq zHi.length s &&
      checkPLoZip s 0 pLo &&
      checkPHiZip s m splitU pHi &&
      checkZHiZip s m lov16 bdry16 0 pLo (pHi.drop 1) zHi &&
      checkZLoZip s m lov16 bdry16 (pHi.getD m 0) 0 0 pLo pHi zLo (hkzTail130List.drop 1) &&
      checkSuffixAbelFast s 0  c0  l0  h0  pLo pHi zLo zHi a0  b0  n0  &&
      checkSuffixAbelFast s 16 c16 l16 h16 pLo pHi zLo zHi a16 b16 n16 &&
      checkSuffixAbelFast s 24 c24 l24 h24 pLo pHi zLo zHi a24 b24 n24 &&
      checkSuffixAbelFast s 32 c32 l32 h32 pLo pHi zLo zHi a32 b32 n32 &&
      checkSuffixAbelFast s 44 c44 l44 h44 pLo pHi zLo zHi a44 b44 n44 &&
      Nat.ble (w6EnumCyFn s (DW5Caps.mk n0 n16 n24 n32 n44).toFn) cap = true) :
    ∃ caps : DW5Caps, DW5LogBoundsCap s 1 z lgsR caps ∧ w6EnumCyFn s caps.toFn ≤ cap := by
  dsimp only at hchk
  simp only [Bool.and_eq_true, and_assoc] at hchk
  obtain ⟨hpLoLen_b, hzLoLen_b, hzHiLen_b, hPLo, hPHi, hZHi, hZLo, hS0, hS16, hS24, hS32, hS44, hCy_b⟩ := hchk
  have hpLoLen : pLo.length = s + 1 := Nat.eq_of_beq_eq_true hpLoLen_b
  have hzLoLen : zLo.length = s := Nat.eq_of_beq_eq_true hzLoLen_b
  have hzHiLen : zHi.length = s := Nat.eq_of_beq_eq_true hzHiLen_b
  have hCy : w6EnumCyFn s (DW5Caps.mk n0 n16 n24 n32 n44).toFn ≤ cap := Nat.le_of_ble_eq_true hCy_b
  have hpLo : ∀ r ≤ s, (pLo.getD r 0 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 r, z j := by
    intro r hr
    have h1 := checkPLoZip_sound 0 pLo hPLo r (by omega)
    simp only [Nat.zero_add] at h1
    exact (div_le_div_of_nonneg_right (by exact_mod_cast h1) d16_pos_r.le).trans (prefLo16Of_le_an hyp hr)
  have hpHi := checkPHiZip_sound hyp hPHi
  have hzHi : ∀ u < s, z u ≤ (zHi.getD u 0 : ℝ) / (D16 : ℝ) := by
    have h := checkZHiZip_sound hyp 0 pLo (pHi.drop 1) zHi (by omega)
      (fun k hk => by simpa using hpLo k (by omega))
      (fun k hk => by rw [list_getD_drop]; simpa [show 1 + k = k + 1 by omega] using hpHi (k + 1) (by omega))
      hZHi
    intro u hu; simpa using h u (by omega)
  have hzLo : ∀ u < s, (zLo.getD u 0 : ℝ) / (D16 : ℝ) ≤ z u := by
    have h := checkZLoZip_sound hyp hsm130 (hpHi m (le_of_lt hyp.hm_lt)) 0 0 pLo pHi zLo (hkzTail130List.drop 1)
      (by omega) (fun h0 => by omega)
      (fun k hk => by simpa using hpLo k (by omega))
      (fun k hk => by simpa using hpHi k (by omega))
      (fun k _ _ => by simp)
      hZLo
    intro u hu; simpa using h u (by omega)
  exact ⟨DW5Caps.mk n0 n16 n24 n32 n44,
    ⟨checkSuffixAbelFast_sound hyp hlgsHi hpLo hpHi hzLo hzHi hS0,
     checkSuffixAbelFast_sound hyp hlgsHi hpLo hpHi hzLo hzHi hS16,
     checkSuffixAbelFast_sound hyp hlgsHi hpLo hpHi hzLo hzHi hS24,
     checkSuffixAbelFast_sound hyp hlgsHi hpLo hpHi hzLo hzHi hS32,
     checkSuffixAbelFast_sound hyp hlgsHi hpLo hpHi hzLo hzHi hS44⟩,
    hCy⟩

theorem w14_dp_top_analytic_unif_gs {s m cInt lnCLo lnCHi N_cap cap : Nat}
    {pLo pHi zLo zHi a0 b0 : List Int} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 s m LN_BDRY34_Q24 LN_LOVASZ_Q24 EPS_DUAL_W14_Q24 0 0 ((gsIterUQ24 s 130 25).getD m 0 : Int) z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 s + EPS_TOP_172 : Nat) : ℝ) / (D24 : ℝ))
    (hsm130 : s - m ≤ 130)
    (hchk :
      let lov16 := q24ToQ16Ceil LN_LOVASZ_Q24
      let bdry16 := q24ToQ16Ceil LN_BDRY34_Q24
      Nat.beq pLo.length (s + 1) &&
      Nat.beq zLo.length s &&
      Nat.beq zHi.length s &&
      checkPLoZip s 0 pLo &&
      checkPHiZip s m ((gsIterUQ24Raw s 130 25).getD m 0 : Int) pHi &&
      checkZHiZip s m lov16 bdry16 0 pLo (pHi.drop 1) zHi &&
      checkZLoZip s m lov16 bdry16 (pHi.getD m 0) 0 0 pLo pHi zLo (hkzTail130List.drop 1) &&
      checkSuffixAbelFast s 0 cInt lnCLo lnCHi pLo pHi zLo zHi a0 b0 N_cap &&
      Nat.ble (w6EnumCyFn s (DW5Caps.unif N_cap).toFn) cap = true) :
    ∃ caps : DW5Caps, DW5LogBoundsCap s 1 z lgsR caps ∧ w6EnumCyFn s caps.toFn ≤ cap := by
  rw [gsIterUQ24_eq_raw] at hyp
  exact w14_dp_top_analytic_unif hyp hlgsHi hsm130 hchk

theorem w14_dp_top_analytic_dw5_gs
    {s m c0 l0 h0 n0 c16 l16 h16 n16 c24 l24 h24 n24 c32 l32 h32 n32 c44 l44 h44 n44 cap : Nat}
    {pLo pHi zLo zHi a0 b0 a16 b16 a24 b24 a32 b32 a44 b44 : List Int} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 s m LN_BDRY34_Q24 LN_LOVASZ_Q24 EPS_DUAL_W14_Q24 0 0 ((gsIterUQ24 s 130 25).getD m 0 : Int) z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 s + EPS_TOP_172 : Nat) : ℝ) / (D24 : ℝ))
    (hsm130 : s - m ≤ 130)
    (hchk :
      let lov16 := q24ToQ16Ceil LN_LOVASZ_Q24
      let bdry16 := q24ToQ16Ceil LN_BDRY34_Q24
      Nat.beq pLo.length (s + 1) &&
      Nat.beq zLo.length s &&
      Nat.beq zHi.length s &&
      checkPLoZip s 0 pLo &&
      checkPHiZip s m ((gsIterUQ24Raw s 130 25).getD m 0 : Int) pHi &&
      checkZHiZip s m lov16 bdry16 0 pLo (pHi.drop 1) zHi &&
      checkZLoZip s m lov16 bdry16 (pHi.getD m 0) 0 0 pLo pHi zLo (hkzTail130List.drop 1) &&
      checkSuffixAbelFast s 0  c0  l0  h0  pLo pHi zLo zHi a0  b0  n0  &&
      checkSuffixAbelFast s 16 c16 l16 h16 pLo pHi zLo zHi a16 b16 n16 &&
      checkSuffixAbelFast s 24 c24 l24 h24 pLo pHi zLo zHi a24 b24 n24 &&
      checkSuffixAbelFast s 32 c32 l32 h32 pLo pHi zLo zHi a32 b32 n32 &&
      checkSuffixAbelFast s 44 c44 l44 h44 pLo pHi zLo zHi a44 b44 n44 &&
      Nat.ble (w6EnumCyFn s (DW5Caps.mk n0 n16 n24 n32 n44).toFn) cap = true) :
    ∃ caps : DW5Caps, DW5LogBoundsCap s 1 z lgsR caps ∧ w6EnumCyFn s caps.toFn ≤ cap := by
  rw [gsIterUQ24_eq_raw] at hyp
  exact w14_dp_top_analytic_dw5 hyp hlgsHi hsm130 hchk

theorem w14_dp_top_analytic_unif_gs3 {s m splitU3 cInt lnCLo lnCHi N_cap cap : Nat}
    {pLo pHi zLo zHi a0 b0 : List Int} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 s m LN_BDRY34_Q24 LN_LOVASZ_Q24 EPS_DUAL_W14_Q24 0 0 ((gsIterUQ24 s 130 25).getD m 0 : Int) z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 s + EPS_TOP_172 : Nat) : ℝ) / (D24 : ℝ))
    (hsm130 : s - m ≤ 130)
    (hchk :
      let lov16 := q24ToQ16Ceil LN_LOVASZ_Q24
      let bdry16 := q24ToQ16Ceil LN_BDRY34_Q24
      gsSplitU3Check s 130 m splitU3 &&
      Nat.beq pLo.length (s + 1) &&
      Nat.beq zLo.length s &&
      Nat.beq zHi.length s &&
      checkPLoZip s 0 pLo &&
      checkPHiZip s m (splitU3 : Int) pHi &&
      checkZHiZip s m lov16 bdry16 0 pLo (pHi.drop 1) zHi &&
      checkZLoZip s m lov16 bdry16 (pHi.getD m 0) 0 0 pLo pHi zLo (hkzTail130List.drop 1) &&
      checkSuffixAbelFast s 0 cInt lnCLo lnCHi pLo pHi zLo zHi a0 b0 N_cap &&
      Nat.ble (w6EnumCyFn s (DW5Caps.unif N_cap).toFn) cap = true) :
    ∃ caps : DW5Caps, DW5LogBoundsCap s 1 z lgsR caps ∧ w6EnumCyFn s caps.toFn ≤ cap := by
  dsimp only at hchk
  have hgs : gsSplitU3Check s 130 m splitU3 = true := by
    revert hchk; cases gsSplitU3Check s 130 m splitU3 <;> intro hc <;> simp_all
  have hrest :
      (Nat.beq pLo.length (s + 1) &&
      Nat.beq zLo.length s &&
      Nat.beq zHi.length s &&
      checkPLoZip s 0 pLo &&
      checkPHiZip s m (splitU3 : Int) pHi &&
      checkZHiZip s m (q24ToQ16Ceil LN_LOVASZ_Q24) (q24ToQ16Ceil LN_BDRY34_Q24) 0 pLo (pHi.drop 1) zHi &&
      checkZLoZip s m (q24ToQ16Ceil LN_LOVASZ_Q24) (q24ToQ16Ceil LN_BDRY34_Q24) (pHi.getD m 0) 0 0 pLo pHi zLo (hkzTail130List.drop 1) &&
      checkSuffixAbelFast s 0 cInt lnCLo lnCHi pLo pHi zLo zHi a0 b0 N_cap &&
      Nat.ble (w6EnumCyFn s (DW5Caps.unif N_cap).toFn) cap) = true := by
    rw [hgs] at hchk; exact hchk
  have hle : ((gsIterUQ24 s 130 25).getD m 0 : Int) ≤ (splitU3 : Int) := by
    exact_mod_cast gsSplitU3Check_sound (T := 25) (by decide) hgs
  exact w14_dp_top_analytic_unif (hyp_weaken_splitU hyp hle) hlgsHi hsm130 hrest

theorem w14_dp_top_analytic_dw5_gs3
    {s m splitU3 c0 l0 h0 n0 c16 l16 h16 n16 c24 l24 h24 n24 c32 l32 h32 n32 c44 l44 h44 n44 cap : Nat}
    {pLo pHi zLo zHi a0 b0 a16 b16 a24 b24 a32 b32 a44 b44 : List Int} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 s m LN_BDRY34_Q24 LN_LOVASZ_Q24 EPS_DUAL_W14_Q24 0 0 ((gsIterUQ24 s 130 25).getD m 0 : Int) z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 s + EPS_TOP_172 : Nat) : ℝ) / (D24 : ℝ))
    (hsm130 : s - m ≤ 130)
    (hchk :
      let lov16 := q24ToQ16Ceil LN_LOVASZ_Q24
      let bdry16 := q24ToQ16Ceil LN_BDRY34_Q24
      gsSplitU3Check s 130 m splitU3 &&
      Nat.beq pLo.length (s + 1) &&
      Nat.beq zLo.length s &&
      Nat.beq zHi.length s &&
      checkPLoZip s 0 pLo &&
      checkPHiZip s m (splitU3 : Int) pHi &&
      checkZHiZip s m lov16 bdry16 0 pLo (pHi.drop 1) zHi &&
      checkZLoZip s m lov16 bdry16 (pHi.getD m 0) 0 0 pLo pHi zLo (hkzTail130List.drop 1) &&
      checkSuffixAbelFast s 0  c0  l0  h0  pLo pHi zLo zHi a0  b0  n0  &&
      checkSuffixAbelFast s 16 c16 l16 h16 pLo pHi zLo zHi a16 b16 n16 &&
      checkSuffixAbelFast s 24 c24 l24 h24 pLo pHi zLo zHi a24 b24 n24 &&
      checkSuffixAbelFast s 32 c32 l32 h32 pLo pHi zLo zHi a32 b32 n32 &&
      checkSuffixAbelFast s 44 c44 l44 h44 pLo pHi zLo zHi a44 b44 n44 &&
      Nat.ble (w6EnumCyFn s (DW5Caps.mk n0 n16 n24 n32 n44).toFn) cap = true) :
    ∃ caps : DW5Caps, DW5LogBoundsCap s 1 z lgsR caps ∧ w6EnumCyFn s caps.toFn ≤ cap := by
  dsimp only at hchk
  have hgs : gsSplitU3Check s 130 m splitU3 = true := by
    revert hchk; cases gsSplitU3Check s 130 m splitU3 <;> intro hc <;> simp_all
  have hrest :
      (Nat.beq pLo.length (s + 1) &&
      Nat.beq zLo.length s &&
      Nat.beq zHi.length s &&
      checkPLoZip s 0 pLo &&
      checkPHiZip s m (splitU3 : Int) pHi &&
      checkZHiZip s m (q24ToQ16Ceil LN_LOVASZ_Q24) (q24ToQ16Ceil LN_BDRY34_Q24) 0 pLo (pHi.drop 1) zHi &&
      checkZLoZip s m (q24ToQ16Ceil LN_LOVASZ_Q24) (q24ToQ16Ceil LN_BDRY34_Q24) (pHi.getD m 0) 0 0 pLo pHi zLo (hkzTail130List.drop 1) &&
      checkSuffixAbelFast s 0  c0  l0  h0  pLo pHi zLo zHi a0  b0  n0  &&
      checkSuffixAbelFast s 16 c16 l16 h16 pLo pHi zLo zHi a16 b16 n16 &&
      checkSuffixAbelFast s 24 c24 l24 h24 pLo pHi zLo zHi a24 b24 n24 &&
      checkSuffixAbelFast s 32 c32 l32 h32 pLo pHi zLo zHi a32 b32 n32 &&
      checkSuffixAbelFast s 44 c44 l44 h44 pLo pHi zLo zHi a44 b44 n44 &&
      Nat.ble (w6EnumCyFn s (DW5Caps.mk n0 n16 n24 n32 n44).toFn) cap) = true := by
    rw [hgs] at hchk; exact hchk
  have hle : ((gsIterUQ24 s 130 25).getD m 0 : Int) ≤ (splitU3 : Int) := by
    exact_mod_cast gsSplitU3Check_sound (T := 25) (by decide) hgs
  exact w14_dp_top_analytic_dw5 (hyp_weaken_splitU hyp hle) hlgsHi hsm130 hrest


end HermiteSVP.W14.DPTopAnalytic
