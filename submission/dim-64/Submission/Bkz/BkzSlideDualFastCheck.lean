import Submission.Bkz.BkzSlideDualBridge

/-!
# Fast Kernel Verifier for `SlideDualCert` (`checkSlideDualCertFast`)

Drop-in kernel-accelerated verifier for `SlideDualCert` (zero changes to `BkzSlideDualBridge.lean`
or `BkzW3Coroutine*`):
1. `lnGbCENat96Fast`: balanced `Nat.ble` binary search tree replacing unary `Nat` matching
   (proven identical to `lnGbCENat96` for all `d ≤ 96`).
2. `splitUnitCheckFast`: branch-free 5-region split telescoping verifier using direct
   `Nat.add`/`Nat.sub`/`Nat.mul` + `match Bool` + `O(1)` closed-form `loopEmpty` for empty dual lists.
3. `checkSlideDualCertFast`: skips unused `hi` box checks when `alphaNum = 0` and uses `O(1)`
   LLL+trim closed-form bounds when `hiD = []`, `hiP0 = 0`, `hiPb = 0`, `hiT0 = 0` (or `loD = []`,
   `loP0 = 0`, `loPb = 0`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

namespace HermiteSVP.Bkz.SlideDualFastCheck

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.Bkz.SlideDualBridge

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl

/-! ## Section 1: O(log d) Binary-Tree `lnGbCENat96Fast` & Fast List Helpers -/

def lnGbQ0 (d : Nat) : Nat := (match Nat.ble d 12 with | true => (match Nat.ble d 6 with | true => (match Nat.ble d 3 with | true => (match Nat.ble d 1 with | true => (match Nat.ble d 0 with | true => 0 | false => 0) | false => (match Nat.ble d 2 with | true => 2455038 | false => 4479640)) | false => (match Nat.ble d 5 with | true => (match Nat.ble d 4 with | true => 6242825 | false => 7804207) | false => 9204193)) | false => (match Nat.ble d 9 with | true => (match Nat.ble d 8 with | true => (match Nat.ble d 7 with | true => 10476455 | false => 11642078) | false => 12718907) | false => (match Nat.ble d 11 with | true => (match Nat.ble d 10 with | true => 13720184 | false => 14649857) | false => 15527384))) | false => (match Nat.ble d 18 with | true => (match Nat.ble d 15 with | true => (match Nat.ble d 14 with | true => (match Nat.ble d 13 with | true => 16355020 | false => 17138787) | false => 17882889) | false => (match Nat.ble d 17 with | true => (match Nat.ble d 16 with | true => 18591397 | false => 19268054) | false => 19915660)) | false => (match Nat.ble d 21 with | true => (match Nat.ble d 20 with | true => (match Nat.ble d 19 with | true => 20522762 | false => 21117145) | false => 21689163) | false => (match Nat.ble d 23 with | true => (match Nat.ble d 22 with | true => 22241115 | false => 22773458) | false => 23288631))))
def lnGbQ1 (d : Nat) : Nat := (match Nat.ble d 36 with | true => (match Nat.ble d 30 with | true => (match Nat.ble d 27 with | true => (match Nat.ble d 26 with | true => (match Nat.ble d 25 with | true => 23787034 | false => 24270030) | false => 24738779) | false => (match Nat.ble d 29 with | true => (match Nat.ble d 28 with | true => 25194078 | false => 25612432) | false => 26043431)) | false => (match Nat.ble d 33 with | true => (match Nat.ble d 32 with | true => (match Nat.ble d 31 with | true => 26458229 | false => 26864643) | false => 27261246) | false => (match Nat.ble d 35 with | true => (match Nat.ble d 34 with | true => 27648302 | false => 28029881) | false => 28398992))) | false => (match Nat.ble d 42 with | true => (match Nat.ble d 39 with | true => (match Nat.ble d 38 with | true => (match Nat.ble d 37 with | true => 28756440 | false => 29110012) | false => 29454403) | false => (match Nat.ble d 41 with | true => (match Nat.ble d 40 with | true => 29781491 | false => 30139911) | false => 30435114)) | false => (match Nat.ble d 45 with | true => (match Nat.ble d 44 with | true => (match Nat.ble d 43 with | true => 30775316 | false => 31065647) | false => 31390866) | false => (match Nat.ble d 47 with | true => (match Nat.ble d 46 with | true => 31688217 | false => 31968315) | false => 32296760))))
def lnGbQ2 (d : Nat) : Nat := (match Nat.ble d 60 with | true => (match Nat.ble d 54 with | true => (match Nat.ble d 51 with | true => (match Nat.ble d 50 with | true => (match Nat.ble d 49 with | true => 32568478 | false => 32819765) | false => 33100574) | false => (match Nat.ble d 53 with | true => (match Nat.ble d 52 with | true => 33376760 | false => 33648451) | false => 33893710)) | false => (match Nat.ble d 57 with | true => (match Nat.ble d 56 with | true => (match Nat.ble d 55 with | true => 34157243 | false => 34416680) | false => 34672188) | false => (match Nat.ble d 59 with | true => (match Nat.ble d 58 with | true => 34923862 | false => 35151268) | false => 35395910))) | false => (match Nat.ble d 66 with | true => (match Nat.ble d 63 with | true => (match Nat.ble d 62 with | true => (match Nat.ble d 61 with | true => 35637036 | false => 35874725) | false => 36109114) | false => (match Nat.ble d 65 with | true => (match Nat.ble d 64 with | true => 36156294 | false => 36492610) | false => 36718582)) | false => (match Nat.ble d 69 with | true => (match Nat.ble d 68 with | true => (match Nat.ble d 67 with | true => 36923077 | false => 37143343) | false => 37360774) | false => (match Nat.ble d 71 with | true => (match Nat.ble d 70 with | true => 37557635 | false => 37769796) | false => 37979290))))
def lnGbQ3 (d : Nat) : Nat := (match Nat.ble d 84 with | true => (match Nat.ble d 78 with | true => (match Nat.ble d 75 with | true => (match Nat.ble d 74 with | true => (match Nat.ble d 73 with | true => 38186218 | false => 38373681) | false => 38575814) | false => (match Nat.ble d 77 with | true => (match Nat.ble d 76 with | true => 38775557 | false => 38972950) | false => 39168032)) | false => (match Nat.ble d 81 with | true => (match Nat.ble d 80 with | true => (match Nat.ble d 79 with | true => 39360887 | false => 39551536) | false => 39646069) | false => (match Nat.ble d 83 with | true => (match Nat.ble d 82 with | true => 39833523 | false => 40018920) | false => 40187083))) | false => (match Nat.ble d 90 with | true => (match Nat.ble d 87 with | true => (match Nat.ble d 86 with | true => (match Nat.ble d 85 with | true => 40368636 | false => 40548230) | false => 40711197) | false => (match Nat.ble d 89 with | true => (match Nat.ble d 88 with | true => 40887195 | false => 41075789) | false => 41248024)) | false => (match Nat.ble d 93 with | true => (match Nat.ble d 92 with | true => (match Nat.ble d 91 with | true => 41432628 | false => 41573262) | false => 41740491) | false => (match Nat.ble d 95 with | true => (match Nat.ble d 94 with | true => 41906055 | false => 42083611) | false => 42218915))))

def lnGbCENat96Fast (d : Nat) : Nat :=
  match Nat.ble d 48 with
  | true => match Nat.ble d 24 with | true => lnGbQ0 d | false => lnGbQ1 d
  | false => match Nat.ble d 96 with
    | true => match Nat.ble d 72 with | true => lnGbQ2 d | false => lnGbQ3 d
    | false => 0

private theorem lnGbCENat96Fast_all :
    (List.range 97).all (fun d => Nat.beq (lnGbCENat96Fast d) (lnGbCENat96 d)) = true := by
  decide

theorem lnGbCENat96Fast_eq {d : Nat} (hd : d ≤ 96) :
    lnGbCENat96Fast d = lnGbCENat96 d := by
  have h := List.all_eq_true.mp lnGbCENat96Fast_all d (List.mem_range.mpr (by omega))
  exact Nat.eq_of_beq_eq_true h

def sumLeftFast (β₁ : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, u) :: rest =>
      match Nat.ble i β₁ with
      | true => Nat.add u (sumLeftFast β₁ rest)
      | false => sumLeftFast β₁ rest

def sumRightFast (β₁ s : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, u) :: rest =>
      match Nat.blt β₁ i with
      | true =>
        match Nat.blt i s with
        | true => Nat.add u (sumRightFast β₁ s rest)
        | false => sumRightFast β₁ s rest
      | false => sumRightFast β₁ s rest

def isSortedBoundFast (lo s : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (i, _) :: rest =>
      match Nat.ble lo i with
      | true =>
        match Nat.blt i s with
        | true => isSortedBoundFast (Nat.add i 1) s rest
        | false => false
      | false => false

def rhsDualSlideFast (β₁ slackNat : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, u) :: rest =>
      let L := match Nat.ble i β₁ with | true => i | false => Nat.sub (Nat.add i 1) β₁
      Nat.add (Nat.mul (Nat.mul u L) (Nat.add (lnGbCENat96Fast L) slackNat))
        (rhsDualSlideFast β₁ slackNat rest)

private theorem sumLeftFast_eq (β₁ : Nat) :
    ∀ mD, sumLeftFast β₁ mD = sumLeftD β₁ mD
  | [] => rfl
  | (i, u) :: rest => by
      simp only [sumLeftFast, sumLeftD, sumLeftFast_eq β₁ rest, nat_add_eq]
      cases Nat.ble i β₁ <;> simp

private theorem sumRightFast_eq (β₁ s : Nat) :
    ∀ mD, sumRightFast β₁ s mD = sumRightD β₁ s mD
  | [] => rfl
  | (i, u) :: rest => by
      simp only [sumRightFast, sumRightD, sumRightFast_eq β₁ s rest, nat_add_eq]
      cases Nat.blt β₁ i <;> cases Nat.blt i s <;> simp

private theorem isSortedBoundFast_isSortedFrom :
    ∀ (lo s : Nat) (mD : List (Nat × Nat)),
      isSortedBoundFast lo s mD = true → isSortedFrom lo mD = true
  | _, _, [], _ => rfl
  | lo, s, (i, _) :: rest, h => by
      unfold isSortedBoundFast at h
      cases hlo : Nat.ble lo i with
      | false => simp [hlo] at h
      | true =>
        cases hs : Nat.blt i s with
        | false => simp [hlo, hs] at h
        | true =>
          simp only [hlo, hs, nat_add_eq] at h
          unfold isSortedFrom
          simp [hlo, isSortedBoundFast_isSortedFrom (i + 1) s rest h]

private theorem isSortedBoundFast_allLtS :
    ∀ (lo s : Nat) (mD : List (Nat × Nat)),
      isSortedBoundFast lo s mD = true → isValidSlideD.allLtS s mD = true
  | _, _, [], _ => rfl
  | lo, s, (i, _) :: rest, h => by
      unfold isSortedBoundFast at h
      cases hlo : Nat.ble lo i with
      | false => simp [hlo] at h
      | true =>
        cases hs : Nat.blt i s with
        | false => simp [hlo, hs] at h
        | true =>
          simp only [hlo, hs, nat_add_eq] at h
          unfold isValidSlideD.allLtS
          simp [hs, isSortedBoundFast_allLtS (i + 1) s rest h]

private theorem isSortedBoundFast_isValid (s : Nat) :
    ∀ mD, isSortedBoundFast 2 s mD = true → isValidSlideD s mD = true
  | [], _ => rfl
  | (i, u) :: rest, h => by
      unfold isSortedBoundFast at h
      cases h2 : Nat.ble 2 i with
      | false => simp [h2] at h
      | true =>
        cases hs : Nat.blt i s with
        | false => simp [h2, hs] at h
        | true =>
          simp only [h2, hs, nat_add_eq] at h
          unfold isValidSlideD
          simp [h2, hs, isSortedBoundFast_isSortedFrom (i + 1) s rest h,
            isSortedBoundFast_allLtS (i + 1) s rest h]

private theorem rhsDualSlideFast_eq {s β₁ : Nat} (slackNat : Nat)
    (hβ96 : β₁ ≤ 96) (hs : s ≤ 2 * β₁) :
    ∀ (lo : Nat) (mD : List (Nat × Nat)),
      isSortedBoundFast lo s mD = true →
      rhsDualSlideFast β₁ slackNat mD = rhsDualSlide β₁ slackNat mD
  | _, [], _ => rfl
  | lo, (i, u) :: rest, h => by
      unfold isSortedBoundFast at h
      cases hlo : Nat.ble lo i with
      | false => simp [hlo] at h
      | true =>
        cases his : Nat.blt i s with
        | false => simp [hlo, his] at h
        | true =>
          simp only [hlo, his, nat_add_eq] at h
          have hi_lt : i < s := Nat.le_of_ble_eq_true his
          have ih := rhsDualSlideFast_eq slackNat hβ96 hs (i + 1) rest h
          unfold rhsDualSlideFast rhsDualSlide
          rw [ih]
          simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
          cases hle : Nat.ble i β₁ with
          | true =>
            have hi_le : i ≤ β₁ := Nat.le_of_ble_eq_true hle
            have hL : lnGbCENat96Fast i = lnGbCENat96 i := lnGbCENat96Fast_eq (by omega)
            simp [hL]
          | false =>
            have hL : lnGbCENat96Fast (i + 1 - β₁) = lnGbCENat96 (i + 1 - β₁) :=
              lnGbCENat96Fast_eq (by omega)
            simp [hL]

/-! ## Section 2: O(1) `loopEmpty` & Branch-Free Split Loops (`loopLF`, `loopRF`) -/

def unitWS (isPos : Bool) (t : Nat) : WeightSpec :=
  match isPos with
  | true => .unitPos t
  | false => .unitNeg t

def arithSum (rem qCur inc : Nat) : Nat :=
  Nat.add (Nat.mul rem qCur) (Nat.mul (Nat.div (Nat.mul rem (Nat.sub rem 1)) 2) inc)

private theorem arithSum_zero (qCur inc : Nat) : arithSum 0 qCur inc = 0 := by simp [arithSum, nat_div_eq]

private theorem arithSum_succ (rem qCur inc : Nat) :
    arithSum (rem + 1) qCur inc = qCur + arithSum rem (qCur + inc) inc := by
  unfold arithSum
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq]
  have htri : (rem + 1) * rem / 2 = rem + rem * (rem - 1) / 2 := by
    cases rem with
    | zero => rfl
    | succ m =>
      have h1 : (m + 2) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by ring
      rw [h1, show m + 1 - 1 = m by omega, Nat.mul_add_div (by omega)]
  have hsub : rem + 1 - 1 = rem := by omega
  rw [hsub, htri]
  ring

def loopEmpty (inc D t : Nat) (isPos : Bool) (rem j qCur sumQ : Nat) :
    Option (Nat × Nat × Nat × List (Nat × Nat)) :=
  match Nat.ble j t with
  | true =>
    match Nat.blt t (Nat.add j rem) with
    | true =>
      let k0 := Nat.sub t j
      let rem2 := Nat.sub (Nat.sub rem 1) k0
      let qAtT := Nat.add qCur (Nat.mul k0 inc)
      let sumAtT := Nat.add sumQ (arithSum k0 qCur inc)
      let sumAfter := Nat.add sumAtT qAtT
      let qInc := Nat.add qAtT inc
      match isPos with
      | true =>
        let qAfter := Nat.add qInc D
        some (Nat.add qAfter (Nat.mul rem2 inc), 0, Nat.add sumAfter (arithSum rem2 qAfter inc), [])
      | false =>
        match Nat.ble D qInc with
        | true =>
          let qAfter := Nat.sub qInc D
          some (Nat.add qAfter (Nat.mul rem2 inc), 0, Nat.add sumAfter (arithSum rem2 qAfter inc), [])
        | false => none
    | false =>
      some (Nat.add qCur (Nat.mul rem inc), 0, Nat.add sumQ (arithSum rem qCur inc), [])
  | false =>
    some (Nat.add qCur (Nat.mul rem inc), 0, Nat.add sumQ (arithSum rem qCur inc), [])

def loopLF (vP0 D t : Nat) (isPos : Bool) :
    Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → Option (Nat × Nat × Nat × List (Nat × Nat))
  | 0, _, qCur, winL, sumQ, curD => some (qCur, winL, sumQ, curD)
  | Nat.succ rem, j, qCur, winL, sumQ, curD =>
      match curD with
      | [] =>
        match Nat.beq winL 0 with
        | true => loopEmpty vP0 D t isPos (Nat.succ rem) j qCur sumQ
        | false =>
          let qA := match isPos with
            | true => match Nat.beq j t with | true => Nat.add (Nat.add qCur vP0) D | false => Nat.add qCur vP0
            | false => Nat.add qCur vP0
          let subW := match isPos with
            | false => match Nat.beq j t with | true => D | false => 0
            | true => 0
          let s1 := Nat.add subW winL
          match Nat.ble s1 qA with
          | true => loopLF vP0 D t isPos rem (Nat.add j 1) (Nat.sub qA s1) winL (Nat.add sumQ qCur) []
          | false => none
      | (i, u) :: rest =>
        let qA := match isPos with
          | true => match Nat.beq j t with | true => Nat.add (Nat.add qCur vP0) D | false => Nat.add qCur vP0
          | false => Nat.add qCur vP0
        let subW := match isPos with
          | false => match Nat.beq j t with | true => D | false => 0
          | true => 0
        match Nat.beq i j with
        | true =>
          match Nat.ble u winL with
          | true =>
            let winL1 := Nat.sub winL u
            let q1 := Nat.add qA (Nat.mul (Nat.sub j 1) u)
            let s1 := Nat.add subW winL1
            match Nat.ble s1 q1 with
            | true => loopLF vP0 D t isPos rem (Nat.add j 1) (Nat.sub q1 s1) winL1 (Nat.add sumQ qCur) rest
            | false => none
          | false => none
        | false =>
          let s1 := Nat.add subW winL
          match Nat.ble s1 qA with
          | true => loopLF vP0 D t isPos rem (Nat.add j 1) (Nat.sub qA s1) winL (Nat.add sumQ qCur) ((i, u) :: rest)
          | false => none

def loopRF (β₁ vPb D t : Nat) (isPos : Bool) :
    Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → Option (Nat × Nat × Nat × List (Nat × Nat))
  | 0, _, qCur, winR, sumQ, curD => some (qCur, winR, sumQ, curD)
  | Nat.succ rem, j, qCur, winR, sumQ, curD =>
      match curD with
      | [] =>
        match Nat.beq winR 0 with
        | true => loopEmpty vPb D t isPos (Nat.succ rem) j qCur sumQ
        | false =>
          let qA := match isPos with
            | true => match Nat.beq j t with | true => Nat.add (Nat.add qCur vPb) D | false => Nat.add qCur vPb
            | false => Nat.add qCur vPb
          let subW := match isPos with
            | false => match Nat.beq j t with | true => D | false => 0
            | true => 0
          let s1 := Nat.add subW winR
          match Nat.ble s1 qA with
          | true => loopRF β₁ vPb D t isPos rem (Nat.add j 1) (Nat.sub qA s1) winR (Nat.add sumQ qCur) []
          | false => none
      | (i, u) :: rest =>
        let qA := match isPos with
          | true => match Nat.beq j t with | true => Nat.add (Nat.add qCur vPb) D | false => Nat.add qCur vPb
          | false => Nat.add qCur vPb
        let subW := match isPos with
          | false => match Nat.beq j t with | true => D | false => 0
          | true => 0
        match Nat.beq i j with
        | true =>
          match Nat.ble u winR with
          | true =>
            let winR1 := Nat.sub winR u
            let q1 := Nat.add qA (Nat.mul (Nat.sub j β₁) u)
            let s1 := Nat.add subW winR1
            match Nat.ble s1 q1 with
            | true => loopRF β₁ vPb D t isPos rem (Nat.add j 1) (Nat.sub q1 s1) winR1 (Nat.add sumQ qCur) rest
            | false => none
          | false => none
        | false =>
          let s1 := Nat.add subW winR
          match Nat.ble s1 qA with
          | true => loopRF β₁ vPb D t isPos rem (Nat.add j 1) (Nat.sub qA s1) winR (Nat.add sumQ qCur) ((i, u) :: rest)
          | false => none

/-! ### Exact Step & Continuation Lemmas for `slideTeleLoop` -/

private lemma ble_true {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h
private lemma ble_false {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hc : Nat.ble a b
  · rfl
  · have := Nat.le_of_ble_eq_true hc; omega
private lemma blt_true {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  Nat.ble_eq_true_of_le h
private lemma blt_false {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hc : Nat.blt a b
  · rfl
  · have : a < b := Nat.le_of_ble_eq_true hc; omega
private lemma beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hc) h

private theorem slideTeleLoop_L_step (s β₁ stop Lb D vP0 vPb t : Nat) (isPos : Bool)
    (rem j qCur winL winR sumQ : Nat) (curD : List (Nat × Nat))
    (uj : Nat) (curD1 : List (Nat × Nat)) (hpop : popAt j curD = (uj, curD1))
    (hj2 : 2 ≤ j) (hjB : j < β₁ - 1) :
    let wP := match isPos with | true => (match Nat.beq j t with | true => D | false => 0) | false => 0
    let wN := match isPos with | false => (match Nat.beq j t with | true => D | false => 0) | true => 0
    slideTeleLoop s β₁ stop Lb D vP0 vPb (rem + 1) j (unitWS isPos t) qCur winL winR sumQ curD =
      if Nat.ble uj winL then
        let winL1 := winL - uj
        let q1 := qCur + vP0 + wP + (j - 1) * uj
        let s1 := wN + winL1
        if Nat.ble s1 q1 then
          slideTeleLoop s β₁ stop Lb D vP0 vPb rem (j + 1) (unitWS isPos t) (q1 - s1) winL1 winR (sumQ + qCur) curD1
        else none
      else none := by
  have h2 : Nat.ble 2 j = true := ble_true hj2
  have hjβ : Nat.ble j β₁ = true := ble_true (by omega)
  have hneq : Nat.beq j (β₁ - 1) = false := beq_false (by omega)
  have hltβ : Nat.blt j β₁ = true := blt_true (by omega)
  have hgeβ : Nat.ble β₁ j = false := ble_false (by omega)
  cases isPos <;> (
    unfold unitWS; dsimp only []; conv_lhs => unfold slideTeleLoop weightAt
    simp only [h2, hjβ, hneq, hltβ, hgeβ, Bool.false_and, hpop, ↓reduceIte, Bool.false_eq_true]
    cases hjt : Nat.beq j t <;> (
      simp only [hjt, ↓reduceIte, Bool.false_eq_true, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
      cases hu : Nat.ble uj winL with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        have hq : qCur + (D + vP0 + (j - 1) * uj) = qCur + vP0 + D + (j - 1) * uj := by ring
        have hq0 : qCur + (vP0 + (j - 1) * uj) = qCur + vP0 + (j - 1) * uj := by ring
        try rw [hq]
        try rw [hq0]
        try rfl))

private theorem slideTeleLoop_L_const (s β₁ stop Lb D vP0 vPb t : Nat) (isPos : Bool) :
    ∀ (rem rem2 j qCur winR sumQ : Nat),
      2 ≤ j → j + rem ≤ β₁ - 1 → (t < j ∨ j + rem ≤ t) →
      slideTeleLoop s β₁ stop Lb D vP0 vPb (rem + rem2) j (unitWS isPos t) qCur 0 winR sumQ [] =
      slideTeleLoop s β₁ stop Lb D vP0 vPb rem2 (j + rem) (unitWS isPos t)
        (qCur + rem * vP0) 0 winR (sumQ + arithSum rem qCur vP0) []
  | 0, rem2, j, qCur, winR, sumQ, _, _, _ => by
      simp [arithSum_zero]
  | rem + 1, rem2, j, qCur, winR, sumQ, hj2, hjb, hnot => by
      have hneq : Nat.beq j t = false := beq_false (by omega)
      rw [show rem + 1 + rem2 = (rem + rem2) + 1 by omega]
      rw [slideTeleLoop_L_step s β₁ stop Lb D vP0 vPb t isPos (rem + rem2) j qCur 0 winR sumQ [] 0 [] rfl hj2 (by omega)]
      simp only [hneq, Nat.ble_self_eq_true, Nat.sub_zero, Nat.mul_zero, Nat.add_zero, ↓reduceIte]
      have h0le : Nat.ble 0 (qCur + vP0) = true := ble_true (Nat.zero_le _)
      cases isPos <;> (
        simp only [h0le, ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.sub_zero]
        rw [slideTeleLoop_L_const s β₁ stop Lb D vP0 vPb t _ rem rem2 (j + 1) (qCur + vP0) winR (sumQ + qCur)
          (by omega) (by omega) (by omega)]
        rw [arithSum_succ]
        congr 1 <;> ring)

private theorem loopEmpty_L_sound (s β₁ stop Lb D vP0 vPb t : Nat) (isPos : Bool)
    (rem rem2 j qCur winR sumQ q' win' sum' : Nat) (curD' : List (Nat × Nat))
    (hj2 : 2 ≤ j) (hjb : j + rem ≤ β₁ - 1)
    (h : loopEmpty vP0 D t isPos rem j qCur sumQ = some (q', win', sum', curD')) :
    win' = 0 ∧ curD' = [] ∧
    slideTeleLoop s β₁ stop Lb D vP0 vPb (rem + rem2) j (unitWS isPos t) qCur 0 winR sumQ [] =
    slideTeleLoop s β₁ stop Lb D vP0 vPb rem2 (j + rem) (unitWS isPos t) q' 0 winR sum' [] := by
  unfold loopEmpty at h
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at h
  cases hle : Nat.ble j t with
  | false =>
    simp only [hle, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hlt : t < j := by
      by_contra hge; exact absurd (ble_true (by omega : j ≤ t)) (by rw [hle]; decide)
    exact ⟨rfl, rfl, slideTeleLoop_L_const s β₁ stop Lb D vP0 vPb t isPos rem rem2 j qCur winR sumQ hj2 hjb (Or.inl hlt)⟩
  | true =>
    have hjt : j ≤ t := Nat.le_of_ble_eq_true hle
    cases hlt : Nat.blt t (j + rem) with
    | false =>
      simp only [hle, hlt, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      have hge : j + rem ≤ t := by
        by_contra hlt'; exact absurd (blt_true (by omega : t < j + rem)) (by rw [hlt]; decide)
      exact ⟨rfl, rfl, slideTeleLoop_L_const s β₁ stop Lb D vP0 vPb t isPos rem rem2 j qCur winR sumQ hj2 hjb (Or.inr hge)⟩
    | true =>
      have ht_lt : t < j + rem := Nat.le_of_ble_eq_true hlt
      set k0 := t - j
      set remB := rem - 1 - k0
      have hstep1 :
          slideTeleLoop s β₁ stop Lb D vP0 vPb (rem + rem2) j (unitWS isPos t) qCur 0 winR sumQ [] =
          slideTeleLoop s β₁ stop Lb D vP0 vPb ((1 + remB) + rem2) t (unitWS isPos t)
            (qCur + k0 * vP0) 0 winR (sumQ + arithSum k0 qCur vP0) [] := by
        rw [show rem + rem2 = k0 + ((1 + remB) + rem2) by omega]
        simpa [show j + k0 = t by omega] using
          slideTeleLoop_L_const s β₁ stop Lb D vP0 vPb t isPos k0 ((1 + remB) + rem2) j qCur winR sumQ
            hj2 (by omega) (Or.inr (by omega))
      rw [hstep1, show (1 + remB) + rem2 = (remB + rem2) + 1 by omega]
      rw [slideTeleLoop_L_step s β₁ stop Lb D vP0 vPb t isPos (remB + rem2) t
        (qCur + k0 * vP0) 0 winR (sumQ + arithSum k0 qCur vP0) [] 0 [] rfl (by omega) (by omega)]
      have hteq : Nat.beq t t = true := Nat.beq_refl t
      simp only [hteq, Nat.ble_self_eq_true, Nat.sub_zero, Nat.mul_zero, Nat.add_zero, ↓reduceIte]
      cases isPos with
      | true =>
        simp only [hle, hlt, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨rfl, rfl, ?_⟩
        have h0le : Nat.ble 0 (qCur + k0 * vP0 + vP0 + D) = true := ble_true (Nat.zero_le _)
        simp only [h0le, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
        simpa [show t + 1 + remB = j + rem by omega, Nat.add_assoc] using
          slideTeleLoop_L_const s β₁ stop Lb D vP0 vPb t true remB rem2 (t + 1)
            (qCur + k0 * vP0 + vP0 + D) winR (sumQ + arithSum k0 qCur vP0 + (qCur + k0 * vP0))
            (by omega) (by omega) (Or.inl (by omega))
      | false =>
        simp only [hle, hlt] at h
        cases hdle : Nat.ble D (qCur + k0 * vP0 + vP0) with
        | false => simp [hdle] at h
        | true =>
          simp only [hdle, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨rfl, rfl, ?_⟩
          simp only [Nat.add_zero, hdle, ↓reduceIte]
          simpa [show t + 1 + remB = j + rem by omega, Nat.add_assoc] using
            slideTeleLoop_L_const s β₁ stop Lb D vP0 vPb t false remB rem2 (t + 1)
              (qCur + k0 * vP0 + vP0 - D) winR (sumQ + arithSum k0 qCur vP0 + (qCur + k0 * vP0))
              (by omega) (by omega) (Or.inl (by omega))

private theorem loopLF_sound (s β₁ stop Lb D vP0 vPb t : Nat) (isPos : Bool) :
    ∀ (rem rem2 j qCur winL winR sumQ : Nat) (curD : List (Nat × Nat))
      (q' winL' sum' : Nat) (curD' : List (Nat × Nat)),
      2 ≤ j → j + rem ≤ β₁ - 1 →
      loopLF vP0 D t isPos rem j qCur winL sumQ curD = some (q', winL', sum', curD') →
      slideTeleLoop s β₁ stop Lb D vP0 vPb (rem + rem2) j (unitWS isPos t) qCur winL winR sumQ curD =
      slideTeleLoop s β₁ stop Lb D vP0 vPb rem2 (j + rem) (unitWS isPos t) q' winL' winR sum' curD'
  | 0, rem2, j, qCur, winL, winR, sumQ, curD, q', winL', sum', curD', _, _, h => by
      simp only [loopLF, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp
  | rem + 1, rem2, j, qCur, winL, winR, sumQ, curD, q', winL', sum', curD', hj2, hjb, h => by
      unfold loopLF at h
      simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at h
      cases curD with
      | nil =>
        cases hwin : Nat.beq winL 0 with
        | true =>
          have hwin0 : winL = 0 := Nat.eq_of_beq_eq_true hwin
          subst hwin0
          simp only [hwin] at h
          rcases loopEmpty_L_sound s β₁ stop Lb D vP0 vPb t isPos (rem + 1) rem2 j qCur winR sumQ q' winL' sum' curD' hj2 hjb h with ⟨rfl, rfl, heq⟩
          exact heq
        | false =>
          simp only [hwin] at h
          rw [show rem + 1 + rem2 = (rem + rem2) + 1 by omega]
          rw [slideTeleLoop_L_step s β₁ stop Lb D vP0 vPb t isPos (rem + rem2) j qCur winL winR sumQ [] 0 [] rfl hj2 (by omega)]
          simp only [ble_true (Nat.zero_le winL), Nat.sub_zero, Nat.mul_zero, Nat.add_zero, ↓reduceIte]
          cases isPos <;> cases hjt : Nat.beq j t <;> simp only [hjt, Nat.zero_add, Nat.add_zero] at h ⊢
          all_goals (
            split at h
            next hble =>
              try simp only [Nat.zero_add, Nat.add_zero] at hble ⊢
              simp only [hble, ↓reduceIte]
              have ih := loopLF_sound s β₁ stop Lb D vP0 vPb t _ rem rem2 (j + 1) _ winL winR (sumQ + qCur) [] q' winL' sum' curD' (by omega) (by omega) h
              simpa [show j + 1 + rem = j + (rem + 1) by omega] using ih
            next => cases h)
      | cons hd rest =>
        rcases hd with ⟨i, u⟩
        rw [show rem + 1 + rem2 = (rem + rem2) + 1 by omega]
        cases hij : Nat.beq i j with
        | true =>
          have hpop : popAt j ((i, u) :: rest) = (u, rest) := by unfold popAt; simp [hij]
          rw [slideTeleLoop_L_step s β₁ stop Lb D vP0 vPb t isPos (rem + rem2) j qCur winL winR sumQ ((i, u) :: rest) u rest hpop hj2 (by omega)]
          simp only [hij] at h
          cases hu : Nat.ble u winL with
          | false => simp [hu] at h
          | true =>
            simp only [hu, ↓reduceIte] at h ⊢
            cases isPos <;> cases hjt : Nat.beq j t <;> simp only [hjt, Nat.zero_add, Nat.add_zero] at h ⊢
            all_goals (
              split at h
              next hble =>
                try simp only [Nat.zero_add, Nat.add_zero] at hble ⊢
                simp only [hble, ↓reduceIte]
                have ih := loopLF_sound s β₁ stop Lb D vP0 vPb t _ rem rem2 (j + 1) _ (winL - u) winR (sumQ + qCur) rest q' winL' sum' curD' (by omega) (by omega) h
                simpa [show j + 1 + rem = j + (rem + 1) by omega] using ih
              next => cases h)
        | false =>
          have hpop : popAt j ((i, u) :: rest) = (0, (i, u) :: rest) := by unfold popAt; simp [hij]
          rw [slideTeleLoop_L_step s β₁ stop Lb D vP0 vPb t isPos (rem + rem2) j qCur winL winR sumQ ((i, u) :: rest) 0 ((i, u) :: rest) hpop hj2 (by omega)]
          simp only [hij] at h
          simp only [ble_true (Nat.zero_le winL), Nat.sub_zero, Nat.mul_zero, Nat.add_zero, ↓reduceIte]
          cases isPos <;> cases hjt : Nat.beq j t <;> simp only [hjt, Nat.zero_add, Nat.add_zero] at h ⊢
          all_goals (
            split at h
            next hble =>
              try simp only [Nat.zero_add, Nat.add_zero] at hble ⊢
              simp only [hble, ↓reduceIte]
              have ih := loopLF_sound s β₁ stop Lb D vP0 vPb t _ rem rem2 (j + 1) _ winL winR (sumQ + qCur) ((i, u) :: rest) q' winL' sum' curD' (by omega) (by omega) h
              simpa [show j + 1 + rem = j + (rem + 1) by omega] using ih
            next => cases h)

private theorem slideTeleLoop_R_step (s β₁ stop Lb D vP0 vPb vPbStep t : Nat) (isPos : Bool)
    (rem j qCur winL winR sumQ : Nat) (curD : List (Nat × Nat))
    (uj : Nat) (curD1 : List (Nat × Nat)) (hpop : popAt j curD = (uj, curD1))
    (hβ2 : 2 ≤ β₁) (hjgt : β₁ < j)
    (hvPb : vPbStep = (if j < stop then vPb else 0)) :
    let wP := match isPos with | true => (match Nat.beq j t with | true => D | false => 0) | false => 0
    let wN := match isPos with | false => (match Nat.beq j t with | true => D | false => 0) | true => 0
    slideTeleLoop s β₁ stop Lb D vP0 vPb (rem + 1) j (unitWS isPos t) qCur winL winR sumQ curD =
      if Nat.ble uj winR then
        let winR1 := winR - uj
        let q1 := qCur + vPbStep + wP + (j - β₁) * uj
        let s1 := wN + winR1
        if Nat.ble s1 q1 then
          slideTeleLoop s β₁ stop Lb D vP0 vPb rem (j + 1) (unitWS isPos t) (q1 - s1) winL winR1 (sumQ + qCur) curD1
        else none
      else none := by
  have h2 : Nat.ble 2 j = true := ble_true (by omega)
  have hjβ : Nat.ble j β₁ = false := ble_false hjgt
  have hneq : Nat.beq j (β₁ - 1) = false := beq_false (by omega)
  have hgeβ : Nat.ble β₁ j = true := ble_true (by omega)
  have hnegPb : (if (Nat.ble β₁ j && Nat.blt j stop) = true then vPb else 0) = vPbStep := by
    rw [hvPb, hgeβ, Bool.true_and]
    by_cases hst : j < stop
    · rw [blt_true hst]; simp [hst]
    · rw [blt_false (by omega)]; simp [hst]
  cases isPos <;> (
    unfold unitWS; dsimp only []; conv_lhs => unfold slideTeleLoop weightAt
    simp only [h2, hjβ, hneq, hnegPb, hpop, ↓reduceIte, Bool.false_eq_true]
    cases hjt : Nat.beq j t <;> (
      simp only [hjt, ↓reduceIte, Bool.false_eq_true, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
      cases hu : Nat.ble uj winR with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        have hq : qCur + (D + vPbStep + (j - β₁) * uj) = qCur + vPbStep + D + (j - β₁) * uj := by ring
        have hq0 : qCur + (vPbStep + (j - β₁) * uj) = qCur + vPbStep + (j - β₁) * uj := by ring
        try rw [hq]
        try rw [hq0]
        try rfl))

private theorem slideTeleLoop_R_const (s β₁ stop Lb D vP0 vPb vPbArg t : Nat) (isPos : Bool) :
    ∀ (rem rem2 j qCur winL sumQ : Nat),
      2 ≤ β₁ → β₁ < j →
      (∀ r, j ≤ r → r < j + rem → vPbArg = (if r < stop then vPb else 0)) →
      (t < j ∨ j + rem ≤ t) →
      slideTeleLoop s β₁ stop Lb D vP0 vPb (rem + rem2) j (unitWS isPos t) qCur winL 0 sumQ [] =
      slideTeleLoop s β₁ stop Lb D vP0 vPb rem2 (j + rem) (unitWS isPos t)
        (qCur + rem * vPbArg) winL 0 (sumQ + arithSum rem qCur vPbArg) []
  | 0, rem2, j, qCur, winL, sumQ, _, _, _, _ => by simp [arithSum_zero]
  | rem + 1, rem2, j, qCur, winL, sumQ, hβ2, hjgt, hv, hnot => by
      have hneq : Nat.beq j t = false := beq_false (by omega)
      rw [show rem + 1 + rem2 = (rem + rem2) + 1 by omega]
      rw [slideTeleLoop_R_step s β₁ stop Lb D vP0 vPb vPbArg t isPos (rem + rem2) j qCur winL 0 sumQ [] 0 [] rfl hβ2 hjgt (hv j (by omega) (by omega))]
      simp only [hneq, Nat.ble_self_eq_true, Nat.sub_zero, Nat.mul_zero, Nat.add_zero, ↓reduceIte]
      have h0le : Nat.ble 0 (qCur + vPbArg) = true := ble_true (Nat.zero_le _)
      cases isPos <;> (
        simp only [h0le, ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.sub_zero]
        rw [slideTeleLoop_R_const s β₁ stop Lb D vP0 vPb vPbArg t _ rem rem2 (j + 1) (qCur + vPbArg) winL (sumQ + qCur)
          hβ2 (by omega) (fun r h1 h2 => hv r (by omega) (by omega)) (by omega)]
        rw [arithSum_succ]; congr 1 <;> ring)

private theorem loopEmpty_R_sound (s β₁ stop Lb D vP0 vPb vPbArg t : Nat) (isPos : Bool)
    (rem rem2 j qCur winL sumQ q' win' sum' : Nat) (curD' : List (Nat × Nat))
    (hβ2 : 2 ≤ β₁) (hjgt : β₁ < j)
    (hv : ∀ r, j ≤ r → r < j + rem → vPbArg = (if r < stop then vPb else 0))
    (h : loopEmpty vPbArg D t isPos rem j qCur sumQ = some (q', win', sum', curD')) :
    win' = 0 ∧ curD' = [] ∧
    slideTeleLoop s β₁ stop Lb D vP0 vPb (rem + rem2) j (unitWS isPos t) qCur winL 0 sumQ [] =
    slideTeleLoop s β₁ stop Lb D vP0 vPb rem2 (j + rem) (unitWS isPos t) q' winL 0 sum' [] := by
  unfold loopEmpty at h
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at h
  cases hle : Nat.ble j t with
  | false =>
    simp only [hle, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hlt : t < j := by
      by_contra hge; exact absurd (ble_true (by omega : j ≤ t)) (by rw [hle]; decide)
    exact ⟨rfl, rfl, slideTeleLoop_R_const s β₁ stop Lb D vP0 vPb vPbArg t isPos rem rem2 j qCur winL sumQ hβ2 hjgt hv (Or.inl hlt)⟩
  | true =>
    have hjt : j ≤ t := Nat.le_of_ble_eq_true hle
    cases hlt : Nat.blt t (j + rem) with
    | false =>
      simp only [hle, hlt, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      have hge : j + rem ≤ t := by
        by_contra hlt'; exact absurd (blt_true (by omega : t < j + rem)) (by rw [hlt]; decide)
      exact ⟨rfl, rfl, slideTeleLoop_R_const s β₁ stop Lb D vP0 vPb vPbArg t isPos rem rem2 j qCur winL sumQ hβ2 hjgt hv (Or.inr hge)⟩
    | true =>
      have ht_lt : t < j + rem := Nat.le_of_ble_eq_true hlt
      set k0 := t - j
      set remB := rem - 1 - k0
      have hstep1 :
          slideTeleLoop s β₁ stop Lb D vP0 vPb (rem + rem2) j (unitWS isPos t) qCur winL 0 sumQ [] =
          slideTeleLoop s β₁ stop Lb D vP0 vPb ((1 + remB) + rem2) t (unitWS isPos t)
            (qCur + k0 * vPbArg) winL 0 (sumQ + arithSum k0 qCur vPbArg) [] := by
        rw [show rem + rem2 = k0 + ((1 + remB) + rem2) by omega]
        simpa [show j + k0 = t by omega] using
          slideTeleLoop_R_const s β₁ stop Lb D vP0 vPb vPbArg t isPos k0 ((1 + remB) + rem2) j qCur winL sumQ
            hβ2 hjgt (fun r h1 h2 => hv r h1 (by omega)) (Or.inr (by omega))
      rw [hstep1, show (1 + remB) + rem2 = (remB + rem2) + 1 by omega]
      rw [slideTeleLoop_R_step s β₁ stop Lb D vP0 vPb vPbArg t isPos (remB + rem2) t
        (qCur + k0 * vPbArg) winL 0 (sumQ + arithSum k0 qCur vPbArg) [] 0 [] rfl hβ2 (by omega) (hv t (by omega) (by omega))]
      have hteq : Nat.beq t t = true := Nat.beq_refl t
      simp only [hteq, Nat.ble_self_eq_true, Nat.sub_zero, Nat.mul_zero, Nat.add_zero, ↓reduceIte]
      cases isPos with
      | true =>
        simp only [hle, hlt, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨rfl, rfl, ?_⟩
        have h0le : Nat.ble 0 (qCur + k0 * vPbArg + vPbArg + D) = true := ble_true (Nat.zero_le _)
        simp only [h0le, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
        simpa [show t + 1 + remB = j + rem by omega, Nat.add_assoc] using
          slideTeleLoop_R_const s β₁ stop Lb D vP0 vPb vPbArg t true remB rem2 (t + 1)
            (qCur + k0 * vPbArg + vPbArg + D) winL (sumQ + arithSum k0 qCur vPbArg + (qCur + k0 * vPbArg))
            hβ2 (by omega) (fun r h1 h2 => hv r (by omega) (by omega)) (Or.inl (by omega))
      | false =>
        simp only [hle, hlt] at h
        cases hdle : Nat.ble D (qCur + k0 * vPbArg + vPbArg) with
        | false => simp [hdle] at h
        | true =>
          simp only [hdle, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨rfl, rfl, ?_⟩
          simp only [Nat.add_zero, hdle, ↓reduceIte]
          simpa [show t + 1 + remB = j + rem by omega, Nat.add_assoc] using
            slideTeleLoop_R_const s β₁ stop Lb D vP0 vPb vPbArg t false remB rem2 (t + 1)
              (qCur + k0 * vPbArg + vPbArg - D) winL (sumQ + arithSum k0 qCur vPbArg + (qCur + k0 * vPbArg))
              hβ2 (by omega) (fun r h1 h2 => hv r (by omega) (by omega)) (Or.inl (by omega))

private theorem loopRF_sound (s β₁ stop Lb D vP0 vPb vPbArg t : Nat) (isPos : Bool) :
    ∀ (rem rem2 j qCur winL winR sumQ : Nat) (curD : List (Nat × Nat))
      (q' winR' sum' : Nat) (curD' : List (Nat × Nat)),
      2 ≤ β₁ → β₁ < j →
      (∀ r, j ≤ r → r < j + rem → vPbArg = (if r < stop then vPb else 0)) →
      loopRF β₁ vPbArg D t isPos rem j qCur winR sumQ curD = some (q', winR', sum', curD') →
      slideTeleLoop s β₁ stop Lb D vP0 vPb (rem + rem2) j (unitWS isPos t) qCur winL winR sumQ curD =
      slideTeleLoop s β₁ stop Lb D vP0 vPb rem2 (j + rem) (unitWS isPos t) q' winL winR' sum' curD'
  | 0, rem2, j, qCur, winL, winR, sumQ, curD, q', winR', sum', curD', _, _, _, h => by
      simp only [loopRF, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp
  | rem + 1, rem2, j, qCur, winL, winR, sumQ, curD, q', winR', sum', curD', hβ2, hjgt, hv, h => by
      unfold loopRF at h
      simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at h
      cases curD with
      | nil =>
        cases hwin : Nat.beq winR 0 with
        | true =>
          have hwin0 : winR = 0 := Nat.eq_of_beq_eq_true hwin
          subst hwin0
          simp only [hwin] at h
          rcases loopEmpty_R_sound s β₁ stop Lb D vP0 vPb vPbArg t isPos (rem + 1) rem2 j qCur winL sumQ q' winR' sum' curD' hβ2 hjgt hv h with ⟨rfl, rfl, heq⟩
          exact heq
        | false =>
          simp only [hwin] at h
          rw [show rem + 1 + rem2 = (rem + rem2) + 1 by omega]
          rw [slideTeleLoop_R_step s β₁ stop Lb D vP0 vPb vPbArg t isPos (rem + rem2) j qCur winL winR sumQ [] 0 [] rfl hβ2 hjgt (hv j (by omega) (by omega))]
          simp only [ble_true (Nat.zero_le winR), Nat.sub_zero, Nat.mul_zero, Nat.add_zero, ↓reduceIte]
          cases isPos <;> cases hjt : Nat.beq j t <;> simp only [hjt, Nat.zero_add, Nat.add_zero] at h ⊢
          all_goals (
            split at h
            next hble =>
              try simp only [Nat.zero_add, Nat.add_zero] at hble ⊢
              simp only [hble, ↓reduceIte]
              have ih := loopRF_sound s β₁ stop Lb D vP0 vPb vPbArg t _ rem rem2 (j + 1) _ winL winR (sumQ + qCur) [] q' winR' sum' curD' hβ2 (by omega) (fun r h1 h2 => hv r (by omega) (by omega)) h
              simpa [show j + 1 + rem = j + (rem + 1) by omega] using ih
            next => cases h)
      | cons hd rest =>
        rcases hd with ⟨i, u⟩
        rw [show rem + 1 + rem2 = (rem + rem2) + 1 by omega]
        cases hij : Nat.beq i j with
        | true =>
          have hpop : popAt j ((i, u) :: rest) = (u, rest) := by unfold popAt; simp [hij]
          rw [slideTeleLoop_R_step s β₁ stop Lb D vP0 vPb vPbArg t isPos (rem + rem2) j qCur winL winR sumQ ((i, u) :: rest) u rest hpop hβ2 hjgt (hv j (by omega) (by omega))]
          simp only [hij] at h
          cases hu : Nat.ble u winR with
          | false => simp [hu] at h
          | true =>
            simp only [hu, ↓reduceIte] at h ⊢
            cases isPos <;> cases hjt : Nat.beq j t <;> simp only [hjt, Nat.zero_add, Nat.add_zero] at h ⊢
            all_goals (
              split at h
              next hble =>
                try simp only [Nat.zero_add, Nat.add_zero] at hble ⊢
                simp only [hble, ↓reduceIte]
                have ih := loopRF_sound s β₁ stop Lb D vP0 vPb vPbArg t _ rem rem2 (j + 1) _ winL (winR - u) (sumQ + qCur) rest q' winR' sum' curD' hβ2 (by omega) (fun r h1 h2 => hv r (by omega) (by omega)) h
                simpa [show j + 1 + rem = j + (rem + 1) by omega] using ih
              next => cases h)
        | false =>
          have hpop : popAt j ((i, u) :: rest) = (0, (i, u) :: rest) := by unfold popAt; simp [hij]
          rw [slideTeleLoop_R_step s β₁ stop Lb D vP0 vPb vPbArg t isPos (rem + rem2) j qCur winL winR sumQ ((i, u) :: rest) 0 ((i, u) :: rest) hpop hβ2 hjgt (hv j (by omega) (by omega))]
          simp only [hij] at h
          simp only [ble_true (Nat.zero_le winR), Nat.sub_zero, Nat.mul_zero, Nat.add_zero, ↓reduceIte]
          cases isPos <;> cases hjt : Nat.beq j t <;> simp only [hjt, Nat.zero_add, Nat.add_zero] at h ⊢
          all_goals (
            split at h
            next hble =>
              try simp only [Nat.zero_add, Nat.add_zero] at hble ⊢
              simp only [hble, ↓reduceIte]
              have ih := loopRF_sound s β₁ stop Lb D vP0 vPb vPbArg t _ rem rem2 (j + 1) _ winL winR (sumQ + qCur) ((i, u) :: rest) q' winR' sum' curD' hβ2 (by omega) (fun r h1 h2 => hv r (by omega) (by omega)) h
              simpa [show j + 1 + rem = j + (rem + 1) by omega] using ih
            next => cases h)

/-! ## Section 3: `splitUnitCheckFast` & `slideTeleCheckMainFast` -/

def splitUnitLoopFast (s β₁ stop Lb D t : Nat) (isPos : Bool)
    (t0 vP0 vPb : Nat) (mD : List (Nat × Nat)) : Option Nat :=
  let winL0 := sumLeftFast β₁ mD
  let winR0 := sumRightFast β₁ s mD
  let wP1 := match isPos with | true => (match Nat.beq 1 t with | true => D | false => 0) | false => 0
  let wN1 := match isPos with | false => (match Nat.beq 1 t with | true => D | false => 0) | true => 0
  let q1A := Nat.add (Nat.add t0 wP1) vP0
  let s1A := Nat.add wN1 winL0
  match Nat.ble s1A q1A with
  | false => none
  | true =>
    match loopLF vP0 D t isPos (Nat.sub β₁ 3) 2 (Nat.sub q1A s1A) winL0 t0 mD with
    | none => none
    | some (qB, winLB, sumB, curDB) =>
      let jB := Nat.sub β₁ 1
      let posPb := Nat.mul (Nat.sub Lb 1) vPb
      let wPB := match isPos with | true => (match Nat.beq jB t with | true => D | false => 0) | false => 0
      let wNB := match isPos with | false => (match Nat.beq jB t with | true => D | false => 0) | true => 0
      let (uB, curDC) := match curDB with
        | (i, u) :: rest => match Nat.beq i jB with | true => (u, rest) | false => (0, curDB)
        | [] => (0, [])
      match Nat.ble uB winLB with
      | false => none
      | true =>
        let winLC := Nat.sub winLB uB
        let qBA := Nat.add (Nat.add (Nat.add qB wPB) vP0) (Nat.mul (Nat.sub jB 1) uB)
        let sBA := Nat.add (Nat.add wNB posPb) winLC
        match Nat.ble sBA qBA with
        | false => none
        | true =>
          let qC := Nat.sub qBA sBA
          let sumC := Nat.add sumB qB
          let wPC := match isPos with | true => (match Nat.beq β₁ t with | true => D | false => 0) | false => 0
          let wNC := match isPos with | false => (match Nat.beq β₁ t with | true => D | false => 0) | true => 0
          let (uC, curDD) := match curDC with
            | (i, u) :: rest => match Nat.beq i β₁ with | true => (u, rest) | false => (0, curDC)
            | [] => (0, [])
          match Nat.ble uC winLC with
          | false => none
          | true =>
            let qCA := Nat.add (Nat.add (Nat.add qC wPC) vPb) (Nat.mul (Nat.sub β₁ 1) uC)
            let sCA := Nat.add wNC winR0
            match Nat.ble sCA qCA with
            | false => none
            | true =>
              match loopRF β₁ vPb D t isPos (Nat.sub stop (Nat.add β₁ 1)) (Nat.add β₁ 1) (Nat.sub qCA sCA) winR0 (Nat.add sumC qC) curDD with
              | none => none
              | some (qE, winRE, sumE, curDE) =>
                match loopRF β₁ 0 D t isPos (Nat.sub s stop) stop qE winRE sumE curDE with
                | none => none
                | some (_, _, sumF, _) => some sumF

def splitUnitCheckFast (s β₁ stop Lb slackNat D t : Nat) (isPos : Bool)
    (t0 vP0 vPb : Nat) (mD : List (Nat × Nat)) (rhsUB : Nat) : Bool :=
  match isSortedBoundFast 2 s mD with
  | false => false
  | true =>
    match splitUnitLoopFast s β₁ stop Lb D t isPos t0 vP0 vPb mD with
    | none => false
    | some sumQ =>
      let rhsP0 := Nat.mul (Nat.mul vP0 β₁) (Nat.add (lnGbCENat96Fast β₁) slackNat)
      let rhsPb := Nat.mul (Nat.mul vPb Lb) (Nat.add (lnGbCENat96Fast Lb) slackNat)
      let rhsD := rhsDualSlideFast β₁ slackNat mD
      Nat.ble (Nat.add (Nat.add (Nat.add (Nat.mul sumQ 5051776) rhsP0) rhsPb) rhsD) rhsUB

private theorem popAt_one_of_sorted (s : Nat) (mD : List (Nat × Nat))
    (hs : isSortedBoundFast 2 s mD = true) : popAt 1 mD = (0, mD) := by
  cases mD with
  | nil => rfl
  | cons hd rest =>
    rcases hd with ⟨i, u⟩
    unfold isSortedBoundFast at hs
    cases h2 : Nat.ble 2 i with
    | false => simp [h2] at hs
    | true =>
      have hi2 : 2 ≤ i := Nat.le_of_ble_eq_true h2
      unfold popAt; simp [beq_false (by omega : i ≠ 1)]

private theorem popAt_match_eq (j : Nat) (l : List (Nat × Nat)) :
    (match l with
    | (i, u) :: rest => match Nat.beq i j with | true => (u, rest) | false => (0, l)
    | [] => (0, [])) = popAt j l := by
  cases l with
  | nil => rfl
  | cons hd rest => rcases hd with ⟨i, u⟩; unfold popAt; cases hb : Nat.beq i j <;> simp [hb]

private def wpVal (isPos : Bool) (j t D : Nat) : Nat :=
  match isPos with | true => (match Nat.beq j t with | true => D | false => 0) | false => 0
private def wnVal (isPos : Bool) (j t D : Nat) : Nat :=
  match isPos with | false => (match Nat.beq j t with | true => D | false => 0) | true => 0

private theorem splitUnitLoopFast_sound (s β₁ stop Lb D t : Nat) (isPos : Bool)
    (t0 vP0 vPb : Nat) (mD : List (Nat × Nat)) (sumQ : Nat)
    (hβ3 : 3 ≤ β₁) (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁)
    (hstop : stop = (if Nat.ble (2 * β₁ - 1) s then 2 * β₁ - 1 else s))
    (hLb : Lb = stop - (β₁ - 1))
    (hvalid : isSortedBoundFast 2 s mD = true)
    (h : splitUnitLoopFast s β₁ stop Lb D t isPos t0 vP0 vPb mD = some sumQ) :
    slideTeleLoop s β₁ stop Lb D vP0 vPb (s - 1) 1 (unitWS isPos t) t0 (sumLeftD β₁ mD) (sumRightD β₁ s mD) 0 mD = some sumQ := by
  have hstop_lo : β₁ < stop := by
    rw [hstop]; split_ifs with hle <;> omega
  have hstop_hi : stop ≤ s := by
    rw [hstop]
    by_cases hle : 2 * β₁ - 1 ≤ s
    · rw [ble_true hle]; simp [hle]
    · rw [ble_false (by omega)]; simp
  unfold splitUnitLoopFast at h
  rw [sumLeftFast_eq, sumRightFast_eq] at h
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at h
  set r1 := β₁ - 3
  set r2 := stop - (β₁ + 1)
  set r3 := s - stop
  have hs_eq : s - 1 = (r1 + (1 + (1 + (r2 + r3)))) + 1 := by omega
  rw [hs_eq]
  have h1_lt2 : Nat.ble 2 1 = false := rfl
  have h1_neqB : Nat.beq 1 (β₁ - 1) = false := beq_false (by omega)
  have hpop1 := popAt_one_of_sorted s mD hvalid
  split at h
  · cases h
  · rename_i hs1A
    split at h
    · cases h
    · rename_i qB winLB sumB curDB hLF
      have hstep1 :
          slideTeleLoop s β₁ stop Lb D vP0 vPb ((r1 + (1 + (1 + (r2 + r3)))) + 1) 1 (unitWS isPos t) t0 (sumLeftD β₁ mD) (sumRightD β₁ s mD) 0 mD =
          slideTeleLoop s β₁ stop Lb D vP0 vPb (r1 + (1 + (1 + (r2 + r3)))) 2 (unitWS isPos t)
            (t0 + wpVal isPos 1 t D + vP0 -
              (wnVal isPos 1 t D + sumLeftD β₁ mD))
            (sumLeftD β₁ mD) (sumRightD β₁ s mD) t0 mD := by
        cases isPos <;> (
          unfold unitWS wpVal wnVal; dsimp only []; conv_lhs => unfold slideTeleLoop weightAt
          simp only [h1_lt2, h1_neqB, hpop1, ↓reduceIte, Bool.false_eq_true]
          cases h1t : Nat.beq 1 t <;> (
            simp only [h1t, ↓reduceIte, Bool.false_eq_true, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hs1A ⊢
            have hq : t0 + (D + vP0) = t0 + D + vP0 := by ring
            try rw [hq]
            try simp only [Nat.zero_add, Nat.add_zero] at hs1A ⊢
            simp only [hs1A, ↓reduceIte]))
      rw [hstep1]
      have hL1 := loopLF_sound s β₁ stop Lb D vP0 vPb t isPos r1 (1 + (1 + (r2 + r3))) 2 _ (sumLeftD β₁ mD) (sumRightD β₁ s mD) t0 mD qB winLB sumB curDB (by omega) (by omega) hLF
      refine hL1.trans ?_
      rw [show 2 + r1 = β₁ - 1 by omega]
      rw [popAt_match_eq] at h
      cases hpopB : popAt (β₁ - 1) curDB with | mk uB curDC =>
      rw [hpopB] at h
      dsimp only [] at h
      split at h
      · cases h
      · rename_i huB
        split at h
        · cases h
        · rename_i hsBA
          set jB := β₁ - 1
          have hjB_2 : Nat.ble 2 jB = true := ble_true (by omega)
          have hjB_le : Nat.ble jB β₁ = true := ble_true (by omega)
          have hjB_eq : Nat.beq jB (β₁ - 1) = true := Nat.beq_refl jB
          have hjB_lt : Nat.blt jB β₁ = true := blt_true (by omega)
          have hjB_ge : Nat.ble β₁ jB = false := ble_false (by omega)
          set qC := qB + wpVal isPos jB t D + vP0 + (jB - 1) * uB -
            (wnVal isPos jB t D + (Lb - 1) * vPb + (winLB - uB))
          have hstepB :
              slideTeleLoop s β₁ stop Lb D vP0 vPb (1 + (1 + (r2 + r3))) jB (unitWS isPos t) qB winLB (sumRightD β₁ s mD) sumB curDB =
              slideTeleLoop s β₁ stop Lb D vP0 vPb (1 + (r2 + r3)) β₁ (unitWS isPos t)
                qC (winLB - uB) (sumRightD β₁ s mD) (sumB + qB) curDC := by
            rw [show 1 + (1 + (r2 + r3)) = (1 + (r2 + r3)) + 1 by omega]
            dsimp only [qC]
            cases isPos <;> (
              unfold unitWS wpVal wnVal; dsimp only []; conv_lhs => unfold slideTeleLoop weightAt
              simp only [hjB_2, hjB_le, hjB_eq, hjB_lt, hjB_ge, Bool.false_and, hpopB, huB, ↓reduceIte, Bool.false_eq_true]
              cases hBt : Nat.beq jB t <;> (
                simp only [hBt, ↓reduceIte, Bool.false_eq_true, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hsBA ⊢
                have hq1 : qB + (D + vP0 + (jB - 1) * uB) = qB + D + vP0 + (jB - 1) * uB := by ring
                have hq0 : qB + (vP0 + (jB - 1) * uB) = qB + vP0 + (jB - 1) * uB := by ring
                try rw [hq1]
                try rw [hq0]
                try simp only [Nat.zero_add, Nat.add_zero] at hsBA ⊢
                simp only [hsBA, ↓reduceIte, show jB + 1 = β₁ by omega]))
          rw [hstepB]
          rw [popAt_match_eq] at h
          cases hpopC : popAt β₁ curDC with | mk uC curDD =>
          rw [hpopC] at h
          dsimp only [] at h
          split at h
          · cases h
          · rename_i huC
            split at h
            · cases h
            · rename_i hsCA
              split at h
              · cases h
              · rename_i qE winRE sumE curDE hRF1
                split at h
                · cases h
                · rename_i qF winRF sumF curDF hRF2
                  simp only [Option.some.injEq] at h
                  subst h
                  have hβ_2 : Nat.ble 2 β₁ = true := ble_true (by omega)
                  have hβ_le : Nat.ble β₁ β₁ = true := Nat.ble_self_eq_true β₁
                  have hβ_neq : Nat.beq β₁ (β₁ - 1) = false := beq_false (by omega)
                  have hβ_lt : Nat.blt β₁ β₁ = false := blt_false le_rfl
                  have hβ_st : Nat.blt β₁ stop = true := blt_true hstop_lo
                  have hstepC :
                      slideTeleLoop s β₁ stop Lb D vP0 vPb (1 + (r2 + r3)) β₁ (unitWS isPos t) qC (winLB - uB) (sumRightD β₁ s mD) (sumB + qB) curDC =
                      slideTeleLoop s β₁ stop Lb D vP0 vPb (r2 + r3) (β₁ + 1) (unitWS isPos t)
                        (qC + wpVal isPos β₁ t D + vPb + (β₁ - 1) * uC -
                          (wnVal isPos β₁ t D + sumRightD β₁ s mD))
                        (winLB - uB - uC) (sumRightD β₁ s mD) (sumB + qB + qC) curDD := by
                    rw [show 1 + (r2 + r3) = (r2 + r3) + 1 by omega]
                    cases isPos <;> (
                      unfold unitWS wpVal wnVal; dsimp only []; conv_lhs => unfold slideTeleLoop weightAt
                      simp only [hβ_2, hβ_le, hβ_neq, hβ_lt, hβ_st, Bool.true_and, hpopC, huC, ↓reduceIte, Bool.false_eq_true]
                      cases hCt : Nat.beq β₁ t <;> (
                        simp only [hCt, ↓reduceIte, Bool.false_eq_true, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hsCA ⊢
                        have hq1 : qC + (D + vPb + (β₁ - 1) * uC) = qC + D + vPb + (β₁ - 1) * uC := by ring
                        have hq0 : qC + (vPb + (β₁ - 1) * uC) = qC + vPb + (β₁ - 1) * uC := by ring
                        try rw [hq1]
                        try rw [hq0]
                        dsimp only [qC, jB] at hsCA ⊢
                        try unfold wpVal wnVal
                        try simp only [Nat.zero_add, Nat.add_zero] at hsCA ⊢
                        simp only [hsCA, ↓reduceIte]))
                  rw [hstepC]
                  erw [loopRF_sound s β₁ stop Lb D vP0 vPb vPb t isPos r2 r3 (β₁ + 1) _ (winLB - uB - uC) (sumRightD β₁ s mD) (sumB + qB + qC) curDD qE winRE sumE curDE (by omega) (by omega) (fun r h1 h2 => by simp [show r < stop by omega]) hRF1]
                  rw [show β₁ + 1 + r2 = stop by omega]
                  rw [show r3 = r3 + 0 by omega]
                  erw [loopRF_sound s β₁ stop Lb D vP0 vPb 0 t isPos r3 0 stop qE (winLB - uB - uC) winRE sumE curDE qF winRF sumF curDF (by omega) hstop_lo (fun r h1 h2 => by simp [show ¬(r < stop) by omega]) hRF2]
                  rfl

theorem splitUnitCheckFast_sound {s β₁ stop Lb slackNat D t : Nat} {isPos : Bool}
    {t0 vP0 vPb : Nat} {mD : List (Nat × Nat)} {rhsUB : Nat}
    (hβ3 : 3 ≤ β₁) (hβ96 : β₁ ≤ 96) (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁)
    (hstop : stop = (if Nat.ble (2 * β₁ - 1) s then 2 * β₁ - 1 else s))
    (hLb : Lb = stop - (β₁ - 1))
    (h : splitUnitCheckFast s β₁ stop Lb slackNat D t isPos t0 vP0 vPb mD rhsUB = true) :
    slideTeleCheckNat s β₁ slackNat D (unitWS isPos t) t0 vP0 vPb mD rhsUB = true := by
  unfold splitUnitCheckFast at h
  cases hval : isSortedBoundFast 2 s mD with
  | false => simp [hval] at h
  | true =>
    simp only [hval] at h
    cases hlp : splitUnitLoopFast s β₁ stop Lb D t isPos t0 vP0 vPb mD with
    | none => simp [hlp] at h
    | some sumQ =>
      simp only [hlp] at h
      have htele := splitUnitLoopFast_sound s β₁ stop Lb D t isPos t0 vP0 vPb mD sumQ hβ3 hs_lo hs_hi hstop hLb hval hlp
      have hvalidD := isSortedBoundFast_isValid s mD hval
      have hrhsD := rhsDualSlideFast_eq slackNat hβ96 hs_hi 2 mD hval
      have hLb_le : Lb ≤ 96 := by
        rw [hLb, hstop]
        by_cases hle : 2 * β₁ - 1 ≤ s
        · rw [ble_true hle]; simp; omega
        · rw [ble_false (by omega)]; simp; omega
      have hlnβ := lnGbCENat96Fast_eq hβ96
      have hlnLb := lnGbCENat96Fast_eq hLb_le
      unfold slideTeleCheckNat
      have hcond : (Nat.ble 2 β₁ && Nat.ble β₁ 96 && Nat.blt β₁ s && Nat.ble s (2 * β₁) && isValidSlideD s mD) = true := by
        simp [ble_true (by omega : 2 ≤ β₁), ble_true hβ96, blt_true hs_lo, ble_true hs_hi, hvalidD]
      rw [hcond, ite_eq_left rfl]
      dsimp only []
      rw [← hstop, ← hLb, htele]
      simpa [nat_add_eq, nat_mul_eq, hlnβ, hlnLb, hrhsD] using h

/-! ### Fast Main Check (for `.negList alphas`, called once per cert) -/

def slideTeleLoopMainFast (β₁ β₁m1 stop Lb D vP0 vPb : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → Option Nat
  | 0, _, _, _, _, _, sumQ, _ => some sumQ
  | Nat.succ rem, j, alphas, qCur, winL, winR, sumQ, curD =>
      let wN := match alphas with | [] => 0 | a :: _ => a
      let alphas1 := match alphas with | [] => [] | _ :: rest => rest
      let (uj, curD1) := match curD with
        | (i, u) :: rest => match Nat.beq i j with | true => (u, rest) | false => (0, curD)
        | [] => (0, [])
      match Nat.ble 2 j with
      | true =>
        match Nat.ble j β₁ with
        | true =>
          match Nat.ble uj winL with
          | true =>
            let winL1 := Nat.sub winL uj
            let posPb := match Nat.beq j β₁m1 with | true => Nat.mul (Nat.sub Lb 1) vPb | false => 0
            let posD := match Nat.blt j β₁ with | true => winL1 | false => winR
            let negP0 := match Nat.blt j β₁ with | true => vP0 | false => 0
            let negPb := match Nat.ble β₁ j with | true => (match Nat.blt j stop with | true => vPb | false => 0) | false => 0
            let addTerm := Nat.add (Nat.add negP0 negPb) (Nat.mul (Nat.sub j 1) uj)
            let subTerm := Nat.add (Nat.add (Nat.mul D wN) posPb) posD
            let qPlus := Nat.add qCur addTerm
            match Nat.ble subTerm qPlus with
            | true => slideTeleLoopMainFast β₁ β₁m1 stop Lb D vP0 vPb rem (Nat.add j 1) alphas1 (Nat.sub qPlus subTerm) winL1 winR (Nat.add sumQ qCur) curD1
            | false => none
          | false => none
        | false =>
          match Nat.ble uj winR with
          | true =>
            let winR1 := Nat.sub winR uj
            let posPb := match Nat.beq j β₁m1 with | true => Nat.mul (Nat.sub Lb 1) vPb | false => 0
            let negPb := match Nat.ble β₁ j with | true => (match Nat.blt j stop with | true => vPb | false => 0) | false => 0
            let addTerm := Nat.add negPb (Nat.mul (Nat.sub j β₁) uj)
            let subTerm := Nat.add (Nat.add (Nat.mul D wN) posPb) winR1
            let qPlus := Nat.add qCur addTerm
            match Nat.ble subTerm qPlus with
            | true => slideTeleLoopMainFast β₁ β₁m1 stop Lb D vP0 vPb rem (Nat.add j 1) alphas1 (Nat.sub qPlus subTerm) winL winR1 (Nat.add sumQ qCur) curD1
            | false => none
          | false => none
      | false =>
        let posPb := match Nat.beq j β₁m1 with | true => Nat.mul (Nat.sub Lb 1) vPb | false => 0
        let addTerm := vP0
        let subTerm := Nat.add (Nat.add (Nat.mul D wN) posPb) winL
        let qPlus := Nat.add qCur addTerm
        match Nat.ble subTerm qPlus with
        | true => slideTeleLoopMainFast β₁ β₁m1 stop Lb D vP0 vPb rem (Nat.add j 1) alphas1 (Nat.sub qPlus subTerm) winL winR (Nat.add sumQ qCur) curD1
        | false => none

private theorem slideTeleLoopMainFast_eq (s β₁ stop Lb D vP0 vPb : Nat) :
    ∀ (rem j : Nat) (alphas : List Nat) (qCur winL winR sumQ : Nat) (curD : List (Nat × Nat)),
      slideTeleLoopMainFast β₁ (β₁ - 1) stop Lb D vP0 vPb rem j alphas qCur winL winR sumQ curD =
      slideTeleLoop s β₁ stop Lb D vP0 vPb rem j (.negList alphas) qCur winL winR sumQ curD
  | 0, _, _, _, _, _, _, _ => rfl
  | rem + 1, j, alphas, qCur, winL, winR, sumQ, curD => by
      unfold slideTeleLoopMainFast slideTeleLoop
      rw [popAt_match_eq]
      cases hpop : popAt j curD with | mk uj curD1 =>
      simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      cases alphas with
      | nil =>
        unfold weightAt; dsimp only []
        cases h2 : Nat.ble 2 j <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
        · cases hpb : Nat.beq j (β₁ - 1) <;> (
            simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add, Nat.add_zero]
            split
            next hble =>
              try simp only [Nat.zero_add, Nat.add_zero] at hble ⊢
              simp only [hble, ↓reduceIte]
              exact slideTeleLoopMainFast_eq s β₁ stop Lb D vP0 vPb rem (j + 1) [] _ winL winR (sumQ + qCur) curD1
            next hble => simp [hble])
        · cases hβ : Nat.ble j β₁ <;> simp only [↓reduceIte, Bool.false_eq_true]
          · cases hu : Nat.ble uj winR with
            | false => simp
            | true =>
              simp only [↓reduceIte]
              cases hpb : Nat.beq j (β₁ - 1) <;> cases hge : Nat.ble β₁ j <;> cases hst : Nat.blt j stop <;> (
                simp only [Bool.true_and, Bool.false_and, ↓reduceIte, Bool.false_eq_true, Nat.zero_add, Nat.add_zero]
                split
                next hble =>
                  simp only [hble, ↓reduceIte]
                  exact slideTeleLoopMainFast_eq s β₁ stop Lb D vP0 vPb rem (j + 1) [] _ winL (winR - uj) (sumQ + qCur) curD1
                next hble => simp [hble])
          · cases hu : Nat.ble uj winL with
            | false => simp
            | true =>
              simp only [↓reduceIte]
              cases hpb : Nat.beq j (β₁ - 1) <;> cases hlt : Nat.blt j β₁ <;> cases hge : Nat.ble β₁ j <;> cases hst : Nat.blt j stop <;> (
                simp only [Bool.true_and, Bool.false_and, ↓reduceIte, Bool.false_eq_true, Nat.zero_add, Nat.add_zero]
                split
                next hble =>
                  simp only [hble, ↓reduceIte]
                  exact slideTeleLoopMainFast_eq s β₁ stop Lb D vP0 vPb rem (j + 1) [] _ (winL - uj) winR (sumQ + qCur) curD1
                next hble => simp [hble])
      | cons a rest =>
        unfold weightAt; dsimp only []
        cases h2 : Nat.ble 2 j <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
        · cases hpb : Nat.beq j (β₁ - 1) <;> (
            simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add, Nat.add_zero]
            split
            next hble =>
              try simp only [Nat.zero_add, Nat.add_zero] at hble ⊢
              simp only [hble, ↓reduceIte]
              exact slideTeleLoopMainFast_eq s β₁ stop Lb D vP0 vPb rem (j + 1) rest _ winL winR (sumQ + qCur) curD1
            next hble => simp [hble])
        · cases hβ : Nat.ble j β₁ <;> simp only [↓reduceIte, Bool.false_eq_true]
          · cases hu : Nat.ble uj winR with
            | false => simp
            | true =>
              simp only [↓reduceIte]
              cases hpb : Nat.beq j (β₁ - 1) <;> cases hge : Nat.ble β₁ j <;> cases hst : Nat.blt j stop <;> (
                simp only [Bool.true_and, Bool.false_and, ↓reduceIte, Bool.false_eq_true, Nat.zero_add, Nat.add_zero]
                split
                next hble =>
                  simp only [hble, ↓reduceIte]
                  exact slideTeleLoopMainFast_eq s β₁ stop Lb D vP0 vPb rem (j + 1) rest _ winL (winR - uj) (sumQ + qCur) curD1
                next hble => simp [hble])
          · cases hu : Nat.ble uj winL with
            | false => simp
            | true =>
              simp only [↓reduceIte]
              cases hpb : Nat.beq j (β₁ - 1) <;> cases hlt : Nat.blt j β₁ <;> cases hge : Nat.ble β₁ j <;> cases hst : Nat.blt j stop <;> (
                simp only [Bool.true_and, Bool.false_and, ↓reduceIte, Bool.false_eq_true, Nat.zero_add, Nat.add_zero]
                split
                next hble =>
                  simp only [hble, ↓reduceIte]
                  exact slideTeleLoopMainFast_eq s β₁ stop Lb D vP0 vPb rem (j + 1) rest _ (winL - uj) winR (sumQ + qCur) curD1
                next hble => simp [hble])

def slideTeleCheckMainFast (s β₁ stop Lb slackNat D : Nat) (alphas : List Nat)
    (t0 vP0 vPb : Nat) (mD : List (Nat × Nat)) (rhsUB : Nat) : Bool :=
  match isSortedBoundFast 2 s mD with
  | false => false
  | true =>
    match slideTeleLoopMainFast β₁ (Nat.sub β₁ 1) stop Lb D vP0 vPb (Nat.sub s 1) 1 alphas t0 (sumLeftFast β₁ mD) (sumRightFast β₁ s mD) 0 mD with
    | none => false
    | some sumQ =>
      let rhsP0 := Nat.mul (Nat.mul vP0 β₁) (Nat.add (lnGbCENat96Fast β₁) slackNat)
      let rhsPb := Nat.mul (Nat.mul vPb Lb) (Nat.add (lnGbCENat96Fast Lb) slackNat)
      let rhsD := rhsDualSlideFast β₁ slackNat mD
      Nat.ble (Nat.add (Nat.add (Nat.add (Nat.mul sumQ 5051776) rhsP0) rhsPb) rhsD) rhsUB

theorem slideTeleCheckMainFast_sound {s β₁ stop Lb slackNat D : Nat} {alphas : List Nat}
    {t0 vP0 vPb : Nat} {mD : List (Nat × Nat)} {rhsUB : Nat}
    (hβ2 : 2 ≤ β₁) (hβ96 : β₁ ≤ 96) (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁)
    (hstop : stop = (if Nat.ble (2 * β₁ - 1) s then 2 * β₁ - 1 else s))
    (hLb : Lb = stop - (β₁ - 1))
    (h : slideTeleCheckMainFast s β₁ stop Lb slackNat D alphas t0 vP0 vPb mD rhsUB = true) :
    slideTeleCheckNat s β₁ slackNat D (.negList alphas) t0 vP0 vPb mD rhsUB = true := by
  unfold slideTeleCheckMainFast at h
  cases hval : isSortedBoundFast 2 s mD with
  | false => simp [hval] at h
  | true =>
    simp only [hval] at h
    simp only [nat_sub_eq] at h; rw [sumLeftFast_eq, sumRightFast_eq, slideTeleLoopMainFast_eq s] at h
    cases hlp : slideTeleLoop s β₁ stop Lb D vP0 vPb (s - 1) 1 (.negList alphas) t0 (sumLeftD β₁ mD) (sumRightD β₁ s mD) 0 mD with
    | none => simp [hlp] at h
    | some sumQ =>
      simp only [hlp] at h
      have hvalidD := isSortedBoundFast_isValid s mD hval
      have hrhsD := rhsDualSlideFast_eq slackNat hβ96 hs_hi 2 mD hval
      have hLb_le : Lb ≤ 96 := by
        rw [hLb, hstop]
        by_cases hle : 2 * β₁ - 1 ≤ s
        · rw [ble_true hle]; simp; omega
        · rw [ble_false (by omega)]; simp; omega
      have hlnβ := lnGbCENat96Fast_eq hβ96
      have hlnLb := lnGbCENat96Fast_eq hLb_le
      unfold slideTeleCheckNat
      have hcond : (Nat.ble 2 β₁ && Nat.ble β₁ 96 && Nat.blt β₁ s && Nat.ble s (2 * β₁) && isValidSlideD s mD) = true := by
        simp [ble_true hβ2, ble_true hβ96, blt_true hs_lo, ble_true hs_hi, hvalidD]
      rw [hcond, ite_eq_left rfl]
      dsimp only []
      rw [← hstop, ← hLb, hlp]
      simpa [nat_add_eq, nat_mul_eq, hlnβ, hlnLb, hrhsD] using h

/-! ## Section 4: `checkSlideDualCertFast` & `mkSlideDualChernoffProfileFast` -/

private lemma slideDualProfile_lo_lll {s β₁ slackNat : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfile s β₁ slackNat d) :
    ∀ j, j < s → -d j ≤ ((j * 5051776 : Nat) : ℝ) / 16777216
  | 0, _ => by simp [hprof.hd0]
  | j + 1, hjs => by
      have ih := slideDualProfile_lo_lll hprof j (by omega)
      have hstep := hprof.hlll j (by omega)
      push_cast at ih ⊢; linarith

private lemma slideDualProfile_hi_lll {s β₁ slackNat : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfile s β₁ slackNat d) :
    ∀ k j, j + k = s - 1 → d j ≤ ((k * 5051776 : Nat) : ℝ) / 16777216
  | 0, j, h => by
      have hj : j = s - 1 := by omega
      subst hj; simpa using hprof.htrim
  | k + 1, j, h => by
      have ih := slideDualProfile_hi_lll hprof k (j + 1) (by omega)
      have hstep := hprof.hlll j (by omega)
      push_cast at ih ⊢; linarith

def checkSlideCoordFast (s β₁ stop Lb slackNat dBox sAlpha lnLo lnHi : Nat)
    (j : Nat) (cc : SlideCoordCert) : Bool :=
  match Nat.ble cc.alphaNum sAlpha with
  | false => false
  | true =>
    let loOk :=
      match cc.loD, Nat.beq cc.loP0 0, Nat.beq cc.loPb 0 with
      | [], true, true => Nat.ble (Nat.mul j 5051776) cc.loNeg
      | _, _, _ => splitUnitCheckFast s β₁ stop Lb slackNat dBox j false cc.loT0 cc.loP0 cc.loPb cc.loD (Nat.mul cc.loNeg dBox)
    match loOk with
    | false => false
    | true =>
      let hiOk :=
        match Nat.beq cc.alphaNum 0 with
        | true => true
        | false =>
          match Nat.ble (Nat.mul cc.alphaNum (Nat.add lnHi cc.hiPos)) cc.betaNum with
          | false => false
          | true =>
            match cc.hiD, Nat.beq cc.hiP0 0, Nat.beq cc.hiPb 0, Nat.beq cc.hiT0 0 with
            | [], true, true, true => Nat.ble (Nat.mul (Nat.sub (Nat.sub s 1) j) 5051776) cc.hiPos
            | _, _, _, _ => splitUnitCheckFast s β₁ stop Lb slackNat dBox j true cc.hiT0 cc.hiP0 cc.hiPb cc.hiD (Nat.mul cc.hiPos dBox)
      match hiOk with
      | false => false
      | true =>
        match Nat.blt lnLo cc.loNeg with
        | true => Nat.ble (Nat.mul (Nat.sub sAlpha cc.alphaNum) (Nat.sub cc.loNeg lnLo)) cc.betaNum
        | false => true

def checkSlideCoordsFast (s β₁ stop Lb slackNat dBox sAlpha lnLo lnHi : Nat) :
    Nat → List SlideCoordCert → Bool
  | _, [] => true
  | j, cc :: rest =>
      match checkSlideCoordFast s β₁ stop Lb slackNat dBox sAlpha lnLo lnHi j cc with
      | true => checkSlideCoordsFast s β₁ stop Lb slackNat dBox sAlpha lnLo lnHi (Nat.add j 1) rest
      | false => false

def checkSlideDualCertFast (cert : SlideDualCert) : Bool :=
  let s := cert.s
  let β₁ := cert.β₁
  let slackNat := cert.slackNat
  let stop := match Nat.ble (Nat.sub (Nat.mul 2 β₁) 1) s with | true => Nat.sub (Nat.mul 2 β₁) 1 | false => s
  let Lb := Nat.sub stop (Nat.sub β₁ 1)
  let sumA := slideSumAlphas cert.coords
  let sumB := slideSumBetas cert.coords
  let denom := Nat.mul (Nat.mul 2 cert.sAlpha) cert.dMain
  let lhsBase := Nat.add (Nat.add (Nat.mul cert.c (Nat.mul denom 16777216)) (Nat.mul (Nat.mul (Nat.sub s 1) 1391864) denom)) (Nat.mul cert.dMain sumB)
  let rhsBase := Nat.add (Nat.mul cert.xNum24 denom) (Nat.mul (Nat.mul cert.dMain sumA) cert.lnCDivPiLo)
  Nat.ble 3 β₁ &&
  Nat.ble β₁ 96 &&
  Nat.blt β₁ s &&
  Nat.ble s (Nat.mul 2 β₁) &&
  Nat.blt 0 cert.dBox &&
  Nat.blt 0 cert.dMain &&
  Nat.blt 0 cert.sAlpha &&
  Nat.beq cert.coords.length (Nat.sub s 1) &&
  lnCDivPiCheck cert.c cert.lnCDivPiLo cert.lnCDivPiHi &&
  checkSlideCoordsFast s β₁ stop Lb slackNat cert.dBox cert.sAlpha cert.lnCDivPiLo cert.lnCDivPiHi 1 cert.coords &&
  Nat.ble lhsBase rhsBase &&
  slideTeleCheckMainFast s β₁ stop Lb slackNat cert.dMain (slideAlphaList cert.coords)
    cert.mainT0 cert.mainP0 cert.mainPb cert.mainD (Nat.sub rhsBase lhsBase) &&
  expMulCheckNat (Nat.mul s (Nat.add s 1)) cert.xNum24 16777216 (Nat.mul 2 cert.nodeUB) 1

private lemma checkSlideCoordsFast_getElem {s β₁ stop Lb slackNat dBox sAlpha lnLo lnHi : Nat} :
    ∀ (j0 : Nat) (l : List SlideCoordCert),
      checkSlideCoordsFast s β₁ stop Lb slackNat dBox sAlpha lnLo lnHi j0 l = true →
      ∀ (k : Nat) (hk : k < l.length),
        checkSlideCoordFast s β₁ stop Lb slackNat dBox sAlpha lnLo lnHi (j0 + k) l[k] = true
  | _, [], _, _, hk => by simp at hk
  | j0, cc :: rest, h, 0, _ => by
      unfold checkSlideCoordsFast at h
      cases hc : checkSlideCoordFast s β₁ stop Lb slackNat dBox sAlpha lnLo lnHi j0 cc with
      | false => simp [hc] at h
      | true => simpa using hc
  | j0, cc :: rest, h, k + 1, hk => by
      unfold checkSlideCoordsFast at h
      cases hc : checkSlideCoordFast s β₁ stop Lb slackNat dBox sAlpha lnLo lnHi j0 cc with
      | false => simp [hc] at h
      | true =>
        simp only [hc, nat_add_eq] at h
        have ih := checkSlideCoordsFast_getElem (j0 + 1) rest h k (by simpa using hk)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private lemma slideAlphaList_getD' :
    ∀ (l : List SlideCoordCert) (k : Nat),
      (slideAlphaList l).getD k 0 = (l[k]?.map (fun cc => cc.alphaNum)).getD 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => slideAlphaList_getD' rest k

private lemma slideSumAlphas_eq' :
    ∀ (l : List SlideCoordCert),
      (slideSumAlphas l : ℝ) = ∑ k ∈ Finset.range l.length, ((l[k]?.map (fun cc => cc.alphaNum)).getD 0 : ℝ)
  | [] => by simp [slideSumAlphas]
  | cc :: rest => by
      simp only [slideSumAlphas, List.length_cons, Finset.sum_range_succ', List.getElem?_cons_zero,
        Option.map_some, Option.getD_some, List.getElem?_cons_succ, Nat.cast_add]
      rw [slideSumAlphas_eq' rest]; ring

private lemma slideSumBetas_eq' :
    ∀ (l : List SlideCoordCert),
      (slideSumBetas l : ℝ) = ∑ k ∈ Finset.range l.length, ((l[k]?.map (fun cc => cc.betaNum)).getD 0 : ℝ)
  | [] => by simp [slideSumBetas]
  | cc :: rest => by
      simp only [slideSumBetas, List.length_cons, Finset.sum_range_succ', List.getElem?_cons_zero,
        Option.map_some, Option.getD_some, List.getElem?_cons_succ, Nat.cast_add]
      rw [slideSumBetas_eq' rest]; ring

private lemma sum_Ico_eq_range_shift'' (n : Nat) (f : Nat → ℝ) :
    ∑ j ∈ Finset.Ico 1 (n + 1), f j = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), Finset.sum_range_succ, ih]

private lemma prod_le_prod_nn'' {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hle a (Finset.mem_insert_self a s)
    have hps_nn := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hps_le := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hps_le hps_nn (hfa.trans hga)

/-- **Fast Master `SlideDual` Chernoff Certificate Builder**:
drop-in replacement for `mkSlideDualChernoffProfile` using `checkSlideDualCertFast`. -/
noncomputable def mkSlideDualChernoffProfileFast (cert : SlideDualCert)
    (hchk : checkSlideDualCertFast cert = true)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < cert.s, 0 < gsRatio j)
    (hprof : SlideDualProfile cert.s cert.β₁ cert.slackNat (fun j => Real.log (gsRatio j))) :
    ChernoffProfile cert.s gsRatio where
  c := (cert.c : ℝ)
  hc_pos := by
    unfold checkSlideDualCertFast at hchk
    simp only [Bool.and_eq_true] at hchk
    have hln := lnCDivPiCheck_sound hchk.1.1.1.1.2
    exact_mod_cast (by omega : 0 < cert.c)
  fZ := fun u => if u < cert.s then theta3 ((cert.c : ℝ) * gsRatio u) else 1
  fP := fun u => if u < cert.s then (theta3 ((cert.c : ℝ) * gsRatio u) - 1) / 2 else 0
  hfZ_nn := fun u => by
    split_ifs with hu
    · have hc_pos : (0 : ℝ) < (cert.c : ℝ) := by
        unfold checkSlideDualCertFast at hchk; simp only [Bool.and_eq_true] at hchk
        have hln := lnCDivPiCheck_sound hchk.1.1.1.1.2
        exact_mod_cast (by omega : 0 < cert.c)
      exact (theta3_pos (mul_pos hc_pos (hpos u hu))).le
    · norm_num
  hfP_nn := fun u => by
    split_ifs with hu
    · have hc_pos : (0 : ℝ) < (cert.c : ℝ) := by
        unfold checkSlideDualCertFast at hchk; simp only [Bool.and_eq_true] at hchk
        have hln := lnCDivPiCheck_sound hchk.1.1.1.1.2
        exact_mod_cast (by omega : 0 < cert.c)
      have hge := theta3_ge_one (mul_pos hc_pos (hpos u hu)); linarith
    · norm_num
  hfZ := fun u hu => by simp [hu]
  hfP := fun u hu => by simp [hu]
  nodeUB := cert.nodeUB
  hnodeUB := by
    unfold checkSlideDualCertFast at hchk
    dsimp only [] at hchk
    simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hβ3_b, hβ96_b⟩, hs_lo_b⟩, hs_hi_b⟩, hdBox_b⟩, hdMain_b⟩, hsAlpha_b⟩, hlen_b⟩, hln_b⟩, hcoords_b⟩, hbase_b⟩, hmain_b⟩, hexp_b⟩
    have hβ3 : 3 ≤ cert.β₁ := Nat.le_of_ble_eq_true hβ3_b
    have hβ96 : cert.β₁ ≤ 96 := Nat.le_of_ble_eq_true hβ96_b
    have hs_lo : cert.β₁ < cert.s := Nat.le_of_ble_eq_true hs_lo_b
    have hs_hi : cert.s ≤ 2 * cert.β₁ := Nat.le_of_ble_eq_true hs_hi_b
    have hdBox : 0 < cert.dBox := Nat.le_of_ble_eq_true hdBox_b
    have hdMain : 0 < cert.dMain := Nat.le_of_ble_eq_true hdMain_b
    have hsAlpha : 0 < cert.sAlpha := Nat.le_of_ble_eq_true hsAlpha_b
    have hlen : cert.coords.length = cert.s - 1 := Nat.eq_of_beq_eq_true hlen_b
    have hln := lnCDivPiCheck_sound hln_b
    have hbase_le :
        cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) +
          (cert.s - 1) * 1391864 * (2 * cert.sAlpha * cert.dMain) +
          cert.dMain * slideSumBetas cert.coords ≤
        cert.xNum24 * (2 * cert.sAlpha * cert.dMain) +
          cert.dMain * slideSumAlphas cert.coords * cert.lnCDivPiLo := Nat.le_of_ble_eq_true hbase_b
    have hexp := (expMulCheckNat_sound hexp_b).2.2
    have hc_pos : (0 : ℝ) < (cert.c : ℝ) := by exact_mod_cast (by omega : 0 < cert.c)
    set d : Nat → ℝ := fun j => Real.log (gsRatio j)
    set stop := match Nat.ble (2 * cert.β₁ - 1) cert.s with | true => 2 * cert.β₁ - 1 | false => cert.s
    set Lb := stop - (cert.β₁ - 1)
    have hstop_eq : stop = (if Nat.ble (2 * cert.β₁ - 1) cert.s then 2 * cert.β₁ - 1 else cert.s) := by
      dsimp only [stop]; cases Nat.ble (2 * cert.β₁ - 1) cert.s <;> rfl
    have hLb_eq : Lb = stop - (cert.β₁ - 1) := rfl
    have hs2 : 2 ≤ cert.s := by omega
    have hfZ_ge1 : ∀ j, (1 : ℝ) ≤ (if j < cert.s then theta3 ((cert.c : ℝ) * gsRatio j) else 1) := fun j => by
      split_ifs with hj
      · exact theta3_ge_one (mul_pos hc_pos (hpos j hj))
      · exact le_rfl
    have hfP_le : ∀ j,
        (if j < cert.s then (theta3 ((cert.c : ℝ) * gsRatio j) - 1) / 2 else 0) ≤
        (if j < cert.s then theta3 ((cert.c : ℝ) * gsRatio j) else 1) / 2 := fun j => by
      split_ifs with hj <;> linarith
    have hSR := chernoffSR_le_sq_prod _ _ hfZ_ge1 hfP_le (cert.s - 1)
    have hs_sub : cert.s - 1 + 1 = cert.s := by omega
    have hs_sub2 : cert.s - 1 + 2 = cert.s + 1 := by omega
    rw [hs_sub, hs_sub2] at hSR
    have hprod_le :
        (∏ j ∈ Finset.Ico 1 cert.s, (if j < cert.s then theta3 ((cert.c : ℝ) * gsRatio j) else 1)) ≤
          ((2173 : ℝ) / 2000) ^ (cert.s - 1) *
            Real.exp ((∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2) := by
      have hpt : ∀ j ∈ Finset.Ico 1 cert.s,
          (if j < cert.s then theta3 ((cert.c : ℝ) * gsRatio j) else 1) ≤
            ((2173 : ℝ) / 2000) * Real.exp (max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) / 2) := by
        intro j hj
        have hjs : j < cert.s := (Finset.mem_Ico.mp hj).2
        rw [ite_eq_left hjs]
        have hgj := hpos j hjs
        have hth := theta3_le_pi_mul_exp_half_posPart (mul_pos hc_pos hgj)
        have hlog : Real.log (Real.pi / ((cert.c : ℝ) * gsRatio j)) = Real.log (Real.pi / (cert.c : ℝ)) - d j := by
          rw [show Real.pi / ((cert.c : ℝ) * gsRatio j) = (Real.pi / (cert.c : ℝ)) / gsRatio j by ring,
            Real.log_div (div_pos Real.pi_pos hc_pos).ne' hgj.ne']
        rwa [hlog] at hth
      have h1 := prod_le_prod_nn'' (Finset.Ico 1 cert.s) (fun j _ => by linarith [hfZ_ge1 j]) hpt
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, ← Real.exp_sum, ← Finset.sum_div] at h1
      exact h1
    have hdBoxR : (0 : ℝ) < (cert.dBox : ℝ) := by exact_mod_cast hdBox
    have hdMainR : (0 : ℝ) < (cert.dMain : ℝ) := by exact_mod_cast hdMain
    have hsAlphaR : (0 : ℝ) < (cert.sAlpha : ℝ) := by exact_mod_cast hsAlpha
    have hcoord_pt : ∀ j ∈ Finset.Ico 1 cert.s,
        max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) ≤
          ((cert.coords[j - 1]?.map (fun cc => cc.betaNum)).getD 0 : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
          ((cert.coords[j - 1]?.map (fun cc => cc.alphaNum)).getD 0 : ℝ) * (cert.lnCDivPiLo : ℝ) /
            ((cert.sAlpha : ℝ) * 16777216) +
          (weightValR (.negList (slideAlphaList cert.coords)) 1 j * d j) / (cert.sAlpha : ℝ) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjs : j < cert.s := (Finset.mem_Ico.mp hj).2
      have hk_lt : j - 1 < cert.coords.length := by omega
      have hget : cert.coords[j - 1]? = some cert.coords[j - 1] := List.getElem?_eq_getElem hk_lt
      have hcc := checkSlideCoordsFast_getElem 1 cert.coords hcoords_b (j - 1) hk_lt
      rw [show 1 + (j - 1) = j by omega] at hcc
      set cc := cert.coords[j - 1]
      unfold checkSlideCoordFast at hcc
      simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hcc
      cases hα_b : Nat.ble cc.alphaNum cert.sAlpha with
      | false => rw [hα_b] at hcc; exact Bool.noConfusion hcc
      | true =>
        rw [hα_b] at hcc; dsimp only [] at hcc
        have hα_le : cc.alphaNum ≤ cert.sAlpha := Nat.le_of_ble_eq_true hα_b
        generalize hlo_def : (match cc.loD, Nat.beq cc.loP0 0, Nat.beq cc.loPb 0 with
          | [], true, true => Nat.ble (j * 5051776) cc.loNeg
          | _, _, _ => splitUnitCheckFast cert.s cert.β₁ stop Lb cert.slackNat cert.dBox j false cc.loT0 cc.loP0 cc.loPb cc.loD (cc.loNeg * cert.dBox)) = loOk at hcc
        cases loOk with
        | false => exact Bool.noConfusion hcc
        | true =>
          dsimp only [] at hcc
          have hd_ge : -(cc.loNeg : ℝ) / 16777216 ≤ d j := by
            have hunit_lo : ∀ hsp : splitUnitCheckFast cert.s cert.β₁ stop Lb cert.slackNat cert.dBox j false cc.loT0 cc.loP0 cc.loPb cc.loD (cc.loNeg * cert.dBox) = true,
                -(cc.loNeg : ℝ) / 16777216 ≤ d j := by
              intro hsp
              have htele := slideTeleCheckNat_sound hprof cert.dBox (.unitNeg j) cc.loT0 cc.loP0 cc.loPb cc.loD (cc.loNeg * cert.dBox)
                (splitUnitCheckFast_sound hβ3 hβ96 hs_lo hs_hi hstop_eq hLb_eq hsp)
              have hsum_lo : ∑ i ∈ Finset.Ico 1 cert.s, weightValR (.unitNeg j) 1 i * d i = -d j := by
                rw [Finset.sum_eq_single j]
                · simp [weightValR]
                · intro i _ hij; simp [weightValR, hij]
                · intro hnot; exact absurd hj hnot
              rw [hsum_lo] at htele; push_cast at htele
              nlinarith [show ((cc.loNeg : ℝ) * (cert.dBox : ℝ)) / 16777216 = (cert.dBox : ℝ) * ((cc.loNeg : ℝ) / 16777216) by ring]
            cases hloD : cc.loD with
            | cons _ _ => rw [hloD] at hlo_def; exact hunit_lo (by rw [hloD]; simpa using hlo_def)
            | nil =>
              cases hloP0 : Nat.beq cc.loP0 0 with
              | false => rw [hloD, hloP0] at hlo_def; exact hunit_lo (by rw [hloD]; simpa using hlo_def)
              | true =>
                cases hloPb : Nat.beq cc.loPb 0 with
                | false => rw [hloD, hloP0, hloPb] at hlo_def; exact hunit_lo (by rw [hloD]; simpa using hlo_def)
                | true =>
                  simp only [hloD, hloP0, hloPb] at hlo_def
                  have hleN : j * 5051776 ≤ cc.loNeg := Nat.le_of_ble_eq_true hlo_def
                  have hlll := slideDualProfile_lo_lll hprof j hjs
                  have hleR : ((j * 5051776 : Nat) : ℝ) ≤ (cc.loNeg : ℝ) := by exact_mod_cast hleN
                  linarith
          generalize hhi_def : (match Nat.beq cc.alphaNum 0 with
            | true => true
            | false =>
              match Nat.ble (cc.alphaNum * (cert.lnCDivPiHi + cc.hiPos)) cc.betaNum with
              | false => false
              | true =>
                match cc.hiD, Nat.beq cc.hiP0 0, Nat.beq cc.hiPb 0, Nat.beq cc.hiT0 0 with
                | [], true, true, true => Nat.ble ((cert.s - 1 - j) * 5051776) cc.hiPos
                | _, _, _, _ => splitUnitCheckFast cert.s cert.β₁ stop Lb cert.slackNat cert.dBox j true cc.hiT0 cc.hiP0 cc.hiPb cc.hiD (cc.hiPos * cert.dBox)) = hiOk at hcc
          cases hiOk with
          | false => exact Bool.noConfusion hcc
          | true =>
            dsimp only [] at hcc
            set αR : ℝ := (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ)
            set βR : ℝ := (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216)
            have hα0 : 0 ≤ αR := by positivity
            have hα1 : αR ≤ 1 := (div_le_one hsAlphaR).mpr (by exact_mod_cast hα_le)
            set bR : ℝ := ((cc.loNeg : ℝ) - (cert.lnCDivPiLo : ℝ)) / 16777216
            have hb : Real.log (Real.pi / (cert.c : ℝ)) - d j ≤ bR := by dsimp only [bR]; linarith [hln.2.2]
            have hR_real : bR ≤ αR * bR + βR := by
              cases hgt : Nat.blt cert.lnCDivPiLo cc.loNeg with
              | true =>
                rw [hgt] at hcc; dsimp only [] at hcc
                have hgt' : cert.lnCDivPiLo < cc.loNeg := Nat.le_of_ble_eq_true hgt
                have hRN : (cert.sAlpha - cc.alphaNum) * (cc.loNeg - cert.lnCDivPiLo) ≤ cc.betaNum :=
                  Nat.le_of_ble_eq_true hcc
                have hRR : ((cert.sAlpha : ℝ) - (cc.alphaNum : ℝ)) * ((cc.loNeg : ℝ) - (cert.lnCDivPiLo : ℝ)) ≤ (cc.betaNum : ℝ) := by
                  have hc : (((cert.sAlpha - cc.alphaNum) * (cc.loNeg - cert.lnCDivPiLo) : Nat) : ℝ) ≤ (cc.betaNum : ℝ) := by exact_mod_cast hRN
                  rw [Nat.cast_mul, Nat.cast_sub hα_le, Nat.cast_sub hgt'.le] at hc; exact hc
                dsimp only [αR, βR, bR]
                have hden : (0 : ℝ) < (cert.sAlpha : ℝ) * 16777216 := by positivity
                rw [← sub_nonneg,
                  show (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * (((cc.loNeg : ℝ) - (cert.lnCDivPiLo : ℝ)) / 16777216) +
                        (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
                        ((cc.loNeg : ℝ) - (cert.lnCDivPiLo : ℝ)) / 16777216 =
                      ((cc.betaNum : ℝ) - ((cert.sAlpha : ℝ) - (cc.alphaNum : ℝ)) * ((cc.loNeg : ℝ) - (cert.lnCDivPiLo : ℝ))) /
                        ((cert.sAlpha : ℝ) * 16777216) by field_simp [hsAlphaR.ne']; ring]
                exact div_nonneg (by linarith) hden.le
              | false =>
                have hle_lo : cc.loNeg ≤ cert.lnCDivPiLo := by
                  by_contra hlt'; exact absurd (blt_true (by omega : cert.lnCDivPiLo < cc.loNeg)) (by rw [hgt]; decide)
                have hb_np : bR ≤ 0 := by
                  dsimp only [bR]
                  have : (cc.loNeg : ℝ) ≤ (cert.lnCDivPiLo : ℝ) := by exact_mod_cast hle_lo
                  linarith
                have hβ_nn : 0 ≤ βR := by dsimp only [βR]; positivity
                nlinarith
            have hmax : max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) ≤ αR * (Real.log (Real.pi / (cert.c : ℝ)) - d j) + βR := by
              cases ha0 : Nat.beq cc.alphaNum 0 with
              | true =>
                have hα_zero : cc.alphaNum = 0 := Nat.eq_of_beq_eq_true ha0
                have hαR0 : αR = 0 := by dsimp only [αR]; simp [hα_zero]
                rw [hαR0, zero_mul, zero_add] at hR_real ⊢
                have hβ_nn : 0 ≤ βR := by dsimp only [βR]; positivity
                exact max_le hβ_nn (hb.trans hR_real)
              | false =>
                simp only [ha0] at hhi_def
                cases hLb_chk : Nat.ble (cc.alphaNum * (cert.lnCDivPiHi + cc.hiPos)) cc.betaNum with
                | false => simp [hLb_chk] at hhi_def
                | true =>
                  simp only [hLb_chk] at hhi_def
                  have hd_le : d j ≤ (cc.hiPos : ℝ) / 16777216 := by
                    have hunit_hi : ∀ hsp : splitUnitCheckFast cert.s cert.β₁ stop Lb cert.slackNat cert.dBox j true cc.hiT0 cc.hiP0 cc.hiPb cc.hiD (cc.hiPos * cert.dBox) = true,
                        d j ≤ (cc.hiPos : ℝ) / 16777216 := by
                      intro hsp
                      have htele := slideTeleCheckNat_sound hprof cert.dBox (.unitPos j) cc.hiT0 cc.hiP0 cc.hiPb cc.hiD (cc.hiPos * cert.dBox)
                        (splitUnitCheckFast_sound hβ3 hβ96 hs_lo hs_hi hstop_eq hLb_eq hsp)
                      have hsum_hi : ∑ i ∈ Finset.Ico 1 cert.s, weightValR (.unitPos j) 1 i * d i = d j := by
                        rw [Finset.sum_eq_single j]
                        · simp [weightValR]
                        · intro i _ hij; simp [weightValR, hij]
                        · intro hnot; exact absurd hj hnot
                      rw [hsum_hi] at htele; push_cast at htele
                      nlinarith [show ((cc.hiPos : ℝ) * (cert.dBox : ℝ)) / 16777216 = (cert.dBox : ℝ) * ((cc.hiPos : ℝ) / 16777216) by ring]
                    cases hhiD : cc.hiD with
                    | cons _ _ => rw [hhiD] at hhi_def; exact hunit_hi (by rw [hhiD]; simpa using hhi_def)
                    | nil =>
                      cases hhiP0 : Nat.beq cc.hiP0 0 with
                      | false => rw [hhiD, hhiP0] at hhi_def; exact hunit_hi (by rw [hhiD]; simpa using hhi_def)
                      | true =>
                        cases hhiPb : Nat.beq cc.hiPb 0 with
                        | false => rw [hhiD, hhiP0, hhiPb] at hhi_def; exact hunit_hi (by rw [hhiD]; simpa using hhi_def)
                        | true =>
                          cases hhiT0 : Nat.beq cc.hiT0 0 with
                          | false => rw [hhiD, hhiP0, hhiPb, hhiT0] at hhi_def; exact hunit_hi (by rw [hhiD]; simpa using hhi_def)
                          | true =>
                            simp only [hhiD, hhiP0, hhiPb, hhiT0] at hhi_def
                            have hleN : (cert.s - 1 - j) * 5051776 ≤ cc.hiPos := Nat.le_of_ble_eq_true hhi_def
                            have hlll := slideDualProfile_hi_lll hprof (cert.s - 1 - j) j (by omega)
                            have hleR : (((cert.s - 1 - j) * 5051776 : Nat) : ℝ) ≤ (cc.hiPos : ℝ) := by exact_mod_cast hleN
                            linarith
                  set aR : ℝ := -((cert.lnCDivPiHi : ℝ) + (cc.hiPos : ℝ)) / 16777216
                  have ha : aR ≤ Real.log (Real.pi / (cert.c : ℝ)) - d j := by dsimp only [aR]; linarith [hln.2.1]
                  have hLR : (cc.alphaNum : ℝ) * ((cert.lnCDivPiHi : ℝ) + (cc.hiPos : ℝ)) ≤ (cc.betaNum : ℝ) := by
                    have := Nat.le_of_ble_eq_true hLb_chk; exact_mod_cast this
                  have hL_real : 0 ≤ αR * aR + βR := by
                    dsimp only [αR, βR, aR]
                    have hden : (0 : ℝ) < (cert.sAlpha : ℝ) * 16777216 := by positivity
                    rw [show (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * (-((cert.lnCDivPiHi : ℝ) + (cc.hiPos : ℝ)) / 16777216) +
                          (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) =
                        ((cc.betaNum : ℝ) - (cc.alphaNum : ℝ) * ((cert.lnCDivPiHi : ℝ) + (cc.hiPos : ℝ))) /
                          ((cert.sAlpha : ℝ) * 16777216) by ring]
                    exact div_nonneg (by linarith) hden.le
                  exact max_zero_le_linear_of_bounds ha hb hα0 hα1 hL_real hR_real
            have hlog_step := mul_le_mul_of_nonneg_left hln.2.2 hα0
            have hmw : weightValR (.negList (slideAlphaList cert.coords)) 1 j = -(cc.alphaNum : ℝ) := by
              unfold weightValR; dsimp only []; rw [slideAlphaList_getD', hget]; simp
            rw [hget, hmw]; simp only [Option.map_some, Option.getD_some]
            dsimp only [αR, βR] at hmax hlog_step
            linarith [show (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
                (cc.alphaNum : ℝ) * (cert.lnCDivPiLo : ℝ) / ((cert.sAlpha : ℝ) * 16777216) +
                (-(cc.alphaNum : ℝ) * d j) / (cert.sAlpha : ℝ) =
              (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * (-(cert.lnCDivPiLo : ℝ) / 16777216) -
                (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * d j +
                (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) by ring]
    have hsum_max :
        ∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) ≤
          ((slideSumBetas cert.coords : ℝ) - (slideSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) /
            ((cert.sAlpha : ℝ) * 16777216) +
          (((cert.xNum24 * (2 * cert.sAlpha * cert.dMain) + cert.dMain * slideSumAlphas cert.coords * cert.lnCDivPiLo) -
              (cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) +
                (cert.s - 1) * 1391864 * (2 * cert.sAlpha * cert.dMain) +
                cert.dMain * slideSumBetas cert.coords) : Nat) : ℝ) /
            ((cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216) := by
      have h1 := Finset.sum_le_sum hcoord_pt
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
        ← Finset.sum_div, ← Finset.sum_mul] at h1
      have hbeta_eq : ∑ j ∈ Finset.Ico 1 cert.s, ((cert.coords[j - 1]?.map (fun cc => cc.betaNum)).getD 0 : ℝ) =
          (slideSumBetas cert.coords : ℝ) := by
        rw [show cert.s = (cert.s - 1) + 1 by omega, sum_Ico_eq_range_shift'', ← hlen, slideSumBetas_eq']
        refine Finset.sum_congr rfl fun k _ => by simp
      have halpha_eq : ∑ j ∈ Finset.Ico 1 cert.s, ((cert.coords[j - 1]?.map (fun cc => cc.alphaNum)).getD 0 : ℝ) =
          (slideSumAlphas cert.coords : ℝ) := by
        rw [show cert.s = (cert.s - 1) + 1 by omega, sum_Ico_eq_range_shift'', ← hlen, slideSumAlphas_eq']
        refine Finset.sum_congr rfl fun k _ => by simp
      have hmain_orig := slideTeleCheckMainFast_sound (by omega : 2 ≤ cert.β₁) hβ96 hs_lo hs_hi hstop_eq hLb_eq hmain_b
      have hmain_tele := slideTeleCheckNat_sound hprof cert.dMain (.negList (slideAlphaList cert.coords))
        cert.mainT0 cert.mainP0 cert.mainPb cert.mainD _ hmain_orig
      have hmain_div :
          (∑ j ∈ Finset.Ico 1 cert.s, weightValR (.negList (slideAlphaList cert.coords)) 1 j * d j) / (cert.sAlpha : ℝ) ≤
            (((cert.xNum24 * (2 * cert.sAlpha * cert.dMain) + cert.dMain * slideSumAlphas cert.coords * cert.lnCDivPiLo) -
                (cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) +
                  (cert.s - 1) * 1391864 * (2 * cert.sAlpha * cert.dMain) +
                  cert.dMain * slideSumBetas cert.coords) : Nat) : ℝ) /
              ((cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216) := by
        have hdiv1 := div_le_div_of_nonneg_right hmain_tele (by positivity : (0 : ℝ) ≤ (cert.sAlpha : ℝ) * (cert.dMain : ℝ))
        have hlhs_eq : ((cert.dMain : ℝ) * ∑ j ∈ Finset.Ico 1 cert.s, weightValR (.negList (slideAlphaList cert.coords)) 1 j * d j) /
            ((cert.sAlpha : ℝ) * (cert.dMain : ℝ)) =
          (∑ j ∈ Finset.Ico 1 cert.s, weightValR (.negList (slideAlphaList cert.coords)) 1 j * d j) / (cert.sAlpha : ℝ) := by
          field_simp [hdMainR.ne', hsAlphaR.ne']
        rw [hlhs_eq] at hdiv1; convert hdiv1 using 1; ring
      rw [hbeta_eq, halpha_eq] at h1
      linarith [show ((slideSumBetas cert.coords : ℝ) - (slideSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) /
          ((cert.sAlpha : ℝ) * 16777216) =
        (slideSumBetas cert.coords : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
          (slideSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ) / ((cert.sAlpha : ℝ) * 16777216) by ring]
    have h2173_pow : ((2173 : ℝ) / 2000) ^ (cert.s - 1) ≤ Real.exp (((cert.s - 1 : Nat) : ℝ) * (1391864 / 16777216)) := by
      have h1 : ((2173 : ℝ) / 2000) ≤ Real.exp ((1391864 : ℝ) / 16777216) :=
        (Real.log_le_iff_le_exp (by norm_num)).mp log_2173_div_2000_le
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) h1 (cert.s - 1)
    have htot_real :
        (cert.c : ℝ) + ((cert.s - 1 : Nat) : ℝ) * (1391864 / 16777216) +
          (∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2 ≤
        (cert.xNum24 : ℝ) / 16777216 := by
      have hsub_cast :
          (((cert.xNum24 * (2 * cert.sAlpha * cert.dMain) + cert.dMain * slideSumAlphas cert.coords * cert.lnCDivPiLo) -
              (cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) +
                (cert.s - 1) * 1391864 * (2 * cert.sAlpha * cert.dMain) +
                cert.dMain * slideSumBetas cert.coords) : Nat) : ℝ) =
          ((cert.xNum24 : ℝ) * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ)) +
            (cert.dMain : ℝ) * (slideSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) -
          ((cert.c : ℝ) * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216) +
            ((cert.s - 1 : Nat) : ℝ) * 1391864 * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ)) +
            (cert.dMain : ℝ) * (slideSumBetas cert.coords : ℝ)) := by
        rw [Nat.cast_sub hbase_le]; push_cast; ring
      rw [hsub_cast] at hsum_max
      have halg :
          (cert.c : ℝ) + ((cert.s - 1 : Nat) : ℝ) * (1391864 / 16777216) +
            (((slideSumBetas cert.coords : ℝ) - (slideSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) /
                ((cert.sAlpha : ℝ) * 16777216) +
              (((cert.xNum24 : ℝ) * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ)) +
                  (cert.dMain : ℝ) * (slideSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) -
                ((cert.c : ℝ) * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216) +
                  ((cert.s - 1 : Nat) : ℝ) * 1391864 * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ)) +
                  (cert.dMain : ℝ) * (slideSumBetas cert.coords : ℝ))) /
                ((cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216)) / 2 =
          (cert.xNum24 : ℝ) / 16777216 := by
        field_simp [hsAlphaR.ne', hdMainR.ne']; ring
      linarith
    have hhexp : ((cert.s * (cert.s + 1) : Nat) : ℝ) / 2 * Real.exp ((cert.xNum24 : ℝ) / 16777216) ≤ (cert.nodeUB : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] at hexp
      push_cast at hexp ⊢; linarith
    calc
      Real.exp (cert.c : ℝ) * chernoffSR _ _ (cert.s - 1)
          ≤ Real.exp (cert.c : ℝ) * ((((cert.s * (cert.s + 1) : Nat) : ℝ) / 2) *
              ∏ j ∈ Finset.Ico 1 cert.s, (if j < cert.s then theta3 ((cert.c : ℝ) * gsRatio j) else 1)) :=
            mul_le_mul_of_nonneg_left hSR (Real.exp_pos _).le
      _ ≤ Real.exp (cert.c : ℝ) * ((((cert.s * (cert.s + 1) : Nat) : ℝ) / 2) *
            (((2173 : ℝ) / 2000) ^ (cert.s - 1) *
              Real.exp ((∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (Real.exp_pos _).le
      _ ≤ Real.exp (cert.c : ℝ) * ((((cert.s * (cert.s + 1) : Nat) : ℝ) / 2) *
            (Real.exp (((cert.s - 1 : Nat) : ℝ) * (1391864 / 16777216)) *
              Real.exp ((∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2173_pow (Real.exp_pos _).le) (by positivity))
              (Real.exp_pos _).le
      _ = (((cert.s * (cert.s + 1) : Nat) : ℝ) / 2) *
            Real.exp ((cert.c : ℝ) + ((cert.s - 1 : Nat) : ℝ) * (1391864 / 16777216) +
              (∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2) := by
            rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ (((cert.s * (cert.s + 1) : Nat) : ℝ) / 2) * Real.exp ((cert.xNum24 : ℝ) / 16777216) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htot_real) (by positivity)
      _ ≤ (cert.nodeUB : ℝ) := hhexp

@[simp] theorem mkSlideDualChernoffProfileFast_nodeUB (cert : SlideDualCert)
    (hchk : checkSlideDualCertFast cert = true)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < cert.s, 0 < gsRatio j)
    (hprof : SlideDualProfile cert.s cert.β₁ cert.slackNat (fun j => Real.log (gsRatio j))) :
    (mkSlideDualChernoffProfileFast cert hchk hpos hprof).nodeUB = cert.nodeUB := rfl

#print axioms mkSlideDualChernoffProfileFast

end HermiteSVP.Bkz.SlideDualFastCheck
