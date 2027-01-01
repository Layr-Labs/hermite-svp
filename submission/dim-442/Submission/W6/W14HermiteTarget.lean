import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 442` Hermite Multiplier (`gamma = 516883 / 10000 = 51.688300`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x21` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `132379422` (`gamma_exact = 51.687409 <= 51.688300`).

Strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
-/

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W14.HermiteTarget

open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem HermiteSVP.W8.Poly180
open HermiteSVP.W14.SdbkzChord HermiteSVP.W14.OuterSched

def W14_EPS_PRE   : Nat := 1024
def W14_EPS_172   : Nat := 44000
def W14_D_FIN     : Nat := 172
def W14_GAMMA_NUM : Nat := 516883
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 21 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨172, 172, W14_EPS_172⟩
  ]

/-! ### Section 1: Generic Zero-Division `Nat` Super-Fixed-Point & Perron Contraction Engine -/

private def ListRealBound (S F E : List Nat) (α : ℝ) : Prop :=
  ∀ r, (S.getD r 0 : ℝ) ≤ (F.getD r 0 : ℝ) + α * (E.getD r 0 : ℝ)

private theorem ListRealBound_cons {a f e : Nat} {as fs es : List Nat} {α : ℝ}
    (h0 : (a : ℝ) ≤ (f : ℝ) + α * (e : ℝ)) (htl : ListRealBound as fs es α) :
    ListRealBound (a :: as) (f :: fs) (e :: es) α := by
  intro r
  cases r with
  | zero => simpa [List.getD] using h0
  | succ r' => simpa [List.getD] using htl r'

private theorem ListRealBound_drop {S F E : List Nat} {α : ℝ} (b : Nat)
    (h : ListRealBound S F E α) :
    ListRealBound (S.drop b) (F.drop b) (E.drop b) α := by
  intro r
  have hr := h (b + r)
  simpa [List.getD, List.getElem?_drop] using hr

private theorem ListRealBound_reverse {A F E : List Nat} {α : ℝ} (hα : 0 ≤ α)
    (hAF : A.length = F.length) (hAE : A.length = E.length)
    (h : ListRealBound A F E α) :
    ListRealBound A.reverse F.reverse E.reverse α := by
  intro r
  by_cases hr : r < A.length
  · have hidx : A.length - 1 - r < A.length := by omega
    have h1 : A.reverse.getD r 0 = A.getD (A.length - 1 - r) 0 := by
      simp only [List.getD, List.getElem?_eq_getElem (by simp; omega : r < A.reverse.length),
        List.getElem?_eq_getElem hidx, List.getElem_reverse, Option.getD_some]
    have h2 : F.reverse.getD r 0 = F.getD (A.length - 1 - r) 0 := by
      have hFr : r < F.reverse.length := by simp [← hAF, hr]
      have hFi : A.length - 1 - r < F.length := by omega
      simp only [List.getD, List.getElem?_eq_getElem hFr, List.getElem?_eq_getElem hFi,
        List.getElem_reverse, Option.getD_some]
      congr 1; omega
    have h3 : E.reverse.getD r 0 = E.getD (A.length - 1 - r) 0 := by
      have hEr : r < E.reverse.length := by simp [← hAE, hr]
      have hEi : A.length - 1 - r < E.length := by omega
      simp only [List.getD, List.getElem?_eq_getElem hEr, List.getElem?_eq_getElem hEi,
        List.getElem_reverse, Option.getD_some]
      congr 1; omega
    rw [h1, h2, h3]
    exact h (A.length - 1 - r)
  · have h0 : A.reverse.getD r 0 = 0 := by
      simp only [List.getD, List.getElem?_eq_none (by simp; omega : A.reverse.length ≤ r), Option.getD_none]
    rw [h0]
    positivity

private theorem nat_div_cast_le (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private def checkFPTail : Nat → List Nat → Nat → List Nat → Bool
  | _, [], _, [_] => true
  | L, c :: cs, fPrev, fCur :: fs =>
    let l1 := Nat.sub L 1
    match Nat.ble (Nat.add (Nat.add (Nat.mul l1 fPrev) l1) (Nat.mul L c)) (Nat.mul L fCur) with
    | true => checkFPTail l1 cs fCur fs
    | false => false
  | _, _, _, _ => false

private def checkFPBulk (b b1 cTerm : Nat) (tailC : List Nat) : Nat → Nat → List Nat → List Nat → Bool
  | 0, fPrev, fs, _ => checkFPTail b tailC fPrev fs
  | Nat.succ rem, fPrev, fCur :: fs, t :: ts =>
    match Nat.ble (Nat.add (Nat.add (Nat.mul b1 fPrev) t) cTerm) (Nat.mul b fCur) with
    | true => checkFPBulk b b1 cTerm tailC rem fCur fs ts
    | false => false
  | Nat.succ _, _, _, _ => false

private def checkEigenTail (p : Nat) : Nat → List Nat → Nat → List Nat → Bool
  | _, [], _, [_] => true
  | L, _ :: cs, ePrev, eCur :: es =>
    let l1 := Nat.sub L 1
    match Nat.ble (Nat.mul (Nat.mul l1 p) ePrev) (Nat.mul (Nat.mul L p) eCur) with
    | true => checkEigenTail p l1 cs eCur es
    | false => false
  | _, _, _, _ => false

private def checkEigenBulk (b b1p bp q : Nat) (tailC : List Nat) : Nat → Nat → List Nat → List Nat → Bool
  | 0, ePrev, es, _ => checkEigenTail (Nat.div bp b) b tailC ePrev es
  | Nat.succ rem, ePrev, eCur :: es, t :: ts =>
    match Nat.ble (Nat.add (Nat.mul b1p ePrev) (Nat.mul q t)) (Nat.mul bp eCur) with
    | true => checkEigenBulk b b1p bp q tailC rem eCur es ts
    | false => false
  | Nat.succ _, _, _, _ => false

private theorem perron_step_real {L l1 c prev t fPrev ft fCur ePrev et eCur p q : Nat} {α : ℝ}
    (hL : 0 < L) (_hl1 : l1 = L - 1) (hq : 0 < q) (hα : 0 ≤ α)
    (hprev : (prev : ℝ) ≤ (fPrev : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (ePrev : ℝ))
    (ht : (t : ℝ) ≤ (ft : ℝ) + α * (et : ℝ))
    (hfp : l1 * fPrev + ft + l1 + L * c ≤ L * fCur)
    (heig : l1 * p * ePrev + q * et ≤ L * p * eCur) :
    (((l1 * prev + t + l1) / L + c : Nat) : ℝ) ≤
      (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hdiv : (((l1 * prev + t + l1) / L : Nat) : ℝ) ≤ ((l1 * prev + t + l1 : Nat) : ℝ) / (L : ℝ) :=
    nat_div_cast_le _ L hL
  have hfpR : (l1 : ℝ) * (fPrev : ℝ) + (ft : ℝ) + (l1 : ℝ) + (L : ℝ) * (c : ℝ) ≤ (L : ℝ) * (fCur : ℝ) := by
    exact_mod_cast hfp
  have heigR : (l1 : ℝ) * (p : ℝ) * (ePrev : ℝ) + (q : ℝ) * (et : ℝ) ≤ (L : ℝ) * (p : ℝ) * (eCur : ℝ) := by
    exact_mod_cast heig
  have hmul : (L : ℝ) * ((((l1 * prev + t + l1) / L + c : Nat) : ℝ)) ≤
      (l1 : ℝ) * (prev : ℝ) + (t : ℝ) + (l1 : ℝ) + (L : ℝ) * (c : ℝ) := by
    have h1 : ((((l1 * prev + t + l1) / L + c : Nat) : ℝ)) ≤
        ((l1 * prev + t + l1 : Nat) : ℝ) / (L : ℝ) + (c : ℝ) := by
      rw [Nat.cast_add]; linarith
    have h2 : (L : ℝ) * (((l1 * prev + t + l1 : Nat) : ℝ) / (L : ℝ) + (c : ℝ)) =
        (l1 : ℝ) * (prev : ℝ) + (t : ℝ) + (l1 : ℝ) + (L : ℝ) * (c : ℝ) := by
      rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hL_pos)]; push_cast; ring
    nlinarith
  have hcomb : (l1 : ℝ) * (prev : ℝ) + (t : ℝ) + (l1 : ℝ) + (L : ℝ) * (c : ℝ) ≤
      (L : ℝ) * ((fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ)) := by
    have h1 : (l1 : ℝ) * (prev : ℝ) ≤ (l1 : ℝ) * ((fPrev : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (ePrev : ℝ)) :=
      mul_le_mul_of_nonneg_left hprev (Nat.cast_nonneg l1)
    have h2 : (α / (q : ℝ)) * ((l1 : ℝ) * (p : ℝ) * (ePrev : ℝ) + (q : ℝ) * (et : ℝ)) ≤
        (α / (q : ℝ)) * ((L : ℝ) * (p : ℝ) * (eCur : ℝ)) :=
      mul_le_mul_of_nonneg_left heigR (div_nonneg hα (le_of_lt hq_pos))
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hid1 : (l1 : ℝ) * ((fPrev : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (ePrev : ℝ)) + ((ft : ℝ) + α * (et : ℝ)) +
        (l1 : ℝ) + (L : ℝ) * (c : ℝ) =
        ((l1 : ℝ) * (fPrev : ℝ) + (ft : ℝ) + (l1 : ℝ) + (L : ℝ) * (c : ℝ)) +
        (α / (q : ℝ)) * ((l1 : ℝ) * (p : ℝ) * (ePrev : ℝ) + (q : ℝ) * (et : ℝ)) := by
      field_simp [hq_ne]; ring
    have hid2 : (L : ℝ) * (fCur : ℝ) + (α / (q : ℝ)) * ((L : ℝ) * (p : ℝ) * (eCur : ℝ)) =
        (L : ℝ) * ((fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ)) := by
      field_simp [hq_ne]
    linarith
  nlinarith

private theorem reverseAux_singleton {α : Type _} (x : α) (xs : List α) :
    List.reverseAux [x] xs = x :: xs := rfl

private theorem reverseAux_nil_eq_reverse {α : Type _} (xs : List α) :
    List.reverseAux xs [] = xs.reverse := rfl

private theorem reverseAux_singleton_eq_reverse_cons {α : Type _} (xs : List α) (x : α) :
    List.reverseAux xs [x] = (x :: xs).reverse := rfl

private theorem gsTailRaw_perron (p q : Nat) (hq : 0 < q) (α : ℝ) (hα : 0 ≤ α) :
    ∀ (L : Nat) (cs : List Nat) (prev fPrev ePrev : Nat)
      (rest fRest eRest fs es : List Nat),
      cs.length < L →
      rest.length = fRest.length →
      rest.length = eRest.length →
      ListRealBound (prev :: rest) (fPrev :: fRest) (ePrev :: eRest) ((p : ℝ) / (q : ℝ) * α) →
      checkFPTail L cs fPrev fs = true →
      checkEigenTail p L cs ePrev es = true →
      ListRealBound (gsTailRaw L cs (prev :: rest))
        (List.reverseAux (fPrev :: fRest) fs)
        (List.reverseAux (ePrev :: eRest) es)
        ((p : ℝ) / (q : ℝ) * α)
  | _, [], prev, fPrev, ePrev, rest, fRest, eRest, fs, es, _, hlenF, hlenE, hacc, hfp, heig => by
    cases fs with
    | nil => simp [checkFPTail] at hfp
    | cons fLast fs' =>
      cases fs' with
      | cons _ _ => simp [checkFPTail] at hfp
      | nil =>
        cases es with
        | nil => simp [checkEigenTail] at heig
        | cons eLast es' =>
          cases es' with
          | cons _ _ => simp [checkEigenTail] at heig
          | nil =>
            unfold gsTailRaw
            rw [reverseAux_nil_eq_reverse, reverseAux_singleton_eq_reverse_cons,
              reverseAux_singleton_eq_reverse_cons]
            have hρ : 0 ≤ (p : ℝ) / (q : ℝ) * α := by positivity
            have h0 : ListRealBound (0 :: prev :: rest) (fLast :: fPrev :: fRest) (eLast :: ePrev :: eRest)
                ((p : ℝ) / (q : ℝ) * α) :=
              ListRealBound_cons (by simp; positivity) hacc
            exact ListRealBound_reverse hρ (by simp [hlenF]) (by simp [hlenE]) h0
  | L, c :: cs, prev, fPrev, ePrev, rest, fRest, eRest, fs, es, hlen, hlenF, hlenE, hacc, hfp, heig => by
    cases fs with
    | nil => simp [checkFPTail] at hfp
    | cons fCur fs' =>
      cases es with
      | nil => simp [checkEigenTail] at heig
      | cons eCur es' =>
        simp only [checkFPTail] at hfp
        split at hfp
        · rename_i hfp_step
          simp only [checkEigenTail] at heig
          split at heig
          · rename_i heig_step
            have hfp_nat : (L - 1) * fPrev + 0 + (L - 1) + L * c ≤ L * fCur := by
              have h := Nat.le_of_ble_eq_true hfp_step
              change ((L - 1) * fPrev + (L - 1)) + L * c ≤ L * fCur at h
              omega
            have heig_nat : (L - 1) * p * ePrev + q * 0 ≤ L * p * eCur := by
              have h := Nat.le_of_ble_eq_true heig_step
              change ((L - 1) * p) * ePrev ≤ (L * p) * eCur at h
              omega
            have hprev : (prev : ℝ) ≤ (fPrev : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (ePrev : ℝ) := by
              simpa [List.getD] using hacc 0
            have hval : ((((L - 1) * prev + 0 + (L - 1)) / L + c : Nat) : ℝ) ≤
                (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) :=
              perron_step_real (by simp at hlen; omega) rfl hq hα hprev (by simp) hfp_nat heig_nat
            have hval' : ((Nat.add (Nat.div (Nat.add (Nat.mul (Nat.sub L 1) prev) (Nat.sub L 1)) L) c : Nat) : ℝ) ≤
                (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) := by
              change ((((L - 1) * prev + (L - 1)) / L + c : Nat) : ℝ) ≤ _
              simpa [Nat.add_zero] using hval
            have hacc' := ListRealBound_cons hval' hacc
            simp only [gsTailRaw]
            exact gsTailRaw_perron p q hq α hα (Nat.sub L 1) cs _ fCur eCur
              (prev :: rest) (fPrev :: fRest) (ePrev :: eRest) fs' es'
              (by change cs.length < L - 1; simp at hlen; omega)
              (by simp [hlenF]) (by simp [hlenE]) hacc' hfp heig
          · simp at heig
        · simp at hfp

private theorem gsBulkRaw_perron (b b1 cBulk cTerm b1p bp p q : Nat) (tailC : List Nat)
    (hb : 1 ≤ b) (hb1 : b1 = b - 1) (hcTerm : cTerm = b1 + b * cBulk)
    (hb1p : b1p = b1 * p) (hbp : bp = b * p) (hq : 0 < q)
    (htail : tailC.length < b) (α : ℝ) (hα : 0 ≤ α) :
    ∀ (rem prev fPrev ePrev : Nat) (rest fRest eRest fs es sTail fTail eTail : List Nat),
      rest.length = fRest.length →
      rest.length = eRest.length →
      ListRealBound (prev :: rest) (fPrev :: fRest) (ePrev :: eRest) ((p : ℝ) / (q : ℝ) * α) →
      ListRealBound sTail fTail eTail α →
      checkFPBulk b b1 cTerm tailC rem fPrev fs fTail = true →
      checkEigenBulk b b1p bp q tailC rem ePrev es eTail = true →
      ListRealBound (gsTailRaw b tailC (gsBulkRaw b b1 cBulk rem sTail (prev :: rest)))
        (List.reverseAux (fPrev :: fRest) fs)
        (List.reverseAux (ePrev :: eRest) es)
        ((p : ℝ) / (q : ℝ) * α)
  | 0, prev, fPrev, ePrev, rest, fRest, eRest, fs, es, sTail, fTail, eTail,
      hlenF, hlenE, hacc, _, hfp, heig => by
    simp only [gsBulkRaw, checkFPBulk, checkEigenBulk] at hfp heig ⊢
    have hdiv : Nat.div bp b = p := by
      rw [hbp]; exact Nat.mul_div_cancel_left p (by omega)
    rw [hdiv] at heig
    exact gsTailRaw_perron p q hq α hα b tailC prev fPrev ePrev rest fRest eRest fs es
      htail hlenF hlenE hacc hfp heig
  | Nat.succ rem, prev, fPrev, ePrev, rest, fRest, eRest, fs, es, sTail, fTail, eTail,
      hlenF, hlenE, hacc, htailB, hfp, heig => by
    cases fs with
    | nil => simp [checkFPBulk] at hfp
    | cons fCur fs' =>
      cases fTail with
      | nil => simp [checkFPBulk] at hfp
      | cons ft fts =>
        cases es with
        | nil => simp [checkEigenBulk] at heig
        | cons eCur es' =>
          cases eTail with
          | nil => simp [checkEigenBulk] at heig
          | cons et ets =>
            simp only [checkFPBulk] at hfp
            split at hfp
            · rename_i hfp_step
              simp only [checkEigenBulk] at heig
              split at heig
              · rename_i heig_step
                have hfp_nat : b1 * fPrev + ft + b1 + b * cBulk ≤ b * fCur := by
                  have h := Nat.le_of_ble_eq_true hfp_step
                  change (b1 * fPrev + ft) + cTerm ≤ b * fCur at h
                  omega
                have heig_nat : b1 * p * ePrev + q * et ≤ b * p * eCur := by
                  have h := Nat.le_of_ble_eq_true heig_step
                  change b1p * ePrev + q * et ≤ bp * eCur at h
                  rw [hb1p, hbp] at h; exact h
                have hprev : (prev : ℝ) ≤ (fPrev : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (ePrev : ℝ) := by
                  simpa [List.getD] using hacc 0
                cases sTail with
                | nil =>
                  have hval : (((b1 * prev + 0 + b1) / b + cBulk : Nat) : ℝ) ≤
                      (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) :=
                    perron_step_real (by omega) hb1 hq hα hprev (by simp; positivity) hfp_nat heig_nat
                  have hval' : ((Nat.add (Nat.div (Nat.add (Nat.mul b1 prev) b1) b) cBulk : Nat) : ℝ) ≤
                      (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) := by
                    change (((b1 * prev + b1) / b + cBulk : Nat) : ℝ) ≤ _
                    simpa [Nat.add_zero] using hval
                  have hacc' := ListRealBound_cons hval' hacc
                  have htailB' : ListRealBound [] fts ets α := fun r => by simp [List.getD]; positivity
                  simp only [gsBulkRaw]
                  exact gsBulkRaw_perron b b1 cBulk cTerm b1p bp p q tailC hb hb1 hcTerm hb1p hbp hq htail α hα
                    rem _ fCur eCur (prev :: rest) (fPrev :: fRest) (ePrev :: eRest) fs' es' [] fts ets
                    (by simp [hlenF]) (by simp [hlenE]) hacc' htailB' hfp heig
                | cons t ts =>
                  have ht : (t : ℝ) ≤ (ft : ℝ) + α * (et : ℝ) := by
                    simpa [List.getD] using htailB 0
                  have hval : (((b1 * prev + t + b1) / b + cBulk : Nat) : ℝ) ≤
                      (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) :=
                    perron_step_real (by omega) hb1 hq hα hprev ht hfp_nat heig_nat
                  have hval' : ((Nat.add (Nat.div (Nat.add (Nat.add (Nat.mul b1 prev) t) b1) b) cBulk : Nat) : ℝ) ≤
                      (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) := hval
                  have hacc' := ListRealBound_cons hval' hacc
                  have htailB' : ListRealBound ts fts ets α := fun r => by
                    simpa [List.getD] using htailB (r + 1)
                  simp only [gsBulkRaw]
                  exact gsBulkRaw_perron b b1 cBulk cTerm b1p bp p q tailC hb hb1 hcTerm hb1p hbp hq htail α hα
                    rem _ fCur eCur (prev :: rest) (fPrev :: fRest) (ePrev :: eRest) fs' es' ts fts ets
                    (by simp [hlenF]) (by simp [hlenE]) hacc' htailB' hfp heig
              · simp at heig
            · simp at hfp

private theorem mkTailCRaw_length (epsP : Nat) : ∀ b, 1 ≤ b → (mkTailCRaw epsP b).length = b - 1
  | 0, h => by omega
  | 1, _ => rfl
  | b' + 2, _ => by simp [mkTailCRaw, mkTailCRaw_length epsP (b' + 1) (by omega)]

private theorem gsPrimalTourEps_perron
    {s b epsP s_sub_b b1 cBulk cTerm b1p bp p q : Nat} {tailC : List Nat}
    {f0 e0 : Nat} {fTail eTail : List Nat}
    (hb : 1 ≤ b) (hbs : b ≤ s)
    (hsb : s_sub_b = s - b) (hb1 : b1 = b - 1)
    (hc : cBulk = lnGbHiLit180 b + epsP) (ht : tailC = mkTailCRaw epsP b)
    (hcTerm : cTerm = b1 + b * cBulk) (hb1p : b1p = b1 * p) (hbp : bp = b * p) (hq : 0 < q)
    (hfp : checkFPBulk b b1 cTerm tailC s_sub_b f0 fTail ((f0 :: fTail).drop b) = true)
    (heig : checkEigenBulk b b1p bp q tailC s_sub_b e0 eTail ((e0 :: eTail).drop b) = true)
    {S : List Nat} {α : ℝ} (hα : 0 ≤ α)
    (hS : ListRealBound S (f0 :: fTail) (e0 :: eTail) α) :
    ListRealBound (gsPrimalTourEps s b epsP S) (f0 :: fTail) (e0 :: eTail) ((p : ℝ) / (q : ℝ) * α) := by
  rw [gsPrimalTourEps_eq_raw hb hbs hsb hb1 hc ht S]
  unfold gsTourRaw
  have htail_len : tailC.length < b := by rw [ht, mkTailCRaw_length epsP b hb]; omega
  have hacc0 : ListRealBound [0] [f0] [e0] ((p : ℝ) / (q : ℝ) * α) := by
    intro r; cases r with
    | zero => simp [List.getD]; positivity
    | succ _ => simp [List.getD]
  have hres := gsBulkRaw_perron b b1 cBulk cTerm b1p bp p q tailC hb hb1 hcTerm hb1p hbp hq htail_len α hα
    s_sub_b 0 f0 e0 [] [] [] fTail eTail (S.drop b) ((f0 :: fTail).drop b) ((e0 :: eTail).drop b)
    rfl rfl hacc0 (ListRealBound_drop b hS) hfp heig
  rw [reverseAux_singleton, reverseAux_singleton] at hres
  exact hres

private theorem runPrimalTours_perron
    {s b epsP s_sub_b b1 cBulk cTerm b1p bp p q : Nat} {tailC : List Nat}
    {f0 e0 : Nat} {fTail eTail : List Nat}
    (hb : 1 ≤ b) (hbs : b ≤ s)
    (hsb : s_sub_b = s - b) (hb1 : b1 = b - 1)
    (hc : cBulk = lnGbHiLit180 b + epsP) (ht : tailC = mkTailCRaw epsP b)
    (hcTerm : cTerm = b1 + b * cBulk) (hb1p : b1p = b1 * p) (hbp : bp = b * p) (hq : 0 < q)
    (hfp : checkFPBulk b b1 cTerm tailC s_sub_b f0 fTail ((f0 :: fTail).drop b) = true)
    (heig : checkEigenBulk b b1p bp q tailC s_sub_b e0 eTail ((e0 :: eTail).drop b) = true) :
    ∀ (t : Nat) {S : List Nat} {α : ℝ}, 0 ≤ α →
      ListRealBound S (f0 :: fTail) (e0 :: eTail) α →
      ListRealBound (runPrimalTours s b epsP t S) (f0 :: fTail) (e0 :: eTail) (((p : ℝ) / (q : ℝ)) ^ t * α)
  | 0, _, _, _, hS => by simpa [runPrimalTours] using hS
  | t + 1, S, α, hα, hS => by
    unfold runPrimalTours
    have h1 := gsPrimalTourEps_perron hb hbs hsb hb1 hc ht hcTerm hb1p hbp hq hfp heig hα hS
    have h2 := runPrimalTours_perron hb hbs hsb hb1 hc ht hcTerm hb1p hbp hq hfp heig t (by positivity) h1
    have hpow : ((p : ℝ) / (q : ℝ)) ^ t * ((p : ℝ) / (q : ℝ) * α) = ((p : ℝ) / (q : ℝ)) ^ (t + 1) * α := by ring
    rwa [hpow] at h2

private def checkInitBound (D A : Nat) : List Nat → List Nat → List Nat → Bool
  | [], _, _ => true
  | s :: ss, f :: fs, e :: es =>
    match Nat.ble (Nat.mul D s) (Nat.add (Nat.mul D f) (Nat.mul A e)) with
    | true => checkInitBound D A ss fs es
    | false => false
  | _ :: _, _, _ => false

private theorem checkInitBound_sound {D A : Nat} (hD : 0 < D) :
    ∀ (S F E : List Nat), checkInitBound D A S F E = true →
      ListRealBound S F E ((A : ℝ) / (D : ℝ))
  | [], F, E, _ => fun r => by simp [List.getD]; positivity
  | s :: ss, f :: fs, e :: es, h => by
    simp only [checkInitBound] at h
    split at h
    · rename_i hstep
      have hnat : D * s ≤ D * f + A * e := Nat.le_of_ble_eq_true hstep
      have h0 : (s : ℝ) ≤ (f : ℝ) + ((A : ℝ) / (D : ℝ)) * (e : ℝ) := by
        have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
        have hR : (D : ℝ) * (s : ℝ) ≤ (D : ℝ) * (f : ℝ) + (A : ℝ) * (e : ℝ) := by exact_mod_cast hnat
        have hR2 : (D : ℝ) * (s : ℝ) ≤ (D : ℝ) * ((f : ℝ) + ((A : ℝ) / (D : ℝ)) * (e : ℝ)) := by
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hD_pos)]
          exact hR
        nlinarith
      exact ListRealBound_cons h0 (checkInitBound_sound hD ss fs es h)
    · simp at h
  | _ :: _, [], _, h => by simp [checkInitBound] at h
  | _ :: _, _ :: _, [], h => by simp [checkInitBound] at h

private def checkOutBound (D B : Nat) : List Nat → List Nat → List Nat → Bool
  | [], [], _ => true
  | f :: fs, e :: es, u :: us =>
    match Nat.ble (Nat.add (Nat.mul D f) (Nat.mul B e)) (Nat.mul D u) with
    | true => checkOutBound D B fs es us
    | false => false
  | _, _, _ => false

private theorem checkOutBound_sound {D B : Nat} (hD : 0 < D) :
    ∀ (F E U : List Nat), checkOutBound D B F E U = true →
      ∀ r, (F.getD r 0 : ℝ) + ((B : ℝ) / (D : ℝ)) * (E.getD r 0 : ℝ) ≤ (U.getD r 0 : ℝ)
  | [], [], U, _ => fun r => by simp [List.getD]
  | f :: fs, e :: es, u :: us, h => by
    simp only [checkOutBound] at h
    split at h
    · rename_i hstep
      have hnat : D * f + B * e ≤ D * u := Nat.le_of_ble_eq_true hstep
      have h0 : (f : ℝ) + ((B : ℝ) / (D : ℝ)) * (e : ℝ) ≤ (u : ℝ) := by
        have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
        have hR : (D : ℝ) * (f : ℝ) + (B : ℝ) * (e : ℝ) ≤ (D : ℝ) * (u : ℝ) := by exact_mod_cast hnat
        have hR2 : (D : ℝ) * ((f : ℝ) + ((B : ℝ) / (D : ℝ)) * (e : ℝ)) ≤ (D : ℝ) * (u : ℝ) := by
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hD_pos)]
          exact hR
        nlinarith
      intro r
      cases r with
      | zero => simpa [List.getD] using h0
      | succ r' => simpa [List.getD] using checkOutBound_sound hD fs es us h r'
    · simp at h
  | [], _ :: _, _, h => by simp [checkOutBound] at h
  | _ :: _, [], _, h => by simp [checkOutBound] at h
  | _ :: _, _ :: _, [], h => by simp [checkOutBound] at h

private theorem perron_stage_le
    {s b epsP s_sub_b b1 cBulk cTerm b1p bp p q D A B t : Nat} {tailC : List Nat}
    {f0 e0 : Nat} {fTail eTail S_in U : List Nat}
    (hb : 1 ≤ b) (hbs : b ≤ s)
    (hsb : s_sub_b = s - b) (hb1 : b1 = b - 1)
    (hc : cBulk = lnGbHiLit180 b + epsP) (ht : tailC = mkTailCRaw epsP b)
    (hcTerm : cTerm = b1 + b * cBulk) (hb1p : b1p = b1 * p) (hbp : bp = b * p)
    (hq : 0 < q) (hD : 0 < D)
    (hfp : checkFPBulk b b1 cTerm tailC s_sub_b f0 fTail ((f0 :: fTail).drop b) = true)
    (heig : checkEigenBulk b b1p bp q tailC s_sub_b e0 eTail ((e0 :: eTail).drop b) = true)
    (hinit : checkInitBound D A S_in (f0 :: fTail) (e0 :: eTail) = true)
    (hpow : A * p ^ t ≤ B * q ^ t)
    (hout : checkOutBound D B (f0 :: fTail) (e0 :: eTail) U = true) :
    ∀ r ≤ s, (runPrimalTours s b epsP t S_in).getD r 0 ≤ U.getD r 0 := by
  have hS0 := checkInitBound_sound hD S_in (f0 :: fTail) (e0 :: eTail) hinit
  have hSt := runPrimalTours_perron hb hbs hsb hb1 hc ht hcTerm hb1p hbp hq hfp heig t (by positivity) hS0
  have hcoef : ((p : ℝ) / (q : ℝ)) ^ t * ((A : ℝ) / (D : ℝ)) ≤ (B : ℝ) / (D : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) ^ t := pow_pos (Nat.cast_pos.mpr hq) t
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hpowR : (A : ℝ) * (p : ℝ) ^ t ≤ (B : ℝ) * (q : ℝ) ^ t := by exact_mod_cast hpow
    rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (mul_pos hq_pos hD_pos) hD_pos]
    nlinarith
  have houtR := checkOutBound_sound hD (f0 :: fTail) (e0 :: eTail) U hout
  intro r _
  have h1 := hSt r
  have h2 : ((p : ℝ) / (q : ℝ)) ^ t * ((A : ℝ) / (D : ℝ)) * ((e0 :: eTail).getD r 0 : ℝ) ≤
      ((B : ℝ) / (D : ℝ)) * ((e0 :: eTail).getD r 0 : ℝ) :=
    mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
  have h3 := houtR r
  exact_mod_cast (show ((runPrimalTours s b epsP t S_in).getD r 0 : ℝ) ≤ (U.getD r 0 : ℝ) by linarith)

/-! ### Section 2: Pure-`Nat` Super-Fixed-Point Lemma for Stage 1 (`52 × 20`) -/

private theorem gsTailRaw_superFP :
    ∀ (L : Nat) (cs : List Nat) (prev fPrev : Nat) (rest fRest fs : List Nat),
      cs.length < L →
      rest.length = fRest.length →
      (∀ r, (prev :: rest).getD r 0 ≤ (fPrev :: fRest).getD r 0) →
      checkFPTail L cs fPrev fs = true →
      ∀ r, (gsTailRaw L cs (prev :: rest)).getD r 0 ≤ (List.reverseAux (fPrev :: fRest) fs).getD r 0
  | _, [], prev, fPrev, rest, fRest, fs, _, hlenF, hacc, hfp => by
    cases fs with
    | nil => simp [checkFPTail] at hfp
    | cons fLast fs' =>
      cases fs' with
      | cons _ _ => simp [checkFPTail] at hfp
      | nil =>
        unfold gsTailRaw
        rw [reverseAux_nil_eq_reverse, reverseAux_singleton_eq_reverse_cons]
        have haccR : ListRealBound (0 :: prev :: rest) (fLast :: fPrev :: fRest) (fLast :: fPrev :: fRest) 0 := by
          intro r
          cases r with
          | zero => simp [List.getD]
          | succ r' =>
            have hr := hacc r'
            simpa [List.getD] using (Nat.cast_le (α := ℝ).mpr hr)
        have hrev := ListRealBound_reverse (le_refl 0) (by simp [hlenF]) (by simp [hlenF]) haccR
        intro r
        have hr := hrev r
        simp only [zero_mul, add_zero] at hr
        exact_mod_cast hr
  | L, c :: cs, prev, fPrev, rest, fRest, fs, hlen, hlenF, hacc, hfp => by
    cases fs with
    | nil => simp [checkFPTail] at hfp
    | cons fCur fs' =>
      simp only [checkFPTail] at hfp
      split at hfp
      · rename_i hfp_step
        have hLpos : 0 < L := by simp at hlen; omega
        have hfp_nat : (L - 1) * fPrev + (L - 1) + L * c ≤ L * fCur := Nat.le_of_ble_eq_true hfp_step
        have hprev : prev ≤ fPrev := by simpa [List.getD] using hacc 0
        have hsum : (L - 1) * prev + (L - 1) + L * c ≤ L * fCur := by
          have := Nat.mul_le_mul_left (L - 1) hprev
          omega
        have hval : ((L - 1) * prev + (L - 1)) / L + c ≤ fCur := by
          rw [← Nat.add_mul_div_left _ _ hLpos]
          exact Nat.le_trans (Nat.div_le_div_right hsum) (by rw [Nat.mul_div_cancel_left _ hLpos])
        have hacc' : ∀ r, (Nat.add (Nat.div (Nat.add (Nat.mul (Nat.sub L 1) prev) (Nat.sub L 1)) L) c :: prev :: rest).getD r 0 ≤
            (fCur :: fPrev :: fRest).getD r 0 := by
          intro r; cases r with
          | zero => change ((L - 1) * prev + (L - 1)) / L + c ≤ fCur; exact hval
          | succ r' => simpa [List.getD] using hacc r'
        simp only [gsTailRaw]
        exact gsTailRaw_superFP (Nat.sub L 1) cs _ fCur (prev :: rest) (fPrev :: fRest) fs'
          (by change cs.length < L - 1; simp at hlen; omega) (by simp [hlenF]) hacc' hfp
      · simp at hfp

private theorem gsBulkRaw_superFP (b b1 cBulk cTerm : Nat) (tailC : List Nat)
    (hb : 1 ≤ b) (hb1 : b1 = b - 1) (hcTerm : cTerm = b1 + b * cBulk) (htail : tailC.length < b) :
    ∀ (rem prev fPrev : Nat) (rest fRest fs sTail fTail : List Nat),
      rest.length = fRest.length →
      (∀ r, (prev :: rest).getD r 0 ≤ (fPrev :: fRest).getD r 0) →
      (∀ r, sTail.getD r 0 ≤ fTail.getD r 0) →
      checkFPBulk b b1 cTerm tailC rem fPrev fs fTail = true →
      ∀ r, (gsTailRaw b tailC (gsBulkRaw b b1 cBulk rem sTail (prev :: rest))).getD r 0 ≤
        (List.reverseAux (fPrev :: fRest) fs).getD r 0
  | 0, prev, fPrev, rest, fRest, fs, _, _, hlenF, hacc, _, hfp => by
    simp only [gsBulkRaw, checkFPBulk] at hfp ⊢
    exact gsTailRaw_superFP b tailC prev fPrev rest fRest fs htail hlenF hacc hfp
  | Nat.succ rem, prev, fPrev, rest, fRest, fs, sTail, fTail, hlenF, hacc, htailLe, hfp => by
    cases fs with
    | nil => simp [checkFPBulk] at hfp
    | cons fCur fs' =>
      cases fTail with
      | nil => simp [checkFPBulk] at hfp
      | cons ft fts =>
        simp only [checkFPBulk] at hfp
        split at hfp
        · rename_i hfp_step
          have hbpos : 0 < b := by omega
          have hfp_nat : b1 * fPrev + ft + b1 + b * cBulk ≤ b * fCur := by
            have h := Nat.le_of_ble_eq_true hfp_step
            change (b1 * fPrev + ft) + cTerm ≤ b * fCur at h
            omega
          have hprev : prev ≤ fPrev := by simpa [List.getD] using hacc 0
          cases sTail with
          | nil =>
            have hsum : b1 * prev + b1 + b * cBulk ≤ b * fCur := by
              have := Nat.mul_le_mul_left b1 hprev
              omega
            have hval : (b1 * prev + b1) / b + cBulk ≤ fCur := by
              rw [← Nat.add_mul_div_left _ _ hbpos]
              exact Nat.le_trans (Nat.div_le_div_right hsum) (by rw [Nat.mul_div_cancel_left _ hbpos])
            have hacc' : ∀ r, (Nat.add (Nat.div (Nat.add (Nat.mul b1 prev) b1) b) cBulk :: prev :: rest).getD r 0 ≤
                (fCur :: fPrev :: fRest).getD r 0 := by
              intro r; cases r with
              | zero => change (b1 * prev + b1) / b + cBulk ≤ fCur; exact hval
              | succ r' => simpa [List.getD] using hacc r'
            simp only [gsBulkRaw]
            exact gsBulkRaw_superFP b b1 cBulk cTerm tailC hb hb1 hcTerm htail
              rem _ fCur (prev :: rest) (fPrev :: fRest) fs' [] fts
              (by simp [hlenF]) hacc' (fun r => by simp [List.getD]) hfp
          | cons t ts =>
            have ht : t ≤ ft := by simpa [List.getD] using htailLe 0
            have hsum : b1 * prev + t + b1 + b * cBulk ≤ b * fCur := by
              have := Nat.mul_le_mul_left b1 hprev
              omega
            have hval : (b1 * prev + t + b1) / b + cBulk ≤ fCur := by
              rw [← Nat.add_mul_div_left _ _ hbpos]
              exact Nat.le_trans (Nat.div_le_div_right hsum) (by rw [Nat.mul_div_cancel_left _ hbpos])
            have hacc' : ∀ r, (Nat.add (Nat.div (Nat.add (Nat.add (Nat.mul b1 prev) t) b1) b) cBulk :: prev :: rest).getD r 0 ≤
                (fCur :: fPrev :: fRest).getD r 0 := by
              intro r; cases r with
              | zero => change (b1 * prev + t + b1) / b + cBulk ≤ fCur; exact hval
              | succ r' => simpa [List.getD] using hacc r'
            have htailLe' : ∀ r, ts.getD r 0 ≤ fts.getD r 0 := fun r => by
              simpa [List.getD] using htailLe (r + 1)
            simp only [gsBulkRaw]
            exact gsBulkRaw_superFP b b1 cBulk cTerm tailC hb hb1 hcTerm htail
              rem _ fCur (prev :: rest) (fPrev :: fRest) fs' ts fts
              (by simp [hlenF]) hacc' htailLe' hfp
        · simp at hfp

private theorem runPrimalTours_mono_same {n β epsP : Nat} (hn : 2 ≤ n) (hβ2 : 2 ≤ β) (hβ180 : β ≤ 180) :
    ∀ (t : Nat) {S1 S2 : List Nat},
      (∀ r ≤ n, S1.getD r 0 ≤ S2.getD r 0) →
      ∀ r ≤ n, (runPrimalTours n β epsP t S1).getD r 0 ≤ (runPrimalTours n β epsP t S2).getD r 0
  | 0, _, _, hle => hle
  | t + 1, _, _, hle =>
    runPrimalTours_mono_same hn hβ2 hβ180 t
      (gsPrimalTourEps_mono hn (le_refl n) hβ2 hβ180 hle).2.2

private theorem runPrimalTours_superFP_of_one {n β epsP : Nat} (hn : 2 ≤ n) (hβ2 : 2 ≤ β) (hβ180 : β ≤ 180)
    {S : List Nat} (h1 : ∀ r ≤ n, (gsPrimalTourEps n β epsP S).getD r 0 ≤ S.getD r 0) :
    ∀ t r, r ≤ n → (runPrimalTours n β epsP t S).getD r 0 ≤ S.getD r 0
  | 0, _, _ => le_refl _
  | t + 1, r, hr =>
    Nat.le_trans
      (runPrimalTours_mono_same hn hβ2 hβ180 t h1 r hr)
      (runPrimalTours_superFP_of_one hn hβ2 hβ180 h1 t r hr)

private theorem runPrimalTours_add (k β epsP t1 t2 : Nat) (S : List Nat) :
    runPrimalTours k β epsP (t1 + t2) S = runPrimalTours k β epsP t2 (runPrimalTours k β epsP t1 S) := by
  induction t1 generalizing S with
  | zero => simp [runPrimalTours]
  | succ n ih => rw [Nat.succ_add, runPrimalTours, runPrimalTours, ih]

/-! ### Section 3: Witness Data -/

private def s0Lit : List Nat :=
[0, 1113916608, 2222781440, 3326594496, 4425355776, 5519065280, 6607723008, 7691328960, 8769883136, 9843385536,
  10911836160, 11975235008, 13033582080, 14086877376, 15135120896, 16178312640, 17216452608, 18249540800, 19277577216, 20300561856,
  21318494720, 22331375808, 23339205120, 24341982656, 25339708416, 26332382400, 27320004608, 28302575040, 29280093696, 30252560576,
  31219975680, 32182339008, 33139650560, 34091910336, 35039118336, 35981274560, 36918379008, 37850431680, 38777432576, 39699381696,
  40616279040, 41528124608, 42434918400, 43336660416, 44233350656, 45124989120, 46011575808, 46893110720, 47769593856, 48641025216,
  49507404800, 50368732608, 51225008640, 52076232896, 52922405376, 53763526080, 54599595008, 55430612160, 56256577536, 57077491136,
  57893352960, 58704163008, 59509921280, 60310627776, 61106282496, 61896885440, 62682436608, 63462936000, 64238383616, 65008779456,
  65774123520, 66534415808, 67289656320, 68039845056, 68784982016, 69525067200, 70260100608, 70990082240, 71715012096, 72434890176,
  73149716480, 73859491008, 74564213760, 75263884736, 75958503936, 76648071360, 77332587008, 78012050880, 78686462976, 79355823296,
  80020131840, 80679388608, 81333593600, 81982746816, 82626848256, 83265897920, 83899895808, 84528841920, 85152736256, 85771578816,
  86385369600, 86994108608, 87597795840, 88196431296, 88790014976, 89378546880, 89962027008, 90540455360, 91113831936, 91682156736,
  92245429760, 92803651008, 93356820480, 93904938176, 94448004096, 94986018240, 95518980608, 96046891200, 96569750016, 97087557056,
  97600312320, 98108015808, 98610667520, 99108267456, 99600815616, 100088312000, 100570756608, 101048149440, 101520490496, 101987779776,
  102450017280, 102907203008, 103359336960, 103806419136, 104248449536, 104685428160, 105117355008, 105544230080, 105966053376, 106382824896,
  106794544640, 107201212608, 107602828800, 107999393216, 108390905856, 108777366720, 109158775808, 109535133120, 109906438656, 110272692416,
  110633894400, 110990044608, 111341143040, 111687189696, 112028184576, 112364127680, 112695019008, 113020858560, 113341646336, 113657382336,
  113968066560, 114273699008, 114574279680, 114869808576, 115160285696, 115445711040, 115726084608, 116001406400, 116271676416, 116536894656,
  116797061120, 117052175808, 117302238720, 117547249856, 117787209216, 118022116800, 118251972608, 118476776640, 118696528896, 118911229376,
  119120878080, 119325475008, 119525020160, 119719513536, 119908955136, 120093344960, 120272683008, 120446969280, 120616203776, 120780386496,
  120939517440, 121093596608, 121242624000, 121386599616, 121525523456, 121659395520, 121788215808, 121911984320, 122030701056, 122144366016,
  122252979200, 122356540608, 122455050240, 122548508096, 122636914176, 122720268480, 122798571008, 122871821760, 122940020736, 123003167936,
  123061263360, 123114307008, 123162298880, 123205238976, 123243127296, 123275963840, 123303748608, 123326481600, 123344162816, 123356792256,
  123364369920, 123366895808, 123364369920, 123356792256, 123344162816, 123326481600, 123303748608, 123275963840, 123243127296, 123205238976,
  123162298880, 123114307008, 123061263360, 123003167936, 122940020736, 122871821760, 122798571008, 122720268480, 122636914176, 122548508096,
  122455050240, 122356540608, 122252979200, 122144366016, 122030701056, 121911984320, 121788215808, 121659395520, 121525523456, 121386599616,
  121242624000, 121093596608, 120939517440, 120780386496, 120616203776, 120446969280, 120272683008, 120093344960, 119908955136, 119719513536,
  119525020160, 119325475008, 119120878080, 118911229376, 118696528896, 118476776640, 118251972608, 118022116800, 117787209216, 117547249856,
  117302238720, 117052175808, 116797061120, 116536894656, 116271676416, 116001406400, 115726084608, 115445711040, 115160285696, 114869808576,
  114574279680, 114273699008, 113968066560, 113657382336, 113341646336, 113020858560, 112695019008, 112364127680, 112028184576, 111687189696,
  111341143040, 110990044608, 110633894400, 110272692416, 109906438656, 109535133120, 109158775808, 108777366720, 108390905856, 107999393216,
  107602828800, 107201212608, 106794544640, 106382824896, 105966053376, 105544230080, 105117355008, 104685428160, 104248449536, 103806419136,
  103359336960, 102907203008, 102450017280, 101987779776, 101520490496, 101048149440, 100570756608, 100088312000, 99600815616, 99108267456,
  98610667520, 98108015808, 97600312320, 97087557056, 96569750016, 96046891200, 95518980608, 94986018240, 94448004096, 93904938176,
  93356820480, 92803651008, 92245429760, 91682156736, 91113831936, 90540455360, 89962027008, 89378546880, 88790014976, 88196431296,
  87597795840, 86994108608, 86385369600, 85771578816, 85152736256, 84528841920, 83899895808, 83265897920, 82626848256, 81982746816,
  81333593600, 80679388608, 80020131840, 79355823296, 78686462976, 78012050880, 77332587008, 76648071360, 75958503936, 75263884736,
  74564213760, 73859491008, 73149716480, 72434890176, 71715012096, 70990082240, 70260100608, 69525067200, 68784982016, 68039845056,
  67289656320, 66534415808, 65774123520, 65008779456, 64238383616, 63462936000, 62682436608, 61896885440, 61106282496, 60310627776,
  59509921280, 58704163008, 57893352960, 57077491136, 56256577536, 55430612160, 54599595008, 53763526080, 52922405376, 52076232896,
  51225008640, 50368732608, 49507404800, 48641025216, 47769593856, 46893110720, 46011575808, 45124989120, 44233350656, 43336660416,
  42434918400, 41528124608, 40616279040, 39699381696, 38777432576, 37850431680, 36918379008, 35981274560, 35039118336, 34091910336,
  33139650560, 32182339008, 31219975680, 30252560576, 29280093696, 28302575040, 27320004608, 26332382400, 25339708416, 24341982656,
  23339205120, 22331375808, 21318494720, 20300561856, 19277577216, 18249540800, 17216452608, 16178312640, 15135120896, 14086877376,
  13033582080, 11975235008, 10911836160, 9843385536, 8769883136, 7691328960, 6607723008, 5519065280, 4425355776, 3326594496,
  2222781440, 1113916608, 0]

private def tailC_130_1024 : List Nat :=
[46408076, 46292180, 46186112, 46068677, 45934212, 45809538, 45683941, 45651022, 45446577, 45323821,
  45200160, 45075581, 44950070, 44823613, 44696196, 44567805, 44432522, 44302089, 44170634, 44038141,
  43904594, 43769975, 43628077, 43491213, 43353223, 43214101, 43073803, 42925855, 42783116, 42639166,
  42493957, 42347480, 42199713, 42050634, 41900218, 41741515, 41588289, 41433652, 41277576, 41120034,
  40961000, 40888219, 40888219, 40712221, 40549254, 40369660, 40188107, 40019944, 39834547, 39647093,
  39552560, 39361911, 39169056, 38973974, 38776581, 38576838, 38374705, 38187242, 37980314, 37770820,
  37558659, 37361798, 37144367, 36924101, 36719606, 36493634, 36322151, 36110138, 35875749, 35638060,
  35396934, 35152292, 34924886, 34673212, 34417704, 34158267, 33894734, 33649475, 33377784, 33101598,
  32820789, 32569502, 32297784, 31969339, 31689241, 31391890, 31066671, 30776340, 30436138, 30140935,
  29782515, 29455427, 29111036, 28757464, 28400016, 28030905, 27649326, 27262270, 26865667, 26459253,
  26044455, 25613456, 25195102, 24739803, 24271054, 23788058, 23289655, 22774482, 22242139, 21690187,
  21118169, 20523786, 19916684, 19269078, 18592421, 17883913, 17139811, 16356044, 15528408, 14650881,
  13721208, 12719931, 11643102, 10477479, 9205217, 7805231, 6243849, 4480664, 2456062]

private def tailC_172_44000 : List Nat :=
[50593546, 50505050, 50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153,
  49829983, 49735283, 49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762,
  48839834, 48739360, 48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395,
  47816652, 47704974, 47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293,
  46685646, 46566144, 46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998,
  45489553, 45366797, 45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065,
  44213610, 44081117, 43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831,
  42826092, 42682142, 42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628,
  41320552, 41163010, 41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920,
  39877523, 39690069, 39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218,
  38023290, 37813796, 37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114,
  35918725, 35681036, 35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451,
  33420760, 33144574, 32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316,
  30479114, 30183911, 29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246,
  26908643, 26502229, 26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458,
  22285115, 21733163, 21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020,
  15571384, 14693857, 13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640,
  2499038]

private def sStar130 : List Nat :=
[0, 159932978, 319146914, 477641847, 635417817, 792474863, 948813025, 1104432342, 1259332852, 1413514593,
  1566977602, 1719721916, 1871747569, 2023054596, 2173643030, 2323512902, 2472664242, 2621097078, 2768811437, 2915807344,
  3062084821, 3207643888, 3352484563, 3496606860, 3640010792, 3782696369, 3924663596, 4065912476, 4206443007, 4346255185,
  4485349001, 4623724442, 4761381489, 4898320121, 5034540309, 5170042020, 5304825216, 5438889851, 5572235875, 5704863230,
  5836771851, 5967961666, 6098432594, 6228184548, 6357217431, 6485531136, 6613125547, 6740000538, 6866155972, 6991591700,
  7116307560, 7240303378, 7363578966, 7486134119, 7607968617, 7729082221, 7849474711, 7969145886, 8088095561, 8206323567,
  8323829752, 8440613979, 8556676132, 8672016106, 8786633810, 8900529168, 9013702118, 9126152611, 9237880612, 9348886099,
  9459169062, 9568729503, 9677567435, 9785682884, 9893075885, 9999746486, 10105694743, 10210920722, 10315424499, 10419206160,
  10522265798, 10624603515, 10726219421, 10827113633, 10927286276, 11026737482, 11125467389, 11223476142, 11320763892, 11417330794,
  11513177009, 11608302703, 11702708046, 11796393213, 11889358381, 11981603732, 12073129455, 12163935753, 12254022828, 12343390886,
  12432040132, 12519970772, 12607183012, 12693677059, 12779453117, 12864511396, 12948852104, 13032475447, 13115381628, 13197570848,
  13279043305, 13359799194, 13439838706, 13519162028, 13597769343, 13675660829, 13752836660, 13829297004, 13905042023, 13980071873,
  14054386704, 14127986662, 14200871887, 14273042509, 14344498651, 14415240426, 14485267938, 14554581283, 14623180545, 14691065799,
  14758237108, 14824694523, 14890438084, 14955467819, 15019783743, 15083385855, 15146274144, 15208448585, 15269909134, 15330655734,
  15390688311, 15450006772, 15508611010, 15566500896, 15623676286, 15680137013, 15735882891, 15790913713, 15845229250, 15898829251,
  15951713440, 16003881517, 16055333156, 16106068005, 16156085685, 16205385787, 16253967873, 16301831476, 16348976095, 16395401197,
  16441106212, 16486090533, 16530353517, 16573894478, 16616712690, 16658807382, 16700177736, 16740822887, 16780741918, 16819933858,
  16858397679, 16896132292, 16933136542, 16969409208, 17004948993, 17039754523, 17073824339, 17107156889, 17139750522, 17171603478,
  17202713874, 17233079694, 17262698768, 17291568752, 17319687092, 17347055910, 17373677374, 17399553532, 17424686271, 17449077523,
  17472729184, 17495643833, 17517822688, 17539267576, 17559980286, 17579962570, 17599216143, 17617742683, 17635543829, 17652621184,
  17668976268, 17684610608, 17699525695, 17713722982, 17727203883, 17739969774, 17752021947, 17763361703, 17773990304, 17783908975,
  17793118900, 17801621177, 17809416914, 17816507181, 17822893007, 17828575382, 17833555257, 17837833542, 17841411108, 17844288731,
  17846467201, 17847947267, 17848729636, 17848814974, 17848203905, 17846897686, 17844898090, 17842205481, 17838820295, 17834742809,
  17829973254, 17824511936, 17818358996, 17811514530, 17803979317, 17795753353, 17786836586, 17777228916, 17766930195, 17755940225,
  17744258758, 17731885628, 17718820484, 17705062922, 17690612486, 17675468805, 17659631312, 17643099385, 17625872490, 17607949889,
  17589331227, 17570015794, 17550002666, 17529290857, 17507879319, 17485766936, 17462952689, 17439435327, 17415213531, 17390285910,
  17364651001, 17338307438, 17311253604, 17283487805, 17255008264, 17225813387, 17195901366, 17165269905, 17133917038, 17101840610,
  17069038197, 17035507592, 17001246144, 16966251493, 16930520725, 16894051113, 16856839729, 16818883506, 16780179280, 16740723723,
  16700513338, 16659544509, 16617813465, 16575316277, 16532048864, 16488006926, 16443186167, 16397581897, 16351189218, 16304003011,
  16256017923, 16207228346, 16157628410, 16107211956, 16055972523, 16003903319, 15950997286, 15897246867, 15842644089, 15787180524,
  15730847243, 15673634765, 15615533002, 15556531186, 15496617818, 15435780481, 15374005769, 15311279131, 15247584671, 15182904902,
  15117220383, 15050509269, 14982746651, 14913902831, 14844583363, 14774796169, 14704527870, 14633759481, 14562498945, 14490743380,
  14418583482, 14345844950, 14272608070, 14198869831, 14124627180, 14049877021, 13974616217, 13898841585, 13822549899, 13745731985,
  13668390430, 13590521865, 13512122874, 13433189989, 13353719690, 13273702216, 13193140139, 13112029777, 13030367405, 12948149215,
  12865364885, 12782016974, 12698101518, 12613614461, 12528551695, 12442909045, 12356682268, 12269867047, 12182452068, 12094439805,
  12005825719, 11916605191, 11826773521, 11736325928, 11645345318, 11553900069, 11461808842, 11369081250, 11275697014, 11181650634,
  11086951897, 10991579715, 10895528294, 10798886752, 10701553895, 10603523544, 10504789422, 10405345091, 10305183996, 10204299459,
  10102701778, 10000366791, 9897287376, 9793456217, 9688883868, 9583544650, 9477430773, 9370552945, 9262884227, 9154473813,
  9045274844, 8935259065, 8824417470, 8712740781, 8600219502, 8486864743, 8372645593, 8257551770, 8141572734, 8024697604,
  7906937692, 7788258983, 7668649622, 7548097420, 7426624119, 7304200569, 7180761387, 7056347121, 6930931299, 6804476806,
  6677009501, 6548469224, 6418891399, 6288201630, 6156421119, 6023521074, 5889480673, 5754284005, 5617906797, 5480323572,
  5341515432, 5201458743, 5060129006, 4917502496, 4773546902, 4628258188, 4481581023, 4333483578, 4183932294, 4032891438,
  3880322815, 3726186646, 3570439375, 3413035577, 3253925913, 3093068937, 2930392785, 2765835658, 2599330529, 2430803875,
  2260175007, 2087355499, 1912246791, 1734743321, 1554713995, 1372017849, 1186492779, 997949201, 806164593, 610867295,
  411725528, 208318827, 0]

private def eVec130 : List Nat :=
[0, 11101091, 22151181, 33149901, 44096885, 54991772, 65834205, 76623831, 87360303, 98043276,
  108672411, 119247372, 129767830, 140233457, 150643930, 160998932, 171298149, 181541270, 191727991, 201858010,
  211931029, 221946756, 231904901, 241805180, 251647313, 261431021, 271156033, 280822080, 290428897, 299976224,
  309463805, 318891386, 328258718, 337565558, 346811664, 355996798, 365120729, 374183227, 383184065, 392123024,
  400999884, 409814431, 418566456, 427255752, 435882115, 444445347, 452945251, 461381637, 469754315, 478063102,
  486307815, 494488277, 502604315, 510655758, 518642439, 526564194, 534420866, 542212304, 549938364, 557598907,
  565193801, 572722918, 580186137, 587583344, 594914430, 602179289, 609377824, 616509943, 623575556, 630574583,
  637506945, 644372571, 651171395, 657903353, 664568390, 671166452, 677697493, 684161470, 690558344, 696888082,
  703150654, 709346037, 715474210, 721535157, 727528866, 733455329, 739314544, 745106509, 750831231, 756488717,
  762078979, 767602034, 773057900, 778446603, 783768168, 789022627, 794210013, 799330363, 804383720, 809370126,
  814289631, 819142283, 823928139, 828647253, 833299687, 837885504, 842404770, 846857554, 851243929, 855563967,
  859817749, 864005352, 868126862, 872182363, 876171943, 880095693, 883953707, 887746080, 891472910, 895134299,
  898730348, 902261162, 905726850, 909127521, 912463287, 915734260, 918940559, 922082300, 925159603, 928172591,
  931121387, 934006118, 936826911, 939583895, 942277202, 944906965, 947473319, 949976401, 952416347, 954793299,
  957107397, 959358785, 961547607, 963674008, 965738136, 967740141, 969680171, 971558379, 973374917, 975129941,
  976823604, 978456064, 980027479, 981538008, 982987812, 984377051, 985705888, 986974487, 988183012, 989331630,
  990420507, 991449810, 992419709, 993330373, 994181972, 994974677, 995708662, 996384099, 997001161, 997560024,
  998060863, 998503855, 998889175, 999217002, 999487514, 999700890, 999857309, 999956952, 1000000000, 999986633,
  999917034, 999791386, 999609870, 999372672, 999079974, 998732203, 998329784, 997873137, 997362678, 996798822,
  996181979, 995512558, 994790962, 994017593, 993192849, 992317125, 991390813, 990414303, 989387981, 988312230,
  987187430, 986013958, 984792189, 983522494, 982205243, 980840800, 979429529, 977971790, 976467940, 974918334,
  973323325, 971683261, 969998489, 968269353, 966496194, 964679351, 962819160, 960915954, 958970064, 956981818,
  954951543, 952879562, 950766194, 948611760, 946416574, 944180951, 941905200, 939589632, 937234551, 934840263,
  932407069, 929935267, 927425155, 924877028, 922291178, 919667896, 917007468, 914310181, 911576319, 908806163,
  905999992, 903158082, 900280710, 897368147, 894420665, 891438532, 888422014, 885371376, 882286881, 879168789,
  876017359, 872832846, 869615505, 866365590, 863083350, 859769034, 856422888, 853045159, 849636088, 846195917,
  842724885, 839223229, 835691185, 832128986, 828536866, 824915053, 821263776, 817583262, 813873736, 810135421,
  806368538, 802573307, 798749946, 794898672, 791019700, 787113241, 783179508, 779218711, 775231058, 771216755,
  767176008, 763109019, 759015990, 754897123, 750752616, 746582665, 742387467, 738167216, 733922104, 729652323,
  725358063, 721039511, 716696856, 712330281, 707939972, 703526110, 699088877, 694628453, 690145016, 685638742,
  681109809, 676558390, 671984657, 667388784, 662770939, 658131292, 653470011, 648787262, 644083211, 639358020,
  634611853, 629844871, 625057235, 620249103, 615440971, 610632839, 605824707, 601016575, 596208443, 591400311,
  586592179, 581784047, 576975915, 572167783, 567359651, 562551519, 557743387, 552935255, 548127123, 543318991,
  538510859, 533702727, 528894595, 524086463, 519278331, 514470199, 509662067, 504853935, 500045803, 495237671,
  490429539, 485621407, 480813275, 476005143, 471197011, 466388879, 461580747, 456772615, 451964483, 447156351,
  442348219, 437540087, 432731955, 427923823, 423115691, 418307559, 413499427, 408691295, 403883163, 399075031,
  394266899, 389458767, 384650635, 379842503, 375034371, 370226239, 365418107, 360609975, 355801842, 350993709,
  346185576, 341377443, 336569310, 331761177, 326953044, 322144911, 317336778, 312528645, 307720512, 302912379,
  298104246, 293296113, 288487980, 283679847, 278871714, 274063581, 269255448, 264447315, 259639182, 254831049,
  250022916, 245214783, 240406650, 235598517, 230790384, 225982251, 221174118, 216365985, 211557852, 206749719,
  201941586, 197133453, 192325320, 187517187, 182709054, 177900921, 173092788, 168284655, 163476522, 158668389,
  153860256, 149052123, 144243990, 139435857, 134627724, 129819591, 125011458, 120203325, 115395192, 110587059,
  105778926, 100970793, 96162660, 91354527, 86546394, 81738261, 76930128, 72121995, 67313862, 62505729,
  57697596, 52889463, 48081330, 43273197, 38465064, 33656931, 28848798, 24040665, 19232532, 14424399,
  9616266, 4808133, 0]

private def u130 : List Nat :=
[0, 159932979, 319146915, 477641848, 635417818, 792474864, 948813026, 1104432343, 1259332853, 1413514594,
  1566977603, 1719721917, 1871747570, 2023054597, 2173643031, 2323512903, 2472664243, 2621097079, 2768811438, 2915807345,
  3062084822, 3207643889, 3352484564, 3496606861, 3640010793, 3782696370, 3924663597, 4065912477, 4206443008, 4346255186,
  4485349002, 4623724443, 4761381490, 4898320122, 5034540310, 5170042021, 5304825217, 5438889852, 5572235876, 5704863231,
  5836771852, 5967961667, 6098432595, 6228184549, 6357217432, 6485531137, 6613125548, 6740000539, 6866155973, 6991591701,
  7116307561, 7240303379, 7363578967, 7486134120, 7607968618, 7729082222, 7849474712, 7969145887, 8088095562, 8206323568,
  8323829753, 8440613980, 8556676133, 8672016107, 8786633811, 8900529169, 9013702119, 9126152612, 9237880613, 9348886100,
  9459169063, 9568729504, 9677567436, 9785682885, 9893075886, 9999746487, 10105694744, 10210920723, 10315424500, 10419206161,
  10522265799, 10624603516, 10726219422, 10827113634, 10927286277, 11026737483, 11125467390, 11223476143, 11320763893, 11417330795,
  11513177010, 11608302704, 11702708047, 11796393214, 11889358382, 11981603733, 12073129456, 12163935754, 12254022829, 12343390887,
  12432040133, 12519970773, 12607183013, 12693677060, 12779453118, 12864511397, 12948852105, 13032475448, 13115381629, 13197570849,
  13279043306, 13359799195, 13439838707, 13519162029, 13597769344, 13675660830, 13752836661, 13829297005, 13905042024, 13980071874,
  14054386705, 14127986663, 14200871888, 14273042510, 14344498652, 14415240427, 14485267939, 14554581284, 14623180546, 14691065800,
  14758237109, 14824694524, 14890438085, 14955467820, 15019783744, 15083385856, 15146274145, 15208448586, 15269909135, 15330655735,
  15390688312, 15450006773, 15508611011, 15566500897, 15623676287, 15680137014, 15735882892, 15790913714, 15845229251, 15898829252,
  15951713441, 16003881518, 16055333157, 16106068006, 16156085686, 16205385788, 16253967874, 16301831477, 16348976096, 16395401198,
  16441106213, 16486090534, 16530353518, 16573894479, 16616712691, 16658807383, 16700177737, 16740822888, 16780741919, 16819933859,
  16858397680, 16896132293, 16933136543, 16969409209, 17004948994, 17039754524, 17073824340, 17107156890, 17139750523, 17171603479,
  17202713875, 17233079695, 17262698769, 17291568753, 17319687093, 17347055911, 17373677375, 17399553533, 17424686272, 17449077524,
  17472729185, 17495643834, 17517822689, 17539267577, 17559980287, 17579962571, 17599216144, 17617742684, 17635543830, 17652621185,
  17668976269, 17684610609, 17699525696, 17713722983, 17727203884, 17739969775, 17752021948, 17763361704, 17773990305, 17783908976,
  17793118901, 17801621178, 17809416915, 17816507182, 17822893008, 17828575383, 17833555258, 17837833543, 17841411109, 17844288732,
  17846467202, 17847947268, 17848729637, 17848814975, 17848203906, 17846897687, 17844898091, 17842205482, 17838820296, 17834742810,
  17829973255, 17824511937, 17818358997, 17811514531, 17803979318, 17795753354, 17786836587, 17777228917, 17766930196, 17755940226,
  17744258759, 17731885629, 17718820485, 17705062923, 17690612487, 17675468806, 17659631313, 17643099386, 17625872491, 17607949890,
  17589331228, 17570015795, 17550002667, 17529290858, 17507879320, 17485766937, 17462952690, 17439435328, 17415213532, 17390285911,
  17364651002, 17338307439, 17311253605, 17283487806, 17255008265, 17225813388, 17195901367, 17165269906, 17133917039, 17101840611,
  17069038198, 17035507593, 17001246145, 16966251494, 16930520726, 16894051114, 16856839730, 16818883507, 16780179281, 16740723724,
  16700513339, 16659544510, 16617813466, 16575316278, 16532048865, 16488006927, 16443186168, 16397581898, 16351189219, 16304003012,
  16256017924, 16207228347, 16157628411, 16107211957, 16055972524, 16003903320, 15950997287, 15897246868, 15842644090, 15787180525,
  15730847244, 15673634766, 15615533003, 15556531187, 15496617819, 15435780482, 15374005770, 15311279132, 15247584672, 15182904903,
  15117220384, 15050509270, 14982746652, 14913902832, 14844583364, 14774796170, 14704527871, 14633759482, 14562498946, 14490743381,
  14418583483, 14345844951, 14272608071, 14198869832, 14124627181, 14049877022, 13974616218, 13898841586, 13822549900, 13745731986,
  13668390431, 13590521866, 13512122875, 13433189990, 13353719691, 13273702217, 13193140140, 13112029778, 13030367406, 12948149216,
  12865364886, 12782016975, 12698101519, 12613614462, 12528551696, 12442909046, 12356682269, 12269867048, 12182452069, 12094439806,
  12005825720, 11916605192, 11826773522, 11736325929, 11645345319, 11553900070, 11461808843, 11369081251, 11275697015, 11181650635,
  11086951898, 10991579716, 10895528295, 10798886753, 10701553896, 10603523545, 10504789423, 10405345092, 10305183997, 10204299460,
  10102701779, 10000366792, 9897287377, 9793456218, 9688883869, 9583544651, 9477430774, 9370552946, 9262884228, 9154473814,
  9045274845, 8935259066, 8824417471, 8712740782, 8600219503, 8486864744, 8372645594, 8257551771, 8141572735, 8024697605,
  7906937693, 7788258984, 7668649623, 7548097421, 7426624120, 7304200570, 7180761388, 7056347122, 6930931300, 6804476807,
  6677009502, 6548469225, 6418891400, 6288201631, 6156421120, 6023521075, 5889480674, 5754284006, 5617906798, 5480323573,
  5341515433, 5201458744, 5060129007, 4917502497, 4773546903, 4628258189, 4481581024, 4333483579, 4183932295, 4032891439,
  3880322816, 3726186647, 3570439376, 3413035578, 3253925914, 3093068938, 2930392786, 2765835659, 2599330530, 2430803876,
  2260175008, 2087355500, 1912246792, 1734743322, 1554713996, 1372017850, 1186492780, 997949202, 806164594, 610867296,
  411725529, 208318828, 0]

private def c172_m0 : List Nat :=
[0, 132380258, 264170981, 395372289, 525984300, 656007131, 785440898, 914285714, 1042541691, 1170208940,
  1297287568, 1423777682, 1549679387, 1674992794, 1799718008, 1923855133, 2047404269, 2170365511, 2292738953, 2414524683,
  2535722786, 2656333345, 2776356440, 2895792145, 3014640529, 3132901657, 3250575589, 3367662379, 3484162076, 3600074724,
  3715400360, 3830139016, 3944290719, 4057855488, 4170833336, 4283224270, 4395028290, 4506245391, 4616875560, 4726918778,
  4836375017, 4945244242, 5053526409, 5161221465, 5268329351, 5374849996, 5480783322, 5586129240, 5690887652, 5795058451,
  5898641518, 6001636725, 6104043934, 6205862995, 6307093746, 6407736014, 6507789614, 6607254348, 6706130006, 6804416363,
  6902113182, 6999220212, 7095737186, 7191663824, 7286999830, 7381744892, 7475898682, 7569460855, 7662431048, 7754808881,
  7846593954, 7937785848, 8028384125, 8118388327, 8207797973, 8296612561, 8384831565, 8472454435, 8559480595, 8645909445,
  8731740356, 8816972670, 8901605700, 8985638728, 9069071003, 9151901739, 9234130114, 9315755267, 9396776297, 9477192259,
  9557002161, 9636204964, 9714799575, 9792784843, 9870159556, 9946922435, 10023072126, 10098607192, 10173526103, 10247827224,
  10321508789, 10394572166, 10467018705, 10538849737, 10610066575, 10680670874, 10750664437, 10820048506, 10888824308, 10956993026,
  11024555850, 11091513953, 11157868489, 11223620596, 11288771367, 11353321904, 11417273292, 11480626596, 11543382864, 11605543101,
  11667108266, 11728079354, 11788457397, 11848243299, 11907437919, 11966042209, 12024057074, 12081483429, 12138322310, 12194574538,
  12250240889, 12305322148, 12359819139, 12413732610, 12467063291, 12519811893, 12571979108, 12623565611, 12674572086, 12724999199,
  12774847568, 12824117790, 12872810475, 12920926213, 12968465638, 13015429301, 13061817640, 13107631137, 13152870253, 13197535975,
  13241628271, 13285147575, 13328094302, 13370468846, 13412271580, 13453502858, 13494163013, 13534252358, 13573771149, 13612719656,
  13651098130, 13688906798, 13726145866, 13762815520, 13798915886, 13834447106, 13869409299, 13903802561, 13937626966, 13970882527,
  14003569273, 14035687208, 14067236314, 14098216548, 14128627843, 14158470109, 14187743230, 14216447026, 14244581331, 14272145955,
  14299140681, 14325565267, 14351419444, 14376703426, 14401417825, 14425562193, 14449136141, 14472139166, 14494570734, 14516430372,
  14537717486, 14558431453, 14578572171, 14598138951, 14617131071, 14635547777, 14653388282, 14670651766, 14687337373, 14703444315,
  14718971665, 14733918461, 14748283705, 14762066464, 14775265664, 14787880189, 14799908993, 14811350880, 14822204945, 14832470018,
  14842144770, 14851227828, 14859717773, 14867613138, 14874912530, 14881614385, 14887717086, 14893218966, 14898118303, 14902413452,
  14906102579, 14909183791, 14911655137, 14913514801, 14914760810, 14915390822, 14915402744, 14914794340, 14913563173, 14911706969,
  14909223118, 14906109231, 14902362499, 14897980254, 14892959676, 14887297839, 14880991741, 14874038258, 14866434134, 14858176023,
  14849260461, 14839683860, 14829442516, 14818532558, 14806950114, 14794691011, 14781750917, 14768125329, 14753809561, 14738798732,
  14723087759, 14706671333, 14689543913, 14671699701, 14653132692, 14633836497, 14613804404, 14593029349, 14571503881, 14549220121,
  14526169721, 14502343806, 14477732936, 14452326963, 14426114973, 14399085169, 14371224715, 14342519548, 14312954093, 14282510917,
  14251170202, 14218908108, 14186261649, 14153229121, 14119808792, 14085998922, 14051859350, 14017417321, 13982578415, 13947340829,
  13911698474, 13875653776, 13839204875, 13802349890, 13765086921, 13727409661, 13689320561, 13650817661, 13611898978, 13572562511,
  13532801715, 13492609959, 13451994287, 13410961825, 13369491961, 13327577837, 13285236001, 13242459560, 13199251054, 13155632173,
  13111567141, 13067048814, 13022079683, 12976667177, 12930799090, 12884472992, 12837686414, 12790436879, 12742721868, 12694543934,
  12645900529, 12596783899, 12547191388, 12497125584, 12446583798, 12395573951, 12344082660, 12292090938, 12239606725, 12186627137,
  12133242866, 12079279609, 12024817649, 11969853972, 11914385521, 11858409199, 11801921864, 11744920331, 11687401370, 11629355804,
  11570786216, 11511689235, 11452061440, 11391899361, 11331199474, 11269952014, 11208159549, 11145818394, 11082924820, 11019475015,
  10955458652, 10890878287, 10825729951, 10760009585, 10693713076, 10626836244, 10559374842, 10491324549, 10422674045, 10353425799,
  10283575268, 10213117828, 10142048774, 10070363320, 9998144366, 9925460285, 9852129732, 9778162314, 9703537747, 9628250524,
  9552310426, 9475696359, 9398402523, 9320518028, 9241941675, 9162667276, 9082688548, 9001999046, 8920592207, 8838461345,
  8755616751, 8672034253, 8587706722, 8502626833, 8416805132, 8330215929, 8242851425, 8154722319, 8065801663, 7976138640,
  7885686379, 7794416615, 7702320330, 7609388235, 7515610822, 7420999188, 7325522408, 7229170188, 7131931974, 7033796870,
  6934776173, 6834835853, 6733964038, 6632148523, 6529411032, 6425722396, 6321017214, 6215336014, 6108652302, 6000928943,
  5892191772, 5782380606, 5671530844, 5559568064, 5446513440, 5332338151, 5217021344, 5100547077, 4982891042, 4864027726,
  4743938193, 4622598768, 4499984908, 4376072843, 4250830212, 4124252926, 3996285597, 3866896335, 3736051516, 3603715334,
  3469849517, 3334414200, 3197365735, 3058658594, 2918243325, 2776078356, 2632091684, 2486221351, 2338400150, 2188554355,
  2036603040, 1882457504, 1726018861, 1567181159, 1405812827, 1241772302, 1074896714, 904995455, 731844571, 555170254,
  374637143, 189817610, 0]

private def c172_out : List Nat :=
[0, 132379425, 264169320, 395369805, 525980998, 656003016, 785435975, 914279989, 1042535169, 1170201626,
  1297279468, 1423768800, 1549669730, 1674982366, 1799706815, 1923843180, 2047391561, 2170352054, 2292724752, 2414509743,
  2535707112, 2656316943, 2776339315, 2895774303, 3014621976, 3132882398, 3250555629, 3367641724, 3484140731, 3600052694,
  3715377651, 3830115634, 3944266668, 4057830774, 4170807964, 4283198246, 4395001619, 4506218079, 4616847613, 4726890201,
  4836345816, 4945214422, 5053495975, 5161190424, 5268297707, 5374817755, 5480750489, 5586095821, 5690853653, 5795023877,
  5898606375, 6001601018, 6104007668, 6205826176, 6307056380, 6407698107, 6507751171, 6607215374, 6706090506, 6804376343,
  6902072648, 6999179169, 7095695640, 7191621781, 7286957295, 7381701871, 7475855180, 7569416878, 7662386601, 7754763969,
  7846548583, 7937740024, 8028337853, 8118341612, 8207750821, 8296564977, 8384783555, 8472406004, 8559431750, 8645860191,
  8731690698, 8816922613, 8901555250, 8985587891, 9069019784, 9151850144, 9234078148, 9315702936, 9396723606, 9477139213,
  9556948766, 9636151225, 9714745497, 9792730432, 9870104818, 9946867375, 10023016749, 10098551504, 10173470110, 10247770930,
  10321452200, 10394515287, 10466961541, 10538792293, 10610008857, 10680612887, 10750606186, 10819989997, 10888765546, 10956934016,
  11024496597, 11091454462, 11157808765, 11223560644, 11288711192, 11353261511, 11417212685, 11480565781, 11543321846, 11605481884,
  11667046855, 11728017755, 11788395613, 11848181335, 11907375781, 11965979901, 12023994601, 12081420795, 12138259520, 12194511597,
  12250177801, 12305258917, 12359755770, 12413669107, 12466999659, 12519748136, 12571915231, 12623501617, 12674507980, 12724934986,
  12774783251, 12824053374, 12872745964, 12920861612, 12968400950, 13015364530, 13061752791, 13107566213, 13152805259, 13197470915,
  13241563149, 13285082395, 13328029068, 13370403561, 13412206249, 13453437485, 13494097602, 13534186912, 13573705672, 13612654152,
  13651032602, 13688841250, 13726080303, 13762749945, 13798850303, 13834381518, 13869343710, 13903736974, 13937561385, 13970816956,
  14003503715, 14035621667, 14067170793, 14098151051, 14128562374, 14158404671, 14187677827, 14216381661, 14244516008, 14272080677,
  14299075452, 14325500090, 14351354322, 14376638363, 14401352823, 14425497256, 14449071273, 14472074369, 14494506012, 14516365727,
  14537652922, 14558366973, 14578507779, 14598074649, 14617066862, 14635483665, 14653324270, 14670587856, 14687273569, 14703380619,
  14718908081, 14733854992, 14748220354, 14762003234, 14775202557, 14787817209, 14799846143, 14811288162, 14822142363, 14832407574,
  14842082467, 14851165669, 14859655761, 14867551276, 14874850821, 14881552830, 14887655689, 14893157729, 14898057229, 14902352544,
  14906041839, 14909123222, 14911594741, 14913454582, 14914700771, 14915330965, 14915343071, 14914734854, 14913503876, 14911647864,
  14909164207, 14906050517, 14902303985, 14897921942, 14892901568, 14887239937, 14880934048, 14873980777, 14866376867, 14858118973,
  14849203630, 14839627251, 14829386131, 14818476399, 14806894183, 14794635311, 14781695450, 14768070097, 14753754566, 14738743977,
  14723033246, 14706617065, 14689489891, 14671645928, 14653079170, 14633783228, 14613751390, 14592976592, 14571451383, 14549167884,
  14526117747, 14502292097, 14477681495, 14452275792, 14426064074, 14399034545, 14371174368, 14342469479, 14312904304, 14282461410,
  14251120979, 14218859171, 14186212998, 14153180756, 14119760713, 14085951129, 14051811843, 14017370101, 13982531481, 13947294181,
  13911652113, 13875607701, 13839159086, 13802304387, 13765041705, 13727364731, 13689275917, 13650773303, 13611854906, 13572518725,
  13532758215, 13492566745, 13451951359, 13410919183, 13369449605, 13327535768, 13285194218, 13242418064, 13199209844, 13155591249,
  13111526503, 13067008462, 13022039618, 12976627398, 12930759597, 12884433785, 12837647494, 12790398246, 12742683521, 12694505873,
  12645862754, 12596746410, 12547154185, 12497088667, 12446547167, 12395537606, 12344046601, 12292055166, 12239571239, 12186591937,
  12133207952, 12079244981, 12024783308, 11969819917, 11914351753, 11858375717, 11801888668, 11744887421, 11687368747, 11629323467,
  11570754166, 11511657471, 11452029963, 11391868170, 11331168569, 11269921395, 11208129216, 11145788347, 11082895059, 11019445540,
  10955429463, 10890849384, 10825701335, 10759981255, 10693685032, 10626808486, 10559347370, 10491297363, 10422647145, 10353399186,
  10283548942, 10213091789, 10142023022, 10070337854, 9998119186, 9925435391, 9852105124, 9778137993, 9703513712, 9628226775,
  9552286963, 9475673182, 9398379632, 9320495423, 9241919356, 9162645243, 9082666801, 9001977585, 8920571032, 8838440456,
  8755596148, 8672013936, 8587686691, 8502607088, 8416785673, 8330196757, 8242832540, 8154703720, 8065783350, 7976120613,
  7885668638, 7794399160, 7702303161, 7609371352, 7515594225, 7420982877, 7325506383, 7229154450, 7131916522, 7033781704,
  6934761293, 6834821259, 6733949730, 6632134501, 6529397296, 6425708946, 6321004050, 6215323136, 6108639711, 6000916638,
  5892179754, 5782368874, 5671519398, 5559556905, 5446502567, 5332327565, 5217011044, 5100537063, 4982881314, 4864018284,
  4743929037, 4622589898, 4499976324, 4376064545, 4250822200, 4124245200, 3996278157, 3866889181, 3736044648, 3603708752,
  3469843221, 3334408190, 3197360011, 3058653156, 2918238173, 2776073491, 2632087105, 2486217058, 2338396144, 2188550635,
  2036599607, 1882454358, 1726016001, 1567178585, 1405810539, 1241770300, 1074894998, 904994025, 731843427, 555169396,
  374636571, 189817324, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 442 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 312 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 83234670 83879900 1000000 tailC_130_1024 312 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 188347073802 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    188347073802 * 645230 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 442, (runPrimalTours 442 130 1024 60 (gsInitList180 442)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 442) (b := 130) (epsP := 1024) (s_sub_b := 312) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 83234670) (bp := 83879900) (p := 645230) (q := 1000000)
    (D := 1000000000) (A := 188347073802) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 442 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 270) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 442 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 270) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 442 172 44000 21 u130 = c172_out := by
  have ha0 : runPrimalTours 442 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 442 172 44000 21 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 442 172 44000 t u130) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 442 172 44000 14 7 u130).trans
        ((congrArg (runPrimalTours 442 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 442 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 442 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 132379422 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 442 W14_D_FIN W14_EPS_172 (runCone 442 w14OuterCone c172_out) = 132379422 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 132379422 D24 (516883 * 516883) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 442 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 442 442 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 442 442 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 442, (gsSchedUQ24_180 442 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 442 w14OuterStages = (runPrimalTours 442 172 W14_EPS_172 21 (runPrimalTours 442 130 W14_EPS_PRE 60 (gsInitList180 442))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 442 w14OuterStages = (runPrimalTours 442 172 44000 21 (runPrimalTours 442 130 1024 60 (gsInitList180 442))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 442 →
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
        ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
  intro k hk hkn
  have hsched_k := gsSchedUQ24_180_mono_k hk hkn w14OuterStages_valid
  have hSk0 := gsSchedUQ24_180_getD_k hk w14OuterStages
  have ⟨hCone0_k, hConeMono_k⟩ :=
    runCone_mono_k hk hkn w14OuterCone_valid hSk0 (fun r hr => hsched_k r (by omega))
  have hmono_k :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) hk hkn (by decide) (by decide)
      w14OuterCone_endTop hCone0_k hConeMono_k
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 442) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 442) (le_refl 442)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 442) (le_refl 442)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 132379422 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 442 W14_D_FIN W14_EPS_172
            (runCone 442 w14OuterCone (gsSchedUQ24_180 442 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 442 W14_D_FIN W14_EPS_172 (runCone 442 w14OuterCone c172_out) := hmono_n
      _ = 132379422 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((132379422 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((516883 * 516883 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
