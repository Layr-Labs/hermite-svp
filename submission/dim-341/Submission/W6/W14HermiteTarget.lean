import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 341` Hermite Multiplier (`gamma = 21488424 / 1000000 = 21.488424`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x13` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `102928702` (`gamma_exact = 21.488424 <= 21.488424`).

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
def W14_GAMMA_NUM : Nat := 21488424
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 13 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  []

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
[0, 858801920, 1712552064, 2561250432, 3404897024, 4243491840, 5077034880, 5905526144, 6728965632, 7547353344,
  8360689280, 9168973440, 9972205824, 10770386432, 11563515264, 12351592320, 13134617600, 13912591104, 14685512832, 15453382784,
  16216200960, 16973967360, 17726681984, 18474344832, 19216955904, 19954515200, 20687022720, 21414478464, 22136882432, 22854234624,
  23566535040, 24273783680, 24975980544, 25673125632, 26365218944, 27052260480, 27734250240, 28411188224, 29083074432, 29749908864,
  30411691520, 31068422400, 31720101504, 32366728832, 33008304384, 33644828160, 34276300160, 34902720384, 35524088832, 36140405504,
  36751670400, 37357883520, 37959044864, 38555154432, 39146212224, 39732218240, 40313172480, 40889074944, 41459925632, 42025724544,
  42586471680, 43142167040, 43692810624, 44238402432, 44778942464, 45314430720, 45844867200, 46370251904, 46890584832, 47405865984,
  47916095360, 48421272960, 48921398784, 49416472832, 49906495104, 50391465600, 50871384320, 51346251264, 51816066432, 52280829824,
  52740541440, 53195201280, 53644809344, 54089365632, 54528870144, 54963322880, 55392723840, 55817073024, 56236370432, 56650616064,
  57059809920, 57463952000, 57863042304, 58257080832, 58646067584, 59030002560, 59408885760, 59782717184, 60151496832, 60515224704,
  60873900800, 61227525120, 61576097664, 61919618432, 62258087424, 62591504640, 62919870080, 63243183744, 63561445632, 63874655744,
  64182814080, 64485920640, 64783975424, 65076978432, 65364929664, 65647829120, 65925676800, 66198472704, 66466216832, 66728909184,
  66986549760, 67239138560, 67486675584, 67729160832, 67966594304, 68198976000, 68426305920, 68648584064, 68865810432, 69077985024,
  69285107840, 69487178880, 69684198144, 69876165632, 70063081344, 70244945280, 70421757440, 70593517824, 70760226432, 70921883264,
  71078488320, 71230041600, 71376543104, 71517992832, 71654390784, 71785736960, 71912031360, 72033273984, 72149464832, 72260603904,
  72366691200, 72467726720, 72563710464, 72654642432, 72740522624, 72821351040, 72897127680, 72967852544, 73033525632, 73094146944,
  73149716480, 73200234240, 73245700224, 73286114432, 73321476864, 73351787520, 73377046400, 73397253504, 73412408832, 73422512384,
  73427564160, 73427564160, 73422512384, 73412408832, 73397253504, 73377046400, 73351787520, 73321476864, 73286114432, 73245700224,
  73200234240, 73149716480, 73094146944, 73033525632, 72967852544, 72897127680, 72821351040, 72740522624, 72654642432, 72563710464,
  72467726720, 72366691200, 72260603904, 72149464832, 72033273984, 71912031360, 71785736960, 71654390784, 71517992832, 71376543104,
  71230041600, 71078488320, 70921883264, 70760226432, 70593517824, 70421757440, 70244945280, 70063081344, 69876165632, 69684198144,
  69487178880, 69285107840, 69077985024, 68865810432, 68648584064, 68426305920, 68198976000, 67966594304, 67729160832, 67486675584,
  67239138560, 66986549760, 66728909184, 66466216832, 66198472704, 65925676800, 65647829120, 65364929664, 65076978432, 64783975424,
  64485920640, 64182814080, 63874655744, 63561445632, 63243183744, 62919870080, 62591504640, 62258087424, 61919618432, 61576097664,
  61227525120, 60873900800, 60515224704, 60151496832, 59782717184, 59408885760, 59030002560, 58646067584, 58257080832, 57863042304,
  57463952000, 57059809920, 56650616064, 56236370432, 55817073024, 55392723840, 54963322880, 54528870144, 54089365632, 53644809344,
  53195201280, 52740541440, 52280829824, 51816066432, 51346251264, 50871384320, 50391465600, 49906495104, 49416472832, 48921398784,
  48421272960, 47916095360, 47405865984, 46890584832, 46370251904, 45844867200, 45314430720, 44778942464, 44238402432, 43692810624,
  43142167040, 42586471680, 42025724544, 41459925632, 40889074944, 40313172480, 39732218240, 39146212224, 38555154432, 37959044864,
  37357883520, 36751670400, 36140405504, 35524088832, 34902720384, 34276300160, 33644828160, 33008304384, 32366728832, 31720101504,
  31068422400, 30411691520, 29749908864, 29083074432, 28411188224, 27734250240, 27052260480, 26365218944, 25673125632, 24975980544,
  24273783680, 23566535040, 22854234624, 22136882432, 21414478464, 20687022720, 19954515200, 19216955904, 18474344832, 17726681984,
  16973967360, 16216200960, 15453382784, 14685512832, 13912591104, 13134617600, 12351592320, 11563515264, 10770386432, 9972205824,
  9168973440, 8360689280, 7547353344, 6728965632, 5905526144, 5077034880, 4243491840, 3404897024, 2561250432, 1712552064,
  858801920, 0]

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
[0, 123927697, 247137200, 369628715, 491402451, 612458616, 732797416, 852419054, 971323731, 1089511645,
  1206982990, 1323737958, 1439776737, 1555099509, 1669706452, 1783597740, 1896773541, 2009234017, 2120979324, 2232009612,
  2342325027, 2451925708, 2560811787, 2668983386, 2776440618, 2883183587, 2989212389, 3094527108, 3199127819, 3303014585,
  3406187457, 3508646475, 3610391667, 3711423047, 3811740616, 3911344362, 4010234260, 4108410266, 4205872323, 4302620356,
  4398654274, 4493973968, 4588579311, 4682470158, 4775646342, 4868107677, 4959853956, 5050884950, 5141200408, 5230800054,
  5319683587, 5407850683, 5495300989, 5582034125, 5668049684, 5753347227, 5837926287, 5921786363, 6004926921, 6087347392,
  6169047170, 6250025611, 6330282029, 6409815698, 6488625846, 6566711657, 6644072265, 6720706753, 6796614150, 6871793428,
  6946243497, 7019963204, 7092951326, 7165206568, 7236727555, 7307512827, 7377560834, 7446869924, 7515438336, 7583264189,
  7650345466, 7716679997, 7782265438, 7847099234, 7911183509, 7974520430, 8037112045, 8098960240, 8160066949, 8220434067,
  8280064173, 8338958485, 8397118830, 8454546997, 8511244738, 8567213768, 8622455764, 8676972367, 8730765179, 8783835719,
  8836185516, 8887816060, 8938728803, 8988925160, 9038406508, 9087174138, 9135229351, 9182573409, 9229207536, 9275132918,
  9320350652, 9364861846, 9408667570, 9451768853, 9494166685, 9535862017, 9576855759, 9617148782, 9656741862, 9695635789,
  9733831312, 9771329138, 9808129933, 9844234321, 9879643558, 9914359418, 9948382266, 9981712537, 10014350508, 10046296410,
  10077550549, 10108113066, 10137984056, 10167164300, 10195653793, 10223452483, 10250560270, 10276977006, 10302702493, 10327736483,
  10352078810, 10375729122, 10398687017, 10420952038, 10442523814, 10463401778, 10483585308, 10503073870, 10521866725, 10539963520,
  10557363544, 10574065873, 10590069521, 10605373439, 10619976513, 10633877723, 10647075818, 10659569479, 10671357315, 10682437862,
  10692809755, 10702471378, 10711421035, 10719656951, 10727177530, 10733980966, 10740064962, 10745427552, 10750066581, 10753979624,
  10757164476, 10759618484, 10761339289, 10762323978, 10762569823, 10762073895, 10760833129, 10758844359, 10756104259, 10752609331,
  10748355958, 10743340371, 10737558640, 10731006684, 10723680203, 10715574901, 10706686088, 10697008866, 10686538116, 10675268484,
  10663194364, 10650309885, 10636608888, 10622084912, 10606731165, 10590540589, 10573505627, 10555618306, 10536870198, 10517252373,
  10496755352, 10475369046, 10453082686, 10429884775, 10405762895, 10380703640, 10354692459, 10327713455, 10299749143, 10270780080,
  10240784423, 10209737262, 10177608899, 10145004887, 10111933150, 10078380308, 10044327376, 10009782296, 9974742188, 9939297747,
  9903274672, 9866753249, 9829730467, 9792203272, 9754168570, 9715623222, 9676564047, 9636987818, 9596885361, 9556259262,
  9515106154, 9473422619, 9431205191, 9388450349, 9345148332, 9301301712, 9256906807, 9211959892, 9166457159, 9120388286,
  9073755832, 9026555833, 8978784233, 8930436924, 8881509731, 8831998410, 8781898646, 8731199124, 8679902317, 8628003688,
  8575498617, 8522382404, 8468650268, 8414385115, 8359655323, 8304279553, 8248267418, 8191598639, 8134267716, 8076284436,
  8017627711, 7958291747, 7898365662, 7837748262, 7776433367, 7714414701, 7651685827, 7588240189, 7524071109, 7459188885,
  7393569355, 7327205397, 7260089695, 7192232803, 7123609042, 7054210621, 6984048249, 6913094988, 6841400031, 6768916519,
  6695616197, 6621490059, 6546528827, 6470723005, 6394083703, 6316580009, 6238201643, 6158938063, 6078778390, 5997733935,
  5915770683, 5832876779, 5749040034, 5664282190, 5578574097, 5491850372, 5404151563, 5315451198, 5225712161, 5134960313,
  5043135493, 4950273125, 4856298813, 4761233759, 4665049171, 4567724226, 4469243015, 4369581264, 4268713495, 4166620812,
  4063279580, 3958665300, 3852754246, 3745514109, 3636940851, 3526979142, 3415597154, 3302761327, 3188435928, 3072582762,
  2955162050, 2836130236, 2715441895, 2593047688, 2468906169, 2342945474, 2215103804, 2085314131, 1953502934, 1819589523,
  1683485472, 1545092221, 1404304208, 1260990339, 1115009650, 966200037, 814371916, 659302765, 500720924, 338294614,
  171603370, 0]

private def eVec130 : List Nat :=
[0, 16262609, 32397202, 48403276, 64280347, 80027944, 95645610, 111132904, 126489401, 141714686,
  156808362, 171770044, 186599362, 201295957, 215859487, 230289620, 244586039, 258748438, 272776525, 286670020,
  300428655, 314052175, 327540335, 340892904, 354109661, 367190397, 380134914, 392943027, 405614558, 418149342,
  430547227, 442808067, 454931729, 466918089, 478767035, 490478462, 502052277, 513488396, 524786744, 535947254,
  546969872, 557854550, 568601248, 579209938, 589680599, 600013217, 610207790, 620264320, 630182819, 639963309,
  649605817, 659110378, 668477037, 677705843, 686796855, 695750139, 704565767, 713243819, 721784381, 730187546,
  738453415, 746582095, 754573698, 762428345, 770146160, 777727276, 785171830, 792479968, 799651838, 806687597,
  813587405, 820351429, 826979843, 833472823, 839830552, 846053220, 852141018, 858094146, 863912806, 869597207,
  875147562, 880564088, 885847008, 890996547, 896013732, 900899581, 905655105, 910281305, 914779178, 919149708,
  923393877, 927512657, 931507011, 935377897, 939126265, 942753058, 946259209, 949645648, 952913295, 956063064,
  959095862, 962012589, 964814137, 967501392, 970075234, 972536535, 974886161, 977124970, 979253816, 981273543,
  983184992, 984988995, 986686380, 988277965, 989764564, 991146987, 992426033, 993602498, 994677171, 995650835,
  996524267, 997298238, 997973514, 998550852, 999031008, 999414728, 999702753, 999895821, 999994662, 1000000000,
  999912555, 999733040, 999462164, 999100629, 998649133, 998108368, 997479021, 996761772, 995957298, 995066271,
  994089355, 993027212, 991880497, 990649861, 989335948, 987939401, 986460854, 984900938, 983260279, 981539499,
  979739213, 977860033, 975902567, 973867415, 971755176, 969566443, 967301805, 964961844, 962547141, 960058270,
  957495802, 954860303, 952152335, 949372456, 946521217, 943599169, 940606857, 937544819, 934413594, 931213713,
  927945704, 924610091, 921207395, 917738131, 914202812, 910601945, 906936034, 903205581, 899411082, 895553028,
  891631910, 887648212, 883602416, 879494999, 875326435, 871097194, 866807745, 862458548, 858050065, 853582751,
  849057059, 844473438, 839832333, 835134186, 830379437, 825568521, 820701869, 815779912, 810803073, 805771775,
  800686437, 795547475, 790355301, 785110325, 779812953, 774463587, 769062628, 763610473, 758107515, 752554146,
  746950752, 741297719, 735595429, 729893139, 724190849, 718488559, 712786269, 707083979, 701381689, 695679399,
  689977109, 684274819, 678572529, 672870239, 667167949, 661465659, 655763369, 650061079, 644358789, 638656499,
  632954209, 627251919, 621549629, 615847339, 610145049, 604442759, 598740469, 593038179, 587335889, 581633599,
  575931309, 570229019, 564526729, 558824439, 553122149, 547419859, 541717569, 536015279, 530312989, 524610699,
  518908409, 513206119, 507503829, 501801539, 496099249, 490396959, 484694669, 478992379, 473290089, 467587799,
  461885509, 456183219, 450480929, 444778639, 439076349, 433374059, 427671769, 421969479, 416267189, 410564899,
  404862609, 399160319, 393458029, 387755739, 382053449, 376351159, 370648869, 364946579, 359244289, 353541999,
  347839709, 342137419, 336435129, 330732839, 325030549, 319328259, 313625969, 307923679, 302221389, 296519099,
  290816809, 285114519, 279412229, 273709939, 268007649, 262305359, 256603069, 250900779, 245198489, 239496199,
  233793909, 228091619, 222389329, 216687039, 210984749, 205282459, 199580169, 193877879, 188175589, 182473299,
  176771009, 171068719, 165366429, 159664139, 153961849, 148259559, 142557269, 136854979, 131152689, 125450399,
  119748109, 114045819, 108343529, 102641238, 96938947, 91236656, 85534365, 79832074, 74129783, 68427492,
  62725201, 57022910, 51320619, 45618328, 39916037, 34213746, 28511455, 22809164, 17106873, 11404582,
  5702291, 0]

private def u130 : List Nat :=
[0, 123927698, 247137201, 369628716, 491402452, 612458617, 732797417, 852419055, 971323732, 1089511646,
  1206982991, 1323737959, 1439776738, 1555099510, 1669706453, 1783597741, 1896773542, 2009234018, 2120979325, 2232009613,
  2342325028, 2451925709, 2560811788, 2668983387, 2776440619, 2883183588, 2989212390, 3094527109, 3199127820, 3303014586,
  3406187458, 3508646476, 3610391668, 3711423048, 3811740617, 3911344363, 4010234261, 4108410267, 4205872324, 4302620357,
  4398654275, 4493973969, 4588579312, 4682470159, 4775646343, 4868107678, 4959853957, 5050884951, 5141200409, 5230800055,
  5319683588, 5407850684, 5495300990, 5582034126, 5668049685, 5753347228, 5837926288, 5921786364, 6004926922, 6087347393,
  6169047171, 6250025612, 6330282030, 6409815699, 6488625847, 6566711658, 6644072266, 6720706754, 6796614151, 6871793429,
  6946243498, 7019963205, 7092951327, 7165206569, 7236727556, 7307512828, 7377560835, 7446869925, 7515438337, 7583264190,
  7650345467, 7716679998, 7782265439, 7847099235, 7911183510, 7974520431, 8037112046, 8098960241, 8160066950, 8220434068,
  8280064174, 8338958486, 8397118831, 8454546998, 8511244739, 8567213769, 8622455765, 8676972368, 8730765180, 8783835720,
  8836185517, 8887816061, 8938728804, 8988925161, 9038406509, 9087174139, 9135229352, 9182573410, 9229207537, 9275132919,
  9320350653, 9364861847, 9408667571, 9451768854, 9494166686, 9535862018, 9576855760, 9617148783, 9656741863, 9695635790,
  9733831313, 9771329139, 9808129934, 9844234322, 9879643559, 9914359419, 9948382267, 9981712538, 10014350509, 10046296411,
  10077550550, 10108113067, 10137984057, 10167164301, 10195653794, 10223452484, 10250560271, 10276977007, 10302702494, 10327736484,
  10352078811, 10375729123, 10398687018, 10420952039, 10442523815, 10463401779, 10483585309, 10503073871, 10521866726, 10539963521,
  10557363545, 10574065874, 10590069522, 10605373440, 10619976514, 10633877724, 10647075819, 10659569480, 10671357316, 10682437863,
  10692809756, 10702471379, 10711421036, 10719656952, 10727177531, 10733980967, 10740064963, 10745427553, 10750066582, 10753979625,
  10757164477, 10759618485, 10761339290, 10762323979, 10762569824, 10762073896, 10760833130, 10758844360, 10756104260, 10752609332,
  10748355959, 10743340372, 10737558641, 10731006685, 10723680204, 10715574902, 10706686089, 10697008867, 10686538117, 10675268485,
  10663194365, 10650309886, 10636608889, 10622084913, 10606731166, 10590540590, 10573505628, 10555618307, 10536870199, 10517252374,
  10496755353, 10475369047, 10453082687, 10429884776, 10405762896, 10380703641, 10354692460, 10327713456, 10299749144, 10270780081,
  10240784424, 10209737263, 10177608900, 10145004888, 10111933151, 10078380309, 10044327377, 10009782297, 9974742189, 9939297748,
  9903274673, 9866753250, 9829730468, 9792203273, 9754168571, 9715623223, 9676564048, 9636987819, 9596885362, 9556259263,
  9515106155, 9473422620, 9431205192, 9388450350, 9345148333, 9301301713, 9256906808, 9211959893, 9166457160, 9120388287,
  9073755833, 9026555834, 8978784234, 8930436925, 8881509732, 8831998411, 8781898647, 8731199125, 8679902318, 8628003689,
  8575498618, 8522382405, 8468650269, 8414385116, 8359655324, 8304279554, 8248267419, 8191598640, 8134267717, 8076284437,
  8017627712, 7958291748, 7898365663, 7837748263, 7776433368, 7714414702, 7651685828, 7588240190, 7524071110, 7459188886,
  7393569356, 7327205398, 7260089696, 7192232804, 7123609043, 7054210622, 6984048250, 6913094989, 6841400032, 6768916520,
  6695616198, 6621490060, 6546528828, 6470723006, 6394083704, 6316580010, 6238201644, 6158938064, 6078778391, 5997733936,
  5915770684, 5832876780, 5749040035, 5664282191, 5578574098, 5491850373, 5404151564, 5315451199, 5225712162, 5134960314,
  5043135494, 4950273126, 4856298814, 4761233760, 4665049172, 4567724227, 4469243016, 4369581265, 4268713496, 4166620813,
  4063279581, 3958665301, 3852754247, 3745514110, 3636940852, 3526979143, 3415597155, 3302761328, 3188435929, 3072582763,
  2955162051, 2836130237, 2715441896, 2593047689, 2468906170, 2342945475, 2215103805, 2085314132, 1953502935, 1819589524,
  1683485473, 1545092222, 1404304209, 1260990340, 1115009651, 966200038, 814371917, 659302766, 500720925, 338294615,
  171603371, 0]

private def c172_out : List Nat :=
[0, 102928703, 205241904, 306940917, 408027396, 508503144, 608369404, 707627402, 806278321, 904323351,
  1001763664, 1098600416, 1194834744, 1290467741, 1385500509, 1479934132, 1573769676, 1667008190, 1759650677, 1851698097,
  1943151445, 2034011752, 2124279923, 2213956818, 2303043387, 2391540536, 2479449179, 2566770353, 2653504879, 2739653532,
  2825217097, 2910196399, 2994592185, 3078405186, 3161636112, 3244285656, 3326354492, 3407843304, 3488752759, 3569083473,
  3648836045, 3728011084, 3806609181, 3884630968, 3962076997, 4038947707, 4115243578, 4190965073, 4266113178, 4340687861,
  4414689556, 4488118678, 4560975620, 4633260757, 4704974442, 4776117008, 4846688767, 4916689976, 4986120906, 5054981806,
  5123272904, 5190994406, 5258146497, 5324729304, 5390742969, 5456187610, 5521063324, 5585370184, 5649108204, 5712277412,
  5774877813, 5836909389, 5898372096, 5959265868, 6019590615, 6079346220, 6138532503, 6197149299, 6255196417, 6312673641,
  6369580728, 6425917409, 6481683899, 6536880809, 6591507691, 6645564157, 6699049703, 6751963795, 6804305960, 6856075605,
  6907272106, 6957895361, 7007944681, 7057419344, 7106318596, 7154641650, 7202387686, 7249555849, 7296145349, 7342155260,
  7387584620, 7432432431, 7476697761, 7520379534, 7563476635, 7605988018, 7647912487, 7689249137, 7729996798, 7770154141,
  7809719793, 7848692334, 7887070298, 7924852292, 7962036751, 7998622059, 8034606549, 8069988499, 8104766263, 8138938008,
  8172501841, 8205455810, 8237798100, 8269526738, 8300639381, 8331133937, 8361008170, 8390259642, 8418886080, 8446884873,
  8474253632, 8500989549, 8527089956, 8552552032, 8577372851, 8601549412, 8625078590, 8647957130, 8670181685, 8691748791,
  8712654861, 8732896190, 8752468908, 8771369142, 8789592720, 8807135309, 8823992405, 8840159324, 8855631185, 8870402903,
  8884469171, 8897824447, 8910462933, 8922378624, 8933565132, 8944015744, 8953723396, 8962680637, 8970879588, 8978311901,
  8984968701, 8990840549, 8995917295, 9000188027, 9003640947, 9006263219, 9008040780, 9008958055, 9008997611, 9008139630,
  9006360272, 9004196549, 9001646756, 8998709163, 8995382028, 8991725191, 8987765898, 8983409728, 8978654878, 8973495259,
  8967933296, 8961967130, 8955594881, 8948814648, 8941620124, 8934013760, 8925993596, 8917557649, 8908703918, 8899425858,
  8889716838, 8879583902, 8869034175, 8858047047, 8846615659, 8834756559, 8822462854, 8809737084, 8796600939, 8783018643,
  8768983052, 8754496657, 8739566887, 8724181536, 8708338174, 8692034332, 8675267533, 8658035258, 8640340060, 8622179391,
  8603545497, 8584435722, 8564852654, 8544793604, 8524266492, 8503257937, 8481748951, 8459747474, 8437250622, 8414349087,
  8390868566, 8366889342, 8342408401, 8317422686, 8291929100, 8265924501, 8239405704, 8212369479, 8184806649, 8156719797,
  8128105552, 8098960493, 8069281150, 8039063999, 8008299275, 7976989546, 7945131127, 7912720289, 7879753220, 7846219593,
  7812121964, 7777456364, 7742218734, 7706404961, 7670010865, 7633032199, 7595464641, 7557296873, 7518531363, 7479163568,
  7439188864, 7398602546, 7357399828, 7315663610, 7273462264, 7230614447, 7187129765, 7142987934, 7098183447, 7052726085,
  7006594754, 6959783654, 6912381895, 6864288277, 6815496614, 6766000621, 6715793855, 6664869751, 6613221625, 6560859766,
  6507760004, 6453915209, 6399318056, 6343979091, 6287872624, 6230990856, 6173344486, 6114906566, 6055726278, 5995756753,
  5934969724, 5873356175, 5810906816, 5747612138, 5683483239, 5618489195, 5552619711, 5485864232, 5418211864, 5349673903,
  5280216319, 5209827240, 5138494461, 5066239706, 4993033806, 4918811360, 4843612896, 4767411920, 4690171297, 4611916862,
  4532588432, 4452221406, 4370741362, 4288169474, 4204476921, 4119642850, 4033651319, 3946478020, 3858097440, 3768490643,
  3677633954, 3585502830, 3492073500, 3397313605, 3301219055, 3203734462, 3104827936, 3004465853, 2902612407, 2799229326,
  2694276745, 2587711016, 2479486611, 2369554078, 2257871845, 2144367909, 2028980312, 1911641847, 1792278788, 1670810209,
  1547147409, 1421191502, 1292836536, 1161950939, 1028393150, 892000298, 752581775, 609913627, 463722046, 313671671,
  159334874, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 341 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 211 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 61015710 61488700 1000000 tailC_130_1024 211 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 120512711470 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    120512711470 * 472990 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 341, (runPrimalTours 341 130 1024 40 (gsInitList180 341)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 341) (b := 130) (epsP := 1024) (s_sub_b := 211) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 61015710) (bp := 61488700) (p := 472990) (q := 1000000)
    (D := 1000000000) (A := 120512711470) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 341 172 44000 13 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 169) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 341 W14_D_FIN W14_EPS_172 (runCone 341 w14OuterCone c172_out) = 102928702 := by
  change gsClosingVal 341 172 44000 c172_out = 102928702
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 102928702 D24 (21488424 * 21488424) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 341 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 341 341 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 341 341 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 341, (gsSchedUQ24_180 341 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 341 w14OuterStages = (runPrimalTours 341 172 W14_EPS_172 13 (runPrimalTours 341 130 W14_EPS_PRE 40 (gsInitList180 341))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 341 w14OuterStages = (runPrimalTours 341 172 44000 13 (runPrimalTours 341 130 1024 40 (gsInitList180 341))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 13 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 341 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 341) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 341) (le_refl 341)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 341) (le_refl 341)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 102928702 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 341 W14_D_FIN W14_EPS_172
            (runCone 341 w14OuterCone (gsSchedUQ24_180 341 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 341 W14_D_FIN W14_EPS_172 (runCone 341 w14OuterCone c172_out) := hmono_n
      _ = 102928702 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((102928702 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((21488424 * 21488424 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
