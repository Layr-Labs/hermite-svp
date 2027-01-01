import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 326` Hermite Multiplier (`gamma = 18761806 / 1000000 = 18.761806`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x12` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `98375219` (`gamma_exact = 18.761558 <= 18.761806`).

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
def W14_GAMMA_NUM : Nat := 18761806
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 12 W14_EPS_172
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
[0, 820913600, 1636775424, 2447585472, 3253343744, 4054050240, 4849704960, 5640307904, 6425859072, 7206358464,
  7981806080, 8752201920, 9517545984, 10277838272, 11033078784, 11783267520, 12528404480, 13268489664, 14003523072, 14733504704,
  15458434560, 16178312640, 16893138944, 17602913472, 18307636224, 19007307200, 19701926400, 20391493824, 21076009472, 21755473344,
  22429885440, 23099245760, 23763554304, 24422811072, 25077016064, 25726169280, 26370270720, 27009320384, 27643318272, 28272264384,
  28896158720, 29515001280, 30128792064, 30737531072, 31341218304, 31939853760, 32533437440, 33121969344, 33705449472, 34283877824,
  34857254400, 35425579200, 35988852224, 36547073472, 37100242944, 37648360640, 38191426560, 38729440704, 39262403072, 39790313664,
  40313172480, 40830979520, 41343734784, 41851438272, 42354089984, 42851689920, 43344238080, 43831734464, 44314179072, 44791571904,
  45263912960, 45731202240, 46193439744, 46650625472, 47102759424, 47549841600, 47991872000, 48428850624, 48860777472, 49287652544,
  49709475840, 50126247360, 50537967104, 50944635072, 51346251264, 51742815680, 52134328320, 52520789184, 52902198272, 53278555584,
  53649861120, 54016114880, 54377316864, 54733467072, 55084565504, 55430612160, 55771607040, 56107550144, 56438441472, 56764281024,
  57085068800, 57400804800, 57711489024, 58017121472, 58317702144, 58613231040, 58903708160, 59189133504, 59469507072, 59744828864,
  60015098880, 60280317120, 60540483584, 60795598272, 61045661184, 61290672320, 61530631680, 61765539264, 61995395072, 62220199104,
  62439951360, 62654651840, 62864300544, 63068897472, 63268442624, 63462936000, 63652377600, 63836767424, 64016105472, 64190391744,
  64359626240, 64523808960, 64682939904, 64837019072, 64986046464, 65130022080, 65268945920, 65402817984, 65531638272, 65655406784,
  65774123520, 65887788480, 65996401664, 66099963072, 66198472704, 66291930560, 66380336640, 66463690944, 66541993472, 66615244224,
  66683443200, 66746590400, 66804685824, 66857729472, 66905721344, 66948661440, 66986549760, 67019386304, 67047171072, 67069904064,
  67087585280, 67100214720, 67107792384, 67110318272, 67107792384, 67100214720, 67087585280, 67069904064, 67047171072, 67019386304,
  66986549760, 66948661440, 66905721344, 66857729472, 66804685824, 66746590400, 66683443200, 66615244224, 66541993472, 66463690944,
  66380336640, 66291930560, 66198472704, 66099963072, 65996401664, 65887788480, 65774123520, 65655406784, 65531638272, 65402817984,
  65268945920, 65130022080, 64986046464, 64837019072, 64682939904, 64523808960, 64359626240, 64190391744, 64016105472, 63836767424,
  63652377600, 63462936000, 63268442624, 63068897472, 62864300544, 62654651840, 62439951360, 62220199104, 61995395072, 61765539264,
  61530631680, 61290672320, 61045661184, 60795598272, 60540483584, 60280317120, 60015098880, 59744828864, 59469507072, 59189133504,
  58903708160, 58613231040, 58317702144, 58017121472, 57711489024, 57400804800, 57085068800, 56764281024, 56438441472, 56107550144,
  55771607040, 55430612160, 55084565504, 54733467072, 54377316864, 54016114880, 53649861120, 53278555584, 52902198272, 52520789184,
  52134328320, 51742815680, 51346251264, 50944635072, 50537967104, 50126247360, 49709475840, 49287652544, 48860777472, 48428850624,
  47991872000, 47549841600, 47102759424, 46650625472, 46193439744, 45731202240, 45263912960, 44791571904, 44314179072, 43831734464,
  43344238080, 42851689920, 42354089984, 41851438272, 41343734784, 40830979520, 40313172480, 39790313664, 39262403072, 38729440704,
  38191426560, 37648360640, 37100242944, 36547073472, 35988852224, 35425579200, 34857254400, 34283877824, 33705449472, 33121969344,
  32533437440, 31939853760, 31341218304, 30737531072, 30128792064, 29515001280, 28896158720, 28272264384, 27643318272, 27009320384,
  26370270720, 25726169280, 25077016064, 24422811072, 23763554304, 23099245760, 22429885440, 21755473344, 21076009472, 20391493824,
  19701926400, 19007307200, 18307636224, 17602913472, 16893138944, 16178312640, 15458434560, 14733504704, 14003523072, 13268489664,
  12528404480, 11783267520, 11033078784, 10277838272, 9517545984, 8752201920, 7981806080, 7206358464, 6425859072, 5640307904,
  4849704960, 4054050240, 3253343744, 2447585472, 1636775424, 820913600, 0]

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
[0, 118646960, 236578594, 353795060, 470296507, 586083081, 701154921, 815512158, 929154915, 1042083305,
  1154297433, 1265797393, 1376583271, 1486655141, 1596013066, 1704657097, 1812587274, 1919803625, 2026306164, 2132094892,
  2237169797, 2341530853, 2445178018, 2548111233, 2650330425, 2751835502, 2852626355, 2952702857, 3052064862, 3150712205,
  3248644699, 3345862137, 3442364290, 3538150906, 3633221710, 3727576402, 3821214656, 3914136121, 4006340416, 4097827133,
  4188595835, 4278646053, 4367977288, 4456589005, 4544480635, 4631651572, 4718101171, 4803828748, 4888833575, 4973114882,
  5056671851, 5139503617, 5221609264, 5302987820, 5383638257, 5463559485, 5542750351, 5621209632, 5698936033, 5775928179,
  5852184610, 5927703776, 6002484025, 6076523596, 6149820608, 6222373043, 6294178733, 6365235333, 6435540288, 6505095722,
  6573903802, 6641966576, 6709285930, 6775863797, 6841702073, 6906803338, 6971168809, 7034800313, 7097699639, 7159868539,
  7221308728, 7282021883, 7342009644, 7401273614, 7459815313, 7517636269, 7574737972, 7631121874, 7686789390, 7741741897,
  7795980686, 7849507057, 7902322274, 7954427560, 8005824101, 8056512994, 8106495347, 8155772229, 8204344670, 8252213661,
  8299380151, 8345845052, 8391609233, 8436673472, 8481038558, 8524705240, 8567674225, 8609946179, 8651521725, 8692402121,
  8732589140, 8772083146, 8810884576, 8848993705, 8886410766, 8923136064, 8959169740, 8994511889, 9029163291, 9063123942,
  9096393790, 9128972736, 9160860630, 9192057275, 9222562424, 9252375909, 9281497380, 9309926434, 9337662614, 9364705548,
  9391054671, 9416709360, 9441669080, 9465933094, 9489501048, 9512372230, 9534545717, 9556020524, 9576795601, 9596869834,
  9616242202, 9634911456, 9652876275, 9670135270, 9686686976, 9702530028, 9717662810, 9732083626, 9745790701, 9758782439,
  9771057033, 9782612188, 9793445937, 9803556124, 9812940326, 9821596337, 9829521504, 9836713468, 9843169316, 9848886320,
  9853861551, 9858091944, 9861574333, 9864305392, 9866281622, 9867499408, 9867954980, 9867644408, 9866563610, 9864708288,
  9862074145, 9858656491, 9854450428, 9849450837, 9843652364, 9837049402, 9829636082, 9821406244, 9812353426, 9802470837,
  9791751419, 9780187616, 9767771454, 9754494504, 9740347838, 9725321975, 9709406828, 9692591627, 9674864875, 9656214154,
  9636626058, 9616086036, 9594578191, 9572085037, 9548587133, 9524062635, 9498486632, 9471829428, 9444696575, 9417095996,
  9389014312, 9360432539, 9331358618, 9301789668, 9271816385, 9241264469, 9210214205, 9178662581, 9146606545, 9114043002,
  9080968813, 9047380797, 9013275727, 8978644428, 8943489488, 8907807539, 8871595163, 8834848893, 8797565210, 8759734351,
  8721358889, 8682435143, 8642959387, 8602927813, 8562330098, 8521168803, 8479439963, 8437139522, 8394263372, 8350807338,
  8306767176, 8262138571, 8216910208, 8171084560, 8124657089, 8077623176, 8029978122, 7981717144, 7932923149, 7883664516,
  7833759905, 7783218929, 7732021309, 7680161545, 7627649424, 7574463858, 7520599053, 7466144126, 7410997885, 7355154149,
  7298606642, 7241348927, 7183374447, 7124676526, 7065265461, 7005117090, 6944224290, 6882579746, 6820194013, 6757041411,
  6693114149, 6628422936, 6562940834, 6496717036, 6429704683, 6361875519, 6293220539, 6223730465, 6153395801, 6082227657,
  6010195122, 5937287915, 5863495494, 5788806980, 5713233683, 5636741590, 5559318845, 5480953259, 5401666574, 5321429639,
  5240177072, 5157949422, 5074720215, 4990452337, 4905171647, 4818817985, 4731426775, 4642923622, 4553329727, 4462616298,
  4370762512, 4277752460, 4183561868, 4088165258, 3991543734, 3893673661, 3794530539, 3694090644, 3592321665, 3489219566,
  3384729016, 3278818186, 3171453518, 3062599278, 2952217271, 2840267717, 2726707062, 2611489879, 2494566831, 2375896470,
  2255406934, 2133036423, 2008717909, 1882377871, 1753935619, 1623302727, 1490380634, 1355063780, 1217221070, 1076711540,
  933373086, 787016123, 637418131, 484307448, 327352297, 166132211, 0]

private def eVec130 : List Nat :=
[0, 17436753, 34723734, 51860421, 68846308, 85680905, 102363739, 118894355, 135272311, 151497184,
  167568562, 183486053, 199249279, 214857874, 230311491, 245609794, 260752463, 275739193, 290569691, 305243678,
  319760890, 334121075, 348323995, 362369424, 376257149, 389986970, 403558700, 416972163, 430227196, 443323647,
  456261376, 469040254, 481660166, 494121005, 506422677, 518565097, 530548193, 542371902, 554036172, 565540960,
  576886235, 588071976, 599098169, 609964812, 620671913, 631219486, 641607559, 651836165, 661905348, 671815160,
  681565662, 691156923, 700589020, 709862040, 718976077, 727931232, 736727616, 745365346, 753844546, 762165350,
  770327898, 778332336, 786178818, 793867507, 801398569, 808772181, 815988523, 823047783, 829950155, 836696847,
  843289057, 849727971, 856014770, 862150624, 868136693, 873974131, 879664080, 885207674, 890606040, 895860295,
  900971548, 905940897, 910769436, 915458246, 920008404, 924420975, 928697017, 932837582, 936843711, 940716438,
  944456789, 948065784, 951544431, 954893734, 958114689, 961208281, 964175491, 967017291, 969734645, 972328512,
  974799840, 977149573, 979378645, 981487986, 983478515, 985351148, 987106790, 988746342, 990270696, 991680740,
  992977351, 994161403, 995233762, 996195287, 997046830, 997789237, 998423348, 998949996, 999370008, 999684203,
  999893396, 999998395, 1000000000, 999899008, 999696207, 999392381, 998988307, 998484756, 997882492, 997182277,
  996384862, 995490996, 994501420, 993416871, 992238080, 990965770, 989600663, 988143471, 986594902, 984955661,
  983226443, 981407942, 979500844, 977505831, 975423579, 973254758, 971000036, 968660072, 966235523, 963727038,
  961135264, 958460842, 955704407, 952866590, 949948017, 946949309, 943871082, 940713949, 937478517, 934165386,
  930775157, 927308420, 923765765, 920147777, 916455033, 912688110, 908847578, 904934003, 900947947, 896889968,
  892760619, 888560448, 884290002, 879949819, 875540437, 871062389, 866516201, 861902398, 857221502, 852474026,
  847660485, 842781385, 837837231, 832828524, 827755761, 822619433, 817420030, 812158037, 806833935, 801448203,
  796001314, 790493739, 784925945, 779298395, 773611548, 767865860, 762061785, 756199772, 750337759, 744475746,
  738613733, 732751720, 726889707, 721027694, 715165681, 709303668, 703441655, 697579642, 691717629, 685855616,
  679993603, 674131590, 668269577, 662407564, 656545551, 650683538, 644821525, 638959512, 633097499, 627235486,
  621373473, 615511460, 609649447, 603787434, 597925421, 592063408, 586201395, 580339382, 574477369, 568615356,
  562753343, 556891330, 551029316, 545167302, 539305288, 533443274, 527581260, 521719246, 515857232, 509995218,
  504133204, 498271190, 492409176, 486547162, 480685148, 474823134, 468961120, 463099106, 457237092, 451375078,
  445513064, 439651050, 433789036, 427927022, 422065008, 416202994, 410340980, 404478966, 398616952, 392754938,
  386892924, 381030910, 375168896, 369306882, 363444868, 357582854, 351720840, 345858826, 339996812, 334134798,
  328272784, 322410770, 316548756, 310686742, 304824728, 298962714, 293100700, 287238686, 281376672, 275514658,
  269652644, 263790630, 257928616, 252066602, 246204588, 240342574, 234480560, 228618546, 222756532, 216894518,
  211032504, 205170490, 199308476, 193446462, 187584448, 181722434, 175860420, 169998406, 164136392, 158274378,
  152412364, 146550350, 140688336, 134826322, 128964308, 123102294, 117240280, 111378266, 105516252, 99654238,
  93792224, 87930210, 82068196, 76206182, 70344168, 64482154, 58620140, 52758126, 46896112, 41034098,
  35172084, 29310070, 23448056, 17586042, 11724028, 5862014, 0]

private def u130 : List Nat :=
[0, 118646961, 236578595, 353795061, 470296508, 586083082, 701154922, 815512159, 929154916, 1042083306,
  1154297434, 1265797394, 1376583272, 1486655142, 1596013067, 1704657098, 1812587275, 1919803626, 2026306165, 2132094893,
  2237169798, 2341530854, 2445178019, 2548111234, 2650330426, 2751835503, 2852626356, 2952702858, 3052064863, 3150712206,
  3248644700, 3345862138, 3442364291, 3538150907, 3633221711, 3727576403, 3821214657, 3914136122, 4006340417, 4097827134,
  4188595836, 4278646054, 4367977289, 4456589006, 4544480636, 4631651573, 4718101172, 4803828749, 4888833576, 4973114883,
  5056671852, 5139503618, 5221609265, 5302987821, 5383638258, 5463559486, 5542750352, 5621209633, 5698936034, 5775928180,
  5852184611, 5927703777, 6002484026, 6076523597, 6149820609, 6222373044, 6294178734, 6365235334, 6435540289, 6505095723,
  6573903803, 6641966577, 6709285931, 6775863798, 6841702074, 6906803339, 6971168810, 7034800314, 7097699640, 7159868540,
  7221308729, 7282021884, 7342009645, 7401273615, 7459815314, 7517636270, 7574737973, 7631121875, 7686789391, 7741741898,
  7795980687, 7849507058, 7902322275, 7954427561, 8005824102, 8056512995, 8106495348, 8155772230, 8204344671, 8252213662,
  8299380152, 8345845053, 8391609234, 8436673473, 8481038559, 8524705241, 8567674226, 8609946180, 8651521726, 8692402122,
  8732589141, 8772083147, 8810884577, 8848993706, 8886410767, 8923136065, 8959169741, 8994511890, 9029163292, 9063123943,
  9096393791, 9128972737, 9160860631, 9192057276, 9222562425, 9252375910, 9281497381, 9309926435, 9337662615, 9364705549,
  9391054672, 9416709361, 9441669081, 9465933095, 9489501049, 9512372231, 9534545718, 9556020525, 9576795602, 9596869835,
  9616242203, 9634911457, 9652876276, 9670135271, 9686686977, 9702530029, 9717662811, 9732083627, 9745790702, 9758782440,
  9771057034, 9782612189, 9793445938, 9803556125, 9812940327, 9821596338, 9829521505, 9836713469, 9843169317, 9848886321,
  9853861552, 9858091945, 9861574334, 9864305393, 9866281623, 9867499409, 9867954981, 9867644409, 9866563611, 9864708289,
  9862074146, 9858656492, 9854450429, 9849450838, 9843652365, 9837049403, 9829636083, 9821406245, 9812353427, 9802470838,
  9791751420, 9780187617, 9767771455, 9754494505, 9740347839, 9725321976, 9709406829, 9692591628, 9674864876, 9656214155,
  9636626059, 9616086037, 9594578192, 9572085038, 9548587134, 9524062636, 9498486633, 9471829429, 9444696576, 9417095997,
  9389014313, 9360432540, 9331358619, 9301789669, 9271816386, 9241264470, 9210214206, 9178662582, 9146606546, 9114043003,
  9080968814, 9047380798, 9013275728, 8978644429, 8943489489, 8907807540, 8871595164, 8834848894, 8797565211, 8759734352,
  8721358890, 8682435144, 8642959388, 8602927814, 8562330099, 8521168804, 8479439964, 8437139523, 8394263373, 8350807339,
  8306767177, 8262138572, 8216910209, 8171084561, 8124657090, 8077623177, 8029978123, 7981717145, 7932923150, 7883664517,
  7833759906, 7783218930, 7732021310, 7680161546, 7627649425, 7574463859, 7520599054, 7466144127, 7410997886, 7355154150,
  7298606643, 7241348928, 7183374448, 7124676527, 7065265462, 7005117091, 6944224291, 6882579747, 6820194014, 6757041412,
  6693114150, 6628422937, 6562940835, 6496717037, 6429704684, 6361875520, 6293220540, 6223730466, 6153395802, 6082227658,
  6010195123, 5937287916, 5863495495, 5788806981, 5713233684, 5636741591, 5559318846, 5480953260, 5401666575, 5321429640,
  5240177073, 5157949423, 5074720216, 4990452338, 4905171648, 4818817986, 4731426776, 4642923623, 4553329728, 4462616299,
  4370762513, 4277752461, 4183561869, 4088165259, 3991543735, 3893673662, 3794530540, 3694090645, 3592321666, 3489219567,
  3384729017, 3278818187, 3171453519, 3062599279, 2952217272, 2840267718, 2726707063, 2611489880, 2494566832, 2375896471,
  2255406935, 2133036424, 2008717910, 1882377872, 1753935620, 1623302728, 1490380635, 1355063781, 1217221071, 1076711541,
  933373087, 787016124, 637418132, 484307449, 327352298, 166132212, 0]

private def c172_out : List Nat :=
[0, 98375220, 196153409, 293335571, 389922666, 485915690, 581315672, 676123518, 770340088, 863966332,
  957003156, 1049451475, 1141312324, 1232586525, 1323274853, 1413378094, 1502897071, 1591832533, 1680185209, 1767955810,
  1855145029, 1941753540, 2027782027, 2113231157, 2198101546, 2282393793, 2366108507, 2449246279, 2531807741, 2613793446,
  2695203831, 2776039378, 2856300548, 2935988328, 3015102686, 3093644056, 3171612853, 3249009471, 3325834283, 3402087643,
  3477769884, 3552881318, 3627422202, 3701392807, 3774793382, 3847624155, 3919885332, 3991577098, 4062699581, 4133252921,
  4203237237, 4272652626, 4341499162, 4409776858, 4477485742, 4544625819, 4611197070, 4677199452, 4742632900, 4807497322,
  4871792602, 4935518561, 4998675032, 5061261825, 5123278724, 5184725486, 5245601842, 5305908007, 5365644592, 5424811149,
  5483407290, 5541432511, 5598886278, 5655768118, 5712077438, 5767813614, 5822976544, 5877565539, 5931579877, 5985018804,
  6037881533, 6090167244, 6141875082, 6193004257, 6243553843, 6293522879, 6342910365, 6391715370, 6439936818, 6487573594,
  6534624652, 6581088796, 6626965122, 6672252458, 6716949476, 6761054803, 6804567019, 6847484659, 6889806328, 6931530462,
  6972655445, 7013179610, 7053101235, 7092418675, 7131130095, 7169233603, 7206727247, 7243609213, 7279877526, 7315529845,
  7350564076, 7384977984, 7418769131, 7451935244, 7484473712, 7516382146, 7547657739, 7578297821, 7608299572, 7637660066,
  7666376302, 7694445155, 7721863370, 7748627601, 7774734383, 7800180128, 7824961133, 7849073526, 7872513435, 7895276688,
  7917358952, 7938755724, 7959462318, 7979473854, 7998785248, 8017391191, 8035286142, 8052464304, 8068919671, 8084645854,
  8099636141, 8113883468, 8127380384, 8140119010, 8152090998, 8163287473, 8173698996, 8183315418, 8192125825, 8200118420,
  8207280368, 8213597604, 8219054554, 8223633785, 8227315479, 8230075796, 8232451748, 8234441631, 8236043713, 8237256254,
  8238139093, 8238719476, 8238902981, 8238687806, 8238067863, 8237045576, 8235619086, 8233786512, 8231545955, 8228891106,
  8225824417, 8222343928, 8218447656, 8214133600, 8209395215, 8204225870, 8198632609, 8192622558, 8186175105, 8179283393,
  8171963968, 8164209939, 8156023844, 8147427374, 8138384753, 8128888837, 8118942118, 8108552023, 8097706347, 8086402660,
  8074638494, 8062411371, 8049718771, 8036563248, 8022942254, 8008848035, 7994277935, 7979234542, 7963715167, 7947727731,
  7931258851, 7914289541, 7896827739, 7878870562, 7860508702, 7841567856, 7822128308, 7802187042, 7781741003, 7760787092,
  7739322168, 7717343046, 7694846497, 7671823342, 7648276166, 7624201596, 7599596213, 7574456545, 7548779069, 7522554020,
  7495783966, 7468465222, 7440594059, 7412166665, 7383172713, 7353614759, 7323488835, 7292790880, 7261516782, 7229662361,
  7197223370, 7164195488, 7130567395, 7096341561, 7061513442, 7026078414, 6990031772, 6953368729, 6916172186, 6878510516,
  6840202374, 6801257368, 6761655212, 6721390400, 6680472713, 6638881057, 6596609632, 6553747548, 6510193606, 6465941618,
  6420985301, 6375318210, 6328933782, 6281825331, 6234003148, 6185443061, 6136137941, 6086080463, 6035281173, 5983714382,
  5931372290, 5878265595, 5824367350, 5769726738, 5714296888, 5658049535, 5600975661, 5543065977, 5484310975, 5424721752,
  5364267383, 5302937575, 5240721772, 5177609079, 5113610793, 5048692884, 4982843480, 4916050376, 4848335296, 4779669071,
  4709986300, 4639327511, 4567666211, 4494965263, 4421250504, 4346461749, 4270634398, 4193694030, 4115661817, 4036508940,
  3956214544, 3874762688, 3792129064, 3708288159, 3623221037, 3536904023, 3449312574, 3360422920, 3270202700, 3178647825,
  3085702907, 2991336056, 2895513648, 2798199877, 2699356471, 2598943565, 2496917511, 2393232781, 2287839923, 2180697366,
  2071733105, 1960885183, 1848086394, 1733263010, 1616334107, 1497210983, 1375794751, 1251979460, 1125633539, 996615425,
  864762248, 729883400, 591754927, 450103021, 304592321, 154795199, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 326 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 196 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 56706465 57146050 1000000 tailC_130_1024 196 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 111699048996 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    111699048996 * 439585 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 326, (runPrimalTours 326 130 1024 40 (gsInitList180 326)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 326) (b := 130) (epsP := 1024) (s_sub_b := 196) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 56706465) (bp := 57146050) (p := 439585) (q := 1000000)
    (D := 1000000000) (A := 111699048996) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 326 172 44000 12 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 154) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 326 W14_D_FIN W14_EPS_172 (runCone 326 w14OuterCone c172_out) = 98375219 := by
  change gsClosingVal 326 172 44000 c172_out = 98375219
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 98375219 D24 (18761806 * 18761806) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 326 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 326 326 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 326 326 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 326, (gsSchedUQ24_180 326 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 326 w14OuterStages = (runPrimalTours 326 172 W14_EPS_172 12 (runPrimalTours 326 130 W14_EPS_PRE 40 (gsInitList180 326))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 326 w14OuterStages = (runPrimalTours 326 172 44000 12 (runPrimalTours 326 130 1024 40 (gsInitList180 326))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 12 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 326 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 326) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 326) (le_refl 326)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 326) (le_refl 326)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 98375219 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 326 W14_D_FIN W14_EPS_172
            (runCone 326 w14OuterCone (gsSchedUQ24_180 326 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 326 W14_D_FIN W14_EPS_172 (runCone 326 w14OuterCone c172_out) := hmono_n
      _ = 98375219 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((98375219 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((18761806 * 18761806 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
