import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 373` Hermite Multiplier (`gamma = 28645501 / 1000000 = 28.645501`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x16` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `112574863` (`gamma_exact = 28.645385 <= 28.645501`).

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
def W14_GAMMA_NUM : Nat := 28645501
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 16 W14_EPS_172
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
[0, 939630336, 1874208896, 2803735680, 3728210688, 4647633920, 5562005376, 6471325056, 7375592960, 8274809088,
  9168973440, 10058086016, 10942146816, 11821155840, 12695113088, 13564018560, 14427872256, 15286674176, 16140424320, 16989122688,
  17832769280, 18671364096, 19504907136, 20333398400, 21156837888, 21975225600, 22788561536, 23596845696, 24400078080, 25198258688,
  25991387520, 26779464576, 27562489856, 28340463360, 29113385088, 29881255040, 30644073216, 31401839616, 32154554240, 32902217088,
  33644828160, 34382387456, 35114894976, 35842350720, 36564754688, 37282106880, 37994407296, 38701655936, 39403852800, 40100997888,
  40793091200, 41480132736, 42162122496, 42839060480, 43510946688, 44177781120, 44839563776, 45496294656, 46147973760, 46794601088,
  47436176640, 48072700416, 48704172416, 49330592640, 49951961088, 50568277760, 51179542656, 51785755776, 52386917120, 52983026688,
  53574084480, 54160090496, 54741044736, 55316947200, 55887797888, 56453596800, 57014343936, 57570039296, 58120682880, 58666274688,
  59206814720, 59742302976, 60272739456, 60798124160, 61318457088, 61833738240, 62343967616, 62849145216, 63349271040, 63844345088,
  64334367360, 64819337856, 65299256576, 65774123520, 66243938688, 66708702080, 67168413696, 67623073536, 68072681600, 68517237888,
  68956742400, 69391195136, 69820596096, 70244945280, 70664242688, 71078488320, 71487682176, 71891824256, 72290914560, 72684953088,
  73073939840, 73457874816, 73836758016, 74210589440, 74579369088, 74943096960, 75301773056, 75655397376, 76003969920, 76347490688,
  76685959680, 77019376896, 77347742336, 77671056000, 77989317888, 78302528000, 78610686336, 78913792896, 79211847680, 79504850688,
  79792801920, 80075701376, 80353549056, 80626344960, 80894089088, 81156781440, 81414422016, 81667010816, 81914547840, 82157033088,
  82394466560, 82626848256, 82854178176, 83076456320, 83293682688, 83505857280, 83712980096, 83915051136, 84112070400, 84304037888,
  84490953600, 84672817536, 84849629696, 85021390080, 85188098688, 85349755520, 85506360576, 85657913856, 85804415360, 85945865088,
  86082263040, 86213609216, 86339903616, 86461146240, 86577337088, 86688476160, 86794563456, 86895598976, 86991582720, 87082514688,
  87168394880, 87249223296, 87324999936, 87395724800, 87461397888, 87522019200, 87577588736, 87628106496, 87673572480, 87713986688,
  87749349120, 87779659776, 87804918656, 87825125760, 87840281088, 87850384640, 87855436416, 87855436416, 87850384640, 87840281088,
  87825125760, 87804918656, 87779659776, 87749349120, 87713986688, 87673572480, 87628106496, 87577588736, 87522019200, 87461397888,
  87395724800, 87324999936, 87249223296, 87168394880, 87082514688, 86991582720, 86895598976, 86794563456, 86688476160, 86577337088,
  86461146240, 86339903616, 86213609216, 86082263040, 85945865088, 85804415360, 85657913856, 85506360576, 85349755520, 85188098688,
  85021390080, 84849629696, 84672817536, 84490953600, 84304037888, 84112070400, 83915051136, 83712980096, 83505857280, 83293682688,
  83076456320, 82854178176, 82626848256, 82394466560, 82157033088, 81914547840, 81667010816, 81414422016, 81156781440, 80894089088,
  80626344960, 80353549056, 80075701376, 79792801920, 79504850688, 79211847680, 78913792896, 78610686336, 78302528000, 77989317888,
  77671056000, 77347742336, 77019376896, 76685959680, 76347490688, 76003969920, 75655397376, 75301773056, 74943096960, 74579369088,
  74210589440, 73836758016, 73457874816, 73073939840, 72684953088, 72290914560, 71891824256, 71487682176, 71078488320, 70664242688,
  70244945280, 69820596096, 69391195136, 68956742400, 68517237888, 68072681600, 67623073536, 67168413696, 66708702080, 66243938688,
  65774123520, 65299256576, 64819337856, 64334367360, 63844345088, 63349271040, 62849145216, 62343967616, 61833738240, 61318457088,
  60798124160, 60272739456, 59742302976, 59206814720, 58666274688, 58120682880, 57570039296, 57014343936, 56453596800, 55887797888,
  55316947200, 54741044736, 54160090496, 53574084480, 52983026688, 52386917120, 51785755776, 51179542656, 50568277760, 49951961088,
  49330592640, 48704172416, 48072700416, 47436176640, 46794601088, 46147973760, 45496294656, 44839563776, 44177781120, 43510946688,
  42839060480, 42162122496, 41480132736, 40793091200, 40100997888, 39403852800, 38701655936, 37994407296, 37282106880, 36564754688,
  35842350720, 35114894976, 34382387456, 33644828160, 32902217088, 32154554240, 31401839616, 30644073216, 29881255040, 29113385088,
  28340463360, 27562489856, 26779464576, 25991387520, 25198258688, 24400078080, 23596845696, 22788561536, 21975225600, 21156837888,
  20333398400, 19504907136, 18671364096, 17832769280, 16989122688, 16140424320, 15286674176, 14427872256, 13564018560, 12695113088,
  11821155840, 10942146816, 10058086016, 9168973440, 8274809088, 7375592960, 6471325056, 5562005376, 4647633920, 3728210688,
  2803735680, 1874208896, 939630336, 0]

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
[0, 135347001, 269971479, 403873449, 537052936, 669509975, 801244613, 932256907, 1062546924, 1192114739,
  1320960437, 1449084112, 1576485867, 1703165810, 1829124060, 1954360741, 2078875985, 2202669930, 2325742721, 2448094509,
  2569725449, 2690635702, 2810825434, 2930294815, 3049044019, 3167073225, 3284382614, 3400972375, 3516842711, 3631993824,
  3746425920, 3860139204, 3973133882, 4085410160, 4196968244, 4307808340, 4417930657, 4527335403, 4636022784, 4743993003,
  4851246261, 4957782756, 5063602682, 5168706231, 5273093591, 5376764944, 5479720468, 5581960337, 5683484719, 5784293776,
  5884387664, 5983766533, 6082430529, 6180379791, 6277614451, 6374134631, 6469940444, 6565031994, 6659409377, 6753072677,
  6846021969, 6938257316, 7029778769, 7120586368, 7210680141, 7300060102, 7388726252, 7476678579, 7563917058, 7650441645,
  7736252283, 7821348897, 7905731396, 7989399671, 8072353595, 8154593023, 8236117788, 8316927704, 8397022564, 8476402139,
  8555066178, 8633014405, 8710246519, 8786762196, 8862561083, 8937642800, 9012006940, 9085653064, 9158580705, 9230789362,
  9302278501, 9373047553, 9443095912, 9512422934, 9581027933, 9648910183, 9716068912, 9782503304, 9848212493, 9913195562,
  9977451540, 10040979399, 10103778049, 10165846337, 10227183040, 10287786863, 10347656431, 10406790284, 10465186872, 10522844543,
  10579761536, 10635935970, 10691365828, 10746048940, 10799982962, 10853165339, 10905598195, 10957283697, 11008223893, 11058420669,
  11107875959, 11156591658, 11204570345, 11251813238, 11298322164, 11344098912, 11389145234, 11433462845, 11477053422, 11519918606,
  11562059999, 11603479120, 11644177498, 11684156623, 11723417947, 11761962885, 11799792814, 11836909025, 11873312819, 11909005458,
  11943988166, 11978262129, 12011828444, 12044688219, 12076842524, 12108292388, 12139038801, 12169082714, 12198425037, 12227066641,
  12255008302, 12282250810, 12308794914, 12334641321, 12359790697, 12384243666, 12408001484, 12431065925, 12453437354, 12475116206,
  12496102758, 12516397241, 12535999961, 12554911059, 12573130630, 12590659455, 12607497529, 12623644800, 12639101168, 12653866485,
  12667940553, 12681323124, 12694014032, 12706012925, 12717319401, 12727933003, 12737853360, 12747079905, 12755612016, 12763449159,
  12770590595, 12777035971, 12782784576, 12787835486, 12792187715, 12795840214, 12798791869, 12801041660, 12802588336, 12803430578,
  12803566995, 12802996123, 12801716597, 12799726801, 12797025039, 12793609536, 12789478696, 12784630713, 12779063290, 12772774461,
  12765762071, 12758023695, 12749557128, 12740359717, 12730429103, 12719762373, 12708356799, 12696209452, 12683317267, 12669677078,
  12655285559, 12640139212, 12624234420, 12607567414, 12590134264, 12571930889, 12552952989, 12533196268, 12512656036, 12491327395,
  12469205226, 12446284175, 12422558636, 12398022738, 12372670322, 12346494927, 12319489761, 12291647766, 12262961385, 12233422645,
  12203023118, 12171753874, 12139605434, 12106567709, 12072629930, 12037780600, 12002007301, 11965296627, 11927634027, 11889003604,
  11849387873, 11808767391, 11767120315, 11724421735, 11680641953, 11636386522, 11591663366, 11546459105, 11500754754, 11454558255,
  11407866728, 11360770868, 11313096374, 11264923532, 11216249331, 11167070717, 11117384596, 11067187829, 11016477235, 10965249587,
  10913495711, 10861218193, 10808413666, 10755078712, 10701209865, 10646803604, 10591850168, 10536352129, 10480305805, 10423707471,
  10366553319, 10308833027, 10250549154, 10191697736, 10132274717, 10072275989, 10011697377, 9950534637, 9888783454, 9826432513,
  9763484287, 9699934238, 9635777748, 9571010116, 9505626561, 9439709989, 9373328778, 9306301589, 9238638035, 9170317837,
  9101335495, 9031700796, 8961392652, 8890405269, 8818827765, 8746558946, 8673592632, 8599922547, 8525542254, 8450445197,
  8374624698, 8298091055, 8220820106, 8142804729, 8064037608, 7984529297, 7904254117, 7823204277, 7741390486, 7658785806,
  7575439430, 7491304499, 7406352758, 7320575200, 7233962549, 7146505308, 7058214587, 6969059474, 6879029689, 6788114690,
  6696303598, 6603607724, 6509993053, 6415447730, 6319959566, 6223550303, 6126190790, 6027815646, 5928465418, 5828113634,
  5726723178, 5624319911, 5520843672, 5416329885, 5310704154, 5203987681, 5096151674, 4987175310, 4877042680, 4765729510,
  4653210322, 4539466220, 4424473569, 4308207870, 4190645397, 4071753841, 3951529164, 3829916036, 3706882629, 3582395383,
  3456418565, 3328913980, 3199841849, 3069158616, 2936818856, 2802773230, 2666980292, 2529368178, 2389875089, 2248433997,
  2104971381, 1959406551, 1811651081, 1661606411, 1509166979, 1354201691, 1196569583, 1036108551, 872629011, 705908441,
  535675181, 361597452, 183254789, 0]

private def eVec130 : List Nat :=
[0, 14216492, 28339162, 42367507, 56301036, 70139274, 83881757, 97528034, 111077666, 124530227,
  137885305, 151142496, 164301413, 177361677, 190322922, 203184793, 215946948, 228609053, 241170787, 253631841,
  265991914, 278250718, 290407974, 302463413, 314416778, 326267820, 338016301, 349661992, 361204674, 372644138,
  383980183, 395212619, 406341262, 417365941, 428286491, 439102755, 449814588, 460421851, 470924412, 481322151,
  491614953, 501802712, 511885329, 521862715, 531734786, 541501467, 551162690, 560718394, 570168526, 579513039,
  588751894, 597885057, 606912504, 615834214, 624650176, 633360382, 641964833, 650463536, 658856502, 667143751,
  675325306, 683401199, 691371466, 699236148, 706995293, 714648954, 722197190, 729640064, 736977645, 744210008,
  751337232, 758359401, 765276604, 772088936, 778796496, 785399386, 791897716, 798291597, 804581148, 810766489,
  816847746, 822825049, 828698533, 834468335, 840134599, 845697470, 851157099, 856513639, 861767248, 866918087,
  871966322, 876912121, 881755655, 886497101, 891136637, 895674445, 900110710, 904445621, 908679369, 912812149,
  916844159, 920775599, 924606672, 928337584, 931968546, 935499767, 938931464, 942263852, 945497151, 948631583,
  951667373, 954604747, 957443935, 960185169, 962828681, 965374708, 967824000, 970177300, 972435349, 974598877,
  976668612, 978645275, 980529584, 982322247, 984023970, 985635452, 987157388, 988590467, 989935371, 991192779,
  992363365, 993447796, 994446735, 995360839, 996190761, 996937149, 997600644, 998181886, 998681506, 999100133,
  999438389, 999696892, 999876257, 999977091, 1000000000, 999945582, 999814432, 999607140, 999324293, 998966471,
  998534251, 998028206, 997448903, 996796905, 996072773, 995277060, 994410318, 993473092, 992465926, 991389357,
  990243918, 989030141, 987748549, 986399666, 984984008, 983502090, 981954420, 980341505, 978663847, 976921944,
  975116289, 973247374, 971315684, 969321704, 967265911, 965148781, 962970787, 960732396, 958434073, 956076280,
  953659472, 951184105, 948650629, 946059491, 943411134, 940705999, 937944523, 935127137, 932254274, 929326359,
  926343817, 923307066, 920216525, 917072607, 913875722, 910626278, 907324680, 903971328, 900566621, 897110953,
  893604718, 890048302, 886442094, 882786475, 879081826, 875328523, 871526942, 867677453, 863780426, 859836225,
  855845214, 851807752, 847724198, 843594905, 839420225, 835200508, 830936100, 826627345, 822274583, 817878154,
  813438393, 808955634, 804430207, 799862441, 795252661, 790601190, 785908350, 781174458, 776399830, 771584780,
  766729618, 761834653, 756900191, 751926536, 746913990, 741862851, 736773417, 731645982, 726480839, 721278276,
  716038584, 710762046, 705448946, 700099566, 694714185, 689328804, 683943423, 678558042, 673172661, 667787280,
  662401899, 657016518, 651631137, 646245756, 640860375, 635474994, 630089613, 624704232, 619318851, 613933470,
  608548089, 603162708, 597777327, 592391946, 587006565, 581621184, 576235803, 570850422, 565465041, 560079660,
  554694279, 549308898, 543923517, 538538136, 533152755, 527767374, 522381993, 516996612, 511611231, 506225850,
  500840469, 495455088, 490069707, 484684326, 479298945, 473913564, 468528183, 463142802, 457757421, 452372040,
  446986659, 441601278, 436215897, 430830516, 425445135, 420059754, 414674373, 409288992, 403903611, 398518230,
  393132849, 387747468, 382362087, 376976706, 371591325, 366205944, 360820563, 355435182, 350049801, 344664420,
  339279039, 333893658, 328508277, 323122896, 317737515, 312352134, 306966753, 301581372, 296195991, 290810610,
  285425229, 280039848, 274654467, 269269086, 263883705, 258498324, 253112943, 247727562, 242342181, 236956800,
  231571419, 226186038, 220800657, 215415276, 210029895, 204644514, 199259133, 193873752, 188488370, 183102988,
  177717606, 172332224, 166946842, 161561460, 156176078, 150790696, 145405314, 140019932, 134634550, 129249168,
  123863786, 118478404, 113093022, 107707640, 102322258, 96936876, 91551494, 86166112, 80780730, 75395348,
  70009966, 64624584, 59239202, 53853820, 48468438, 43083056, 37697674, 32312292, 26926910, 21541528,
  16156146, 10770764, 5385382, 0]

private def u130 : List Nat :=
[0, 135347002, 269971480, 403873450, 537052937, 669509976, 801244614, 932256908, 1062546925, 1192114740,
  1320960438, 1449084113, 1576485868, 1703165811, 1829124061, 1954360742, 2078875986, 2202669931, 2325742722, 2448094510,
  2569725450, 2690635703, 2810825435, 2930294816, 3049044020, 3167073226, 3284382616, 3400972377, 3516842713, 3631993826,
  3746425922, 3860139206, 3973133884, 4085410162, 4196968246, 4307808342, 4417930659, 4527335405, 4636022786, 4743993005,
  4851246263, 4957782758, 5063602684, 5168706233, 5273093593, 5376764946, 5479720470, 5581960339, 5683484721, 5784293778,
  5884387666, 5983766535, 6082430531, 6180379793, 6277614453, 6374134633, 6469940446, 6565031996, 6659409379, 6753072680,
  6846021972, 6938257319, 7029778772, 7120586371, 7210680144, 7300060105, 7388726255, 7476678582, 7563917061, 7650441648,
  7736252286, 7821348900, 7905731399, 7989399674, 8072353598, 8154593026, 8236117791, 8316927707, 8397022567, 8476402142,
  8555066181, 8633014408, 8710246522, 8786762199, 8862561086, 8937642803, 9012006943, 9085653067, 9158580708, 9230789365,
  9302278504, 9373047556, 9443095915, 9512422937, 9581027936, 9648910186, 9716068915, 9782503307, 9848212496, 9913195565,
  9977451543, 10040979402, 10103778052, 10165846340, 10227183043, 10287786866, 10347656434, 10406790287, 10465186875, 10522844546,
  10579761539, 10635935973, 10691365831, 10746048943, 10799982965, 10853165342, 10905598198, 10957283700, 11008223896, 11058420672,
  11107875962, 11156591661, 11204570348, 11251813241, 11298322167, 11344098915, 11389145237, 11433462848, 11477053425, 11519918609,
  11562060002, 11603479123, 11644177501, 11684156626, 11723417950, 11761962888, 11799792817, 11836909028, 11873312822, 11909005461,
  11943988169, 11978262132, 12011828447, 12044688222, 12076842527, 12108292391, 12139038804, 12169082717, 12198425040, 12227066644,
  12255008305, 12282250813, 12308794917, 12334641324, 12359790700, 12384243669, 12408001487, 12431065928, 12453437357, 12475116209,
  12496102761, 12516397244, 12535999964, 12554911062, 12573130633, 12590659458, 12607497532, 12623644803, 12639101171, 12653866488,
  12667940556, 12681323127, 12694014035, 12706012928, 12717319404, 12727933006, 12737853363, 12747079908, 12755612019, 12763449162,
  12770590598, 12777035974, 12782784579, 12787835489, 12792187718, 12795840217, 12798791872, 12801041663, 12802588339, 12803430581,
  12803566998, 12802996126, 12801716600, 12799726804, 12797025042, 12793609539, 12789478699, 12784630716, 12779063293, 12772774464,
  12765762074, 12758023698, 12749557131, 12740359720, 12730429106, 12719762376, 12708356802, 12696209455, 12683317270, 12669677081,
  12655285562, 12640139215, 12624234423, 12607567417, 12590134267, 12571930892, 12552952992, 12533196271, 12512656039, 12491327398,
  12469205229, 12446284178, 12422558639, 12398022741, 12372670325, 12346494930, 12319489764, 12291647769, 12262961388, 12233422648,
  12203023121, 12171753877, 12139605437, 12106567712, 12072629933, 12037780603, 12002007304, 11965296630, 11927634030, 11889003607,
  11849387876, 11808767394, 11767120318, 11724421738, 11680641956, 11636386525, 11591663369, 11546459108, 11500754757, 11454558258,
  11407866730, 11360770870, 11313096376, 11264923534, 11216249333, 11167070719, 11117384598, 11067187831, 11016477237, 10965249589,
  10913495713, 10861218195, 10808413668, 10755078714, 10701209867, 10646803606, 10591850170, 10536352131, 10480305807, 10423707473,
  10366553321, 10308833029, 10250549156, 10191697738, 10132274719, 10072275991, 10011697379, 9950534639, 9888783456, 9826432515,
  9763484289, 9699934240, 9635777750, 9571010118, 9505626563, 9439709991, 9373328780, 9306301591, 9238638037, 9170317839,
  9101335497, 9031700798, 8961392654, 8890405271, 8818827767, 8746558948, 8673592634, 8599922549, 8525542256, 8450445199,
  8374624700, 8298091057, 8220820108, 8142804731, 8064037610, 7984529299, 7904254119, 7823204279, 7741390488, 7658785808,
  7575439432, 7491304501, 7406352759, 7320575201, 7233962550, 7146505309, 7058214588, 6969059475, 6879029690, 6788114691,
  6696303599, 6603607725, 6509993054, 6415447731, 6319959567, 6223550304, 6126190791, 6027815647, 5928465419, 5828113635,
  5726723179, 5624319912, 5520843673, 5416329886, 5310704155, 5203987682, 5096151675, 4987175311, 4877042681, 4765729511,
  4653210323, 4539466221, 4424473570, 4308207871, 4190645398, 4071753842, 3951529165, 3829916037, 3706882630, 3582395384,
  3456418566, 3328913981, 3199841850, 3069158617, 2936818857, 2802773231, 2666980293, 2529368179, 2389875090, 2248433998,
  2104971382, 1959406552, 1811651082, 1661606412, 1509166980, 1354201692, 1196569584, 1036108552, 872629012, 705908442,
  535675182, 361597453, 183254790, 0]

private def c172_m0 : List Nat :=
[0, 112574871, 224556569, 335944656, 446738672, 556938138, 666542551, 775551386, 883964092, 991780095,
  1098998792, 1205619555, 1311641727, 1417064621, 1521887518, 1626109668, 1729730284, 1832748545, 1935163589, 2036974515,
  2138180378, 2238780187, 2338772902, 2438157430, 2536932621, 2635097263, 2732650076, 2829589706, 2925914717, 3021623578,
  3116714654, 3211186180, 3305039523, 3398276033, 3490897041, 3582903861, 3674298147, 3765081702, 3855255769, 3944821573,
  4033780298, 4122133134, 4209881254, 4297025812, 4383567946, 4469508749, 4554849324, 4639590754, 4723734105, 4807280425,
  4890230718, 4972585944, 5054347098, 5135515211, 5216091188, 5296075888, 5375470263, 5454275217, 5532491666, 5610120645,
  5687162976, 5763619434, 5839490805, 5914777912, 5989481504, 6063602310, 6137141041, 6210098390, 6282475031, 6354271648,
  6425488908, 6496127427, 6566187804, 6635670648, 6704576550, 6772906142, 6840659976, 6907838490, 6974442166, 7040471466,
  7105927376, 7170809864, 7235119364, 7298856290, 7362021037, 7424613978, 7486635467, 7548085837, 7608965400, 7669274413,
  7729013147, 7788181851, 7846780753, 7904810059, 7962269954, 8019160565, 8075482034, 8131234479, 8186417997, 8241032661,
  8295078485, 8348555497, 8401463702, 8453803081, 8505573592, 8556775168, 8607407718, 8657471127, 8706965214, 8755889813,
  8804244735, 8852029762, 8899244652, 8945889136, 8991963429, 9037468142, 9082402827, 9126767096, 9170560445, 9213782340,
  9256432308, 9298509755, 9340014059, 9380945117, 9421302239, 9461084705, 9500291760, 9538922617, 9576976456, 9614452421,
  9651349723, 9687667437, 9723404600, 9758560214, 9793133346, 9827122921, 9860527824, 9893347010, 9925579281, 9957223734,
  9988279197, 10018744342, 10048617796, 10077898139, 10106583905, 10134673701, 10162165962, 10189059072, 10215351364, 10241041116,
  10266126682, 10290606229, 10314477864, 10337739635, 10360389727, 10382426167, 10403846612, 10424648969, 10444831003, 10464390277,
  10483324516, 10501631111, 10519307672, 10536351391, 10552759599, 10568529476, 10583658096, 10598142459, 10611979439, 10625165780,
  10637698137, 10649573045, 10660786917, 10671336048, 10681216567, 10690424602, 10698955981, 10706806371, 10713971269, 10720445989,
  10726225651, 10731305171, 10735679240, 10739342317, 10742288604, 10744512096, 10746006405, 10746764818, 10746780271, 10746045313,
  10744552065, 10742292179, 10739256780, 10735436429, 10730820976, 10725399509, 10719160230, 10712090303, 10704175664, 10695400740,
  10685748097, 10675197917, 10663726359, 10651870437, 10639628445, 10626998652, 10613979318, 10600630282, 10586978790, 10572930421,
  10558483372, 10543631554, 10528377392, 10512719027, 10496654579, 10480182147, 10463295424, 10445996861, 10428284497, 10410156351,
  10391610421, 10372640161, 10353238942, 10333413806, 10313171880, 10292492553, 10271368966, 10249817666, 10227831762, 10205413793,
  10182585448, 10159310952, 10135583161, 10111404567, 10086782597, 10061705046, 10036169484, 10010173443, 9983714445, 9956789970,
  9929402573, 9901549704, 9873223610, 9844421635, 9815146367, 9785395118, 9755175807, 9724475053, 9693273868, 9661580192,
  9629391140, 9596797406, 9563624686, 9529953263, 9495780122, 9461102208, 9425916422, 9390219623, 9354008626, 9317280202,
  9280025172, 9242246121, 9203939677, 9165102419, 9125730877, 9085821527, 9045364603, 9004362675, 8962812057, 8920709020,
  8878049751, 8834823925, 8791034097, 8746676298, 8701746469, 8656240497, 8610154202, 8563483336, 8516223579, 8468363612,
  8419905903, 8370845909, 8321179006, 8270900489, 8220005571, 8168577153, 8116683608, 8064143592, 8010966711, 7957132680,
  7902635993, 7847486432, 7791662901, 7735159601, 7678065642, 7620279825, 7561795962, 7502607770, 7442708804, 7382092501,
  7320752176, 7258698118, 7195906157, 7132369163, 7068079810, 7003048645, 6937249979, 6870676012, 6803337443, 6735207324,
  6666334837, 6596673113, 6526193885, 6454888136, 6382746578, 6309759701, 6235938603, 6161252360, 6085690677, 6009242999,
  5931898432, 5853668272, 5774518489, 5694437211, 5613412232, 5531465277, 5448567178, 5364652532, 5279761868, 5193868693,
  5106935870, 5018989236, 4929968607, 4839909382, 4748737139, 4656473052, 4563088300, 4468562030, 4372878299, 4276012801,
  4177940021, 4078641024, 3978092135, 3876268812, 3773147283, 3668695188, 3562908438, 3455731646, 3347132921, 3237078639,
  3125532994, 3012457714, 2897812933, 2781555004, 2663638399, 2544013667, 2422639235, 2299443099, 2174363303, 2047332639,
  1918277381, 1787116603, 1653761604, 1518113497, 1380066332, 1239488536, 1096238547, 950153496, 801042773, 648682426,
  492798645, 333056070, 169027073, 0]

private def c172_out : List Nat :=
[0, 112574864, 224556555, 335944635, 446738645, 556938105, 666542512, 775551340, 883964040, 991780036,
  1098998727, 1205619484, 1311641650, 1417064538, 1521887429, 1626109573, 1729730183, 1832748438, 1935163476, 2036974396,
  2138180254, 2238780058, 2338772768, 2438157291, 2536932477, 2635097114, 2732649922, 2829589547, 2925914552, 3021623408,
  3116714479, 3211186000, 3305039338, 3398275843, 3490896846, 3582903661, 3674297942, 3765081492, 3855255554, 3944821354,
  4033780075, 4122132907, 4209881023, 4297025577, 4383567707, 4469508506, 4554849076, 4639590501, 4723733848, 4807280164,
  4890230453, 4972585675, 5054346826, 5135514935, 5216090908, 5296075605, 5375469976, 5454274927, 5532491373, 5610120349,
  5687162677, 5763619132, 5839490500, 5914777604, 5989481193, 6063601996, 6137140724, 6210098070, 6282474708, 6354271322,
  6425488579, 6496127095, 6566187469, 6635670310, 6704576209, 6772905799, 6840659631, 6907838143, 6974441817, 7040471114,
  7105927022, 7170809507, 7235119005, 7298855929, 7362020674, 7424613613, 7486635100, 7548085468, 7608965029, 7669274040,
  7729012772, 7788181474, 7846780374, 7904809678, 7962269572, 8019160182, 8075481649, 8131234092, 8186417608, 8241032271,
  8295078094, 8348555105, 8401463309, 8453802687, 8505573197, 8556774772, 8607407321, 8657470729, 8706964815, 8755889413,
  8804244334, 8852029360, 8899244249, 8945888733, 8991963025, 9037467737, 9082402421, 9126766689, 9170560037, 9213781931,
  9256431898, 9298509345, 9340013648, 9380944705, 9421301827, 9461084292, 9500291346, 9538922203, 9576976041, 9614452006,
  9651349308, 9687667022, 9723404185, 9758559798, 9793132930, 9827122505, 9860527409, 9893346595, 9925578866, 9957223319,
  9988278782, 10018743927, 10048617381, 10077897725, 10106583492, 10134673289, 10162165551, 10189058662, 10215350954, 10241040706,
  10266126273, 10290605820, 10314477456, 10337739228, 10360389321, 10382425762, 10403846208, 10424648566, 10444830601, 10464389875,
  10483324115, 10501630711, 10519307273, 10536350993, 10552759202, 10568529080, 10583657701, 10598142065, 10611979046, 10625165389,
  10637697747, 10649572656, 10660786529, 10671335661, 10681216181, 10690424217, 10698955597, 10706805988, 10713970887, 10720445608,
  10726225271, 10731304792, 10735678863, 10739341942, 10742288231, 10744511725, 10746006035, 10746764449, 10746779903, 10746044946,
  10744551700, 10742291816, 10739256419, 10735436070, 10730820619, 10725399153, 10719159876, 10712089951, 10704175314, 10695400391,
  10685747750, 10675197572, 10663726016, 10651870096, 10639628106, 10626998315, 10613978983, 10600629949, 10586978459, 10572930092,
  10558483045, 10543631229, 10528377069, 10512718706, 10496654260, 10480181830, 10463295109, 10445996548, 10428284186, 10410156042,
  10391610114, 10372639856, 10353238639, 10333413505, 10313171581, 10292492256, 10271368671, 10249817373, 10227831471, 10205413504,
  10182585161, 10159310667, 10135582878, 10111404286, 10086782318, 10061704769, 10036169209, 10010173170, 9983714174, 9956789701,
  9929402306, 9901549439, 9873223347, 9844421374, 9815146108, 9785394861, 9755175552, 9724474800, 9693273617, 9661579943,
  9629390893, 9596797161, 9563624443, 9529953022, 9495779883, 9461101971, 9425916187, 9390219390, 9354008395, 9317279973,
  9280024945, 9242245896, 9203939454, 9165102198, 9125730658, 9085821310, 9045364388, 9004362462, 8962811846, 8920708811,
  8878049544, 8834823720, 8791033894, 8746676097, 8701746270, 8656240300, 8610154007, 8563483143, 8516223388, 8468363423,
  8419905716, 8370845724, 8321178823, 8270900308, 8220005392, 8168576976, 8116683433, 8064143419, 8010966540, 7957132511,
  7902635827, 7847486268, 7791662739, 7735159441, 7678065484, 7620279669, 7561795808, 7502607618, 7442708654, 7382092353,
  7320752030, 7258697974, 7195906015, 7132369023, 7068079672, 7003048509, 6937249845, 6870675880, 6803337313, 6735207196,
  6666334711, 6596672989, 6526193763, 6454888016, 6382746460, 6309759585, 6235938489, 6161252248, 6085690567, 6009242891,
  5931898326, 5853668168, 5774518387, 5694437111, 5613412134, 5531465181, 5448567084, 5364652440, 5279761778, 5193868605,
  5106935784, 5018989152, 4929968525, 4839909302, 4748737061, 4656472976, 4563088226, 4468561958, 4372878229, 4276012733,
  4177939955, 4078640960, 3978092073, 3876268752, 3773147225, 3668695132, 3562908384, 3455731594, 3347132871, 3237078591,
  3125532948, 3012457670, 2897812891, 2781554964, 2663638361, 2544013631, 2422639201, 2299443067, 2174363273, 2047332611,
  1918277355, 1787116579, 1653761582, 1518113477, 1380066314, 1239488520, 1096238533, 950153484, 801042763, 648682418,
  492798639, 333056066, 169027071, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 373 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 243 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 69270033 69807010 1000000 tailC_130_1024 243 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 140449748412 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    140449748412 * 536977 ^ 40 ≤ 3 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 373, (runPrimalTours 373 130 1024 40 (gsInitList180 373)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 373) (b := 130) (epsP := 1024) (s_sub_b := 243) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 69270033) (bp := 69807010) (p := 536977) (q := 1000000)
    (D := 1000000000) (A := 140449748412) (B := 3) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 373 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 201) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 373 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 201) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 373 172 44000 16 u130 = c172_out := by
  have ha0 : runPrimalTours 373 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 373 172 44000 16 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 373 172 44000 t u130) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 373 172 44000 14 2 u130).trans
        ((congrArg (runPrimalTours 373 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 373 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 373 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 112574863 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 373 W14_D_FIN W14_EPS_172 (runCone 373 w14OuterCone c172_out) = 112574863 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 112574863 D24 (28645501 * 28645501) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 373 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 373 373 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 373 373 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 373, (gsSchedUQ24_180 373 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 373 w14OuterStages = (runPrimalTours 373 172 W14_EPS_172 16 (runPrimalTours 373 130 W14_EPS_PRE 40 (gsInitList180 373))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 373 w14OuterStages = (runPrimalTours 373 172 44000 16 (runPrimalTours 373 130 1024 40 (gsInitList180 373))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 373 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 373) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 373) (le_refl 373)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 373) (le_refl 373)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 112574863 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 373 W14_D_FIN W14_EPS_172
            (runCone 373 w14OuterCone (gsSchedUQ24_180 373 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 373 W14_D_FIN W14_EPS_172 (runCone 373 w14OuterCone c172_out) := hmono_n
      _ = 112574863 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((112574863 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((28645501 * 28645501 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
