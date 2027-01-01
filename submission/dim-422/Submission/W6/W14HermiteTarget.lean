import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 422` Hermite Multiplier (`gamma = 435335 / 10000 = 43.533500`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x19` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `126618613` (`gamma_exact = 43.533412 <= 43.533500`).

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
def W14_GAMMA_NUM : Nat := 435335
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 19 W14_EPS_172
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
[0, 1063398848, 2121745920, 3175041216, 4223284736, 5266476480, 6304616448, 7337704640, 8365741056, 9388725696,
  10406658560, 11419539648, 12427368960, 13430146496, 14427872256, 15420546240, 16408168448, 17390738880, 18368257536, 19340724416,
  20308139520, 21270502848, 22227814400, 23180074176, 24127282176, 25069438400, 26006542848, 26938595520, 27865596416, 28787545536,
  29704442880, 30616288448, 31523082240, 32424824256, 33321514496, 34213152960, 35099739648, 35981274560, 36857757696, 37729189056,
  38595568640, 39456896448, 40313172480, 41164396736, 42010569216, 42851689920, 43687758848, 44518776000, 45344741376, 46165654976,
  46981516800, 47792326848, 48598085120, 49398791616, 50194446336, 50985049280, 51770600448, 52551099840, 53326547456, 54096943296,
  54862287360, 55622579648, 56377820160, 57128008896, 57873145856, 58613231040, 59348264448, 60078246080, 60803175936, 61523054016,
  62237880320, 62947654848, 63652377600, 64352048576, 65046667776, 65736235200, 66420750848, 67100214720, 67774626816, 68443987136,
  69108295680, 69767552448, 70421757440, 71070910656, 71715012096, 72354061760, 72988059648, 73617005760, 74240900096, 74859742656,
  75473533440, 76082272448, 76685959680, 77284595136, 77878178816, 78466710720, 79050190848, 79628619200, 80201995776, 80770320576,
  81333593600, 81891814848, 82444984320, 82993102016, 83536167936, 84074182080, 84607144448, 85135055040, 85657913856, 86175720896,
  86688476160, 87196179648, 87698831360, 88196431296, 88688979456, 89176475840, 89658920448, 90136313280, 90608654336, 91075943616,
  91538181120, 91995366848, 92447500800, 92894582976, 93336613376, 93773592000, 94205518848, 94632393920, 95054217216, 95470988736,
  95882708480, 96289376448, 96690992640, 97087557056, 97479069696, 97865530560, 98246939648, 98623296960, 98994602496, 99360856256,
  99722058240, 100078208448, 100429306880, 100775353536, 101116348416, 101452291520, 101783182848, 102109022400, 102429810176, 102745546176,
  103056230400, 103361862848, 103662443520, 103957972416, 104248449536, 104533874880, 104814248448, 105089570240, 105359840256, 105625058496,
  105885224960, 106140339648, 106390402560, 106635413696, 106875373056, 107110280640, 107340136448, 107564940480, 107784692736, 107999393216,
  108209041920, 108413638848, 108613184000, 108807677376, 108997118976, 109181508800, 109360846848, 109535133120, 109704367616, 109868550336,
  110027681280, 110181760448, 110330787840, 110474763456, 110613687296, 110747559360, 110876379648, 111000148160, 111118864896, 111232529856,
  111341143040, 111444704448, 111543214080, 111636671936, 111725078016, 111808432320, 111886734848, 111959985600, 112028184576, 112091331776,
  112149427200, 112202470848, 112250462720, 112293402816, 112331291136, 112364127680, 112391912448, 112414645440, 112432326656, 112444956096,
  112452533760, 112455059648, 112452533760, 112444956096, 112432326656, 112414645440, 112391912448, 112364127680, 112331291136, 112293402816,
  112250462720, 112202470848, 112149427200, 112091331776, 112028184576, 111959985600, 111886734848, 111808432320, 111725078016, 111636671936,
  111543214080, 111444704448, 111341143040, 111232529856, 111118864896, 111000148160, 110876379648, 110747559360, 110613687296, 110474763456,
  110330787840, 110181760448, 110027681280, 109868550336, 109704367616, 109535133120, 109360846848, 109181508800, 108997118976, 108807677376,
  108613184000, 108413638848, 108209041920, 107999393216, 107784692736, 107564940480, 107340136448, 107110280640, 106875373056, 106635413696,
  106390402560, 106140339648, 105885224960, 105625058496, 105359840256, 105089570240, 104814248448, 104533874880, 104248449536, 103957972416,
  103662443520, 103361862848, 103056230400, 102745546176, 102429810176, 102109022400, 101783182848, 101452291520, 101116348416, 100775353536,
  100429306880, 100078208448, 99722058240, 99360856256, 98994602496, 98623296960, 98246939648, 97865530560, 97479069696, 97087557056,
  96690992640, 96289376448, 95882708480, 95470988736, 95054217216, 94632393920, 94205518848, 93773592000, 93336613376, 92894582976,
  92447500800, 91995366848, 91538181120, 91075943616, 90608654336, 90136313280, 89658920448, 89176475840, 88688979456, 88196431296,
  87698831360, 87196179648, 86688476160, 86175720896, 85657913856, 85135055040, 84607144448, 84074182080, 83536167936, 82993102016,
  82444984320, 81891814848, 81333593600, 80770320576, 80201995776, 79628619200, 79050190848, 78466710720, 77878178816, 77284595136,
  76685959680, 76082272448, 75473533440, 74859742656, 74240900096, 73617005760, 72988059648, 72354061760, 71715012096, 71070910656,
  70421757440, 69767552448, 69108295680, 68443987136, 67774626816, 67100214720, 66420750848, 65736235200, 65046667776, 64352048576,
  63652377600, 62947654848, 62237880320, 61523054016, 60803175936, 60078246080, 59348264448, 58613231040, 57873145856, 57128008896,
  56377820160, 55622579648, 54862287360, 54096943296, 53326547456, 52551099840, 51770600448, 50985049280, 50194446336, 49398791616,
  48598085120, 47792326848, 46981516800, 46165654976, 45344741376, 44518776000, 43687758848, 42851689920, 42010569216, 41164396736,
  40313172480, 39456896448, 38595568640, 37729189056, 36857757696, 35981274560, 35099739648, 34213152960, 33321514496, 32424824256,
  31523082240, 30616288448, 29704442880, 28787545536, 27865596416, 26938595520, 26006542848, 25069438400, 24127282176, 23180074176,
  22227814400, 21270502848, 20308139520, 19340724416, 18368257536, 17390738880, 16408168448, 15420546240, 14427872256, 13430146496,
  12427368960, 11419539648, 10406658560, 9388725696, 8365741056, 7337704640, 6304616448, 5266476480, 4223284736, 3175041216,
  2121745920, 1063398848, 0]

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
[0, 152815192, 304911992, 456290415, 606950473, 756892175, 906115527, 1054620532, 1202407188, 1349475491,
  1495825432, 1641456998, 1786370171, 1930564928, 2074041241, 2216799077, 2358838398, 2500159158, 2640761307, 2780644787,
  2919809533, 3058255473, 3195982527, 3332990606, 3469279614, 3604849444, 3739699980, 3873831096, 4007242655, 4139934508,
  4271906494, 4403158437, 4533690150, 4663501428, 4792592051, 4920961780, 5048610396, 5175537696, 5301743496, 5427227627,
  5551989937, 5676030289, 5799348567, 5921944666, 6043818495, 6164969978, 6285399053, 6405105671, 6524089797, 6642351409,
  6759890497, 6876707063, 6992801120, 7108172694, 7222821820, 7336748546, 7449952928, 7562435032, 7674194934, 7785232720,
  7895548483, 8005142325, 8114014356, 8222164693, 8329593461, 8436300792, 8542286825, 8647551704, 8752095579, 8855918606,
  8959020947, 9061402766, 9163064235, 9264005527, 9364226820, 9463728296, 9562510144, 9660572567, 9757915768, 9854539951,
  9950445322, 10045632087, 10140100452, 10233850624, 10326882807, 10419197211, 10510794044, 10601673512, 10691835818, 10781281163,
  10870009745, 10958021759, 11045317396, 11131896843, 11217760283, 11302907894, 11387339850, 11471056319, 11554057463, 11636343438,
  11717914395, 11798770479, 11878911829, 11958338576, 12037050843, 12115048743, 12192332380, 12268901850, 12344757238, 12419898617,
  12494326051, 12568039591, 12641039278, 12713325138, 12784897187, 12855755424, 12925899838, 12995330404, 13064047078, 13132049803,
  13199338505, 13265913091, 13331773454, 13396919465, 13461350980, 13525067832, 13588069835, 13650356783, 13711928446, 13772784572,
  13832924886, 13892349088, 13951056852, 14009047826, 14066321631, 14122877858, 14178716069, 14233835797, 14288236541, 14341917768,
  14394878908, 14447119355, 14498638464, 14549435550, 14599509887, 14648860704, 14697487183, 14745388459, 14792563615, 14839011681,
  14884731627, 14929722365, 14973982741, 15017511532, 15060307442, 15102369097, 15143695038, 15184283713, 15224133471, 15263242552,
  15301609073, 15339231018, 15376106217, 15412232326, 15447606791, 15482231734, 15516109323, 15549241606, 15581630470, 15613277847,
  15644185633, 15674356407, 15703791388, 15732492401, 15760461236, 15787699646, 15814209344, 15839992009, 15865049280, 15889382760,
  15912993969, 15935884434, 15958055646, 15979509058, 16000246084, 16020268101, 16039576399, 16058172280, 16076057006, 16093231802,
  16109697853, 16125456256, 16140508119, 16154854511, 16168496462, 16181434962, 16193670962, 16205205372, 16216039063, 16226172812,
  16235607408, 16244343599, 16252382093, 16259723556, 16266368612, 16272318518, 16277575047, 16282138563, 16286009502, 16289188141,
  16291674712, 16293469520, 16294572706, 16294984365, 16294705277, 16293735438, 16292074796, 16289723251, 16286680655, 16282946810,
  16278521468, 16273404463, 16267595444, 16261094007, 16253899697, 16246012141, 16237430773, 16228154972, 16218184202, 16207517726,
  16196155190, 16184095882, 16171338879, 16157883196, 16143727783, 16128871526, 16113313404, 16097052167, 16080086496, 16062415000,
  16044036216, 16024948778, 16005151069, 15984641395, 15963417979, 15941479227, 15918823331, 15895447995, 15871351253, 15846530950,
  15820984662, 15794710182, 15767704859, 15739966333, 15711491691, 15682278204, 15652322945, 15621622847, 15590174746, 15557975314,
  15525021054, 15491308350, 15456833431, 15421592369, 15385581081, 15348795269, 15311230635, 15272882490, 15233745936, 15193815855,
  15153086892, 15111553440, 15069209630, 15026049302, 14982065994, 14937252915, 14891603007, 14845108714, 14797762061, 14749554621,
  14700477465, 14650521112, 14599675474, 14547929783, 14495272541, 14441691330, 14387172743, 14331702230, 14275263895, 14217840251,
  14159411857, 14099956868, 14039450375, 13977862680, 13915799337, 13853268268, 13790256094, 13726743831, 13662739420, 13598239980,
  13533336207, 13467853800, 13401873046, 13335390932, 13268404406, 13200910372, 13132905693, 13064387186, 12995351626, 12925789837,
  12855704407, 12785091967, 12713949101, 12642272341, 12570058168, 12497296819, 12423990867, 12350136630, 12275730384, 12200768319,
  12125240114, 12049148328, 11972488997, 11895258066, 11817451426, 11739064901, 11660094249, 11580535153, 11500376299, 11419620161,
  11338262200, 11256297797, 11173722252, 11090530784, 11006806299, 10922617175, 10837782074, 10752310608, 10666182498, 10579392243,
  10491949631, 10403833574, 10315038279, 10225652862, 10135576131, 10044801905, 9953323908, 9861135702, 9768230732, 9674602320,
  9580260765, 9485181903, 9389358613, 9292783579, 9195467356, 9097384263, 8998526511, 8898904808, 8798492216, 8697337928,
  8595395084, 8492635430, 8389049960, 8284629396, 8179364242, 8073265608, 7966302583, 7858464885, 7749741974, 7640122969,
  7529619182, 7418196599, 7305843363, 7192547286, 7078330110, 6963162685, 6846979628, 6729821487, 6611661790, 6492463422,
  6372252242, 6250968090, 6128646390, 6005212747, 5880688361, 5755044442, 5628260166, 5500319623, 5371198540, 5240871440,
  5109319425, 4976518861, 4842445249, 4707074864, 4570375395, 4432342806, 4292921766, 4152080446, 4009785288, 3866000557,
  3720688060, 3573808016, 3425316870, 3275169197, 3123315658, 2969714807, 2814294780, 2656993779, 2497744775, 2336474246,
  2173101503, 2007538120, 1839685537, 1669438193, 1496664993, 1321224972, 1142956028, 961668575, 777140092, 589098919,
  397213278, 201062702, 0]

private def eVec130 : List Nat :=
[0, 11863469, 23667009, 35410202, 47092639, 58713913, 70273624, 81771377, 93206781, 104579453,
  115889011, 127135082, 138317296, 149435288, 160488699, 171477174, 182400364, 193257924, 204049515, 214774803,
  225433457, 236025152, 246549569, 257006393, 267395313, 277716023, 287968223, 298151617, 308265913, 318310824,
  328286069, 338191371, 348026456, 357791056, 367484907, 377107752, 386659337, 396139421, 405547769, 414884154,
  424148356, 433340163, 442459372, 451505785, 460479214, 469379476, 478206395, 486959804, 495639542, 504245455,
  512777394, 521235219, 529618796, 537927995, 546162697, 554322786, 562408152, 570418692, 578354310, 586214914,
  594000420, 601710747, 609345821, 616905575, 624389945, 631798875, 639132312, 646390210, 653572527, 660679226,
  667710276, 674665652, 681545330, 688349294, 695077533, 701730039, 708306810, 714807846, 721233154, 727582745,
  733856634, 740054840, 746177386, 752224300, 758195613, 764091361, 769911583, 775656323, 781325627, 786919547,
  792438137, 797881455, 803249563, 808542526, 813760413, 818903295, 823971249, 828964353, 833882689, 838726341,
  843495399, 848189953, 852810097, 857355930, 861827550, 866225061, 870548569, 874798181, 878974011, 883076170,
  887104777, 891059949, 894941810, 898750481, 902486091, 906148768, 909738643, 913255850, 916700525, 920072805,
  923372832, 926600746, 929756693, 932840818, 935853271, 938794202, 941663762, 944462107, 947189393, 949845776,
  952431418, 954946478, 957391121, 959765512, 962069815, 964304200, 966468836, 968563895, 970589548, 972545970,
  974433336, 976251823, 978001609, 979682875, 981295800, 982840567, 984317359, 985726362, 987067759, 988341740,
  989548491, 990688202, 991761063, 992767265, 993707001, 994580463, 995387846, 996129346, 996805158, 997415479,
  997960507, 998440440, 998855479, 999205823, 999491673, 999713525, 999871872, 999967202, 1000000000, 999970747,
  999879920, 999727993, 999515435, 999242714, 998910292, 998518629, 998068179, 997559395, 996992726, 996368618,
  995687511, 994949845, 994156055, 993306571, 992401824, 991442237, 990428232, 989360229, 988238643, 987063885,
  985836365, 984556489, 983224659, 981841275, 980406733, 978921428, 977385750, 975800085, 974164819, 972480333,
  970747006, 968965214, 967135328, 965257720, 963332756, 961360801, 959342216, 957277360, 955166588, 953010254,
  950808708, 948562299, 946271371, 943936267, 941557326, 939134886, 936669281, 934160843, 931609903, 929016786,
  926381817, 923705319, 920987610, 918229008, 915429827, 912590379, 909710974, 906791920, 903833521, 900836081,
  897799899, 894725273, 891612499, 888461871, 885273680, 882048214, 878785761, 875486605, 872151028, 868779310,
  865371731, 861928564, 858450084, 854936563, 851388271, 847805474, 844188438, 840537427, 836852702, 833134522,
  829383144, 825598825, 821781816, 817932371, 814050737, 810137164, 806191896, 802215178, 798207251, 794168355,
  790098729, 785998609, 781868230, 777707823, 773517622, 769297853, 765048746, 760770525, 756463415, 752127637,
  747763413, 743370961, 738950498, 734502240, 730026400, 725523192, 720992824, 716435507, 711851447, 707240850,
  702603920, 697940861, 693251872, 688537154, 683796903, 679031318, 674240592, 669424919, 664584490, 659719497,
  654830128, 649916571, 644979012, 640017635, 635056258, 630094881, 625133504, 620172127, 615210750, 610249373,
  605287996, 600326619, 595365242, 590403865, 585442488, 580481111, 575519734, 570558357, 565596980, 560635603,
  555674226, 550712849, 545751472, 540790095, 535828718, 530867341, 525905964, 520944587, 515983210, 511021833,
  506060456, 501099079, 496137702, 491176325, 486214948, 481253571, 476292194, 471330817, 466369440, 461408063,
  456446686, 451485309, 446523932, 441562555, 436601178, 431639801, 426678424, 421717047, 416755670, 411794293,
  406832916, 401871539, 396910162, 391948785, 386987408, 382026031, 377064654, 372103277, 367141900, 362180523,
  357219146, 352257769, 347296392, 342335015, 337373638, 332412261, 327450884, 322489507, 317528130, 312566753,
  307605376, 302643999, 297682622, 292721245, 287759868, 282798491, 277837114, 272875737, 267914360, 262952983,
  257991606, 253030229, 248068852, 243107475, 238146098, 233184721, 228223344, 223261967, 218300590, 213339213,
  208377836, 203416459, 198455082, 193493705, 188532328, 183570951, 178609574, 173648197, 168686820, 163725443,
  158764066, 153802689, 148841312, 143879935, 138918558, 133957181, 128995804, 124034427, 119073050, 114111673,
  109150296, 104188919, 99227542, 94266165, 89304788, 84343411, 79382034, 74420657, 69459280, 64497903,
  59536526, 54575149, 49613772, 44652395, 39691018, 34729641, 29768264, 24806887, 19845510, 14884133,
  9922756, 4961378, 0]

private def u130 : List Nat :=
[0, 152815193, 304911993, 456290416, 606950474, 756892176, 906115528, 1054620533, 1202407189, 1349475492,
  1495825433, 1641456999, 1786370172, 1930564929, 2074041242, 2216799078, 2358838399, 2500159159, 2640761308, 2780644788,
  2919809534, 3058255474, 3195982528, 3332990607, 3469279615, 3604849445, 3739699981, 3873831097, 4007242656, 4139934509,
  4271906495, 4403158438, 4533690151, 4663501429, 4792592052, 4920961781, 5048610397, 5175537697, 5301743497, 5427227628,
  5551989938, 5676030290, 5799348568, 5921944667, 6043818496, 6164969979, 6285399054, 6405105672, 6524089798, 6642351410,
  6759890498, 6876707064, 6992801121, 7108172695, 7222821821, 7336748547, 7449952929, 7562435033, 7674194935, 7785232721,
  7895548484, 8005142326, 8114014357, 8222164694, 8329593462, 8436300793, 8542286826, 8647551705, 8752095580, 8855918607,
  8959020948, 9061402767, 9163064236, 9264005528, 9364226821, 9463728297, 9562510145, 9660572568, 9757915769, 9854539952,
  9950445323, 10045632088, 10140100453, 10233850625, 10326882808, 10419197212, 10510794045, 10601673513, 10691835819, 10781281164,
  10870009746, 10958021760, 11045317397, 11131896844, 11217760284, 11302907895, 11387339851, 11471056320, 11554057464, 11636343439,
  11717914396, 11798770480, 11878911830, 11958338577, 12037050844, 12115048744, 12192332381, 12268901851, 12344757239, 12419898618,
  12494326052, 12568039592, 12641039279, 12713325139, 12784897188, 12855755425, 12925899839, 12995330405, 13064047079, 13132049804,
  13199338506, 13265913092, 13331773455, 13396919466, 13461350981, 13525067833, 13588069836, 13650356784, 13711928447, 13772784573,
  13832924887, 13892349089, 13951056853, 14009047827, 14066321632, 14122877859, 14178716070, 14233835798, 14288236542, 14341917769,
  14394878909, 14447119356, 14498638465, 14549435551, 14599509888, 14648860705, 14697487184, 14745388460, 14792563616, 14839011682,
  14884731628, 14929722366, 14973982742, 15017511533, 15060307443, 15102369098, 15143695039, 15184283714, 15224133472, 15263242553,
  15301609074, 15339231019, 15376106218, 15412232327, 15447606792, 15482231735, 15516109324, 15549241607, 15581630471, 15613277848,
  15644185634, 15674356408, 15703791389, 15732492402, 15760461237, 15787699647, 15814209345, 15839992010, 15865049281, 15889382761,
  15912993970, 15935884435, 15958055647, 15979509059, 16000246085, 16020268102, 16039576400, 16058172281, 16076057007, 16093231803,
  16109697854, 16125456257, 16140508120, 16154854512, 16168496463, 16181434963, 16193670963, 16205205373, 16216039064, 16226172813,
  16235607409, 16244343600, 16252382094, 16259723557, 16266368613, 16272318519, 16277575048, 16282138564, 16286009503, 16289188142,
  16291674713, 16293469521, 16294572707, 16294984366, 16294705278, 16293735439, 16292074797, 16289723252, 16286680656, 16282946811,
  16278521469, 16273404464, 16267595445, 16261094008, 16253899698, 16246012142, 16237430774, 16228154973, 16218184203, 16207517727,
  16196155191, 16184095883, 16171338880, 16157883197, 16143727784, 16128871527, 16113313405, 16097052168, 16080086497, 16062415001,
  16044036217, 16024948779, 16005151070, 15984641396, 15963417980, 15941479228, 15918823332, 15895447996, 15871351254, 15846530951,
  15820984663, 15794710183, 15767704860, 15739966334, 15711491692, 15682278205, 15652322946, 15621622848, 15590174747, 15557975315,
  15525021055, 15491308351, 15456833432, 15421592370, 15385581082, 15348795270, 15311230636, 15272882491, 15233745937, 15193815856,
  15153086893, 15111553441, 15069209631, 15026049303, 14982065995, 14937252916, 14891603008, 14845108715, 14797762062, 14749554622,
  14700477466, 14650521113, 14599675475, 14547929784, 14495272542, 14441691331, 14387172744, 14331702231, 14275263896, 14217840252,
  14159411858, 14099956869, 14039450376, 13977862681, 13915799338, 13853268269, 13790256095, 13726743832, 13662739421, 13598239981,
  13533336208, 13467853801, 13401873047, 13335390933, 13268404407, 13200910373, 13132905694, 13064387187, 12995351627, 12925789838,
  12855704408, 12785091968, 12713949102, 12642272342, 12570058169, 12497296820, 12423990868, 12350136631, 12275730385, 12200768320,
  12125240115, 12049148329, 11972488998, 11895258067, 11817451427, 11739064902, 11660094250, 11580535154, 11500376300, 11419620162,
  11338262201, 11256297798, 11173722253, 11090530785, 11006806300, 10922617176, 10837782075, 10752310609, 10666182499, 10579392244,
  10491949632, 10403833575, 10315038280, 10225652863, 10135576132, 10044801906, 9953323909, 9861135703, 9768230733, 9674602321,
  9580260766, 9485181904, 9389358614, 9292783580, 9195467357, 9097384264, 8998526512, 8898904809, 8798492217, 8697337929,
  8595395085, 8492635431, 8389049961, 8284629397, 8179364243, 8073265609, 7966302584, 7858464886, 7749741975, 7640122970,
  7529619183, 7418196600, 7305843364, 7192547287, 7078330111, 6963162686, 6846979629, 6729821488, 6611661791, 6492463423,
  6372252243, 6250968091, 6128646391, 6005212748, 5880688362, 5755044443, 5628260167, 5500319624, 5371198541, 5240871441,
  5109319426, 4976518862, 4842445250, 4707074865, 4570375396, 4432342807, 4292921767, 4152080447, 4009785289, 3866000558,
  3720688061, 3573808017, 3425316871, 3275169198, 3123315659, 2969714808, 2814294781, 2656993780, 2497744776, 2336474247,
  2173101504, 2007538121, 1839685538, 1669438194, 1496664994, 1321224973, 1142956029, 961668576, 777140093, 589098920,
  397213279, 201062703, 0]

private def c172_m0 : List Nat :=
[0, 126618887, 252650313, 378094352, 502951074, 627220544, 750902821, 873997960, 996506010, 1118427014,
  1239761010, 1360508030, 1480668099, 1600241238, 1719227460, 1837626771, 1955439172, 2072664657, 2189303214, 2305354824,
  2420819459, 2535697083, 2649987652, 2763691115, 2876807410, 2989336468, 3101278211, 3212632549, 3323399385, 3433578611,
  3543170110, 3652173752, 3760589399, 3868416902, 3975656099, 4082306817, 4188368870, 4293842061, 4398726179, 4503020999,
  4606726285, 4709841786, 4812367235, 4914302351, 5015646839, 5116400386, 5216562665, 5316133330, 5415112019, 5513498351,
  5611291927, 5708492328, 5805099115, 5901111830, 5996529993, 6091353102, 6185580630, 6279212028, 6372246720, 6464684105,
  6556523554, 6647764410, 6738405986, 6828447563, 6917888391, 7006727683, 7094964618, 7182598335, 7269627932, 7356052464,
  7441870940, 7527082320, 7611685511, 7695679363, 7779062664, 7861834134, 7943992420, 8025536084, 8106463597, 8186773323,
  8266463497, 8345535486, 8423990640, 8501830290, 8579055750, 8655668675, 8731670866, 8807063568, 8881848006, 8956025363,
  9029596829, 9102563577, 9174926762, 9246687520, 9317846946, 9388406142, 9458366191, 9527728159, 9596493095, 9664662002,
  9732235841, 9799215606, 9865602328, 9931396912, 9996600218, 10061213197, 10125236754, 10188671804, 10251519383, 10313780312,
  10375455367, 10436545333, 10497051033, 10556973216, 10616312612, 10675069932, 10733245868, 10790841094, 10847856295, 10904292137,
  10960149237, 11015428193, 11070129615, 11124254093, 11177802260, 11230774668, 11283171755, 11334994002, 11386241871, 11436916349,
  11487017403, 11536545468, 11585500958, 11633884267, 11681695770, 11728935819, 11775604748, 11821702868, 11867230437, 11912187725,
  11956574982, 12000392435, 12043640291, 12086318735, 12128427894, 12169967909, 12210938899, 12251340961, 12291174168, 12330438534,
  12369134086, 12407260830, 12444818747, 12481807794, 12518227905, 12554078989, 12589360931, 12624073549, 12658216679, 12691790130,
  12724793685, 12757227102, 12789090112, 12820382930, 12851106166, 12881259374, 12910842164, 12939854033, 12968294447, 12996162933,
  13023458897, 13050181716, 13076331288, 13101906924, 13126907902, 13151333468, 13175182835, 13198455183, 13221149657, 13243265467,
  13264801687, 13285757355, 13306131473, 13325923108, 13345131185, 13363754589, 13381792274, 13399243044, 13416105994, 13432379954,
  13448063595, 13463155544, 13477654381, 13491558640, 13504866928, 13517577680, 13529689280, 13541200061, 13552108301, 13562412355,
  13572110388, 13581200508, 13589680763, 13597549339, 13604804262, 13611443189, 13617464027, 13622864541, 13627642294, 13631795011,
  13635320083, 13638215120, 13640477314, 13642103997, 13643092348, 13643439441, 13643142276, 13642197727, 13640602539, 13638353366,
  13635446743, 13631879083, 13627646681, 13622745666, 13617172166, 13610922010, 13603990864, 13596374225, 13588067407, 13579065530,
  13569363510, 13558956039, 13547837575, 13536002321, 13523444271, 13510157037, 13496133906, 13481367814, 13465851310, 13449576516,
  13432535083, 13414718136, 13396116237, 13376719235, 13356516218, 13335495389, 13313643911, 13290947720, 13267391243, 13242957046,
  13217625312, 13191372200, 13164734723, 13137711176, 13110299829, 13082498941, 13054368350, 13025935303, 12997105379, 12967876775,
  12938243402, 12908207685, 12877767765, 12846921762, 12815667775, 12783999497, 12751919379, 12719425461, 12686515760, 12653188275,
  12619436461, 12585253687, 12550646997, 12515623517, 12480162635, 12444257493, 12407924639, 12371157180, 12333957656, 12296347757,
  12258291707, 12219782362, 12180822213, 12141418689, 12101559584, 12061242468, 12020464872, 11979224319, 11937518290, 11895349338,
  11852714915, 11809607267, 11766023738, 11721966916, 11677434112, 11632433246, 11586950937, 11540968197, 11494492966, 11447522360,
  11400147071, 11352192796, 11303739818, 11254785123, 11205325654, 11155358314, 11104879961, 11053887410, 11002377431, 10950340847,
  10897780241, 10844692242, 10791073429, 10736920332, 10682229427, 10626990949, 10571207466, 10514875293, 10457990701, 10400549878,
  10342542497, 10283971114, 10224831760, 10165120376, 10104832849, 10043964999, 9982512579, 9920471267, 9857829745, 9794590481,
  9730748932, 9666300474, 9601240402, 9535563930, 9469353958, 9402678859, 9335357288, 9267398852, 9198783267, 9129505026,
  9059573910, 8988968825, 8917683971, 8845808458, 8773241087, 8699975670, 8626005923, 8551325403, 8475927545, 8399805665,
  8322970052, 8245396536, 8167077987, 8088007080, 8008194361, 7927614140, 7846258618, 7764138494, 7681226820, 7597572778,
  7513129499, 7427868716, 7341781413, 7254858300, 7167089868, 7078487216, 6989019418, 6898676180, 6807446947, 6715320825,
  6622309110, 6528377772, 6433514939, 6337708406, 6240979897, 6143300243, 6044604043, 5944931825, 5844257095, 5742542718,
  5639814529, 5536012345, 5431171565, 5325217767, 5218172125, 5110005818, 5000697993, 4890232708, 4778585655, 4665731321,
  4551650770, 4436320327, 4319715449, 4201812366, 4082578717, 3962010413, 3840052066, 3716671786, 3591835949, 3465508749,
  3337651914, 3208225579, 3077186096, 2944487937, 2810081650, 2673925663, 2535947973, 2396086622, 2254274403, 2110437590,
  1964495257, 1816358703, 1665929042, 1513100322, 1357740971, 1199709428, 1038842822, 874950545, 707808643, 537143308,
  362619179, 183808628, 0]

private def c172_out : List Nat :=
[0, 126618616, 252649773, 378093546, 502950004, 627219211, 750901227, 873996107, 996503899, 1118424647,
  1239758389, 1360505157, 1480664976, 1600237867, 1719223842, 1837622909, 1955435068, 2072660313, 2189298632, 2305350005,
  2420814405, 2535691796, 2649982134, 2763685368, 2876801436, 2989330269, 3101271788, 3212625905, 3323392522, 3433571531,
  3543162814, 3652166242, 3760581677, 3868408970, 3975647959, 4082298471, 4188360320, 4293833309, 4398717226, 4503011848,
  4606716938, 4709832244, 4812357500, 4914292426, 5015636725, 5116390086, 5216552180, 5316122662, 5415101170, 5513487323,
  5611280722, 5708480948, 5805087562, 5901100106, 5996518100, 6091341041, 6185568404, 6279199638, 6372234169, 6464671394,
  6556510686, 6647751386, 6738392808, 6828434234, 6917874912, 7006714057, 7094950846, 7182584419, 7269613874, 7356038266,
  7441856604, 7527067848, 7611670905, 7695664625, 7779047796, 7861819138, 7943977297, 8025520837, 8106448227, 8186757832,
  8266447887, 8345519759, 8423974798, 8501814335, 8579039684, 8655652499, 8731654583, 8807047179, 8881831513, 8956008768,
  9029580134, 9102546783, 9174909871, 9246670535, 9317829868, 9388388972, 9458348931, 9527710811, 9596475661, 9664644484,
  9732218240, 9799197924, 9865584567, 9931379074, 9996582304, 10061195209, 10125218694, 10188653673, 10251501182, 10313762043,
  10375437032, 10436526933, 10497032571, 10556954693, 10616294029, 10675051291, 10733227170, 10790822341, 10847837489, 10904273279,
  10960130329, 11015409236, 11070110611, 11124235043, 11177783166, 11230755531, 11283152576, 11334974783, 11386222614, 11436897055,
  11486998074, 11536526105, 11585481562, 11633864840, 11681676313, 11728916334, 11775585236, 11821683331, 11867210876, 11912168141,
  11956555376, 12000372809, 12043620646, 12086299073, 12128408216, 12169948216, 12210919192, 12251321241, 12291154437, 12330418793,
  12369114337, 12407241074, 12444798985, 12481788028, 12518208136, 12554059218, 12589341159, 12624053778, 12658196909, 12691770363,
  12724773922, 12757207344, 12789070360, 12820363185, 12851086430, 12881239647, 12910822448, 12939834329, 12968274756, 12996143256,
  13023439236, 13050162072, 13076311662, 13101887317, 13126888315, 13151313902, 13175163291, 13198435662, 13221130160, 13243245995,
  13264782241, 13285737937, 13306112083, 13325903748, 13345111856, 13363735292, 13381773010, 13399223814, 13416086799, 13432360795,
  13448044473, 13463136460, 13477635336, 13491539635, 13504847964, 13517558758, 13529670401, 13541181226, 13552089511, 13562393610,
  13572091690, 13581181858, 13589662162, 13597530787, 13604785760, 13611424738, 13617445629, 13622846197, 13627624004, 13631776776,
  13635301904, 13638196998, 13640459250, 13642085992, 13643074402, 13643421556, 13643124452, 13642179965, 13640584840, 13638335730,
  13635429171, 13631861576, 13627629240, 13622728293, 13617154861, 13610904773, 13603973696, 13596357127, 13588050381, 13579048576,
  13569346629, 13558939232, 13547820843, 13535985664, 13523427690, 13510140532, 13496117478, 13481351465, 13465835041, 13449560327,
  13432518975, 13414702110, 13396100293, 13376703374, 13356500441, 13335479696, 13313628303, 13290932198, 13267375808, 13242941699,
  13217610053, 13191357029, 13164719641, 13137696183, 13110284924, 13082484124, 13054353622, 13025920664, 12997090829, 12967862314,
  12938229030, 12908193402, 12877753571, 12846907657, 12815653759, 12783985570, 12751905541, 12719411711, 12686502099, 12653174703,
  12619422977, 12585240292, 12550633690, 12515610298, 12480149505, 12444244452, 12407911686, 12371144316, 12333944881, 12296335070,
  12258279108, 12219769851, 12180809791, 12141406355, 12101547338, 12061230310, 12020452803, 11979212339, 11937506398, 11895337535,
  11852703200, 11809595640, 11766012199, 11721955465, 11677422750, 11632421973, 11586939753, 11540957102, 11494481960, 11447511442,
  11400136242, 11352182056, 11303729167, 11254774560, 11205315180, 11155347928, 11104869663, 11053877200, 11002367310, 10950330815,
  10897770298, 10844682388, 10791063664, 10736910656, 10682219840, 10626981451, 10571198057, 10514865973, 10457981470, 10400540735,
  10342533443, 10283962149, 10224822884, 10165111589, 10104824151, 10043956390, 9982504058, 9920462835, 9857821402, 9794582227,
  9730740767, 9666292398, 9601232415, 9535556031, 9469346147, 9402671136, 9335349654, 9267391307, 9198775810, 9129497658,
  9059566631, 8988961635, 8917676869, 8845801445, 8773234162, 8699968833, 8625999175, 8551318743, 8475920974, 8399799183,
  8322963659, 8245390232, 8167071772, 8088000954, 8008188323, 7927608191, 7846252758, 7764132723, 7681221138, 7597567185,
  7513123995, 7427863301, 7341776087, 7254853063, 7167084720, 7078482156, 6989014447, 6898671298, 6807442154, 6715316121,
  6622304495, 6528373246, 6433510502, 6337704057, 6240975636, 6143296071, 6044599959, 5944927830, 5844253189, 5742538900,
  5639810800, 5536008705, 5431168014, 5325214305, 5218168752, 5110002534, 5000694798, 4890229602, 4778582638, 4665728392,
  4551647930, 4436317576, 4319712787, 4201809792, 4082576232, 3962008016, 3840049758, 3716669567, 3591833819, 3465506708,
  3337649962, 3208223716, 3077184322, 2944486251, 2810080053, 2673924155, 2535946553, 2396085291, 2254273161, 2110436437,
  1964494193, 1816357728, 1665928156, 1513099525, 1357740263, 1199708809, 1038842292, 874950103, 707808290, 537143043,
  362619002, 183808539, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 422 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 292 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 79668465 80286050 1000000 tailC_130_1024 292 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 173809805663 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    173809805663 * 617585 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 422, (runPrimalTours 422 130 1024 60 (gsInitList180 422)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 422) (b := 130) (epsP := 1024) (s_sub_b := 292) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 79668465) (bp := 80286050) (p := 617585) (q := 1000000)
    (D := 1000000000) (A := 173809805663) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 422 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 250) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 422 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 250) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 422 172 44000 19 u130 = c172_out := by
  have ha0 : runPrimalTours 422 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 422 172 44000 19 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 422 172 44000 t u130) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 422 172 44000 14 5 u130).trans
        ((congrArg (runPrimalTours 422 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 422 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 422 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 126618613 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 422 W14_D_FIN W14_EPS_172 (runCone 422 w14OuterCone c172_out) = 126618613 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 126618613 D24 (435335 * 435335) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 422 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 422 422 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 422 422 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 422, (gsSchedUQ24_180 422 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 422 w14OuterStages = (runPrimalTours 422 172 W14_EPS_172 19 (runPrimalTours 422 130 W14_EPS_PRE 60 (gsInitList180 422))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 422 w14OuterStages = (runPrimalTours 422 172 44000 19 (runPrimalTours 422 130 1024 60 (gsInitList180 422))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 422 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 422) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 422) (le_refl 422)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 422) (le_refl 422)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 126618613 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 422 W14_D_FIN W14_EPS_172
            (runCone 422 w14OuterCone (gsSchedUQ24_180 422 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 422 W14_D_FIN W14_EPS_172 (runCone 422 w14OuterCone c172_out) := hmono_n
      _ = 126618613 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((126618613 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((435335 * 435335 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
