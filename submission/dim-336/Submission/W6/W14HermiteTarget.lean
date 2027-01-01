import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 336` Hermite Multiplier (`gamma = 20518961 / 1000000 = 20.518961`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x13` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `101379661` (`gamma_exact = 20.518960 <= 20.518961`).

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
def W14_GAMMA_NUM : Nat := 20518961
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
[0, 846172480, 1687293184, 2523362112, 3354379264, 4180344640, 5001258240, 5817120064, 6627930112, 7433688384,
  8234394880, 9030049600, 9820652544, 10606203712, 11386703104, 12162150720, 12932546560, 13697890624, 14458182912, 15213423424,
  15963612160, 16708749120, 17448834304, 18183867712, 18913849344, 19638779200, 20358657280, 21073483584, 21783258112, 22487980864,
  23187651840, 23882271040, 24571838464, 25256354112, 25935817984, 26610230080, 27279590400, 27943898944, 28603155712, 29257360704,
  29906513920, 30550615360, 31189665024, 31823662912, 32452609024, 33076503360, 33695345920, 34309136704, 34917875712, 35521562944,
  36120198400, 36713782080, 37302313984, 37885794112, 38464222464, 39037599040, 39605923840, 40169196864, 40727418112, 41280587584,
  41828705280, 42371771200, 42909785344, 43442747712, 43970658304, 44493517120, 45011324160, 45524079424, 46031782912, 46534434624,
  47032034560, 47524582720, 48012079104, 48494523712, 48971916544, 49444257600, 49911546880, 50373784384, 50830970112, 51283104064,
  51730186240, 52172216640, 52609195264, 53041122112, 53467997184, 53889820480, 54306592000, 54718311744, 55124979712, 55526595904,
  55923160320, 56314672960, 56701133824, 57082542912, 57458900224, 57830205760, 58196459520, 58557661504, 58913811712, 59264910144,
  59610956800, 59951951680, 60287894784, 60618786112, 60944625664, 61265413440, 61581149440, 61891833664, 62197466112, 62498046784,
  62793575680, 63084052800, 63369478144, 63649851712, 63925173504, 64195443520, 64460661760, 64720828224, 64975942912, 65226005824,
  65471016960, 65710976320, 65945883904, 66175739712, 66400543744, 66620296000, 66834996480, 67044645184, 67249242112, 67448787264,
  67643280640, 67832722240, 68017112064, 68196450112, 68370736384, 68539970880, 68704153600, 68863284544, 69017363712, 69166391104,
  69310366720, 69449290560, 69583162624, 69711982912, 69835751424, 69954468160, 70068133120, 70176746304, 70280307712, 70378817344,
  70472275200, 70560681280, 70644035584, 70722338112, 70795588864, 70863787840, 70926935040, 70985030464, 71038074112, 71086065984,
  71129006080, 71166894400, 71199730944, 71227515712, 71250248704, 71267929920, 71280559360, 71288137024, 71290662912, 71288137024,
  71280559360, 71267929920, 71250248704, 71227515712, 71199730944, 71166894400, 71129006080, 71086065984, 71038074112, 70985030464,
  70926935040, 70863787840, 70795588864, 70722338112, 70644035584, 70560681280, 70472275200, 70378817344, 70280307712, 70176746304,
  70068133120, 69954468160, 69835751424, 69711982912, 69583162624, 69449290560, 69310366720, 69166391104, 69017363712, 68863284544,
  68704153600, 68539970880, 68370736384, 68196450112, 68017112064, 67832722240, 67643280640, 67448787264, 67249242112, 67044645184,
  66834996480, 66620296000, 66400543744, 66175739712, 65945883904, 65710976320, 65471016960, 65226005824, 64975942912, 64720828224,
  64460661760, 64195443520, 63925173504, 63649851712, 63369478144, 63084052800, 62793575680, 62498046784, 62197466112, 61891833664,
  61581149440, 61265413440, 60944625664, 60618786112, 60287894784, 59951951680, 59610956800, 59264910144, 58913811712, 58557661504,
  58196459520, 57830205760, 57458900224, 57082542912, 56701133824, 56314672960, 55923160320, 55526595904, 55124979712, 54718311744,
  54306592000, 53889820480, 53467997184, 53041122112, 52609195264, 52172216640, 51730186240, 51283104064, 50830970112, 50373784384,
  49911546880, 49444257600, 48971916544, 48494523712, 48012079104, 47524582720, 47032034560, 46534434624, 46031782912, 45524079424,
  45011324160, 44493517120, 43970658304, 43442747712, 42909785344, 42371771200, 41828705280, 41280587584, 40727418112, 40169196864,
  39605923840, 39037599040, 38464222464, 37885794112, 37302313984, 36713782080, 36120198400, 35521562944, 34917875712, 34309136704,
  33695345920, 33076503360, 32452609024, 31823662912, 31189665024, 30550615360, 29906513920, 29257360704, 28603155712, 27943898944,
  27279590400, 26610230080, 25935817984, 25256354112, 24571838464, 23882271040, 23187651840, 22487980864, 21783258112, 21073483584,
  20358657280, 19638779200, 18913849344, 18183867712, 17448834304, 16708749120, 15963612160, 15213423424, 14458182912, 13697890624,
  12932546560, 12162150720, 11386703104, 10606203712, 9820652544, 9030049600, 8234394880, 7433688384, 6627930112, 5817120064,
  5001258240, 4180344640, 3354379264, 2523362112, 1687293184, 846172480, 0]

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
[0, 122161593, 243606024, 364333495, 484344203, 603638342, 722216104, 840077676, 957223241, 1073652978,
  1189367059, 1304365653, 1418648922, 1532217023, 1645070105, 1757208314, 1868631789, 1979340661, 2089335053, 2198615078,
  2307180840, 2415032435, 2522169948, 2628593453, 2734303012, 2839298677, 2943580489, 3047148475, 3150002649, 3252143012,
  3353569552, 3454282243, 3554281042, 3653565892, 3752136719, 3849993431, 3947135919, 4043564055, 4139277695, 4234276672,
  4328560801, 4422129874, 4514983662, 4607121913, 4698544352, 4789250679, 4879240568, 4968513667, 5057069597, 5144907949,
  5232028286, 5318430139, 5404113008, 5489076360, 5573319625, 5656842197, 5739643431, 5821722643, 5903079105, 5983712047,
  6063620651, 6142804052, 6221261333, 6298991524, 6375993595, 6452266458, 6527808959, 6602619875, 6676697910, 6750041690,
  6822649756, 6894520556, 6965652440, 7036043646, 7105692292, 7174596362, 7242753687, 7310161922, 7376818512, 7442725580,
  7507885294, 7572299703, 7635970692, 7698900194, 7761090105, 7822543004, 7883260110, 7943243248, 8002494209, 8061014744,
  8118806568, 8175871358, 8232210754, 8287826359, 8342719693, 8396892284, 8450345621, 8503081158, 8555100309, 8606404451,
  8656994874, 8706872880, 8756039731, 8804496652, 8852244828, 8899285356, 8945619344, 8991247861, 9036171937, 9080392562,
  9123910687, 9166727223, 9208843039, 9250258913, 9290975634, 9330993950, 9370314570, 9408938158, 9446865339, 9484097370,
  9520636024, 9556481665, 9591634729, 9626095493, 9659864189, 9692941122, 9725326433, 9757020217, 9788023254, 9818335540,
  9847957023, 9876887603, 9905127132, 9932675412, 9959532195, 9985697315, 10011170421, 10035951110, 10060038925, 10083433494,
  10106134251, 10128140575, 10149451930, 10170067579, 10189987168, 10209209985, 10227735107, 10245561549, 10262688261, 10279114129,
  10294838132, 10309859021, 10324175475, 10337786104, 10350689445, 10362884132, 10374368549, 10385141000, 10395199709, 10404543082,
  10413169311, 10421076100, 10428261483, 10434723305, 10440459142, 10445466788, 10449743590, 10453287189, 10456094672, 10458163311,
  10459490177, 10460072204, 10459906228, 10458988921, 10457316786, 10454886207, 10451693414, 10447734477, 10443005314, 10437501627,
  10431219118, 10424153099, 10416298670, 10407650714, 10398203876, 10387952549, 10376890864, 10365012661, 10352311478, 10338780524,
  10324412741, 10309200573, 10293136045, 10276210730, 10258415699, 10239741471, 10220177958, 10199714392, 10178339275, 10156040189,
  10132803727, 10108615339, 10083459129, 10057317610, 10030171341, 10001998478, 9972774110, 9942468540, 9911687322, 9880438378,
  9848708329, 9816478191, 9783755905, 9750538590, 9716916942, 9682716660, 9648018031, 9612818042, 9577113641, 9540901732,
  9504179178, 9466942796, 9429189361, 9390909697, 9352106392, 9312776078, 9272915337, 9232520702, 9191588654, 9150109430,
  9108085603, 9065513492, 9022389371, 8978709432, 8934463352, 8889653692, 8844276486, 8798327680, 8751803165, 8704698766,
  8657010239, 8608733268, 8559856540, 8510382527, 8460306691, 8409624413, 8358330993, 8306421650, 8253979290, 8201072291,
  8147519315, 8093329974, 8038483989, 7982975860, 7926815373, 7869981441, 7812468271, 7754364979, 7695570373, 7636078272,
  7575882400, 7514976319, 7453353474, 7391007188, 7327947758, 7264151021, 7199609856, 7134316947, 7068282849, 7001481881,
  6933906254, 6865566676, 6796436209, 6726564046, 6655903328, 6584425799, 6512122454, 6438984015, 6365000986, 6290184477,
  6214503577, 6137948004, 6060507218, 5982170338, 5902948676, 5822808218, 5741737107, 5659723155, 5576788104, 5492902804,
  5408001872, 5322125856, 5235248284, 5147332041, 5058402986, 4968400959, 4877361384, 4785209866, 4691967606, 4597605812,
  4502103661, 4405445243, 4307606285, 4208561310, 4108291421, 4006772983, 3903981496, 3799893236, 3694475892, 3587725428,
  3479586513, 3370027318, 3259014285, 3146511680, 3032481308, 2916883389, 2799674368, 2680808820, 2560237406, 2437918680,
  2313780778, 2187761902, 2059795023, 1929806619, 1797716001, 1663434744, 1526864286, 1387899067, 1246407992, 1102250096,
  955263277, 805257949, 652011591, 495252543, 334649027, 169780576, 0]

private def eVec130 : List Nat :=
[0, 16635794, 33136857, 49502682, 65732780, 81826673, 97783904, 113604028, 129286614, 144831247,
  160237529, 175505071, 190633503, 205622467, 220471617, 235180624, 249749169, 264176950, 278463674, 292609062,
  306612851, 320474785, 334194624, 347772139, 361207113, 374499341, 387648629, 400654795, 413517668, 426237087,
  438812905, 451244983, 463533193, 475677418, 487677552, 499533497, 511245168, 522812488, 534235389, 545513815,
  556647717, 567637056, 578481803, 589181938, 599737448, 610148331, 620414593, 630536247, 640513316, 650345831,
  660033830, 669577361, 678976477, 688231241, 697341724, 706308001, 715130158, 723808287, 732342486, 740732863,
  748979529, 757082604, 765042215, 772858494, 780531581, 788061622, 795448768, 802693178, 809795015, 816754449,
  823571657, 830246820, 836780124, 843171763, 849421934, 855530842, 861498694, 867325705, 873012093, 878558941,
  883967321, 889238298, 894372931, 899372266, 904237346, 908969203, 913568861, 918037338, 922375643, 926584776,
  930665733, 934619498, 938447050, 942149359, 945727391, 949182099, 952514433, 955725335, 958815737, 961786569,
  964638748, 967373188, 969990794, 972492465, 974879094, 977151564, 979310755, 981357536, 983292774, 985117326,
  986832044, 988437772, 989935349, 991325607, 992609371, 993787460, 994860688, 995829861, 996695779, 997459237,
  998121023, 998681918, 999142700, 999504138, 999766996, 999932032, 1000000000, 999971645, 999847710, 999628928,
  999316029, 998909739, 998410774, 997819847, 997137667, 996364935, 995502348, 994550597, 993510367, 992382340,
  991167191, 989865589, 988478200, 987005684, 985448696, 983807885, 982083896, 980277370, 978388940, 976419237,
  974368887, 972238509, 970028719, 967740128, 965373342, 962928963, 960407587, 957809807, 955136211, 952387381,
  949563897, 946666332, 943695257, 940651237, 937534833, 934346602, 931087096, 927756865, 924356451, 920886394,
  917347231, 913739493, 910063707, 906320397, 902510082, 898633278, 894690496, 890682244, 886609025, 882471340,
  878269683, 874004547, 869676420, 865285788, 860833130, 856318923, 851743643, 847107757, 842411732, 837656031,
  832841113, 827967434, 823035445, 818045595, 812998329, 807894088, 802733312, 797516435, 792243888, 786916099,
  781533494, 776096495, 770605519, 765060982, 759463295, 753812869, 748110108, 742355415, 736600722, 730846029,
  725091336, 719336643, 713581950, 707827257, 702072564, 696317871, 690563178, 684808485, 679053792, 673299099,
  667544406, 661789713, 656035020, 650280327, 644525634, 638770941, 633016248, 627261555, 621506862, 615752169,
  609997476, 604242783, 598488090, 592733397, 586978704, 581224011, 575469318, 569714625, 563959932, 558205239,
  552450546, 546695853, 540941160, 535186467, 529431774, 523677081, 517922388, 512167695, 506413002, 500658309,
  494903616, 489148923, 483394230, 477639537, 471884844, 466130151, 460375458, 454620765, 448866072, 443111379,
  437356686, 431601993, 425847300, 420092607, 414337914, 408583221, 402828528, 397073835, 391319142, 385564449,
  379809756, 374055063, 368300370, 362545677, 356790984, 351036291, 345281598, 339526905, 333772212, 328017519,
  322262826, 316508133, 310753440, 304998747, 299244054, 293489361, 287734668, 281979975, 276225282, 270470589,
  264715896, 258961203, 253206510, 247451817, 241697124, 235942431, 230187738, 224433045, 218678352, 212923659,
  207168966, 201414273, 195659580, 189904887, 184150194, 178395501, 172640808, 166886115, 161131422, 155376729,
  149622036, 143867343, 138112650, 132357957, 126603264, 120848571, 115093878, 109339185, 103584492, 97829798,
  92075104, 86320410, 80565716, 74811022, 69056328, 63301634, 57546940, 51792246, 46037552, 40282858,
  34528164, 28773470, 23018776, 17264082, 11509388, 5754694, 0]

private def u130 : List Nat :=
[0, 122161594, 243606025, 364333496, 484344204, 603638343, 722216105, 840077677, 957223242, 1073652979,
  1189367060, 1304365654, 1418648923, 1532217024, 1645070106, 1757208315, 1868631790, 1979340662, 2089335054, 2198615079,
  2307180841, 2415032436, 2522169949, 2628593454, 2734303013, 2839298678, 2943580490, 3047148476, 3150002650, 3252143013,
  3353569553, 3454282244, 3554281043, 3653565893, 3752136720, 3849993432, 3947135920, 4043564056, 4139277696, 4234276673,
  4328560802, 4422129875, 4514983663, 4607121914, 4698544353, 4789250680, 4879240569, 4968513668, 5057069598, 5144907950,
  5232028287, 5318430140, 5404113009, 5489076361, 5573319626, 5656842198, 5739643432, 5821722644, 5903079106, 5983712048,
  6063620652, 6142804053, 6221261334, 6298991525, 6375993596, 6452266459, 6527808960, 6602619876, 6676697911, 6750041691,
  6822649757, 6894520557, 6965652441, 7036043647, 7105692293, 7174596363, 7242753688, 7310161923, 7376818513, 7442725581,
  7507885295, 7572299704, 7635970693, 7698900195, 7761090106, 7822543005, 7883260111, 7943243249, 8002494210, 8061014745,
  8118806569, 8175871359, 8232210755, 8287826360, 8342719694, 8396892285, 8450345622, 8503081159, 8555100310, 8606404452,
  8656994875, 8706872881, 8756039732, 8804496653, 8852244829, 8899285357, 8945619345, 8991247862, 9036171938, 9080392563,
  9123910688, 9166727224, 9208843040, 9250258914, 9290975635, 9330993951, 9370314571, 9408938159, 9446865340, 9484097371,
  9520636025, 9556481666, 9591634730, 9626095494, 9659864190, 9692941123, 9725326434, 9757020218, 9788023255, 9818335541,
  9847957024, 9876887604, 9905127133, 9932675413, 9959532196, 9985697316, 10011170422, 10035951111, 10060038926, 10083433495,
  10106134252, 10128140576, 10149451931, 10170067580, 10189987169, 10209209986, 10227735108, 10245561550, 10262688262, 10279114130,
  10294838133, 10309859022, 10324175476, 10337786105, 10350689446, 10362884133, 10374368550, 10385141001, 10395199710, 10404543083,
  10413169312, 10421076101, 10428261484, 10434723306, 10440459143, 10445466789, 10449743591, 10453287190, 10456094673, 10458163312,
  10459490178, 10460072205, 10459906229, 10458988922, 10457316787, 10454886208, 10451693415, 10447734478, 10443005315, 10437501628,
  10431219119, 10424153100, 10416298671, 10407650715, 10398203877, 10387952550, 10376890865, 10365012662, 10352311479, 10338780525,
  10324412742, 10309200574, 10293136046, 10276210731, 10258415700, 10239741472, 10220177959, 10199714393, 10178339276, 10156040190,
  10132803728, 10108615340, 10083459130, 10057317611, 10030171342, 10001998479, 9972774111, 9942468541, 9911687323, 9880438379,
  9848708330, 9816478192, 9783755906, 9750538591, 9716916943, 9682716661, 9648018032, 9612818043, 9577113642, 9540901733,
  9504179179, 9466942797, 9429189362, 9390909698, 9352106393, 9312776079, 9272915338, 9232520703, 9191588655, 9150109431,
  9108085604, 9065513493, 9022389372, 8978709433, 8934463353, 8889653693, 8844276487, 8798327681, 8751803166, 8704698767,
  8657010240, 8608733269, 8559856541, 8510382528, 8460306692, 8409624414, 8358330994, 8306421651, 8253979291, 8201072292,
  8147519316, 8093329975, 8038483990, 7982975861, 7926815374, 7869981442, 7812468272, 7754364980, 7695570374, 7636078273,
  7575882401, 7514976320, 7453353475, 7391007189, 7327947759, 7264151022, 7199609857, 7134316948, 7068282850, 7001481882,
  6933906255, 6865566677, 6796436210, 6726564047, 6655903329, 6584425800, 6512122455, 6438984016, 6365000987, 6290184478,
  6214503578, 6137948005, 6060507219, 5982170339, 5902948677, 5822808219, 5741737108, 5659723156, 5576788105, 5492902805,
  5408001873, 5322125857, 5235248285, 5147332042, 5058402987, 4968400960, 4877361385, 4785209867, 4691967607, 4597605813,
  4502103662, 4405445244, 4307606286, 4208561311, 4108291422, 4006772984, 3903981497, 3799893237, 3694475893, 3587725429,
  3479586514, 3370027319, 3259014286, 3146511681, 3032481309, 2916883390, 2799674369, 2680808821, 2560237407, 2437918681,
  2313780779, 2187761903, 2059795024, 1929806620, 1797716002, 1663434745, 1526864287, 1387899068, 1246407993, 1102250097,
  955263278, 805257950, 652011592, 495252544, 334649028, 169780577, 0]

private def c172_out : List Nat :=
[0, 101379662, 202151062, 302315382, 401873813, 500827528, 599177682, 696925412, 794071811, 890617981,
  986565006, 1081913952, 1176665868, 1270821757, 1364382579, 1457349329, 1549723038, 1641504611, 1732694907, 1823294878,
  1913305429, 2002727474, 2091562050, 2179809977, 2267472032, 2354548999, 2441041703, 2526950891, 2612277293, 2697021621,
  2781184567, 2864766804, 2947769018, 3030191875, 3112035991, 3193301965, 3273990406, 3354101905, 3433637094, 3512596525,
  3590980637, 3668789910, 3746024807, 3822686314, 3898774399, 3974289496, 4049232020, 4123602364, 4197400903, 4270627990,
  4343283958, 4415369119, 4486883730, 4557828062, 4628202364, 4698006864, 4767241768, 4835907261, 4904003470, 4971530537,
  5038488580, 5104877696, 5170697958, 5235949380, 5300631990, 5364745793, 5428290771, 5491266880, 5553674054, 5615512203,
  5676781210, 5737480895, 5797611093, 5857171613, 5916162239, 5974582728, 6032432811, 6089712703, 6146423015, 6202563299,
  6258133167, 6313132115, 6367559609, 6421415176, 6474698223, 6527408126, 6579544783, 6631107505, 6682095570, 6732508224,
  6782344680, 6831604118, 6880285683, 6928388585, 6975911898, 7022854661, 7069215874, 7114994606, 7160189781, 7204800284,
  7248825069, 7292262940, 7335112992, 7377374055, 7419044800, 7460123854, 7500609797, 7540501163, 7579796559, 7618494420,
  7656593130, 7694091022, 7730986374, 7767277540, 7802962687, 7838039922, 7872507293, 7906362986, 7939605026, 7972231072,
  8004239030, 8035626665, 8066391539, 8096531379, 8126043574, 8154925735, 8183175054, 8210788863, 8237764341, 8264098562,
  8289788525, 8314831105, 8339223047, 8362961005, 8386041514, 8408460986, 8430215718, 8451301838, 8471715474, 8491452454,
  8510508445, 8528878944, 8546559265, 8563544528, 8579829649, 8595409320, 8610277998, 8624429887, 8637858981, 8650558891,
  8662522905, 8673743959, 8684214602, 8693926955, 8702872670, 8711042872, 8718428122, 8725018271, 8730802405, 8735768728,
  8739904403, 8743195366, 8745626043, 8747179001, 8747834422, 8747568466, 8746918145, 8745881755, 8744457564, 8742643832,
  8740500398, 8738054508, 8735211740, 8731970292, 8728324076, 8724275516, 8719822753, 8714963906, 8709697076, 8704015954,
  8697922992, 8691416230, 8684493685, 8677153356, 8669388698, 8661193081, 8652573547, 8643537223, 8634063498, 8624145513,
  8613799815, 8603019513, 8591807145, 8580184402, 8568115508, 8555593319, 8542620327, 8529203959, 8515332010, 8501002050,
  8486211611, 8470958215, 8455239342, 8439057546, 8422410279, 8405289787, 8387693414, 8369623748, 8351078100, 8332064391,
  8312569238, 8292573655, 8272085580, 8251102130, 8229713997, 8207746878, 8185281057, 8162313518, 8138841206, 8114861022,
  8090369825, 8065364430, 8039841608, 8013792180, 7987218731, 7960117889, 7932486233, 7904320292, 7875616544, 7846365222,
  7816568895, 7786223879, 7755326443, 7723872776, 7691852551, 7659268324, 7626116127, 7592391899, 7558091528, 7523210835,
  7487745571, 7451691416, 7415037050, 7377784943, 7339930551, 7301469250, 7262396335, 7222707019, 7182484203, 7141796260,
  7100461845, 7058490566, 7015862137, 6972571052, 6928627092, 6884009163, 6838711465, 6792823108, 6746242893, 6698964632,
  6650982042, 6602288678, 6552877977, 6502743253, 6451894797, 6400308438, 6347977045, 6294893294, 6241067731, 6186474667,
  6131106302, 6074973334, 6018048816, 5960381931, 5901925808, 5842652182, 5782552035, 5721616078, 5659834803, 5597219307,
  5533738666, 5469382585, 5404140509, 5338001543, 5270976984, 5203032802, 5134157125, 5064337748, 4993596395, 4921903897,
  4849194853, 4775509791, 4700822218, 4625094997, 4548353965, 4470538937, 4391685313, 4311718672, 4230660186, 4148481036,
  4065160367, 3980682238, 3895022341, 3808155163, 3720061768, 3630718481, 3540100759, 3448184832, 3354938339, 3260357191,
  3164386000, 3066992877, 2968144196, 2867804153, 2765934474, 2662495295, 2557442968, 2450731965, 2342312835, 2232144005,
  2120153471, 2006279277, 1890454215, 1772604559, 1652649383, 1530499986, 1406057481, 1279215917, 1149843723, 1017799336,
  882919886, 745014765, 603860019, 459181840, 310644867, 157821472, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 336 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 206 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 59611416 60073520 1000000 tailC_130_1024 206 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 117537423189 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    117537423189 * 462104 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 336, (runPrimalTours 336 130 1024 40 (gsInitList180 336)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 336) (b := 130) (epsP := 1024) (s_sub_b := 206) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 59611416) (bp := 60073520) (p := 462104) (q := 1000000)
    (D := 1000000000) (A := 117537423189) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 336 172 44000 13 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 164) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 336 W14_D_FIN W14_EPS_172 (runCone 336 w14OuterCone c172_out) = 101379661 := by
  change gsClosingVal 336 172 44000 c172_out = 101379661
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 101379661 D24 (20518961 * 20518961) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 336 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 336 336 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 336 336 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 336, (gsSchedUQ24_180 336 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 336 w14OuterStages = (runPrimalTours 336 172 W14_EPS_172 13 (runPrimalTours 336 130 W14_EPS_PRE 40 (gsInitList180 336))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 336 w14OuterStages = (runPrimalTours 336 172 44000 13 (runPrimalTours 336 130 1024 40 (gsInitList180 336))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 13 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 336 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 336) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 336) (le_refl 336)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 336) (le_refl 336)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 101379661 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 336 W14_D_FIN W14_EPS_172
            (runCone 336 w14OuterCone (gsSchedUQ24_180 336 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 336 W14_D_FIN W14_EPS_172 (runCone 336 w14OuterCone c172_out) := hmono_n
      _ = 101379661 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((101379661 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((20518961 * 20518961 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
