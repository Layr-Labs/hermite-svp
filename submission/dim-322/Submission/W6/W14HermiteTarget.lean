import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 322` Hermite Multiplier (`gamma = 18118107 / 1000000 = 18.118107`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x11` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `97203963` (`gamma_exact = 18.117962 <= 18.118107`).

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
def W14_GAMMA_NUM : Nat := 18118107
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 11 W14_EPS_172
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
[0, 810810048, 1616568320, 2417274816, 3212929536, 4003532480, 4789083648, 5569583040, 6345030656, 7115426496,
  7880770560, 8641062848, 9396303360, 10146492096, 10891629056, 11631714240, 12366747648, 13096729280, 13821659136, 14541537216,
  15256363520, 15966138048, 16670860800, 17370531776, 18065150976, 18754718400, 19439234048, 20118697920, 20793110016, 21462470336,
  22126778880, 22786035648, 23440240640, 24089393856, 24733495296, 25372544960, 26006542848, 26635488960, 27259383296, 27878225856,
  28492016640, 29100755648, 29704442880, 30303078336, 30896662016, 31485193920, 32068674048, 32647102400, 33220478976, 33788803776,
  34352076800, 34910298048, 35463467520, 36011585216, 36554651136, 37092665280, 37625627648, 38153538240, 38676397056, 39194204096,
  39706959360, 40214662848, 40717314560, 41214914496, 41707462656, 42194959040, 42677403648, 43154796480, 43627137536, 44094426816,
  44556664320, 45013850048, 45465984000, 45913066176, 46355096576, 46792075200, 47224002048, 47650877120, 48072700416, 48489471936,
  48901191680, 49307859648, 49709475840, 50106040256, 50497552896, 50884013760, 51265422848, 51641780160, 52013085696, 52379339456,
  52740541440, 53096691648, 53447790080, 53793836736, 54134831616, 54470774720, 54801666048, 55127505600, 55448293376, 55764029376,
  56074713600, 56380346048, 56680926720, 56976455616, 57266932736, 57552358080, 57832731648, 58108053440, 58378323456, 58643541696,
  58903708160, 59158822848, 59408885760, 59653896896, 59893856256, 60128763840, 60358619648, 60583423680, 60803175936, 61017876416,
  61227525120, 61432122048, 61631667200, 61826160576, 62015602176, 62199992000, 62379330048, 62553616320, 62722850816, 62887033536,
  63046164480, 63200243648, 63349271040, 63493246656, 63632170496, 63766042560, 63894862848, 64018631360, 64137348096, 64251013056,
  64359626240, 64463187648, 64561697280, 64655155136, 64743561216, 64826915520, 64905218048, 64978468800, 65046667776, 65109814976,
  65167910400, 65220954048, 65268945920, 65311886016, 65349774336, 65382610880, 65410395648, 65433128640, 65450809856, 65463439296,
  65471016960, 65473542848, 65471016960, 65463439296, 65450809856, 65433128640, 65410395648, 65382610880, 65349774336, 65311886016,
  65268945920, 65220954048, 65167910400, 65109814976, 65046667776, 64978468800, 64905218048, 64826915520, 64743561216, 64655155136,
  64561697280, 64463187648, 64359626240, 64251013056, 64137348096, 64018631360, 63894862848, 63766042560, 63632170496, 63493246656,
  63349271040, 63200243648, 63046164480, 62887033536, 62722850816, 62553616320, 62379330048, 62199992000, 62015602176, 61826160576,
  61631667200, 61432122048, 61227525120, 61017876416, 60803175936, 60583423680, 60358619648, 60128763840, 59893856256, 59653896896,
  59408885760, 59158822848, 58903708160, 58643541696, 58378323456, 58108053440, 57832731648, 57552358080, 57266932736, 56976455616,
  56680926720, 56380346048, 56074713600, 55764029376, 55448293376, 55127505600, 54801666048, 54470774720, 54134831616, 53793836736,
  53447790080, 53096691648, 52740541440, 52379339456, 52013085696, 51641780160, 51265422848, 50884013760, 50497552896, 50106040256,
  49709475840, 49307859648, 48901191680, 48489471936, 48072700416, 47650877120, 47224002048, 46792075200, 46355096576, 45913066176,
  45465984000, 45013850048, 44556664320, 44094426816, 43627137536, 43154796480, 42677403648, 42194959040, 41707462656, 41214914496,
  40717314560, 40214662848, 39706959360, 39194204096, 38676397056, 38153538240, 37625627648, 37092665280, 36554651136, 36011585216,
  35463467520, 34910298048, 34352076800, 33788803776, 33220478976, 32647102400, 32068674048, 31485193920, 30896662016, 30303078336,
  29704442880, 29100755648, 28492016640, 27878225856, 27259383296, 26635488960, 26006542848, 25372544960, 24733495296, 24089393856,
  23440240640, 22786035648, 22126778880, 21462470336, 20793110016, 20118697920, 19439234048, 18754718400, 18065150976, 17370531776,
  16670860800, 15966138048, 15256363520, 14541537216, 13821659136, 13096729280, 12366747648, 11631714240, 10891629056, 10146492096,
  9396303360, 8641062848, 7880770560, 7115426496, 6345030656, 5569583040, 4789083648, 4003532480, 3212929536, 2417274816,
  1616568320, 810810048, 0]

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
[0, 117247122, 233779510, 349597296, 464700601, 579089540, 692764216, 805724725, 917971151, 1029503569,
  1140322042, 1250426621, 1359817346, 1468494245, 1576457332, 1683706608, 1790242061, 1896063665, 2001171378, 2105565142,
  2209244882, 2312210507, 2414461908, 2515998958, 2616821511, 2716929402, 2816322444, 2915000430, 3012963131, 3110210295,
  3206741647, 3302556887, 3397655690, 3492037703, 3585702546, 3678649812, 3770879062, 3862389829, 3953181612, 4043253877,
  4132606055, 4221237540, 4309147687, 4396335812, 4482801188, 4568543043, 4653560561, 4737852876, 4821419071, 4904258175,
  4986369160, 5067750936, 5148402350, 5228322179, 5307509128, 5385961822, 5463678801, 5540658515, 5616899312, 5692399431,
  5767156991, 5841169975, 5914436213, 5986953361, 6058718864, 6129734846, 6200003474, 6269526796, 6338306698, 6406345114,
  6473643939, 6540205752, 6606031771, 6671123823, 6735483697, 6799113145, 6862013882, 6924187585, 6985635895, 7046360414,
  7106362661, 7165644165, 7224206416, 7282050866, 7339178930, 7395591985, 7451291322, 7506278242, 7560554007, 7614119841,
  7666976930, 7719126371, 7770569272, 7821306702, 7871339691, 7920669230, 7969296269, 8017221718, 8064446448, 8110971235,
  8156796869, 8201924099, 8246353632, 8290086134, 8333122229, 8375463173, 8417110740, 8458065295, 8498327273, 8537896950,
  8576774559, 8614960405, 8652454629, 8689257326, 8725369277, 8760790476, 8795520872, 8829560366, 8862908808, 8895566001,
  8927531698, 8958805732, 8989387751, 9019277353, 9048474081, 9076977564, 9104787235, 9131902472, 9158322741, 9184047303,
  9209075805, 9233407536, 9257041572, 9279976927, 9302212552, 9323747333, 9344580250, 9364710052, 9384135420, 9402854963,
  9420867217, 9438170817, 9454764147, 9470645511, 9485813134, 9500265420, 9514000563, 9527016266, 9539310563, 9550881298,
  9561726048, 9571842607, 9581228322, 9589880834, 9597797230, 9604974782, 9611410561, 9617101502, 9622044439, 9626236046,
  9629672824, 9632351158, 9634267278, 9635417254, 9635797005, 9635402231, 9634228636, 9632271530, 9629526015, 9625986972,
  9621649047, 9616506633, 9610553861, 9603784571, 9596192302, 9587770262, 9578511392, 9568408137, 9557452523, 9545636121,
  9532950003, 9519384688, 9504930089, 9489575436, 9473309232, 9456119059, 9437991511, 9418912037, 9398864740, 9377832134,
  9355794778, 9332730828, 9308615373, 9283418717, 9257746412, 9231606382, 9204985246, 9177864021, 9150250648, 9122142247,
  9093629512, 9064538144, 9034948428, 9004857353, 8974261865, 8943158870, 8911545229, 8879417761, 8846773239, 8813602488,
  8779908096, 8745686695, 8710934867, 8675649146, 8639826011, 8603455700, 8566540786, 8529077588, 8491062380, 8452491354,
  8413354188, 8373653441, 8333385149, 8292545256, 8251129654, 8209134168, 8166554554, 8123386497, 8079618682, 8035253582,
  7990286659, 7944713295, 7898528789, 7851728359, 7804394913, 7756596828, 7708152765, 7659072337, 7609335265, 7558936049,
  7507884476, 7456159458, 7403755201, 7350760822, 7297075129, 7242691941, 7187604982, 7131807815, 7075293884, 7018056511,
  6960105994, 6901418171, 6841985920, 6781801924, 6720876739, 6659184685, 6596717971, 6533487306, 6469465752, 6404702502,
  6339150697, 6272782081, 6205587649, 6137558124, 6068684009, 5998976414, 5928404427, 5856957768, 5784625895, 5711397929,
  5637285180, 5562253635, 5486291438, 5409386400, 5331560263, 5252783876, 5172991857, 5092224755, 5010456096, 4927648766,
  4843828625, 4758935511, 4673004850, 4585962245, 4497828898, 4408576017, 4318182779, 4226633275, 4133903231, 4039967169,
  3944806193, 3848396668, 3750714094, 3651734747, 3551426317, 3449784766, 3346754764, 3242304482, 3136400362, 3029006670,
  2920085211, 2809596205, 2697496098, 2583739464, 2468276964, 2351067151, 2232038163, 2111128200, 1988270234, 1863390744,
  1736409040, 1607236696, 1475775151, 1341918845, 1205536683, 1066487701, 924609795, 779713381, 631575937, 479925803,
  324431200, 164671663, 0]

private def eVec130 : List Nat :=
[0, 17779002, 35401510, 52866994, 70174938, 87324845, 104316235, 121148644, 137821625, 154334747,
  170687596, 186879772, 202910892, 218780588, 234488507, 250034312, 265417680, 280638302, 295695885, 310590147,
  325320824, 339887663, 354290426, 368528887, 382602834, 396512068, 410256403, 423835665, 437249692, 450498337,
  463581461, 476498939, 489250660, 501836519, 514256428, 526510307, 538598087, 550519712, 562275135, 573864319,
  585287240, 596543881, 607634238, 618558315, 629316126, 639907695, 650333055, 660592251, 670685332, 680612361,
  690373407, 699968548, 709397873, 718661476, 727759461, 736691942, 745459038, 754060877, 762497596, 770769338,
  778876255, 786818505, 794596254, 802209676, 809658950, 816945341, 824070100, 831034470, 837839687, 844486973,
  850977544, 857312605, 863493353, 869520974, 875396646, 881121539, 886696811, 892123615, 897403092, 902536375,
  907524589, 912368849, 917070264, 921629932, 926048943, 930328380, 934469315, 938472815, 942339936, 946071728,
  949669231, 953133479, 956465497, 959666301, 962736902, 965678300, 968491490, 971177457, 973737181, 976171633,
  978481775, 980668565, 982732952, 984675875, 986498272, 988201067, 989785181, 991251528, 992601013, 993834535,
  994952986, 995957251, 996848209, 997626731, 998293682, 998849920, 999296297, 999633659, 999862842, 999984681,
  1000000000, 999909619, 999714351, 999415002, 999012374, 998507261, 997900451, 997192726, 996384863, 995477632,
  994471798, 993368118, 992167346, 990870228, 989477506, 987989915, 986408184, 984733039, 982965196, 981105371,
  979154269, 977112593, 974981040, 972760302, 970451064, 968054007, 965569806, 962999132, 960342651, 957601022,
  954774899, 951864934, 948871771, 945796050, 942638406, 939399469, 936079865, 932680214, 929201132, 925643229,
  922007113, 918293385, 914502641, 910635475, 906692474, 902674221, 898581296, 894414272, 890173720, 885860205,
  881474289, 877016529, 872487476, 867887681, 863217685, 858478031, 853669253, 848791884, 843846450, 838833476,
  833753481, 828606980, 823394486, 818116505, 812773542, 807366096, 801894664, 796359738, 790761805, 785101351,
  779378857, 773594800, 767749653, 761843887, 755938121, 750032355, 744126589, 738220823, 732315057, 726409291,
  720503525, 714597759, 708691993, 702786227, 696880461, 690974695, 685068929, 679163163, 673257397, 667351631,
  661445865, 655540099, 649634333, 643728567, 637822801, 631917035, 626011269, 620105503, 614199737, 608293971,
  602388205, 596482439, 590576673, 584670907, 578765141, 572859375, 566953609, 561047843, 555142077, 549236311,
  543330545, 537424779, 531519013, 525613247, 519707481, 513801715, 507895949, 501990183, 496084417, 490178651,
  484272885, 478367119, 472461353, 466555587, 460649821, 454744055, 448838289, 442932523, 437026757, 431120991,
  425215224, 419309457, 413403690, 407497923, 401592156, 395686389, 389780622, 383874855, 377969088, 372063321,
  366157554, 360251787, 354346020, 348440253, 342534486, 336628719, 330722952, 324817185, 318911418, 313005651,
  307099884, 301194117, 295288350, 289382583, 283476816, 277571049, 271665282, 265759515, 259853748, 253947981,
  248042214, 242136447, 236230680, 230324913, 224419146, 218513379, 212607612, 206701845, 200796078, 194890311,
  188984544, 183078777, 177173010, 171267243, 165361476, 159455709, 153549942, 147644175, 141738408, 135832641,
  129926874, 124021107, 118115340, 112209573, 106303806, 100398039, 94492272, 88586505, 82680738, 76774971,
  70869204, 64963437, 59057670, 53151903, 47246136, 41340369, 35434602, 29528835, 23623068, 17717301,
  11811534, 5905767, 0]

private def u130 : List Nat :=
[0, 117247123, 233779511, 349597297, 464700602, 579089541, 692764217, 805724726, 917971152, 1029503570,
  1140322043, 1250426622, 1359817347, 1468494246, 1576457333, 1683706609, 1790242062, 1896063666, 2001171379, 2105565143,
  2209244883, 2312210508, 2414461909, 2515998959, 2616821512, 2716929403, 2816322445, 2915000431, 3012963132, 3110210296,
  3206741648, 3302556888, 3397655691, 3492037704, 3585702547, 3678649813, 3770879063, 3862389830, 3953181613, 4043253878,
  4132606056, 4221237541, 4309147688, 4396335813, 4482801189, 4568543044, 4653560562, 4737852877, 4821419072, 4904258176,
  4986369161, 5067750937, 5148402351, 5228322180, 5307509129, 5385961823, 5463678802, 5540658516, 5616899313, 5692399432,
  5767156992, 5841169976, 5914436214, 5986953362, 6058718865, 6129734847, 6200003475, 6269526797, 6338306699, 6406345115,
  6473643940, 6540205753, 6606031772, 6671123824, 6735483698, 6799113146, 6862013883, 6924187586, 6985635896, 7046360415,
  7106362662, 7165644166, 7224206417, 7282050867, 7339178931, 7395591986, 7451291323, 7506278243, 7560554008, 7614119842,
  7666976931, 7719126372, 7770569273, 7821306703, 7871339692, 7920669231, 7969296270, 8017221719, 8064446449, 8110971236,
  8156796870, 8201924100, 8246353633, 8290086135, 8333122230, 8375463174, 8417110741, 8458065296, 8498327274, 8537896951,
  8576774560, 8614960406, 8652454630, 8689257327, 8725369278, 8760790477, 8795520873, 8829560367, 8862908809, 8895566002,
  8927531699, 8958805733, 8989387752, 9019277354, 9048474082, 9076977565, 9104787236, 9131902473, 9158322742, 9184047304,
  9209075806, 9233407537, 9257041573, 9279976928, 9302212553, 9323747334, 9344580251, 9364710053, 9384135421, 9402854964,
  9420867218, 9438170818, 9454764148, 9470645512, 9485813135, 9500265421, 9514000564, 9527016267, 9539310564, 9550881299,
  9561726049, 9571842608, 9581228323, 9589880835, 9597797231, 9604974783, 9611410562, 9617101503, 9622044440, 9626236047,
  9629672825, 9632351159, 9634267279, 9635417255, 9635797006, 9635402232, 9634228637, 9632271531, 9629526016, 9625986973,
  9621649048, 9616506634, 9610553862, 9603784572, 9596192303, 9587770263, 9578511393, 9568408138, 9557452524, 9545636122,
  9532950004, 9519384689, 9504930090, 9489575437, 9473309233, 9456119060, 9437991512, 9418912038, 9398864741, 9377832135,
  9355794779, 9332730829, 9308615374, 9283418718, 9257746413, 9231606383, 9204985247, 9177864022, 9150250649, 9122142248,
  9093629513, 9064538145, 9034948429, 9004857354, 8974261866, 8943158871, 8911545230, 8879417762, 8846773240, 8813602489,
  8779908097, 8745686696, 8710934868, 8675649147, 8639826012, 8603455701, 8566540787, 8529077589, 8491062381, 8452491355,
  8413354189, 8373653442, 8333385150, 8292545257, 8251129655, 8209134169, 8166554555, 8123386498, 8079618683, 8035253583,
  7990286660, 7944713296, 7898528790, 7851728360, 7804394914, 7756596829, 7708152766, 7659072338, 7609335266, 7558936050,
  7507884477, 7456159459, 7403755202, 7350760823, 7297075130, 7242691942, 7187604983, 7131807816, 7075293885, 7018056512,
  6960105995, 6901418172, 6841985921, 6781801925, 6720876740, 6659184686, 6596717972, 6533487307, 6469465753, 6404702503,
  6339150698, 6272782082, 6205587650, 6137558125, 6068684010, 5998976415, 5928404428, 5856957769, 5784625896, 5711397930,
  5637285181, 5562253636, 5486291439, 5409386401, 5331560264, 5252783877, 5172991858, 5092224756, 5010456097, 4927648767,
  4843828626, 4758935512, 4673004851, 4585962246, 4497828899, 4408576018, 4318182780, 4226633276, 4133903232, 4039967170,
  3944806194, 3848396669, 3750714095, 3651734748, 3551426318, 3449784767, 3346754765, 3242304483, 3136400363, 3029006671,
  2920085212, 2809596206, 2697496099, 2583739465, 2468276965, 2351067152, 2232038164, 2111128201, 1988270235, 1863390745,
  1736409041, 1607236697, 1475775152, 1341918846, 1205536684, 1066487702, 924609796, 779713382, 631575938, 479925804,
  324431201, 164671664, 0]

private def c172_out : List Nat :=
[0, 97203965, 193814889, 289833677, 385261188, 480098374, 574346139, 668005399, 761077189, 853562331,
  945461601, 1036775783, 1127505701, 1217652104, 1307215721, 1396197263, 1484597423, 1572416875, 1659656304, 1746316375,
  1832397706, 1917900894, 2002826549, 2087175262, 2170947666, 2254144312, 2336765638, 2418812126, 2500284237, 2581182959,
  2661508258, 2741260570, 2820440308, 2899047867, 2977083620, 3054547921, 3131441103, 3207763478, 3283515303, 3358696849,
  3433308365, 3507350079, 3580822197, 3653724904, 3726058327, 3797822608, 3869017865, 3939644195, 4009701671, 4079190307,
  4148110131, 4216461148, 4284243340, 4351456663, 4418101051, 4484176413, 4549682634, 4614619533, 4678986945, 4742784679,
  4806012519, 4868670222, 4930757519, 4992274625, 5053222150, 5113599648, 5173406730, 5232642891, 5291307599, 5349400380,
  5406920640, 5463867756, 5520241627, 5576041562, 5631266840, 5685916708, 5739990378, 5793487029, 5846405807, 5898745922,
  5950506449, 6001686425, 6052284852, 6102300797, 6151733185, 6200580902, 6248842901, 6296517985, 6343605251, 6390103527,
  6436011485, 6481327752, 6526050909, 6570179489, 6613712099, 6656647173, 6698983097, 6740718202, 6781850767, 6822379147,
  6862301507, 6901615955, 6940320539, 6978413445, 7015892698, 7052755957, 7089001128, 7124625976, 7159628063, 7194005116,
  7227754524, 7260873898, 7293360430, 7325211452, 7356424143, 7386995577, 7416922753, 7446202546, 7474831701, 7502806872,
  7530124593, 7556781278, 7582773223, 7608096556, 7632747405, 7656721598, 7680014802, 7702622513, 7724540047, 7745762523,
  7766284856, 7786101739, 7805207630, 7823596731, 7841263037, 7858200160, 7874401387, 7889859654, 7904567510, 7918517076,
  7931700004, 7944107419, 7955729882, 7966557243, 7976578590, 7985782125, 7994155012, 8001683187, 8008351077, 8014141248,
  8019033882, 8023005138, 8026592030, 8029792852, 8032605873, 8035029353, 8037123131, 8038914453, 8040308898, 8041304663,
  8041895659, 8042084311, 8041868760, 8041247126, 8040217508, 8038773599, 8036917850, 8034648300, 8031962968, 8028859852,
  8025332406, 8021374001, 8016991679, 8012192567, 8006956054, 8001275281, 7995166795, 7988623705, 7981648550, 7974263020,
  7966431338, 7958146361, 7949410581, 7940231425, 7930596688, 7920503941, 7909950714, 7898934530, 7887452869, 7875508286,
  7863098231, 7850214952, 7836855792, 7823023338, 7808714903, 7793938406, 7778680466, 7762922095, 7746671233, 7729924995,
  7712774075, 7695044169, 7676815560, 7658085233, 7638850133, 7619107161, 7598853176, 7578084994, 7556799384, 7534987169,
  7512650932, 7489787302, 7466392858, 7442464130, 7417997594, 7392983485, 7367424371, 7341316567, 7314656344, 7287439889,
  7259656877, 7231309863, 7202394878, 7172907863, 7142844705, 7112201224, 7080973172, 7049156229, 7016739076, 6983724181,
  6950107001, 6915882912, 6881047209, 6845595105, 6809609502, 6773158771, 6736061569, 6698327502, 6659936286, 6620882414,
  6581175667, 6540794951, 6499734466, 6458083322, 6415740319, 6372699270, 6328953892, 6284497740, 6239324251, 6193426740,
  6146815496, 6099466349, 6051372169, 6002525631, 5952937280, 5902581428, 5851450275, 5799554520, 5746867215, 5693437542,
  5639218632, 5584182218, 5528319284, 5471620540, 5414076477, 5355698193, 5296454764, 5236335895, 5175331031, 5113429278,
  5050641932, 4986934963, 4922296499, 4856714335, 4790210194, 4722754909, 4654283077, 4584835228, 4514384867, 4442894858,
  4370391038, 4296813223, 4222196812, 4146467383, 4069646110, 3991704172, 3912620716, 3832379800, 3750957116, 3668327150,
  3584470968, 3499364894, 3412984385, 3325305670, 3236296390, 3145952455, 3054218477, 2961062566, 2866451098, 2770348267,
  2672715801, 2573513835, 2472698721, 2370224930, 2266043012, 2160111394, 2052358072, 1942721090, 1831133240, 1717520796,
  1601802832, 1483890647, 1363685355, 1241081004, 1115946022, 988138848, 857496611, 723828703, 586911170, 446470203,
  302170442, 153584259, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 322 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 192 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 55508184 55938480 1000000 tailC_130_1024 192 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 109408038787 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    109408038787 * 430296 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 322, (runPrimalTours 322 130 1024 40 (gsInitList180 322)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 322) (b := 130) (epsP := 1024) (s_sub_b := 192) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 55508184) (bp := 55938480) (p := 430296) (q := 1000000)
    (D := 1000000000) (A := 109408038787) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 322 172 44000 11 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 150) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 322 W14_D_FIN W14_EPS_172 (runCone 322 w14OuterCone c172_out) = 97203963 := by
  change gsClosingVal 322 172 44000 c172_out = 97203963
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 97203963 D24 (18118107 * 18118107) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 322 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 322 322 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 322 322 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 322, (gsSchedUQ24_180 322 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 322 w14OuterStages = (runPrimalTours 322 172 W14_EPS_172 11 (runPrimalTours 322 130 W14_EPS_PRE 40 (gsInitList180 322))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 322 w14OuterStages = (runPrimalTours 322 172 44000 11 (runPrimalTours 322 130 1024 40 (gsInitList180 322))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 11 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 322 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 322) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 322) (le_refl 322)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 322) (le_refl 322)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 97203963 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 322 W14_D_FIN W14_EPS_172
            (runCone 322 w14OuterCone (gsSchedUQ24_180 322 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 322 W14_D_FIN W14_EPS_172 (runCone 322 w14OuterCone c172_out) := hmono_n
      _ = 97203963 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((97203963 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((18118107 * 18118107 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
