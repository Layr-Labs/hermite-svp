import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 315` Hermite Multiplier (`gamma = 17063791 / 1000000 = 17.063791`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x11` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `95192440` (`gamma_exact = 17.063741 <= 17.063791`).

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
def W14_GAMMA_NUM : Nat := 17063791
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
[0, 793128832, 1581205888, 2364231168, 3142204672, 3915126400, 4682996352, 5445814528, 6203580928, 6956295552,
  7703958400, 8446569472, 9184128768, 9916636288, 10644092032, 11366496000, 12083848192, 12796148608, 13503397248, 14205594112,
  14902739200, 15594832512, 16281874048, 16963863808, 17640801792, 18312688000, 18979522432, 19641305088, 20298035968, 20949715072,
  21596342400, 22237917952, 22874441728, 23505913728, 24132333952, 24753702400, 25370019072, 25981283968, 26587497088, 27188658432,
  27784768000, 28375825792, 28961831808, 29542786048, 30118688512, 30689539200, 31255338112, 31816085248, 32371780608, 32922424192,
  33468016000, 34008556032, 34544044288, 35074480768, 35599865472, 36120198400, 36635479552, 37145708928, 37650886528, 38151012352,
  38646086400, 39136108672, 39621079168, 40100997888, 40575864832, 41045680000, 41510443392, 41970155008, 42424814848, 42874422912,
  43318979200, 43758483712, 44192936448, 44622337408, 45046686592, 45465984000, 45880229632, 46289423488, 46693565568, 47092655872,
  47486694400, 47875681152, 48259616128, 48638499328, 49012330752, 49381110400, 49744838272, 50103514368, 50457138688, 50805711232,
  51149232000, 51487700992, 51821118208, 52149483648, 52472797312, 52791059200, 53104269312, 53412427648, 53715534208, 54013588992,
  54306592000, 54594543232, 54877442688, 55155290368, 55428086272, 55695830400, 55958522752, 56216163328, 56468752128, 56716289152,
  56958774400, 57196207872, 57428589568, 57655919488, 57878197632, 58095424000, 58307598592, 58514721408, 58716792448, 58913811712,
  59105779200, 59292694912, 59474558848, 59651371008, 59823131392, 59989840000, 60151496832, 60308101888, 60459655168, 60606156672,
  60747606400, 60884004352, 61015350528, 61141644928, 61262887552, 61379078400, 61490217472, 61596304768, 61697340288, 61793324032,
  61884256000, 61970136192, 62050964608, 62126741248, 62197466112, 62263139200, 62323760512, 62379330048, 62429847808, 62475313792,
  62515728000, 62551090432, 62581401088, 62606659968, 62626867072, 62642022400, 62652125952, 62657177728, 62657177728, 62652125952,
  62642022400, 62626867072, 62606659968, 62581401088, 62551090432, 62515728000, 62475313792, 62429847808, 62379330048, 62323760512,
  62263139200, 62197466112, 62126741248, 62050964608, 61970136192, 61884256000, 61793324032, 61697340288, 61596304768, 61490217472,
  61379078400, 61262887552, 61141644928, 61015350528, 60884004352, 60747606400, 60606156672, 60459655168, 60308101888, 60151496832,
  59989840000, 59823131392, 59651371008, 59474558848, 59292694912, 59105779200, 58913811712, 58716792448, 58514721408, 58307598592,
  58095424000, 57878197632, 57655919488, 57428589568, 57196207872, 56958774400, 56716289152, 56468752128, 56216163328, 55958522752,
  55695830400, 55428086272, 55155290368, 54877442688, 54594543232, 54306592000, 54013588992, 53715534208, 53412427648, 53104269312,
  52791059200, 52472797312, 52149483648, 51821118208, 51487700992, 51149232000, 50805711232, 50457138688, 50103514368, 49744838272,
  49381110400, 49012330752, 48638499328, 48259616128, 47875681152, 47486694400, 47092655872, 46693565568, 46289423488, 45880229632,
  45465984000, 45046686592, 44622337408, 44192936448, 43758483712, 43318979200, 42874422912, 42424814848, 41970155008, 41510443392,
  41045680000, 40575864832, 40100997888, 39621079168, 39136108672, 38646086400, 38151012352, 37650886528, 37145708928, 36635479552,
  36120198400, 35599865472, 35074480768, 34544044288, 34008556032, 33468016000, 32922424192, 32371780608, 31816085248, 31255338112,
  30689539200, 30118688512, 29542786048, 28961831808, 28375825792, 27784768000, 27188658432, 26587497088, 25981283968, 25370019072,
  24753702400, 24132333952, 23505913728, 22874441728, 22237917952, 21596342400, 20949715072, 20298035968, 19641305088, 18979522432,
  18312688000, 17640801792, 16963863808, 16281874048, 15594832512, 14902739200, 14205594112, 13503397248, 12796148608, 12083848192,
  11366496000, 10644092032, 9916636288, 9184128768, 8446569472, 7703958400, 6956295552, 6203580928, 5445814528, 4682996352,
  3915126400, 3142204672, 2364231168, 1581205888, 793128832, 0]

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
[0, 114804282, 228894556, 342270885, 454933320, 566881901, 678116656, 788637599, 898444731, 1007538040,
  1115917501, 1223583070, 1330534690, 1436772286, 1542295767, 1647105025, 1751199931, 1854580341, 1957246088, 2059196986,
  2160432828, 2260953385, 2360758406, 2459847615, 2558220712, 2655877371, 2752817240, 2849039939, 2944545061, 3039332167,
  3133400790, 3226750429, 3319380550, 3411290584, 3502479925, 3592947929, 3682693910, 3771717142, 3860016854, 3947592228,
  4034442399, 4120566450, 4205963410, 4290632251, 4374571884, 4457781154, 4540258840, 4622003645, 4703014195, 4783289031,
  4862826601, 4941625254, 5019683229, 5096998645, 5173569485, 5249393579, 5324468583, 5398791943, 5472365781, 5545192265,
  5617273443, 5688611202, 5759207474, 5829064155, 5898183824, 5966567699, 6034217607, 6101135337, 6167322641, 6232781234,
  6297512794, 6361518960, 6424801335, 6487361439, 6549200799, 6610320906, 6670723212, 6730409133, 6789380044, 6847637237,
  6905182013, 6962015634, 7018139325, 7073554270, 7128261567, 7182262324, 7235557611, 7288148457, 7340035852, 7391220747,
  7441704052, 7491486638, 7540569281, 7588952771, 7636637857, 7683625246, 7729915604, 7775509555, 7820408356, 7864613779,
  7908126190, 7950946024, 7993073558, 8034509023, 8075252725, 8115304805, 8154665359, 8193335166, 8231314222, 8268602475,
  8305199825, 8341106124, 8376321174, 8410844727, 8444676617, 8477816493, 8510263951, 8542018535, 8573079874, 8603447401,
  8633120494, 8662098619, 8690381037, 8717967395, 8744856982, 8771048874, 8796542085, 8821335566, 8845428203, 8868818976,
  8891506634, 8913489858, 8934767257, 8955337367, 8975198824, 8994350010, 9012789231, 9030514710, 9047524852, 9063817851,
  9079391410, 9094243563, 9108372155, 9121774762, 9134449177, 9146392749, 9157603118, 9168077370, 9177812778, 9186806414,
  9195055211, 9202556005, 9209305468, 9215300103, 9220536293, 9225010269, 9228718101, 9231655708, 9233818790, 9235203051,
  9235803801, 9235616142, 9234634955, 9232854887, 9230270330, 9226875414, 9222663980, 9217629567, 9211765383, 9205064370,
  9197518971, 9189121213, 9179862668, 9169734407, 9158726949, 9146830206, 9134033410, 9120325062, 9105692745, 9090123053,
  9073601435, 9056111995, 9037637246, 9018157746, 8997651652, 8976094054, 8953455254, 8930340806, 8906758632, 8882695353,
  8858131984, 8833076468, 8807525923, 8781571045, 8755037533, 8728005673, 8700472454, 8672434823, 8643889684, 8614833899,
  8585264287, 8555177621, 8524564727, 8493428192, 8461764647, 8429570676, 8396842811, 8363577532, 8329765078, 8295408021,
  8260502679, 8225045327, 8189032157, 8152452847, 8115309956, 8077599520, 8039317483, 8000459737, 7961022107, 7921000350,
  7880390149, 7839180190, 7797372947, 7754963881, 7711948373, 7668321723, 7624079150, 7579303560, 7534063331, 7488177124,
  7441654552, 7394475336, 7346633976, 7298140259, 7248973097, 7199126696, 7148690174, 7097562337, 7045737006, 6993207903,
  6939968592, 6886012517, 6831333000, 6775940339, 6719810372, 6662935977, 6605309838, 6546942509, 6487808311, 6427899454,
  6367226646, 6305762948, 6243557554, 6180563605, 6116752846, 6052116271, 5986644602, 5920328343, 5853178604, 5785164474,
  5716275671, 5646501655, 5575831545, 5504276653, 5431802964, 5358398623, 5284051441, 5208783160, 5132564630, 5055330468,
  4977121222, 4897910420, 4817660947, 4736398662, 4654063405, 4570690600, 4486205851, 4400630360, 4313935335, 4226099954,
  4137108306, 4046936118, 3955557913, 3862954793, 3769103124, 3673978407, 3577556917, 3479806343, 3380722648, 3280250503,
  3178358078, 3075011814, 2970175978, 2863812375, 2755881226, 2646338975, 2535140197, 2422235553, 2307583597, 2191112465,
  2072760358, 1952460249, 1830138615, 1705714767, 1579100279, 1450196591, 1318898141, 1185073835, 1048582709, 909262659,
  766924101, 621344513, 472252235, 319315488, 162113807, 0]

private def eVec130 : List Nat :=
[0, 18411190, 36652954, 54724737, 72626007, 90356248, 107914963, 125301671, 142515911, 159557237,
  176425223, 193119455, 209639541, 225985102, 242155777, 258151218, 273971095, 289615094, 305082915, 320374273,
  335488898, 350426535, 365186942, 379769894, 394175177, 408402592, 422451954, 436323091, 450015843, 463530066,
  476865625, 490022401, 503000285, 515799182, 528419007, 540859689, 553121168, 565203395, 577106333, 588829956,
  600374248, 611739205, 622924834, 633931152, 644758185, 655405972, 665874560, 676164006, 686274377, 696205751,
  705958212, 715531857, 724926790, 734143124, 743180982, 752040495, 760721801, 769225050, 777551610, 785702841,
  793680091, 801484700, 809117994, 816581292, 823875901, 831003119, 837964233, 844760522, 851393253, 857863684,
  864173064, 870322631, 876313616, 882147237, 887824706, 893347223, 898715980, 903932160, 908996938, 913911476,
  918676932, 923294452, 927765174, 932090227, 936270731, 940307799, 944202534, 947956031, 951569376, 955043647,
  958379914, 961579239, 964642675, 967571268, 970366054, 973028063, 975558317, 977957828, 980227603, 982368639,
  984381927, 986268449, 988029181, 989665090, 991177137, 992566273, 993833446, 994979592, 996005643, 996912522,
  997701147, 998372427, 998927264, 999366554, 999691187, 999902044, 1000000000, 999985924, 999860677, 999625115,
  999280087, 998826434, 998264991, 997596589, 996822050, 995942190, 994957819, 993869742, 992678756, 991385652,
  989991217, 988496229, 986901463, 985207685, 983415658, 981526137, 979539872, 977457607, 975280081, 973008026,
  970642170, 968183234, 965631934, 962988981, 960255080, 957430930, 954517225, 951514655, 948423903, 945245647,
  941980560, 938629311, 935192562, 931670971, 928065190, 924375867, 920603645, 916749162, 912813049, 908795936,
  904698444, 900521194, 896264797, 891929863, 887516996, 883026795, 878459855, 873816768, 869098117, 864304485,
  859436449, 854494580, 849479447, 844391613, 839231637, 834000075, 828697477, 823324390, 817881355, 812368911,
  806787591, 801137927, 795420442, 789635659, 783784096, 777866267, 771882681, 765899095, 759915509, 753931923,
  747948337, 741964751, 735981165, 729997579, 724013993, 718030407, 712046821, 706063235, 700079649, 694096063,
  688112477, 682128891, 676145305, 670161719, 664178133, 658194547, 652210961, 646227375, 640243789, 634260203,
  628276617, 622293031, 616309445, 610325859, 604342273, 598358687, 592375101, 586391515, 580407929, 574424343,
  568440757, 562457171, 556473585, 550489999, 544506413, 538522827, 532539241, 526555655, 520572069, 514588482,
  508604895, 502621308, 496637721, 490654134, 484670547, 478686960, 472703373, 466719786, 460736199, 454752612,
  448769025, 442785438, 436801851, 430818264, 424834677, 418851090, 412867503, 406883916, 400900329, 394916742,
  388933155, 382949568, 376965981, 370982394, 364998807, 359015220, 353031633, 347048046, 341064459, 335080872,
  329097285, 323113698, 317130111, 311146524, 305162937, 299179350, 293195763, 287212176, 281228589, 275245002,
  269261415, 263277828, 257294241, 251310654, 245327067, 239343480, 233359893, 227376306, 221392719, 215409132,
  209425545, 203441958, 197458371, 191474784, 185491197, 179507610, 173524023, 167540436, 161556849, 155573262,
  149589675, 143606088, 137622501, 131638914, 125655327, 119671740, 113688153, 107704566, 101720979, 95737392,
  89753805, 83770218, 77786631, 71803044, 65819457, 59835870, 53852283, 47868696, 41885109, 35901522,
  29917935, 23934348, 17950761, 11967174, 5983587, 0]

private def u130 : List Nat :=
[0, 114804283, 228894557, 342270886, 454933321, 566881902, 678116657, 788637600, 898444732, 1007538041,
  1115917502, 1223583071, 1330534691, 1436772287, 1542295768, 1647105026, 1751199932, 1854580342, 1957246089, 2059196987,
  2160432829, 2260953386, 2360758407, 2459847616, 2558220713, 2655877372, 2752817241, 2849039940, 2944545062, 3039332168,
  3133400791, 3226750430, 3319380551, 3411290585, 3502479926, 3592947930, 3682693911, 3771717143, 3860016855, 3947592229,
  4034442400, 4120566451, 4205963411, 4290632252, 4374571885, 4457781155, 4540258841, 4622003646, 4703014196, 4783289032,
  4862826602, 4941625255, 5019683230, 5096998646, 5173569486, 5249393580, 5324468584, 5398791944, 5472365782, 5545192266,
  5617273444, 5688611203, 5759207475, 5829064156, 5898183825, 5966567700, 6034217608, 6101135338, 6167322642, 6232781235,
  6297512795, 6361518961, 6424801336, 6487361440, 6549200800, 6610320907, 6670723213, 6730409134, 6789380045, 6847637238,
  6905182014, 6962015635, 7018139326, 7073554271, 7128261568, 7182262325, 7235557612, 7288148458, 7340035853, 7391220748,
  7441704053, 7491486639, 7540569282, 7588952772, 7636637858, 7683625247, 7729915605, 7775509556, 7820408357, 7864613780,
  7908126191, 7950946025, 7993073559, 8034509024, 8075252726, 8115304806, 8154665360, 8193335167, 8231314223, 8268602476,
  8305199826, 8341106125, 8376321175, 8410844728, 8444676618, 8477816494, 8510263952, 8542018536, 8573079875, 8603447402,
  8633120495, 8662098620, 8690381038, 8717967396, 8744856983, 8771048875, 8796542086, 8821335567, 8845428204, 8868818977,
  8891506635, 8913489859, 8934767258, 8955337368, 8975198825, 8994350011, 9012789232, 9030514711, 9047524853, 9063817852,
  9079391411, 9094243564, 9108372156, 9121774763, 9134449178, 9146392750, 9157603119, 9168077371, 9177812779, 9186806415,
  9195055212, 9202556006, 9209305469, 9215300104, 9220536294, 9225010270, 9228718102, 9231655709, 9233818791, 9235203052,
  9235803802, 9235616143, 9234634956, 9232854888, 9230270331, 9226875415, 9222663981, 9217629568, 9211765384, 9205064371,
  9197518972, 9189121214, 9179862669, 9169734408, 9158726950, 9146830207, 9134033411, 9120325063, 9105692746, 9090123054,
  9073601436, 9056111996, 9037637247, 9018157747, 8997651653, 8976094055, 8953455255, 8930340807, 8906758633, 8882695354,
  8858131985, 8833076469, 8807525924, 8781571046, 8755037534, 8728005674, 8700472455, 8672434824, 8643889685, 8614833900,
  8585264288, 8555177622, 8524564728, 8493428193, 8461764648, 8429570677, 8396842812, 8363577533, 8329765079, 8295408022,
  8260502680, 8225045328, 8189032158, 8152452848, 8115309957, 8077599521, 8039317484, 8000459738, 7961022108, 7921000351,
  7880390150, 7839180191, 7797372948, 7754963882, 7711948374, 7668321724, 7624079151, 7579303561, 7534063332, 7488177125,
  7441654553, 7394475337, 7346633977, 7298140260, 7248973098, 7199126697, 7148690175, 7097562338, 7045737007, 6993207904,
  6939968593, 6886012518, 6831333001, 6775940340, 6719810373, 6662935978, 6605309839, 6546942510, 6487808312, 6427899455,
  6367226647, 6305762949, 6243557555, 6180563606, 6116752847, 6052116272, 5986644603, 5920328344, 5853178605, 5785164475,
  5716275672, 5646501656, 5575831546, 5504276654, 5431802965, 5358398624, 5284051442, 5208783161, 5132564631, 5055330469,
  4977121223, 4897910421, 4817660948, 4736398663, 4654063406, 4570690601, 4486205852, 4400630361, 4313935336, 4226099955,
  4137108307, 4046936119, 3955557914, 3862954794, 3769103125, 3673978408, 3577556918, 3479806344, 3380722649, 3280250504,
  3178358079, 3075011815, 2970175979, 2863812376, 2755881227, 2646338976, 2535140198, 2422235554, 2307583598, 2191112466,
  2072760359, 1952460250, 1830138616, 1705714768, 1579100280, 1450196592, 1318898142, 1185073836, 1048582710, 909262660,
  766924102, 621344514, 472252236, 319315489, 162113808, 0]

private def c172_out : List Nat :=
[0, 95192441, 189798234, 283818154, 377252987, 470103556, 562370610, 654054878, 745157071, 835677882,
  925617985, 1014978065, 1103758787, 1191960769, 1279584608, 1366630914, 1453100278, 1538993333, 1624310630, 1709052607,
  1793219746, 1876812508, 1959831881, 2042277831, 2124150794, 2205451183, 2286179393, 2366335797, 2445920750, 2524934583,
  2603377609, 2681250086, 2758552283, 2835284450, 2911446815, 2987039584, 3062062943, 3136517018, 3210401950, 3283717858,
  3356464839, 3428642967, 3500252255, 3571292731, 3641764400, 3711667243, 3781001218, 3849766258, 3917962272, 3985589145,
  4052646696, 4119134759, 4185053145, 4250401636, 4315179990, 4379387939, 4443025696, 4506093873, 4568592022, 4630519755,
  4691876568, 4752661927, 4812875359, 4872516271, 4931584039, 4990078561, 5047999148, 5105345078, 5162115597, 5218309918,
  5273927221, 5328966651, 5383427418, 5437308596, 5490609224, 5543328302, 5595464899, 5647017939, 5697986307, 5748368957,
  5798164693, 5847372611, 5895991539, 5944020149, 5991457068, 6038300876, 6084550108, 6130203369, 6175259095, 6219715670,
  6263571427, 6306824644, 6349473676, 6391516688, 6432951788, 6473777024, 6513990582, 6553590487, 6592574398, 6630940221,
  6668685721, 6705808460, 6742306165, 6778176225, 6813416251, 6848023435, 6881995109, 6915328452, 6948020538, 6980068366,
  7011468811, 7042218618, 7072314441, 7101752815, 7130530152, 7158642749, 7186086734, 7212858235, 7238953080, 7264366936,
  7289095300, 7313133486, 7336476614, 7359119600, 7381057135, 7402283678, 7422793432, 7442580391, 7461638166, 7479960045,
  7497538964, 7514367472, 7530437690, 7545741270, 7560269337, 7574012452, 7586960466, 7599102465, 7610426652, 7620920191,
  7630569019, 7639357561, 7647268384, 7654281670, 7660373579, 7666081123, 7671402598, 7676336272, 7680880405, 7685094836,
  7689006810, 7692521907, 7695638324, 7698349972, 7700659277, 7702564379, 7704063397, 7705154432, 7705831175, 7706096078,
  7705947181, 7705382501, 7704400037, 7702993244, 7701155491, 7698893822, 7696215363, 7693099502, 7689539381, 7685551548,
  7681129110, 7676274607, 7671009729, 7665298700, 7659134376, 7652519249, 7645460746, 7637946662, 7629974567, 7621541992,
  7612646461, 7603285453, 7593461522, 7583172120, 7572409493, 7561170985, 7549459184, 7537271401, 7524615557, 7511478269,
  7497840551, 7483710341, 7469084756, 7454054488, 7438445234, 7422337277, 7405727603, 7388613155, 7370990836, 7352857504,
  7334209974, 7315045017, 7295353454, 7275137869, 7254394891, 7233121100, 7211313024, 7188967140, 7166073683, 7142635221,
  7118648069, 7094108498, 7069012696, 7043350336, 7017123974, 6990329642, 6962963279, 6935020773, 6906497944, 6877390545,
  6847694255, 6817397754, 6786503511, 6755006983, 6722903547, 6690188497, 6656857046, 6622992095, 6588662017, 6553685467,
  6518072053, 6481801489, 6444868269, 6407282174, 6369022110, 6330082277, 6290551785, 6250329435, 6209409039, 6167784314,
  6125448815, 6082395979, 6038619120, 5994128529, 5948900034, 5902926506, 5856200620, 5808732922, 5760497723, 5711487223,
  5661712120, 5611145467, 5559836447, 5507738189, 5454822428, 5401080146, 5346502054, 5291078644, 5234821013, 5177698236,
  5119700019, 5060815808, 5001034707, 4940368013, 4878781696, 4816263884, 4752802372, 4688418884, 4623084251, 4556733072,
  4489405875, 4421076166, 4351706810, 4281323643, 4209866480, 4137370721, 4063761944, 3989061323, 3913240038, 3836277234,
  3758156970, 3678854938, 3598345625, 3516610095, 3433624673, 3349364816, 3263806754, 3176918126, 3088694843, 2999081517,
  2908046258, 2815555442, 2721573263, 2626061449, 2528980135, 2430285673, 2329932535, 2227871269, 2124060303, 2018427634,
  1910911304, 1801444107, 1689952315, 1576355004, 1460563471, 1342478831, 1221995132, 1098980803, 973294281, 844772696,
  713225440, 578428559, 440108245, 297929137, 151463607, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 315 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 185 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 53360850 53774500 1000000 tailC_130_1024 185 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 105457650236 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    105457650236 * 413650 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 315, (runPrimalTours 315 130 1024 40 (gsInitList180 315)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 315) (b := 130) (epsP := 1024) (s_sub_b := 185) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 53360850) (bp := 53774500) (p := 413650) (q := 1000000)
    (D := 1000000000) (A := 105457650236) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 315 172 44000 11 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 143) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 315 W14_D_FIN W14_EPS_172 (runCone 315 w14OuterCone c172_out) = 95192440 := by
  change gsClosingVal 315 172 44000 c172_out = 95192440
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 95192440 D24 (17063791 * 17063791) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 315 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 315 315 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 315 315 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 315, (gsSchedUQ24_180 315 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 315 w14OuterStages = (runPrimalTours 315 172 W14_EPS_172 11 (runPrimalTours 315 130 W14_EPS_PRE 40 (gsInitList180 315))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 315 w14OuterStages = (runPrimalTours 315 172 44000 11 (runPrimalTours 315 130 1024 40 (gsInitList180 315))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 11 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 315 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 315) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 315) (le_refl 315)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 315) (le_refl 315)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 95192440 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 315 W14_D_FIN W14_EPS_172
            (runCone 315 w14OuterCone (gsSchedUQ24_180 315 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 315 W14_D_FIN W14_EPS_172 (runCone 315 w14OuterCone c172_out) := hmono_n
      _ = 95192440 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((95192440 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((17063791 * 17063791 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
