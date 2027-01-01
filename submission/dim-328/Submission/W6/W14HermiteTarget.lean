import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 328` Hermite Multiplier (`gamma = 19095769 / 1000000 = 19.095769`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x12` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `98967120` (`gamma_exact = 19.095449 <= 19.095769`).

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
def W14_GAMMA_NUM : Nat := 19095769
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
[0, 825965376, 1646878976, 2462740800, 3273550848, 4079309120, 4880015616, 5675670336, 6466273280, 7251824448,
  8032323840, 8807771456, 9578167296, 10343511360, 11103803648, 11859044160, 12609232896, 13354369856, 14094455040, 14829488448,
  15559470080, 16284399936, 17004278016, 17719104320, 18428878848, 19133601600, 19833272576, 20527891776, 21217459200, 21901974848,
  22581438720, 23255850816, 23925211136, 24589519680, 25248776448, 25902981440, 26552134656, 27196236096, 27835285760, 28469283648,
  29098229760, 29722124096, 30340966656, 30954757440, 31563496448, 32167183680, 32765819136, 33359402816, 33947934720, 34531414848,
  35109843200, 35683219776, 36251544576, 36814817600, 37373038848, 37926208320, 38474326016, 39017391936, 39555406080, 40088368448,
  40616279040, 41139137856, 41656944896, 42169700160, 42677403648, 43180055360, 43677655296, 44170203456, 44657699840, 45140144448,
  45617537280, 46089878336, 46557167616, 47019405120, 47476590848, 47928724800, 48375806976, 48817837376, 49254816000, 49686742848,
  50113617920, 50535441216, 50952212736, 51363932480, 51770600448, 52172216640, 52568781056, 52960293696, 53346754560, 53728163648,
  54104520960, 54475826496, 54842080256, 55203282240, 55559432448, 55910530880, 56256577536, 56597572416, 56933515520, 57264406848,
  57590246400, 57911034176, 58226770176, 58537454400, 58843086848, 59143667520, 59439196416, 59729673536, 60015098880, 60295472448,
  60570794240, 60841064256, 61106282496, 61366448960, 61621563648, 61871626560, 62116637696, 62356597056, 62591504640, 62821360448,
  63046164480, 63265916736, 63480617216, 63690265920, 63894862848, 64094408000, 64288901376, 64478342976, 64662732800, 64842070848,
  65016357120, 65185591616, 65349774336, 65508905280, 65662984448, 65812011840, 65955987456, 66094911296, 66228783360, 66357603648,
  66481372160, 66600088896, 66713753856, 66822367040, 66925928448, 67024438080, 67117895936, 67206302016, 67289656320, 67367958848,
  67441209600, 67509408576, 67572555776, 67630651200, 67683694848, 67731686720, 67774626816, 67812515136, 67845351680, 67873136448,
  67895869440, 67913550656, 67926180096, 67933757760, 67936283648, 67933757760, 67926180096, 67913550656, 67895869440, 67873136448,
  67845351680, 67812515136, 67774626816, 67731686720, 67683694848, 67630651200, 67572555776, 67509408576, 67441209600, 67367958848,
  67289656320, 67206302016, 67117895936, 67024438080, 66925928448, 66822367040, 66713753856, 66600088896, 66481372160, 66357603648,
  66228783360, 66094911296, 65955987456, 65812011840, 65662984448, 65508905280, 65349774336, 65185591616, 65016357120, 64842070848,
  64662732800, 64478342976, 64288901376, 64094408000, 63894862848, 63690265920, 63480617216, 63265916736, 63046164480, 62821360448,
  62591504640, 62356597056, 62116637696, 61871626560, 61621563648, 61366448960, 61106282496, 60841064256, 60570794240, 60295472448,
  60015098880, 59729673536, 59439196416, 59143667520, 58843086848, 58537454400, 58226770176, 57911034176, 57590246400, 57264406848,
  56933515520, 56597572416, 56256577536, 55910530880, 55559432448, 55203282240, 54842080256, 54475826496, 54104520960, 53728163648,
  53346754560, 52960293696, 52568781056, 52172216640, 51770600448, 51363932480, 50952212736, 50535441216, 50113617920, 49686742848,
  49254816000, 48817837376, 48375806976, 47928724800, 47476590848, 47019405120, 46557167616, 46089878336, 45617537280, 45140144448,
  44657699840, 44170203456, 43677655296, 43180055360, 42677403648, 42169700160, 41656944896, 41139137856, 40616279040, 40088368448,
  39555406080, 39017391936, 38474326016, 37926208320, 37373038848, 36814817600, 36251544576, 35683219776, 35109843200, 34531414848,
  33947934720, 33359402816, 32765819136, 32167183680, 31563496448, 30954757440, 30340966656, 29722124096, 29098229760, 28469283648,
  27835285760, 27196236096, 26552134656, 25902981440, 25248776448, 24589519680, 23925211136, 23255850816, 22581438720, 21901974848,
  21217459200, 20527891776, 19833272576, 19133601600, 18428878848, 17719104320, 17004278016, 16284399936, 15559470080, 14829488448,
  14094455040, 13354369856, 12609232896, 11859044160, 11103803648, 10343511360, 9578167296, 8807771456, 8032323840, 7251824448,
  6466273280, 5675670336, 4880015616, 4079309120, 3273550848, 2462740800, 1646878976, 825965376, 0]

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
[0, 119348100, 237980545, 355897503, 473099136, 589585600, 705357045, 820413617, 934755455, 1048382691,
  1161295447, 1273493836, 1384977962, 1495747921, 1605803797, 1715145665, 1823773588, 1931687617, 2038887792, 2145374141,
  2251146678, 2356205404, 2460550307, 2564181362, 2667098525, 2769301739, 2870790929, 2971566004, 3071626855, 3170973355,
  3269605359, 3367522700, 3464725192, 3561212628, 3656984779, 3752041394, 3846382197, 3940006888, 4032915141, 4125106604,
  4216580897, 4307337613, 4397376313, 4486696530, 4575297763, 4663179478, 4750341106, 4836782041, 4922501639, 5007499214,
  5091774040, 5175325345, 5258152313, 5340254078, 5421629723, 5502278277, 5582198712, 5661389938, 5739850802, 5817580081,
  5894576480, 5970838624, 6046365053, 6121154217, 6195204464, 6268514033, 6341081043, 6412903477, 6483979165, 6554305763,
  6623880716, 6692706148, 6760784226, 6828116998, 6894706350, 6960554216, 7025662491, 7090033754, 7153669223, 7216570725,
  7278740049, 7340178947, 7400889134, 7460872287, 7520130047, 7578664016, 7636475713, 7693566667, 7749938368, 7805592268,
  7860529782, 7914752287, 7968261074, 8021057444, 8073142659, 8124517943, 8175184482, 8225143373, 8274395724, 8322942605,
  8370785045, 8417924034, 8464360523, 8510095422, 8555129602, 8599463839, 8643098923, 8686035603, 8728274586, 8769816538,
  8810662083, 8850812478, 8890269495, 8929033500, 8967104928, 9004484056, 9041171115, 9077166411, 9112470085, 9147082232,
  9181003633, 9214234283, 9246774130, 9278623074, 9309780967, 9340247611, 9370022758, 9399106242, 9427497712, 9455196764,
  9482202942, 9508515875, 9534134996, 9559059683, 9583289402, 9606823414, 9629661366, 9651802547, 9673246033, 9693990838,
  9714035913, 9733380144, 9752022511, 9769961763, 9787196581, 9803725574, 9819547278, 9834660328, 9849063108, 9862753923,
  9875730996, 9887992732, 9899537325, 9910362478, 9920466225, 9929846411, 9938500612, 9946426621, 9953621786, 9960083749,
  9965809595, 9970796597, 9975041827, 9978542218, 9981294605, 9983295662, 9984541891, 9985029675, 9984755245, 9983714671,
  9981903872, 9979318548, 9975954403, 9971806747, 9966870682, 9961141089, 9954612614, 9947279651, 9939136329, 9930176489,
  9920393670, 9909781080, 9898331661, 9886037856, 9872891692, 9858884741, 9844008074, 9828252210, 9811607061, 9794061858,
  9775605104, 9756224381, 9735906283, 9714636259, 9692398412, 9669175257, 9644947351, 9619692851, 9593386847, 9565999641,
  9538136787, 9509806207, 9480994522, 9451682747, 9421878825, 9391579874, 9360876590, 9329594672, 9297814406, 9265532781,
  9232746743, 9199453198, 9165649007, 9131330989, 9096495917, 9061134617, 9025249675, 8988837724, 8951895346, 8914419075,
  8876405390, 8837844530, 8798739067, 8759085319, 8718879561, 8678117985, 8636790269, 8594898972, 8552440130, 8509409687,
  8465803535, 8421617499, 8376847336, 8331488729, 8285530364, 8238974714, 8191817242, 8144053328, 8095678272, 8046687293,
  7997163297, 7947174662, 7896540049, 7845269071, 7793341449, 7740751683, 7687509560, 7633593992, 7578999185, 7523814257,
  7467938014, 7411364276, 7354086767, 7296099050, 7237394569, 7177966646, 7117825579, 7056947206, 6995324405, 6932949860,
  6869834125, 6805951521, 6741294257, 6675873042, 6609660938, 6542707138, 6474964783, 6406405618, 6337020637, 6266800562,
  6195735897, 6123837752, 6051075215, 5977438006, 5902915583, 5827497067, 5751193769, 5673971674, 5595818927, 5516723339,
  5436706652, 5355739716, 5273757148, 5190799496, 5106840288, 5021842408, 4935831717, 4848748054, 4760626843, 4671393688,
  4581069791, 4489626360, 4397042572, 4303302518, 4208381924, 4112255313, 4014903787, 3916303712, 3816430589, 3715260692,
  3612761712, 3508929611, 3403709059, 3297068228, 3188973558, 3079389316, 2968277307, 2855597752, 2741307095, 2625359911,
  2507706861, 2388306499, 2267086961, 2143986448, 2018937933, 1891867893, 1762695639, 1631332745, 1497680651, 1361633795,
  1223061083, 1081821551, 937753095, 790666131, 640338137, 486497453, 328812300, 166862213, 0]

private def eVec130 : List Nat :=
[0, 17270436, 34394300, 51371073, 68200253, 84881354, 101413907, 117797457, 134031568, 150115816,
  166049796, 181833115, 197465396, 212946278, 228275412, 243452466, 258477120, 273349069, 288068021, 302633699,
  317045836, 331304183, 345408500, 359358561, 373154154, 386795076, 400281140, 413612170, 426787999, 439808476,
  452673459, 465382817, 477936432, 490334197, 502576013, 514661795, 526591468, 538364965, 549982231, 561443223,
  572747904, 583896250, 594888244, 605723881, 616403164, 626926105, 637292726, 647503058, 657557138, 667455016,
  677196748, 686782397, 696212038, 705485751, 714603626, 723565759, 732372255, 741023225, 749518791, 757859079,
  766044223, 774074365, 781949653, 789670243, 797236296, 804647982, 811905475, 819008958, 825958619, 832754652,
  839397257, 845887614, 852226895, 858416263, 864456869, 870349858, 876096366, 881697520, 887154438, 892468229,
  897639994, 902670826, 907561809, 912314018, 916928521, 921406378, 925748639, 929956348, 934030539, 937972240,
  941782470, 945462240, 949012553, 952434406, 955728786, 958896674, 961939044, 964856860, 967651082, 970322658,
  972872534, 975301645, 977610919, 979801280, 981873641, 983828911, 985667989, 987391771, 989001142, 990496983,
  991880166, 993151560, 994312023, 995362409, 996303565, 997136330, 997861539, 998480019, 998992592, 999400070,
  999703264, 999902976, 1000000000, 999995128, 999889142, 999682822, 999376938, 998972257, 998469538, 997869535,
  997172998, 996380668, 995493282, 994511573, 993436264, 992268076, 991007724, 989655917, 988213357, 986680744,
  985058769, 983348121, 981549481, 979663527, 977690929, 975632355, 973488465, 971259917, 968947360, 966551442,
  964072804, 961512082, 958869907, 956146906, 953343701, 950460908, 947499140, 944459005, 941341105, 938146038,
  934874398, 931526774, 928103751, 924605908, 921033821, 917388061, 913669195, 909877786, 906014390, 902079563,
  898073853, 893997805, 889851962, 885636859, 881353029, 877001002, 872581301, 868094447, 863540957, 858921344,
  854236115, 849485777, 844670829, 839791768, 834849088, 829843279, 824774825, 819644209, 814451909, 809198399,
  803884150, 798509629, 793075301, 787581624, 782029056, 776418050, 770749055, 765022517, 759238879, 753398580,
  747558281, 741717982, 735877683, 730037384, 724197085, 718356786, 712516487, 706676188, 700835889, 694995590,
  689155291, 683314992, 677474693, 671634394, 665794095, 659953796, 654113497, 648273198, 642432899, 636592600,
  630752301, 624912002, 619071703, 613231404, 607391105, 601550806, 595710507, 589870208, 584029909, 578189610,
  572349311, 566509012, 560668713, 554828414, 548988115, 543147816, 537307517, 531467218, 525626919, 519786620,
  513946321, 508106022, 502265723, 496425424, 490585125, 484744826, 478904527, 473064228, 467223929, 461383630,
  455543331, 449703032, 443862733, 438022434, 432182135, 426341836, 420501537, 414661238, 408820939, 402980640,
  397140341, 391300042, 385459743, 379619444, 373779145, 367938846, 362098547, 356258248, 350417949, 344577650,
  338737351, 332897052, 327056753, 321216454, 315376155, 309535856, 303695557, 297855258, 292014959, 286174660,
  280334361, 274494062, 268653763, 262813464, 256973165, 251132866, 245292567, 239452268, 233611969, 227771670,
  221931371, 216091072, 210250773, 204410474, 198570175, 192729876, 186889577, 181049278, 175208979, 169368680,
  163528381, 157688082, 151847783, 146007484, 140167185, 134326886, 128486587, 122646288, 116805989, 110965690,
  105125391, 99285092, 93444793, 87604494, 81764195, 75923896, 70083597, 64243298, 58402999, 52562700,
  46722400, 40882100, 35041800, 29201500, 23361200, 17520900, 11680600, 5840300, 0]

private def u130 : List Nat :=
[0, 119348101, 237980546, 355897504, 473099137, 589585601, 705357046, 820413618, 934755456, 1048382692,
  1161295448, 1273493837, 1384977963, 1495747922, 1605803798, 1715145666, 1823773589, 1931687618, 2038887793, 2145374142,
  2251146679, 2356205405, 2460550308, 2564181363, 2667098526, 2769301740, 2870790930, 2971566005, 3071626856, 3170973356,
  3269605360, 3367522701, 3464725193, 3561212629, 3656984780, 3752041395, 3846382198, 3940006889, 4032915142, 4125106605,
  4216580898, 4307337614, 4397376314, 4486696531, 4575297764, 4663179479, 4750341107, 4836782042, 4922501640, 5007499215,
  5091774041, 5175325346, 5258152314, 5340254079, 5421629724, 5502278278, 5582198713, 5661389939, 5739850803, 5817580082,
  5894576481, 5970838625, 6046365054, 6121154218, 6195204465, 6268514034, 6341081044, 6412903478, 6483979166, 6554305764,
  6623880717, 6692706149, 6760784227, 6828116999, 6894706351, 6960554217, 7025662492, 7090033755, 7153669224, 7216570726,
  7278740050, 7340178948, 7400889135, 7460872288, 7520130048, 7578664017, 7636475714, 7693566668, 7749938369, 7805592269,
  7860529783, 7914752288, 7968261075, 8021057445, 8073142660, 8124517944, 8175184483, 8225143374, 8274395725, 8322942606,
  8370785046, 8417924035, 8464360524, 8510095423, 8555129603, 8599463840, 8643098924, 8686035604, 8728274587, 8769816539,
  8810662084, 8850812479, 8890269496, 8929033501, 8967104929, 9004484057, 9041171116, 9077166412, 9112470086, 9147082233,
  9181003634, 9214234284, 9246774131, 9278623075, 9309780968, 9340247612, 9370022759, 9399106243, 9427497713, 9455196765,
  9482202943, 9508515876, 9534134997, 9559059684, 9583289403, 9606823415, 9629661367, 9651802548, 9673246034, 9693990839,
  9714035914, 9733380145, 9752022512, 9769961764, 9787196582, 9803725575, 9819547279, 9834660329, 9849063109, 9862753924,
  9875730997, 9887992733, 9899537326, 9910362479, 9920466226, 9929846412, 9938500613, 9946426622, 9953621787, 9960083750,
  9965809596, 9970796598, 9975041828, 9978542219, 9981294606, 9983295663, 9984541892, 9985029676, 9984755246, 9983714672,
  9981903873, 9979318549, 9975954404, 9971806748, 9966870683, 9961141090, 9954612615, 9947279652, 9939136330, 9930176490,
  9920393671, 9909781081, 9898331662, 9886037857, 9872891693, 9858884742, 9844008075, 9828252211, 9811607062, 9794061859,
  9775605105, 9756224382, 9735906284, 9714636260, 9692398413, 9669175258, 9644947352, 9619692852, 9593386848, 9565999642,
  9538136788, 9509806208, 9480994523, 9451682748, 9421878826, 9391579875, 9360876591, 9329594673, 9297814407, 9265532782,
  9232746744, 9199453199, 9165649008, 9131330990, 9096495918, 9061134618, 9025249676, 8988837725, 8951895347, 8914419076,
  8876405391, 8837844531, 8798739068, 8759085320, 8718879562, 8678117986, 8636790270, 8594898973, 8552440131, 8509409688,
  8465803536, 8421617500, 8376847337, 8331488730, 8285530365, 8238974715, 8191817243, 8144053329, 8095678273, 8046687294,
  7997163298, 7947174663, 7896540050, 7845269072, 7793341450, 7740751684, 7687509561, 7633593993, 7578999186, 7523814258,
  7467938015, 7411364277, 7354086768, 7296099051, 7237394570, 7177966647, 7117825580, 7056947207, 6995324406, 6932949861,
  6869834126, 6805951522, 6741294258, 6675873043, 6609660939, 6542707139, 6474964784, 6406405619, 6337020638, 6266800563,
  6195735898, 6123837753, 6051075216, 5977438007, 5902915584, 5827497068, 5751193770, 5673971675, 5595818928, 5516723340,
  5436706653, 5355739717, 5273757149, 5190799497, 5106840289, 5021842409, 4935831718, 4848748055, 4760626844, 4671393689,
  4581069792, 4489626361, 4397042573, 4303302519, 4208381925, 4112255314, 4014903788, 3916303713, 3816430590, 3715260693,
  3612761713, 3508929612, 3403709060, 3297068229, 3188973559, 3079389317, 2968277308, 2855597753, 2741307096, 2625359912,
  2507706862, 2388306500, 2267086962, 2143986449, 2018937934, 1891867894, 1762695640, 1631332746, 1497680652, 1361633796,
  1223061084, 1081821552, 937753096, 790666132, 640338138, 486497454, 328812301, 166862214, 0]

private def c172_out : List Nat :=
[0, 98967121, 197335097, 295104994, 392277861, 488854701, 584836474, 680224175, 775018835, 869221359,
  962832606, 1055853528, 1148285030, 1240128026, 1331383553, 1422052432, 1512135438, 1601633356, 1690547011, 1778877150,
  1866624504, 1953789783, 2040373680, 2126376868, 2211800033, 2296643841, 2380908908, 2464595833, 2547705225, 2630237675,
  2712193815, 2793574197, 2874379260, 2954609484, 3034265332, 3113347790, 3191856826, 3269792874, 3347156349, 3423947644,
  3500167134, 3575815172, 3650892091, 3725398203, 3799333765, 3872699048, 3945494301, 4017719751, 4089375606, 4160462050,
  4230979210, 4300927228, 4370306222, 4439116289, 4507357502, 4575029875, 4642133436, 4708668190, 4774634118, 4840031178,
  4904859303, 4969118402, 5032808360, 5095928996, 5158480145, 5220461616, 5281873193, 5342714633, 5402985667, 5462686510,
  5521817772, 5580379007, 5638369826, 5695789724, 5752638169, 5808914687, 5864618684, 5919749538, 5974307146, 6028290819,
  6081699835, 6134533440, 6186790847, 6238471236, 6289573752, 6340097605, 6390041869, 6439405582, 6488187746, 6536387429,
  6584003555, 6631035009, 6677480745, 6723339566, 6768610569, 6813292583, 6857384279, 6900884284, 6943791178, 6986103495,
  7027819842, 7068938654, 7109458315, 7149377157, 7188693460, 7227405577, 7265511675, 7303009861, 7339898183, 7376174826,
  7411837817, 7446884813, 7481313721, 7515122307, 7548308132, 7580868922, 7612802068, 7644105180, 7674775450, 7704810210,
  7734206638, 7762961810, 7791072724, 7818536255, 7845349148, 7871508056, 7897009515, 7921849938, 7946025620, 7969532691,
  7992367277, 8014525207, 8036002148, 8056793597, 8076894869, 8096301082, 8115007153, 8133007774, 8150297403, 8166870242,
  8182720286, 8197841146, 8212226110, 8225868115, 8238759709, 8250893013, 8262259679, 8272850832, 8282657033, 8291668132,
  8299873217, 8307260490, 8313817115, 8319529028, 8324380656, 8328354565, 8331430937, 8333585932, 8335356562, 8336741122,
  8337737881, 8338345099, 8338622615, 8338597675, 8338175858, 8337355361, 8336130095, 8334502485, 8332470672, 8330032776,
  8327186896, 8323926725, 8320254714, 8316168902, 8311667308, 8306747930, 8301404222, 8295629555, 8289430971, 8282815597,
  8275762822, 8268265787, 8260341039, 8251981687, 8243190270, 8233988478, 8224340534, 8214239295, 8203687253, 8192691835,
  8181240836, 8169331827, 8156962338, 8144129892, 8130831969, 8117071124, 8102844808, 8088145267, 8072969845, 8057321129,
  8041196432, 8024603673, 8007529471, 7989954838, 7971887714, 7953325214, 7934358032, 7914811864, 7894766993, 7874220405,
  7853169043, 7831609809, 7809539563, 7786955119, 7763853247, 7740224770, 7716072271, 7691392379, 7666181673, 7640436683,
  7614153885, 7587323514, 7559948138, 7532024072, 7503547587, 7474514870, 7444915596, 7414752320, 7384021073, 7352717796,
  7320838376, 7288378633, 7255334319, 7221701114, 7187467699, 7152636542, 7117203100, 7081162749, 7044510784, 7007242418,
  6969440553, 6931173560, 6892260096, 6852709767, 6812502289, 6771632155, 6730109146, 6687912168, 6645035421, 6601568015,
  6557408750, 6512551440, 6466989800, 6420717386, 6373727635, 6326013862, 6277586356, 6228420947, 6178510505, 6127847705,
  6076443092, 6024270978, 5971323563, 5917611546, 5863107979, 5807862044, 5751826872, 5694974196, 5637295000, 5578779994,
  5519419669, 5459225123, 5398165432, 5336230301, 5273409175, 5209691160, 5145087552, 5079564321, 5013109595, 4945711169,
  4877390766, 4808119219, 4737831126, 4666567015, 4594300392, 4520994121, 4446674039, 4371279962, 4294847289, 4217301598,
  4138664063, 4058905863, 3978006145, 3895948967, 3812710021, 3728263793, 3642591349, 3555669013, 3467472242, 3377977265,
  3287151723, 3194991526, 3101441286, 3006469113, 2910041383, 2812122290, 2712673562, 2611655334, 2509023958, 2404733906,
  2298735726, 2190987846, 2081418262, 1969965018, 1856560906, 1741132200, 1623597974, 1503869527, 1381847973, 1257427360,
  1130476116, 1000852680, 868394181, 732910011, 594176216, 451918987, 305802965, 155400521, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 328 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 198 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 57297930 57742100 1000000 tailC_130_1024 198 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 112854333340 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    112854333340 * 444170 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 328, (runPrimalTours 328 130 1024 40 (gsInitList180 328)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 328) (b := 130) (epsP := 1024) (s_sub_b := 198) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 57297930) (bp := 57742100) (p := 444170) (q := 1000000)
    (D := 1000000000) (A := 112854333340) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 328 172 44000 12 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 156) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 328 W14_D_FIN W14_EPS_172 (runCone 328 w14OuterCone c172_out) = 98967120 := by
  change gsClosingVal 328 172 44000 c172_out = 98967120
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 98967120 D24 (19095769 * 19095769) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 328 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 328 328 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 328 328 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 328, (gsSchedUQ24_180 328 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 328 w14OuterStages = (runPrimalTours 328 172 W14_EPS_172 12 (runPrimalTours 328 130 W14_EPS_PRE 40 (gsInitList180 328))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 328 w14OuterStages = (runPrimalTours 328 172 44000 12 (runPrimalTours 328 130 1024 40 (gsInitList180 328))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 12 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 328 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 328) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 328) (le_refl 328)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 328) (le_refl 328)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 98967120 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 328 W14_D_FIN W14_EPS_172
            (runCone 328 w14OuterCone (gsSchedUQ24_180 328 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 328 W14_D_FIN W14_EPS_172 (runCone 328 w14OuterCone c172_out) := hmono_n
      _ = 98967120 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((98967120 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((19095769 * 19095769 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
