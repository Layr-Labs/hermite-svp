import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 316` Hermite Multiplier (`gamma = 17209027 / 1000000 = 17.209027`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x11` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `95476809` (`gamma_exact = 17.208968 <= 17.209027`).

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
def W14_GAMMA_NUM : Nat := 17209027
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
[0, 795654720, 1586257664, 2371808832, 3152308224, 3927755840, 4698151680, 5463495744, 6223788032, 6979028544,
  7729217280, 8474354240, 9214439424, 9949472832, 10679454464, 11404384320, 12124262400, 12839088704, 13548863232, 14253585984,
  14953256960, 15647876160, 16337443584, 17021959232, 17701423104, 18375835200, 19045195520, 19709504064, 20368760832, 21022965824,
  21672119040, 22316220480, 22955270144, 23589268032, 24218214144, 24842108480, 25460951040, 26074741824, 26683480832, 27287168064,
  27885803520, 28479387200, 29067919104, 29651399232, 30229827584, 30803204160, 31371528960, 31934801984, 32493023232, 33046192704,
  33594310400, 34137376320, 34675390464, 35208352832, 35736263424, 36259122240, 36776929280, 37289684544, 37797388032, 38300039744,
  38797639680, 39290187840, 39777684224, 40260128832, 40737521664, 41209862720, 41677152000, 42139389504, 42596575232, 43048709184,
  43495791360, 43937821760, 44374800384, 44806727232, 45233602304, 45655425600, 46072197120, 46483916864, 46890584832, 47292201024,
  47688765440, 48080278080, 48466738944, 48848148032, 49224505344, 49595810880, 49962064640, 50323266624, 50679416832, 51030515264,
  51376561920, 51717556800, 52053499904, 52384391232, 52710230784, 53031018560, 53346754560, 53657438784, 53963071232, 54263651904,
  54559180800, 54849657920, 55135083264, 55415456832, 55690778624, 55961048640, 56226266880, 56486433344, 56741548032, 56991610944,
  57236622080, 57476581440, 57711489024, 57941344832, 58166148864, 58385901120, 58600601600, 58810250304, 59014847232, 59214392384,
  59408885760, 59598327360, 59782717184, 59962055232, 60136341504, 60305576000, 60469758720, 60628889664, 60782968832, 60931996224,
  61075971840, 61214895680, 61348767744, 61477588032, 61601356544, 61720073280, 61833738240, 61942351424, 62045912832, 62144422464,
  62237880320, 62326286400, 62409640704, 62487943232, 62561193984, 62629392960, 62692540160, 62750635584, 62803679232, 62851671104,
  62894611200, 62932499520, 62965336064, 62993120832, 63015853824, 63033535040, 63046164480, 63053742144, 63056268032, 63053742144,
  63046164480, 63033535040, 63015853824, 62993120832, 62965336064, 62932499520, 62894611200, 62851671104, 62803679232, 62750635584,
  62692540160, 62629392960, 62561193984, 62487943232, 62409640704, 62326286400, 62237880320, 62144422464, 62045912832, 61942351424,
  61833738240, 61720073280, 61601356544, 61477588032, 61348767744, 61214895680, 61075971840, 60931996224, 60782968832, 60628889664,
  60469758720, 60305576000, 60136341504, 59962055232, 59782717184, 59598327360, 59408885760, 59214392384, 59014847232, 58810250304,
  58600601600, 58385901120, 58166148864, 57941344832, 57711489024, 57476581440, 57236622080, 56991610944, 56741548032, 56486433344,
  56226266880, 55961048640, 55690778624, 55415456832, 55135083264, 54849657920, 54559180800, 54263651904, 53963071232, 53657438784,
  53346754560, 53031018560, 52710230784, 52384391232, 52053499904, 51717556800, 51376561920, 51030515264, 50679416832, 50323266624,
  49962064640, 49595810880, 49224505344, 48848148032, 48466738944, 48080278080, 47688765440, 47292201024, 46890584832, 46483916864,
  46072197120, 45655425600, 45233602304, 44806727232, 44374800384, 43937821760, 43495791360, 43048709184, 42596575232, 42139389504,
  41677152000, 41209862720, 40737521664, 40260128832, 39777684224, 39290187840, 38797639680, 38300039744, 37797388032, 37289684544,
  36776929280, 36259122240, 35736263424, 35208352832, 34675390464, 34137376320, 33594310400, 33046192704, 32493023232, 31934801984,
  31371528960, 30803204160, 30229827584, 29651399232, 29067919104, 28479387200, 27885803520, 27287168064, 26683480832, 26074741824,
  25460951040, 24842108480, 24218214144, 23589268032, 22955270144, 22316220480, 21672119040, 21022965824, 20368760832, 19709504064,
  19045195520, 18375835200, 17701423104, 17021959232, 16337443584, 15647876160, 14953256960, 14253585984, 13548863232, 12839088704,
  12124262400, 11404384320, 10679454464, 9949472832, 9214439424, 8474354240, 7729217280, 6979028544, 6223788032, 5463495744,
  4698151680, 3927755840, 3152308224, 2371808832, 1586257664, 795654720, 0]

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
[0, 115152800, 229591518, 343316228, 456326993, 568623864, 680206881, 791076072, 901231451, 1010673019,
  1119400764, 1227414660, 1334714665, 1441300720, 1547172752, 1652330669, 1756774362, 1860503704, 1963518549, 2065818731,
  2167404065, 2268274343, 2368429336, 2467868792, 2566592436, 2664599968, 2761891062, 2858465367, 2954322502, 3049462059,
  3143883601, 3237586659, 3330570734, 3422835291, 3514379761, 3605203538, 3695305977, 3784686394, 3873344061, 3961278208,
  4048488017, 4134972623, 4220731110, 4305762506, 4390065783, 4473639851, 4556483557, 4638595678, 4719974918, 4800619903,
  4880529174, 4959701180, 5038134269, 5115826680, 5192776532, 5268981807, 5344440337, 5419149777, 5493107572, 5566315846,
  5638776766, 5710492380, 5781464574, 5851695281, 5921186397, 5989940501, 6057958812, 6125243156, 6191795322, 6257617062,
  6322710091, 6387076086, 6450716687, 6513633497, 6575828036, 6637301832, 6698056375, 6758093117, 6817413473, 6876018820,
  6933910449, 6991089660, 7047557717, 7103315843, 7158365224, 7212706957, 7266342150, 7319271872, 7371497153, 7423018984,
  7473838314, 7523956055, 7573373076, 7622090155, 7670108081, 7717427603, 7764049428, 7809974222, 7855202608, 7899735844,
  7943575703, 7986722549, 8029176819, 8070938788, 8112008689, 8152386827, 8192073343, 8231068332, 8269372574, 8306986065,
  8343908753, 8380140539, 8415681273, 8450530758, 8484688747, 8518155072, 8550929383, 8583011277, 8614400297, 8645096071,
  8675098034, 8704405563, 8733018123, 8760934977, 8788155771, 8814679793, 8840506120, 8865633767, 8890061684, 8913788757,
  8936813965, 8959136059, 8980753718, 9001665553, 9021870099, 9041365991, 9060151613, 9078225269, 9095585184, 9112229762,
  9128157196, 9143365191, 9157851779, 9171614806, 9184651848, 9196960699, 9208538706, 9219383510, 9229492198, 9238862042,
  9247490113, 9255373346, 9262508575, 9268892474, 9274521544, 9279392170, 9283500582, 9286842850, 9289414892, 9291212410,
  9292231107, 9292466293, 9291913070, 9290566319, 9288420686, 9285470564, 9281710084, 9277133086, 9271733108, 9265503359,
  9258436781, 9250525818, 9241762496, 9232138386, 9221644560, 9210271537, 9198009229, 9184846868, 9170772956, 9155775075,
  9139839819, 9122952637, 9105097632, 9086257318, 9066412254, 9045540596, 9023617433, 9000613069, 8977133056, 8953185317,
  8928756473, 8903827540, 8878406459, 8852490349, 8826169906, 8799270830, 8771873406, 8743974622, 8715571426, 8686660723,
  8657239374, 8627304198, 8596851968, 8565873509, 8534371409, 8502342300, 8469782764, 8436689334, 8403058491, 8368880472,
  8334157850, 8298886944, 8263064028, 8226685294, 8189740419, 8152231964, 8114155964, 8075508363, 8036285053, 7996481859,
  7956094537, 7915118772, 7873543249, 7831370441, 7788595810, 7745214737, 7701222523, 7656614385, 7611473230, 7565867437,
  7519615666, 7472727530, 7425182750, 7376975826, 7328116545, 7278583819, 7228371854, 7177569767, 7126076366, 7073885470,
  7020990803, 6967385928, 6913064288, 6858019207, 6802260982, 6745765451, 6688525491, 6630533787, 6571800894, 6512301132,
  6452026710, 6390988337, 6329159075, 6266588117, 6203228604, 6139052280, 6074050140, 6008212906, 5941531082, 5874015778,
  5805636083, 5736381716, 5666242135, 5595206461, 5523286004, 5450446751, 5376676846, 5301964100, 5226330254, 5149746159,
  5072146432, 4993571622, 4913995255, 4833380217, 4751752367, 4669051545, 4585313175, 4500462862, 4414521807, 4327461218,
  4239260272, 4149903060, 4059365308, 3967621538, 3874652854, 3780435621, 3684945339, 3588158284, 3490042145, 3390592886,
  3289755176, 3187497186, 3083785358, 2978583958, 2871854791, 2763558077, 2653650262, 2542085919, 2428815711, 2313798190,
  2196961494, 2078243823, 1957578149, 1834890951, 1710101539, 1583121487, 1453852234, 1322188220, 1187998350, 1051141660,
  911456046, 768751923, 622806771, 473348928, 320046617, 162479371, 0]

private def eVec130 : List Nat :=
[0, 18318085, 36468691, 54451269, 72265289, 89910238, 107385621, 124690961, 141825799, 158789691,
  175582212, 192202953, 208651522, 224927541, 241030651, 256960507, 272716779, 288299154, 303707334, 318941033,
  333999984, 348883930, 363592633, 378125865, 392483415, 406665082, 420670682, 434500042, 448153004, 461629421,
  474929159, 488052098, 500998129, 513767155, 526359092, 538773867, 551011417, 563071695, 574954661, 586660287,
  598188557, 609539465, 620713016, 631709225, 642528118, 653169729, 663634106, 673921301, 684031382, 693964422,
  703720504, 713299722, 722702178, 731927982, 740977254, 749850123, 758546725, 767067204, 775411715, 783581611,
  791578235, 799402920, 807056988, 814541753, 821858515, 829008569, 835993195, 842813667, 849471247, 855967189,
  862302735, 868479119, 874497567, 880359292, 886065500, 891617388, 897016142, 902262941, 907358953, 912305339,
  917103249, 921753825, 926258201, 930617502, 934832843, 938905331, 942836066, 946626139, 950276630, 953788614,
  957163156, 960401313, 963504136, 966472663, 969307929, 972010959, 974582770, 977024371, 979336764, 981520943,
  983577894, 985508595, 987314018, 988995127, 990552878, 991988220, 993302093, 994495434, 995569168, 996524217,
  997361492, 998081900, 998686340, 999175704, 999550877, 999812737, 999962156, 1000000000, 999927126, 999744386,
  999452625, 999052681, 998545388, 997931570, 997212048, 996387633, 995459134, 994427351, 993293077, 992057103,
  990720209, 989283172, 987746763, 986111746, 984378879, 982548916, 980622603, 978600681, 976483885, 974272946,
  971968588, 969571529, 967082482, 964502155, 961831250, 959070465, 956220489, 953282010, 950255708, 947142258,
  943942332, 940656593, 937285703, 933830317, 930291084, 926668649, 922963652, 919176729, 915308509, 911359619,
  907330678, 903222302, 899035102, 894769685, 890426653, 886006602, 881510124, 876937809, 872290238, 867567991,
  862771643, 857901764, 852958918, 847943667, 842856569, 837698176, 832469036, 827169694, 821800689, 816362558,
  810855832, 805281039, 799638702, 793929342, 788153473, 782311607, 776404252, 770431912, 764459572, 758487232,
  752514892, 746542552, 740570212, 734597872, 728625532, 722653192, 716680852, 710708512, 704736172, 698763832,
  692791492, 686819152, 680846812, 674874472, 668902132, 662929792, 656957452, 650985112, 645012772, 639040432,
  633068092, 627095752, 621123412, 615151072, 609178732, 603206392, 597234052, 591261712, 585289372, 579317032,
  573344692, 567372352, 561400012, 555427672, 549455332, 543482992, 537510652, 531538312, 525565972, 519593632,
  513621292, 507648952, 501676612, 495704272, 489731932, 483759592, 477787252, 471814912, 465842572, 459870232,
  453897892, 447925552, 441953212, 435980872, 430008532, 424036192, 418063852, 412091512, 406119172, 400146832,
  394174492, 388202152, 382229812, 376257472, 370285132, 364312792, 358340452, 352368112, 346395772, 340423432,
  334451092, 328478752, 322506412, 316534072, 310561732, 304589391, 298617050, 292644709, 286672368, 280700027,
  274727686, 268755345, 262783004, 256810663, 250838322, 244865981, 238893640, 232921299, 226948958, 220976617,
  215004276, 209031935, 203059594, 197087253, 191114912, 185142571, 179170230, 173197889, 167225548, 161253207,
  155280866, 149308525, 143336184, 137363843, 131391502, 125419161, 119446820, 113474479, 107502138, 101529797,
  95557456, 89585115, 83612774, 77640433, 71668092, 65695751, 59723410, 53751069, 47778728, 41806387,
  35834046, 29861705, 23889364, 17917023, 11944682, 5972341, 0]

private def u130 : List Nat :=
[0, 115152801, 229591519, 343316229, 456326994, 568623865, 680206882, 791076073, 901231452, 1010673020,
  1119400765, 1227414661, 1334714666, 1441300721, 1547172753, 1652330670, 1756774363, 1860503705, 1963518550, 2065818732,
  2167404066, 2268274344, 2368429337, 2467868793, 2566592437, 2664599969, 2761891063, 2858465368, 2954322503, 3049462060,
  3143883602, 3237586660, 3330570735, 3422835292, 3514379762, 3605203539, 3695305978, 3784686395, 3873344062, 3961278209,
  4048488018, 4134972624, 4220731111, 4305762507, 4390065784, 4473639852, 4556483558, 4638595679, 4719974919, 4800619904,
  4880529175, 4959701181, 5038134270, 5115826681, 5192776533, 5268981808, 5344440338, 5419149778, 5493107573, 5566315847,
  5638776767, 5710492381, 5781464575, 5851695282, 5921186398, 5989940502, 6057958813, 6125243157, 6191795323, 6257617063,
  6322710092, 6387076087, 6450716688, 6513633498, 6575828037, 6637301833, 6698056376, 6758093118, 6817413474, 6876018821,
  6933910450, 6991089661, 7047557718, 7103315844, 7158365225, 7212706958, 7266342151, 7319271873, 7371497154, 7423018985,
  7473838315, 7523956056, 7573373077, 7622090156, 7670108082, 7717427604, 7764049429, 7809974223, 7855202609, 7899735845,
  7943575704, 7986722550, 8029176820, 8070938789, 8112008690, 8152386828, 8192073344, 8231068333, 8269372575, 8306986066,
  8343908754, 8380140540, 8415681274, 8450530759, 8484688748, 8518155073, 8550929384, 8583011278, 8614400298, 8645096072,
  8675098035, 8704405564, 8733018124, 8760934978, 8788155772, 8814679794, 8840506121, 8865633768, 8890061685, 8913788758,
  8936813966, 8959136060, 8980753719, 9001665554, 9021870100, 9041365992, 9060151614, 9078225270, 9095585185, 9112229763,
  9128157197, 9143365192, 9157851780, 9171614807, 9184651849, 9196960700, 9208538707, 9219383511, 9229492199, 9238862043,
  9247490114, 9255373347, 9262508576, 9268892475, 9274521545, 9279392171, 9283500583, 9286842851, 9289414893, 9291212411,
  9292231108, 9292466294, 9291913071, 9290566320, 9288420687, 9285470565, 9281710085, 9277133087, 9271733109, 9265503360,
  9258436782, 9250525819, 9241762497, 9232138387, 9221644561, 9210271538, 9198009230, 9184846869, 9170772957, 9155775076,
  9139839820, 9122952638, 9105097633, 9086257319, 9066412255, 9045540597, 9023617434, 9000613070, 8977133057, 8953185318,
  8928756474, 8903827541, 8878406460, 8852490350, 8826169907, 8799270831, 8771873407, 8743974623, 8715571427, 8686660724,
  8657239375, 8627304199, 8596851969, 8565873510, 8534371410, 8502342301, 8469782765, 8436689335, 8403058492, 8368880473,
  8334157851, 8298886945, 8263064029, 8226685295, 8189740420, 8152231965, 8114155965, 8075508364, 8036285054, 7996481860,
  7956094538, 7915118773, 7873543250, 7831370442, 7788595811, 7745214738, 7701222524, 7656614386, 7611473231, 7565867438,
  7519615667, 7472727531, 7425182751, 7376975827, 7328116546, 7278583820, 7228371855, 7177569768, 7126076367, 7073885471,
  7020990804, 6967385929, 6913064289, 6858019208, 6802260983, 6745765452, 6688525492, 6630533788, 6571800895, 6512301133,
  6452026711, 6390988338, 6329159076, 6266588118, 6203228605, 6139052281, 6074050141, 6008212907, 5941531083, 5874015779,
  5805636084, 5736381717, 5666242136, 5595206462, 5523286005, 5450446752, 5376676847, 5301964101, 5226330255, 5149746160,
  5072146433, 4993571623, 4913995256, 4833380218, 4751752368, 4669051546, 4585313176, 4500462863, 4414521808, 4327461219,
  4239260273, 4149903061, 4059365309, 3967621539, 3874652855, 3780435622, 3684945340, 3588158285, 3490042146, 3390592887,
  3289755177, 3187497187, 3083785359, 2978583959, 2871854792, 2763558078, 2653650263, 2542085920, 2428815712, 2313798191,
  2196961495, 2078243824, 1957578150, 1834890952, 1710101540, 1583121488, 1453852235, 1322188221, 1187998351, 1051141661,
  911456047, 768751924, 622806772, 473348929, 320046618, 162479372, 0]

private def c172_out : List Nat :=
[0, 95476810, 190366150, 284668842, 378385661, 471517393, 564064861, 656028814, 747409981, 838209073,
  928426783, 1018063785, 1107120764, 1195598385, 1283497266, 1370818004, 1457561210, 1543727473, 1629317427, 1714331623,
  1798770499, 1882634537, 1965924199, 2048640471, 2130783321, 2212353183, 2293350471, 2373775580, 2453628884, 2532910736,
  2611621469, 2689761395, 2767330771, 2844329867, 2920758933, 2996618197, 3071907865, 3146628123, 3220779097, 3294360928,
  3367373735, 3439817615, 3511692642, 3582998829, 3653736204, 3723904772, 3793504514, 3862535388, 3930997327, 3998890240,
  4066214012, 4132968462, 4199153425, 4264768710, 4329814100, 4394289353, 4458194201, 4521528857, 4584293933, 4646488981,
  4708113613, 4769167325, 4829649583, 4889559914, 4948897725, 5007662392, 5065853813, 5123471299, 5180514128, 5236981546,
  5292872767, 5348186969, 5402923298, 5457080964, 5510659041, 5563656568, 5616072545, 5667906041, 5719155980, 5769821247,
  5819900796, 5869393431, 5918298248, 5966614075, 6014339584, 6061473402, 6108014109, 6153960240, 6199310400, 6244063025,
  6288216499, 6331769155, 6374719271, 6417065202, 6458805113, 6499937112, 6540459247, 6580369704, 6619666508, 6658347318,
  6696410040, 6733852439, 6770672077, 6806866681, 6842433640, 6877370565, 6911674648, 6945343221, 6978373463, 7010762448,
  7042507175, 7073604519, 7104051225, 7133843947, 7162979220, 7191453456, 7219262952, 7246403836, 7272872236, 7298663980,
  7323774735, 7348199998, 7371935083, 7394975110, 7417314995, 7438949429, 7459872871, 7480079524, 7499563382, 7518318056,
  7536336834, 7553612652, 7570138059, 7585905176, 7600905655, 7615130621, 7628570635, 7641215548, 7653054446, 7664075532,
  7674265970, 7683611697, 7692097138, 7699704860, 7706415045, 7712203853, 7717608296, 7722626670, 7727257243, 7731498275,
  7735409605, 7739018478, 7742230474, 7745043790, 7747452337, 7749458541, 7751060542, 7752256459, 7753044393, 7753418035,
  7753379837, 7752927839, 7752060058, 7750774493, 7749064599, 7746923745, 7744358975, 7741377415, 7737958453, 7734095231,
  7729804297, 7725078758, 7719921154, 7714353175, 7708339045, 7701871620, 7694953392, 7687591788, 7679774603, 7671499407,
  7662763731, 7653565099, 7643900990, 7633773958, 7623181455, 7612115727, 7600574118, 7588559216, 7576068332, 7563109387,
  7549668998, 7535728179, 7521294868, 7506366182, 7491032813, 7475120458, 7458709400, 7441796625, 7424379076, 7406453656,
  7388017223, 7369066592, 7349598534, 7329603870, 7309085184, 7288039105, 7266462213, 7244351036, 7221702051, 7198505493,
  7174763930, 7150473677, 7125631005, 7100232102, 7074266641, 7047737178, 7020639744, 6992970280, 6964724673, 6935898743,
  6906488243, 6876488852, 6845889250, 6814691906, 6782892277, 6750485740, 6717467589, 6683833037, 6649664985, 6615031806,
  6579752155, 6543835640, 6507261975, 6470025654, 6432136458, 6393573293, 6354330359, 6314496766, 6273971315, 6232747818,
  6190819992, 6148181392, 6104825455, 6060745495, 6015951803, 5970420207, 5924143578, 5877114591, 5829343792, 5780805491,
  5731491890, 5681413686, 5630543932, 5578931811, 5526530452, 5473311590, 5419266207, 5364385014, 5308658503, 5252097771,
  5194671893, 5136370575, 5077183263, 5017099061, 4956129266, 4894239848, 4831418935, 4767654322, 4702967733, 4637329999,
  4570675719, 4503045421, 4434412611, 4364740154, 4294053886, 4222293622, 4149494762, 4075582884, 4000579162, 3924454775,
  3847188870, 3768765505, 3689160372, 3608347958, 3526309327, 3443020804, 3358457846, 3272596683, 3185404954, 3096878570,
  3006962143, 2915623783, 2822829866, 2728544586, 2632729671, 2535345256, 2436347693, 2335691454, 2233327087, 2129213020,
  2023277250, 1915457819, 1805687521, 1693892628, 1579992216, 1463897582, 1345509841, 1224723041, 1101405611, 975415988,
  846591302, 714740945, 579640963, 441017548, 298535339, 151766708, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 316 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 186 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 53671482 54087540 1000000 tailC_130_1024 186 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 106017949913 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    106017949913 * 416058 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 316, (runPrimalTours 316 130 1024 40 (gsInitList180 316)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 316) (b := 130) (epsP := 1024) (s_sub_b := 186) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 53671482) (bp := 54087540) (p := 416058) (q := 1000000)
    (D := 1000000000) (A := 106017949913) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 316 172 44000 11 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 144) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 316 W14_D_FIN W14_EPS_172 (runCone 316 w14OuterCone c172_out) = 95476809 := by
  change gsClosingVal 316 172 44000 c172_out = 95476809
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 95476809 D24 (17209027 * 17209027) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 316 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 316 316 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 316 316 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 316, (gsSchedUQ24_180 316 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 316 w14OuterStages = (runPrimalTours 316 172 W14_EPS_172 11 (runPrimalTours 316 130 W14_EPS_PRE 40 (gsInitList180 316))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 316 w14OuterStages = (runPrimalTours 316 172 44000 11 (runPrimalTours 316 130 1024 40 (gsInitList180 316))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 11 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 316 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 316) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 316) (le_refl 316)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 316) (le_refl 316)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 95476809 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 316 W14_D_FIN W14_EPS_172
            (runCone 316 w14OuterCone (gsSchedUQ24_180 316 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 316 W14_D_FIN W14_EPS_172 (runCone 316 w14OuterCone c172_out) := hmono_n
      _ = 95476809 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((95476809 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((17209027 * 17209027 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
