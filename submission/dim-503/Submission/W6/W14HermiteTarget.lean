import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 503` Hermite Multiplier (`gamma = 880574 / 10000 = 88.057400`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x7 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `150255530` (`gamma_exact = 88.055187 <= 88.057400`).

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
def W14_GAMMA_NUM : Nat := 880574
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 7 W14_EPS_172
  , .primal 172 23 W14_EPS_172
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
[0, 1267995776, 2530939776, 3788832000, 5041672448, 6289461120, 7532198016, 8769883136, 10002516480, 11230098048,
  12452627840, 13670105856, 14882532096, 16089906560, 17292229248, 18489500160, 19681719296, 20868886656, 22051002240, 23228066048,
  24400078080, 25567038336, 26728946816, 27885803520, 29037608448, 30184361600, 31326062976, 32462712576, 33594310400, 34720856448,
  35842350720, 36958793216, 38070183936, 39176522880, 40277810048, 41374045440, 42465229056, 43551360896, 44632440960, 45708469248,
  46779445760, 47845370496, 48906243456, 49962064640, 51012834048, 52058551680, 53099217536, 54134831616, 55165393920, 56190904448,
  57211363200, 58226770176, 59237125376, 60242428800, 61242680448, 62237880320, 63228028416, 64213124736, 65193169280, 66168162048,
  67138103040, 68102992256, 69062829696, 70017615360, 70967349248, 71912031360, 72851661696, 73786240256, 74715767040, 75640242048,
  76559665280, 77474036736, 78383356416, 79287624320, 80186840448, 81081004800, 81970117376, 82854178176, 83733187200, 84607144448,
  85476049920, 86339903616, 87198705536, 88052455680, 88901154048, 89744800640, 90583395456, 91416938496, 92245429760, 93068869248,
  93887256960, 94700592896, 95508877056, 96312109440, 97110290048, 97903418880, 98691495936, 99474521216, 100252494720, 101025416448,
  101793286400, 102556104576, 103313870976, 104066585600, 104814248448, 105556859520, 106294418816, 107026926336, 107754382080, 108476786048,
  109194138240, 109906438656, 110613687296, 111315884160, 112013029248, 112705122560, 113392164096, 114074153856, 114751091840, 115422978048,
  116089812480, 116751595136, 117408326016, 118060005120, 118706632448, 119348208000, 119984731776, 120616203776, 121242624000, 121863992448,
  122480309120, 123091574016, 123697787136, 124298948480, 124895058048, 125486115840, 126072121856, 126653076096, 127228978560, 127799829248,
  128365628160, 128926375296, 129482070656, 130032714240, 130578306048, 131118846080, 131654334336, 132184770816, 132710155520, 133230488448,
  133745769600, 134255998976, 134761176576, 135261302400, 135756376448, 136246398720, 136731369216, 137211287936, 137686154880, 138155970048,
  138620733440, 139080445056, 139535104896, 139984712960, 140429269248, 140868773760, 141303226496, 141732627456, 142156976640, 142576274048,
  142990519680, 143399713536, 143803855616, 144202945920, 144596984448, 144985971200, 145369906176, 145748789376, 146122620800, 146491400448,
  146855128320, 147213804416, 147567428736, 147916001280, 148259522048, 148597991040, 148931408256, 149259773696, 149583087360, 149901349248,
  150214559360, 150522717696, 150825824256, 151123879040, 151416882048, 151704833280, 151987732736, 152265580416, 152538376320, 152806120448,
  153068812800, 153326453376, 153579042176, 153826579200, 154069064448, 154306497920, 154538879616, 154766209536, 154988487680, 155205714048,
  155417888640, 155625011456, 155827082496, 156024101760, 156216069248, 156402984960, 156584848896, 156761661056, 156933421440, 157100130048,
  157261786880, 157418391936, 157569945216, 157716446720, 157857896448, 157994294400, 158125640576, 158251934976, 158373177600, 158489368448,
  158600507520, 158706594816, 158807630336, 158903614080, 158994546048, 159080426240, 159161254656, 159237031296, 159307756160, 159373429248,
  159434050560, 159489620096, 159540137856, 159585603840, 159626018048, 159661380480, 159691691136, 159716950016, 159737157120, 159752312448,
  159762416000, 159767467776, 159767467776, 159762416000, 159752312448, 159737157120, 159716950016, 159691691136, 159661380480, 159626018048,
  159585603840, 159540137856, 159489620096, 159434050560, 159373429248, 159307756160, 159237031296, 159161254656, 159080426240, 158994546048,
  158903614080, 158807630336, 158706594816, 158600507520, 158489368448, 158373177600, 158251934976, 158125640576, 157994294400, 157857896448,
  157716446720, 157569945216, 157418391936, 157261786880, 157100130048, 156933421440, 156761661056, 156584848896, 156402984960, 156216069248,
  156024101760, 155827082496, 155625011456, 155417888640, 155205714048, 154988487680, 154766209536, 154538879616, 154306497920, 154069064448,
  153826579200, 153579042176, 153326453376, 153068812800, 152806120448, 152538376320, 152265580416, 151987732736, 151704833280, 151416882048,
  151123879040, 150825824256, 150522717696, 150214559360, 149901349248, 149583087360, 149259773696, 148931408256, 148597991040, 148259522048,
  147916001280, 147567428736, 147213804416, 146855128320, 146491400448, 146122620800, 145748789376, 145369906176, 144985971200, 144596984448,
  144202945920, 143803855616, 143399713536, 142990519680, 142576274048, 142156976640, 141732627456, 141303226496, 140868773760, 140429269248,
  139984712960, 139535104896, 139080445056, 138620733440, 138155970048, 137686154880, 137211287936, 136731369216, 136246398720, 135756376448,
  135261302400, 134761176576, 134255998976, 133745769600, 133230488448, 132710155520, 132184770816, 131654334336, 131118846080, 130578306048,
  130032714240, 129482070656, 128926375296, 128365628160, 127799829248, 127228978560, 126653076096, 126072121856, 125486115840, 124895058048,
  124298948480, 123697787136, 123091574016, 122480309120, 121863992448, 121242624000, 120616203776, 119984731776, 119348208000, 118706632448,
  118060005120, 117408326016, 116751595136, 116089812480, 115422978048, 114751091840, 114074153856, 113392164096, 112705122560, 112013029248,
  111315884160, 110613687296, 109906438656, 109194138240, 108476786048, 107754382080, 107026926336, 106294418816, 105556859520, 104814248448,
  104066585600, 103313870976, 102556104576, 101793286400, 101025416448, 100252494720, 99474521216, 98691495936, 97903418880, 97110290048,
  96312109440, 95508877056, 94700592896, 93887256960, 93068869248, 92245429760, 91416938496, 90583395456, 89744800640, 88901154048,
  88052455680, 87198705536, 86339903616, 85476049920, 84607144448, 83733187200, 82854178176, 81970117376, 81081004800, 80186840448,
  79287624320, 78383356416, 77474036736, 76559665280, 75640242048, 74715767040, 73786240256, 72851661696, 71912031360, 70967349248,
  70017615360, 69062829696, 68102992256, 67138103040, 66168162048, 65193169280, 64213124736, 63228028416, 62237880320, 61242680448,
  60242428800, 59237125376, 58226770176, 57211363200, 56190904448, 55165393920, 54134831616, 53099217536, 52058551680, 51012834048,
  49962064640, 48906243456, 47845370496, 46779445760, 45708469248, 44632440960, 43551360896, 42465229056, 41374045440, 40277810048,
  39176522880, 38070183936, 36958793216, 35842350720, 34720856448, 33594310400, 32462712576, 31326062976, 30184361600, 29037608448,
  27885803520, 26728946816, 25567038336, 24400078080, 23228066048, 22051002240, 20868886656, 19681719296, 18489500160, 17292229248,
  16089906560, 14882532096, 13670105856, 12452627840, 11230098048, 10002516480, 8769883136, 7532198016, 6289461120, 5041672448,
  3788832000, 2530939776, 1267995776, 0]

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

private def tailC_171_44000 : List Nat :=
[50505050, 50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983,
  49735283, 49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834,
  48739360, 48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652,
  47704974, 47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646,
  46566144, 46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553,
  45366797, 45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610,
  44081117, 43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092,
  42682142, 42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552,
  41163010, 41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523,
  39690069, 39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290,
  37813796, 37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725,
  35681036, 35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760,
  33144574, 32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114,
  30183911, 29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643,
  26502229, 26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115,
  21733163, 21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384,
  14693857, 13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 181735007, 362750376, 543046085, 722622113, 901478437, 1079615037, 1257031892, 1433728982, 1609706288,
  1784963791, 1959501473, 2133319318, 2306417309, 2478795431, 2650453671, 2821392015, 2991610451, 3161108969, 3329887559,
  3497946213, 3665284924, 3831903687, 3997802496, 4162981349, 4327440244, 4491179181, 4654198161, 4816497186, 4978076261,
  5138935391, 5299074583, 5458493846, 5617193190, 5775172627, 5932432169, 6088971832, 6244791632, 6399891586, 6554271713,
  6707932034, 6860872571, 7013093347, 7164594387, 7315375716, 7465437362, 7614779353, 7763401718, 7911304488, 8058487694,
  8204951369, 8350695547, 8495720262, 8640025549, 8783611444, 8926477985, 9068625208, 9210053152, 9350761856, 9490751358,
  9630021698, 9768572915, 9906405050, 10043518142, 10179912231, 10315587357, 10450543559, 10584780877, 10718299350, 10851099016,
  10983179914, 11114542080, 11245185550, 11375110360, 11504316543, 11632804133, 11760573161, 11887623657, 12013955650, 12139569166,
  12264464229, 12388640862, 12512099085, 12634838916, 12756860370, 12878163459, 12998748192, 13118614575, 13237762611, 13356192299,
  13473903633, 13590896605, 13707171202, 13822727406, 13937565194, 14051684538, 14165085406, 14277767758, 14389731550, 14500976730,
  14611503241, 14721311018, 14830399989, 14938770074, 15046421184, 15153353223, 15259566084, 15365059652, 15469833800, 15573888390,
  15677223274, 15779838291, 15881733266, 15982908010, 16083362319, 16183095973, 16282108734, 16380400381, 16477970712, 16574819543,
  16670946705, 16766352046, 16861035429, 16954996739, 17048235869, 17140752729, 17232547243, 17323619349, 17413968998, 17503596155,
  17592500798, 17680682917, 17768142514, 17854879602, 17940894207, 18026186365, 18110756122, 18194603535, 18277728670, 18360131604,
  18441812421, 18522771215, 18603008088, 18682523150, 18761316518, 18839388318, 18916738681, 18993367745, 19069275655, 19144462561,
  19218928620, 19292673992, 19365698843, 19438003343, 19509587666, 19580451990, 19650596497, 19720021377, 19788726831, 19856713063,
  19923980277, 19990528679, 20056358475, 20121469872, 20185863075, 20249538289, 20312495724, 20374735588, 20436258087, 20497063424,
  20557151801, 20616523415, 20675178460, 20733117128, 20790339606, 20846846077, 20902636720, 20957711707, 21012071207, 21065715382,
  21118644389, 21170858377, 21222357492, 21273141873, 21323211651, 21372566949, 21421207880, 21469134548, 21516347049, 21562845468,
  21608629879, 21653700344, 21698056915, 21741699633, 21784628525, 21826843605, 21868344874, 21909132320, 21949205917, 21988565622,
  22027211378, 22065143111, 22102360729, 22138864123, 22174653165, 22209727711, 22244087594, 22277732629, 22310662608, 22342877302,
  22374376459, 22405159804, 22435227037, 22464577832, 22493211837, 22521128673, 22548327931, 22574809174, 22600571933, 22625615708,
  22649939966, 22673544137, 22696427615, 22718589755, 22740029873, 22760747241, 22780741089, 22800010599, 22818554906, 22836373093,
  22853464190, 22869827167, 22885460936, 22900364343, 22914536165, 22927975106, 22940679792, 22952648764, 22963880470, 22974373260,
  22984125372, 22993134924, 23001399900, 23008918131, 23015687272, 23021704768, 23026972742, 23031493362, 23035268677, 23038300572,
  23040590980, 23042141797, 23042955602, 23043033614, 23042377658, 23040989525, 23038870966, 23036023696, 23032449392, 23028149694,
  23023126205, 23017380445, 23010913942, 23003728185, 22995824628, 22987204685, 22977869733, 22967821062, 22957059974, 22945587731,
  22933405558, 22920514640, 22906916074, 22892610968, 22877600391, 22861885373, 22845466904, 22828345935, 22810523377, 22792000099,
  22772776879, 22752854506, 22732233728, 22710915253, 22688899747, 22666187834, 22642780771, 22618680331, 22593886878, 22568400848,
  22542222518, 22515352120, 22487789959, 22459536176, 22430590866, 22400954809, 22370628001, 22339610390, 22307901876, 22275502311,
  22242411497, 22208629186, 22174155212, 22138989224, 22103130819, 22066579540, 22029335015, 21991396678, 21952763908, 21913436169,
  21873412724, 21832693219, 21791276942, 21749162970, 21706350318, 21662837936, 21618624710, 21573709619, 21528091414, 21481768774,
  21434740309, 21387004556, 21338560149, 21289405472, 21239538829, 21188958444, 21137662723, 21085649858, 21032917553, 20979463842,
  20925286570, 20870383313, 20814751865, 20758389573, 20701294078, 20643462467, 20584892012, 20525579784, 20465522717, 20404717647,
  20343161246, 20280850017, 20217780344, 20153948457, 20089350426, 20023982169, 19957839388, 19890917785, 19823212672, 19754719149,
  19685432099, 19615346167, 19544455746, 19472754967, 19400237670, 19326897393, 19252727345, 19177720468, 19101869206, 19025165584,
  18947601175, 18869167050, 18789853728, 18709651121, 18628548461, 18546534250, 18463596070, 18379720514, 18294893032, 18209097728,
  18122317115, 18034531752, 17945719795, 17855856333, 17764911669, 17673491357, 17581603319, 17489234176, 17396364944, 17303003564,
  17209147155, 17114886413, 17020047037, 16924709314, 16828870231, 16732526736, 16635675733, 16538314085, 16440438609, 16342046080,
  16243127322, 16143684923, 16043715515, 15943215680, 15842181951, 15740610809, 15638492491, 15535829570, 15432618365, 15328855150,
  15224536117, 15119650943, 15014202188, 14908185888, 14801597988, 14694434379, 14586690886, 14478363265, 14369447200, 14259931378,
  14149818271, 14039103341, 13927781969, 13815849455, 13703301018, 13590219564, 13476673471, 13362481401, 13247652966, 13132167887,
  13016020663, 12899221082, 12781748056, 12663595792, 12544853406, 12425419706, 12305288511, 12184453545, 12062908370, 11940646431,
  11817661051, 11693962527, 11569526696, 11444346437, 11318414434, 11191741242, 11064301180, 10936086459, 10807107787, 10677338226,
  10546826969, 10415527157, 10283410534, 10150468095, 10016690562, 9882068439, 9746612836, 9610292842, 9473098175, 9335018295,
  9196042321, 9056181565, 8915402013, 8773691808, 8631038762, 8487464617, 8342940223, 8197400197, 8050885087, 7903368421,
  7754813084, 7605244935, 7454603814, 7302925145, 7150134533, 6996253179, 6841252291, 6685111046, 6527813534, 6369335482,
  6209651413, 6048742430, 5886584898, 5723154317, 5558426963, 5392370525, 5224980967, 5056202958, 4886004669, 4714352542,
  4541210843, 4366541377, 4190304364, 4012456249, 3832951607, 3651741099, 3468783279, 3284006283, 3097348313, 2908742340,
  2718114842, 2525385130, 2330464779, 2133255227, 1933650914, 1731520745, 1526723755, 1319097842, 1108453420, 894567968,
  677169826, 455927216, 230419671, 0]

private def eVec130 : List Nat :=
[0, 9271284, 18509893, 27715556, 36888002, 46026965, 55132181, 64203385, 73240320, 82242726,
  91210350, 100142938, 109040241, 117902009, 126727999, 135517966, 144271671, 152988875, 161669342, 170312840,
  178919138, 187488007, 196019221, 204512558, 212967796, 221384716, 229763103, 238102743, 246403425, 254664940,
  262887082, 271069647, 279212435, 287315245, 295377881, 303400150, 311381860, 319322822, 327222849, 335081756,
  342899363, 350675488, 358409956, 366102592, 373753223, 381361680, 388927795, 396451403, 403932341, 411370449,
  418765569, 426117545, 433426225, 440691456, 447913092, 455090984, 462224990, 469314968, 476360779, 483362284,
  490319351, 497231846, 504099639, 510922602, 517700609, 524433538, 531121267, 537763677, 544360651, 550912074,
  557417836, 563877824, 570291932, 576660053, 582982085, 589257925, 595487474, 601670634, 607807312, 613897414,
  619940848, 625937527, 631887363, 637790272, 643646171, 649454980, 655216620, 660931015, 666598089, 672217771,
  677789990, 683314678, 688791768, 694221195, 699602896, 704936812, 710222882, 715461051, 720651262, 725793464,
  730887604, 735933633, 740931504, 745881170, 750782588, 755635717, 760440514, 765196943, 769904965, 774564547,
  779175654, 783738256, 788252323, 792717826, 797134739, 801503037, 805822698, 810093702, 814316031, 818489673,
  822614617, 826690857, 830718386, 834697205, 838627314, 842508719, 846341425, 850125444, 853860788, 857547471,
  861185513, 864774934, 868315757, 871808007, 875251714, 878646907, 881993619, 885291886, 888541746, 891743239,
  894896406, 898001293, 901057946, 904066413, 907026746, 909938997, 912803222, 915619477, 918387822, 921108317,
  923781026, 926406011, 928983341, 931513084, 933995309, 936430088, 938817495, 941157605, 943450494, 945696242,
  947894927, 950046633, 952151441, 954209437, 956220706, 958185336, 960103417, 961975037, 963800290, 965579267,
  967312064, 968998776, 970639500, 972234334, 973783377, 975286730, 976744495, 978156775, 979523672, 980845293,
  982121744, 983353131, 984539563, 985681150, 986778000, 987830226, 988837939, 989801253, 990720281, 991595137,
  992425939, 993212801, 993955842, 994655179, 995310931, 995923219, 996492161, 997017879, 997500495, 997940131,
  998336911, 998690958, 999002396, 999271351, 999497948, 999682313, 999824574, 999924856, 999983289, 1000000000,
  999975118, 999908774, 999801095, 999652213, 999462259, 999231363, 998959657, 998647273, 998294344, 997901001,
  997467378, 996993609, 996479827, 995926167, 995332761, 994699746, 994027256, 993315427, 992564393, 991774291,
  990945256, 990077424, 989170933, 988225918, 987242516, 986220864, 985161099, 984063358, 982927780, 981754500,
  980543658, 979295390, 978009835, 976687130, 975327413, 973930824, 972497644, 971028156, 969522639, 967981370,
  966404625, 964792675, 963145792, 961464245, 959748300, 957998221, 956214272, 954396713, 952545803, 950661797,
  948744951, 946795517, 944813746, 942799887, 940754186, 938676888, 936568237, 934428474, 932257837, 930056565,
  927824893, 925563055, 923271283, 920949807, 918598856, 916218656, 913809433, 911371409, 908904807, 906409845,
  903886743, 901335717, 898756981, 896150749, 893517232, 890856640, 888169181, 885455063, 882714489, 879947664,
  877154789, 874336066, 871491692, 868621865, 865726780, 862806633, 859861616, 856891920, 853897735, 850879250,
  847836650, 844770123, 841679852, 838566019, 835428805, 832268392, 829084956, 825878676, 822649727, 819398283,
  816124517, 812828601, 809510706, 806171000, 802809652, 799426827, 796022691, 792597408, 789151141, 785684050,
  782196297, 778688040, 775159436, 771610643, 768041816, 764453108, 760844673, 757216662, 753569227, 749902516,
  746216677, 742511858, 738788205, 735045863, 731284976, 727505685, 723708133, 719892460, 716058806, 712207309,
  708338106, 704451333, 700547125, 696625617, 692686942, 688731232, 684758617, 680769228, 676763194, 672740643,
  668701702, 664646496, 660575152, 656487793, 652384543, 648265523, 644130855, 639980660, 635815056, 631634163,
  627438097, 623226977, 619000916, 614760031, 610504436, 606234243, 601949565, 597650513, 593337198, 589009730,
  584668217, 580312767, 575943488, 571560487, 567163868, 562767249, 558370630, 553974011, 549577392, 545180773,
  540784154, 536387535, 531990916, 527594297, 523197678, 518801059, 514404440, 510007821, 505611202, 501214583,
  496817964, 492421345, 488024726, 483628107, 479231488, 474834869, 470438250, 466041631, 461645012, 457248393,
  452851774, 448455155, 444058536, 439661917, 435265298, 430868679, 426472060, 422075441, 417678822, 413282203,
  408885584, 404488965, 400092346, 395695727, 391299108, 386902489, 382505870, 378109251, 373712632, 369316013,
  364919394, 360522775, 356126156, 351729537, 347332918, 342936299, 338539680, 334143061, 329746442, 325349823,
  320953204, 316556585, 312159966, 307763347, 303366728, 298970109, 294573490, 290176871, 285780252, 281383633,
  276987014, 272590395, 268193776, 263797157, 259400538, 255003919, 250607300, 246210681, 241814062, 237417443,
  233020824, 228624205, 224227586, 219830967, 215434348, 211037729, 206641110, 202244491, 197847872, 193451253,
  189054634, 184658015, 180261396, 175864777, 171468158, 167071539, 162674920, 158278301, 153881682, 149485063,
  145088444, 140691825, 136295206, 131898587, 127501968, 123105349, 118708730, 114312111, 109915492, 105518873,
  101122254, 96725635, 92329016, 87932397, 83535778, 79139159, 74742540, 70345920, 65949300, 61552680,
  57156060, 52759440, 48362820, 43966200, 39569580, 35172960, 30776340, 26379720, 21983100, 17586480,
  13189860, 8793240, 4396620, 0]

private def u130 : List Nat :=
[0, 181735008, 362750377, 543046086, 722622114, 901478438, 1079615038, 1257031893, 1433728983, 1609706289,
  1784963792, 1959501474, 2133319319, 2306417310, 2478795432, 2650453672, 2821392016, 2991610452, 3161108970, 3329887560,
  3497946214, 3665284925, 3831903688, 3997802497, 4162981350, 4327440245, 4491179182, 4654198162, 4816497187, 4978076262,
  5138935392, 5299074584, 5458493847, 5617193191, 5775172628, 5932432170, 6088971833, 6244791633, 6399891587, 6554271714,
  6707932035, 6860872572, 7013093348, 7164594388, 7315375717, 7465437363, 7614779354, 7763401719, 7911304489, 8058487695,
  8204951370, 8350695548, 8495720263, 8640025550, 8783611445, 8926477986, 9068625209, 9210053153, 9350761857, 9490751359,
  9630021699, 9768572916, 9906405051, 10043518143, 10179912232, 10315587358, 10450543560, 10584780878, 10718299351, 10851099017,
  10983179915, 11114542081, 11245185551, 11375110361, 11504316544, 11632804134, 11760573162, 11887623658, 12013955651, 12139569167,
  12264464230, 12388640863, 12512099086, 12634838917, 12756860371, 12878163460, 12998748193, 13118614576, 13237762612, 13356192300,
  13473903634, 13590896606, 13707171203, 13822727407, 13937565195, 14051684539, 14165085407, 14277767759, 14389731551, 14500976731,
  14611503242, 14721311019, 14830399990, 14938770075, 15046421185, 15153353224, 15259566085, 15365059653, 15469833801, 15573888391,
  15677223275, 15779838292, 15881733267, 15982908011, 16083362320, 16183095974, 16282108735, 16380400382, 16477970713, 16574819544,
  16670946706, 16766352047, 16861035430, 16954996740, 17048235870, 17140752730, 17232547244, 17323619350, 17413968999, 17503596156,
  17592500799, 17680682918, 17768142515, 17854879603, 17940894208, 18026186366, 18110756123, 18194603536, 18277728671, 18360131605,
  18441812422, 18522771216, 18603008089, 18682523151, 18761316519, 18839388319, 18916738682, 18993367746, 19069275656, 19144462562,
  19218928621, 19292673993, 19365698844, 19438003344, 19509587667, 19580451991, 19650596498, 19720021378, 19788726832, 19856713064,
  19923980278, 19990528680, 20056358476, 20121469873, 20185863076, 20249538290, 20312495725, 20374735589, 20436258088, 20497063425,
  20557151802, 20616523416, 20675178461, 20733117129, 20790339607, 20846846078, 20902636721, 20957711708, 21012071208, 21065715383,
  21118644390, 21170858378, 21222357493, 21273141874, 21323211652, 21372566950, 21421207881, 21469134549, 21516347050, 21562845469,
  21608629880, 21653700345, 21698056916, 21741699634, 21784628526, 21826843606, 21868344875, 21909132321, 21949205918, 21988565623,
  22027211379, 22065143112, 22102360730, 22138864124, 22174653166, 22209727712, 22244087595, 22277732630, 22310662609, 22342877303,
  22374376460, 22405159805, 22435227038, 22464577833, 22493211838, 22521128674, 22548327932, 22574809175, 22600571934, 22625615709,
  22649939967, 22673544138, 22696427616, 22718589756, 22740029874, 22760747242, 22780741090, 22800010600, 22818554907, 22836373094,
  22853464191, 22869827168, 22885460937, 22900364344, 22914536166, 22927975107, 22940679793, 22952648765, 22963880471, 22974373261,
  22984125373, 22993134925, 23001399901, 23008918132, 23015687273, 23021704769, 23026972743, 23031493363, 23035268678, 23038300573,
  23040590981, 23042141798, 23042955603, 23043033615, 23042377659, 23040989526, 23038870967, 23036023697, 23032449393, 23028149695,
  23023126206, 23017380446, 23010913943, 23003728186, 22995824629, 22987204686, 22977869734, 22967821063, 22957059975, 22945587732,
  22933405559, 22920514641, 22906916075, 22892610969, 22877600392, 22861885374, 22845466905, 22828345936, 22810523378, 22792000100,
  22772776880, 22752854507, 22732233729, 22710915254, 22688899748, 22666187835, 22642780772, 22618680332, 22593886879, 22568400849,
  22542222519, 22515352121, 22487789960, 22459536177, 22430590867, 22400954810, 22370628002, 22339610391, 22307901877, 22275502312,
  22242411498, 22208629187, 22174155213, 22138989225, 22103130820, 22066579541, 22029335016, 21991396679, 21952763909, 21913436170,
  21873412725, 21832693220, 21791276943, 21749162971, 21706350319, 21662837937, 21618624711, 21573709620, 21528091415, 21481768775,
  21434740310, 21387004557, 21338560150, 21289405473, 21239538830, 21188958445, 21137662724, 21085649859, 21032917554, 20979463843,
  20925286571, 20870383314, 20814751866, 20758389574, 20701294079, 20643462468, 20584892013, 20525579785, 20465522718, 20404717648,
  20343161247, 20280850018, 20217780345, 20153948458, 20089350427, 20023982170, 19957839389, 19890917786, 19823212673, 19754719150,
  19685432100, 19615346168, 19544455747, 19472754968, 19400237671, 19326897394, 19252727346, 19177720469, 19101869207, 19025165585,
  18947601176, 18869167051, 18789853729, 18709651122, 18628548462, 18546534251, 18463596071, 18379720515, 18294893033, 18209097729,
  18122317116, 18034531753, 17945719796, 17855856334, 17764911670, 17673491358, 17581603320, 17489234177, 17396364945, 17303003565,
  17209147156, 17114886414, 17020047038, 16924709315, 16828870232, 16732526737, 16635675734, 16538314086, 16440438610, 16342046081,
  16243127323, 16143684924, 16043715516, 15943215681, 15842181952, 15740610810, 15638492492, 15535829571, 15432618366, 15328855151,
  15224536118, 15119650944, 15014202189, 14908185889, 14801597989, 14694434380, 14586690887, 14478363266, 14369447201, 14259931379,
  14149818272, 14039103342, 13927781970, 13815849456, 13703301019, 13590219565, 13476673472, 13362481402, 13247652967, 13132167888,
  13016020664, 12899221083, 12781748057, 12663595793, 12544853407, 12425419707, 12305288512, 12184453546, 12062908371, 11940646432,
  11817661052, 11693962528, 11569526697, 11444346438, 11318414435, 11191741243, 11064301181, 10936086460, 10807107788, 10677338227,
  10546826970, 10415527158, 10283410535, 10150468096, 10016690563, 9882068440, 9746612837, 9610292843, 9473098176, 9335018296,
  9196042322, 9056181566, 8915402014, 8773691809, 8631038763, 8487464618, 8342940224, 8197400198, 8050885088, 7903368422,
  7754813085, 7605244936, 7454603815, 7302925146, 7150134534, 6996253180, 6841252292, 6685111047, 6527813535, 6369335483,
  6209651414, 6048742431, 5886584899, 5723154318, 5558426964, 5392370526, 5224980968, 5056202959, 4886004670, 4714352543,
  4541210844, 4366541378, 4190304365, 4012456250, 3832951608, 3651741100, 3468783280, 3284006284, 3097348314, 2908742341,
  2718114843, 2525385131, 2330464780, 2133255228, 1933650915, 1731520746, 1526723756, 1319097843, 1108453421, 894567969,
  677169827, 455927217, 230419672, 0]

private def c171_out : List Nat :=
[0, 151635366, 302670715, 453105959, 602941019, 752175824, 900810309, 1048844417, 1196278097, 1343111306,
  1489344007, 1634976170, 1780007771, 1924438792, 2068269221, 2211499054, 2354128290, 2496156935, 2637585000, 2778412503,
  2918639466, 3058265918, 3197291893, 3335717427, 3473542564, 3610767351, 3747391839, 3883416084, 4018840145, 4153664086,
  4287887975, 4421511883, 4554535885, 4686960059, 4818784487, 4950009254, 5080634448, 5210660161, 5340086487, 5468913522,
  5597141364, 5724770118, 5851799888, 5978230779, 6104062900, 6229296361, 6353931273, 6477967750, 6601405908, 6724245862,
  6846487730, 6968131631, 7089177685, 7209626013, 7329476735, 7448729974, 7567385853, 7685444494, 7802906020, 7919770554,
  8036038219, 8151709137, 8266783431, 8381261223, 8495142634, 8608427784, 8721116793, 8833209780, 8944706863, 9055608157,
  9165913777, 9275623836, 9384738446, 9493257715, 9601181752, 9708510664, 9815244564, 9921383559, 10026927756, 10131877257,
  10236232160, 10339992562, 10443158554, 10545730224, 10647707660, 10749090943, 10849880152, 10950075361, 11049676638, 11148684047,
  11247097646, 11344917489, 11442143623, 11538776091, 11634814930, 11730260170, 11825111836, 11919369946, 12013034512, 12106105540,
  12198583029, 12290466972, 12381757356, 12472454158, 12562557348, 12652066887, 12740982730, 12829304821, 12917033097, 13004167484,
  13090707900, 13176654253, 13262006442, 13346764354, 13430927867, 13514496848, 13597471154, 13679850629, 13761635106, 13842824406,
  13923418337, 14003416694, 14082819259, 14161625801, 14239836075, 14317449820, 14394466762, 14470886610, 14546709059, 14621933786,
  14696560451, 14770588697, 14844018149, 14916848414, 14989079078, 15060709708, 15131739850, 15202169029, 15271996747, 15341222483,
  15409845692, 15477865803, 15545282219, 15612094315, 15678301437, 15743902902, 15808897996, 15873285970, 15937066041, 16000237389,
  16062799156, 16124750442, 16186090304, 16246817752, 16306931746, 16366431194, 16425314944, 16483581784, 16541230433, 16598259534,
  16654667648, 16710453241, 16765614671, 16820150167, 16874061132, 16927348950, 16980014987, 17032060952, 17083488701, 17134299529,
  17184494713, 17234075485, 17283043086, 17331398738, 17379143644, 17426278991, 17472805920, 17518725581, 17564039105, 17608747606,
  17652852178, 17696353872, 17739253693, 17781552682, 17823251915, 17864352341, 17904854865, 17944760481, 17984070139, 18022784797,
  18060905535, 18098433217, 18135368660, 18171712691, 18207466176, 18242629905, 18277204647, 18311191155, 18344590160, 18377402377,
  18409628530, 18441269324, 18472325415, 18502797439, 18532686044, 18561991858, 18590715552, 18618857715, 18646418822, 18673399390,
  18699799917, 18725621429, 18750863926, 18775527877, 18799613732, 18823121920, 18846052848, 18868406904, 18890184455, 18911385846,
  18932011367, 18952061321, 18971535990, 18990435634, 19008760492, 19026510779, 19043686653, 19060288287, 19076315829, 19091769407,
  19106649124, 19120955023, 19134687161, 19147845572, 19160430266, 19172441229, 19183878423, 19194741784, 19205031224, 19214746589,
  19223887741, 19232454516, 19240446723, 19247864146, 19254706542, 19260974153, 19266667621, 19271786523, 19276330494, 19280299054,
  19283691692, 19286507958, 19288747282, 19290409062, 19291493222, 19291999093, 19291925975, 19291273136, 19290039808, 19288225192,
  19285828453, 19282848821, 19279285390, 19275137216, 19270403320, 19265082789, 19259174565, 19252677551, 19245590718, 19237912888,
  19229643174, 19220780423, 19211323322, 19201270514, 19190620594, 19179372111, 19167523686, 19155073769, 19142020758, 19128362998,
  19114098781, 19099226475, 19083744257, 19067650247, 19050942505, 19033619227, 19015678451, 18997117843, 18977935321, 18958128658,
  18937695425, 18916633357, 18894939851, 18872612526, 18849648579, 18826045349, 18801800020, 18776909672, 18751371308, 18725181806,
  18698337915, 18670836290, 18642673468, 18613845864, 18584349773, 18554181323, 18523336641, 18491811553, 18459601722, 18426702641,
  18393109619, 18358817768, 18323821998, 18288116991, 18251697195, 18214556800, 18176689789, 18138089758, 18098749977, 18058663365,
  18017822448, 17976219326, 17933845623, 17890692436, 17846750294, 17802009012, 17756457636, 17710084324, 17662876189, 17614819109,
  17565897444, 17516093684, 17465387920, 17413756199, 17361738409, 17309332818, 17256537686, 17203412852, 17149985561, 17096161393,
  17041938545, 16987310928, 16932280967, 16876846803, 16821006556, 16764758325, 16708095803, 16651021441, 16593533279, 16535629334,
  16477307605, 16418561547, 16359384529, 16299783595, 16239765871, 16179310745, 16118411359, 16057084261, 15995322558, 15933128790,
  15870524647, 15807474353, 15743970764, 15680016371, 15615618603, 15550765254, 15485453894, 15419682054, 15353447257, 15286746984,
  15219583788, 15151955121, 15083853229, 15015275456, 14946224390, 14876697342, 14806702233, 14736225680, 14665248696, 14593779221,
  14521814371, 14449444838, 14376496319, 14303049097, 14229100158, 14154646445, 14079684861, 14004212264, 13928225469, 13851721246,
  13774690418, 13697135568, 13619053325, 13540440268, 13461292927, 13381607778, 13301375056, 13220597329, 13139270912, 13057392076,
  12974957009, 12891955384, 12808389757, 12724256159, 12639550531, 12554268760, 12468406666, 12381960002, 12294924446, 12207288680,
  12119055172, 12030219379, 11940776677, 11850722361, 11760051645, 11668847429, 11577178086, 11484862271, 11391909591, 11298299762,
  11204027277, 11109101917, 11013502588, 10917223490, 10820353733, 10722792118, 10624532457, 10525568466, 10425893702, 10325501600,
  10224385476, 10122555619, 10019987859, 9916675066, 9812609915, 9707802952, 9602228487, 9495878721, 9388764353, 9280858435,
  9172210149, 9062772626, 8952517599, 8841436052, 8729518695, 8616756020, 8503159124, 8388697082, 8273359600, 8157136123,
  8040015757, 7922009798, 7803084216, 7683227139, 7562426362, 7440703609, 7318029711, 7194339267, 7069672805, 6944003831,
  6817295210, 6689572777, 6560776349, 6430941325, 6299993283, 6167953397, 6034792846, 5900490777, 5765031248, 5628389951,
  5490541373, 5351466578, 5211141891, 5069542769, 4926645442, 4782417549, 4636855001, 4489902410, 4341527886, 4191697805,
  4040376361, 3887525282, 3733104703, 3577070976, 3419378573, 3259978042, 3098827811, 2935855877, 2771000282, 2604193819,
  2435362762, 2264426185, 2091295387, 1915871482, 1738048518, 1557694923, 1374669136, 1188808286, 999921765, 807785619,
  612126040, 412607667, 208802872, 0]

private def c172_m0 : List Nat :=
[0, 150255920, 299917766, 448985490, 597459049, 745338409, 892623540, 1039314420, 1185411033, 1330913369,
  1475821423, 1620135196, 1763854695, 1906979933, 2049510927, 2191447700, 2332790280, 2473538700, 2613692999, 2753253220,
  2892219411, 3030591624, 3168369915, 3305554345, 3442144978, 3578141882, 3713545130, 3848354796, 3982570959, 4116193701,
  4249223108, 4381659268, 4513502273, 4644752216, 4775409195, 4905473310, 5034944663, 5163823358, 5292109502, 5419803206,
  5546904580, 5673413737, 5799330791, 5924655858, 6049389055, 6173530501, 6297080316, 6420038621, 6542405537, 6664181188,
  6785365697, 6905959188, 7025961785, 7145373613, 7264194798, 7382425464, 7500065736, 7617115739, 7733575598, 7849445436,
  7964725377, 8079415543, 8193516056, 8307027037, 8419948605, 8532280879, 8644023977, 8755178013, 8865743102, 8975719355,
  9085106883, 9193905794, 9302116193, 9409738187, 9516771886, 9623217395, 9729074818, 9834344255, 9939025802, 10043119551,
  10146625592, 10249544009, 10351874886, 10453618302, 10554774331, 10655343043, 10755324502, 10854718768, 10953525895, 11051745933,
  11149378925, 11246424908, 11342883915, 11438755972, 11534041098, 11628739306, 11722850604, 11816374991, 11909312462, 12001663005,
  12093426601, 12184603221, 12275192830, 12365195385, 12454610833, 12543439113, 12631680156, 12719333883, 12806400205, 12892879025,
  12978770235, 13064073718, 13148789344, 13232916975, 13316456461, 13399407641, 13481770342, 13563544378, 13644729552, 13725325652,
  13805332455, 13884749724, 13963577207, 14041814638, 14119461737, 14196518207, 14272983736, 14348857997, 14424140644, 14498831315,
  14572929629, 14646435186, 14719347568, 14791666337, 14863391034, 14934521179, 15005056269, 15074995778, 15144339157, 15213085830,
  15281235196, 15348786626, 15415739463, 15482093019, 15547846577, 15612999385, 15677550658, 15741499574, 15804845271, 15867586848,
  15929723361, 15991253818, 16052177179, 16112492351, 16172198184, 16231293466, 16289776917, 16347647183, 16404902828, 16461542322,
  16517564029, 16572966183, 16627750153, 16681917287, 16735468918, 16788406359, 16840731264, 16892445436, 16943550118, 16994046536,
  17043935873, 17093219319, 17141898047, 17189973212, 17237445951, 17284317358, 17330588534, 17376260563, 17421334512, 17465811428,
  17509692316, 17552978135, 17595669881, 17637768584, 17679275149, 17720190436, 17760515395, 17800250933, 17839397964, 17877957523,
  17915930433, 17953317468, 17990119414, 18026337095, 18061971259, 18097022635, 18131491935, 18165379851, 18198687058, 18231414240,
  18263562063, 18295131144, 18326122081, 18356535483, 18386371942, 18415632090, 18444316478, 18472425545, 18499959772, 18526919622,
  18553306080, 18579119115, 18604359160, 18629026631, 18653121921, 18676645404, 18699597434, 18721978343, 18743788444, 18765027994,
  18785697263, 18805796500, 18825325934, 18844285771, 18862676196, 18880497336, 18897749332, 18914432303, 18930546345, 18946091532,
  18961067878, 18975475411, 18989314135, 19002584032, 19015285060, 19027417152, 19038980217, 19049974139, 19060398738, 19070253848,
  19079539279, 19088254815, 19096400213, 19103975204, 19110980002, 19117415219, 19123280407, 19128575178, 19133299027, 19137451421,
  19141031887, 19144039832, 19146474632, 19148336185, 19149623801, 19150336759, 19150474306, 19150035654, 19149019982, 19147426436,
  19145254226, 19142502426, 19139170074, 19135256172, 19130759788, 19125679846, 19120015231, 19113764897, 19106927647, 19099502578,
  19091488518, 19082884139, 19073688068, 19063898886, 19053515126, 19042535395, 19030958128, 19018781709, 19006004470, 18992624690,
  18978640724, 18964050738, 18948852839, 18933045075, 18916625631, 18899592534, 18881943441, 18863676260, 18844788755, 18825278488,
  18805143186, 18784380238, 18762987256, 18740961431, 18718300094, 18695000425, 18671059499, 18646474314, 18621241745, 18595358537,
  18568821344, 18541626701, 18513771021, 18485250599, 18456061565, 18426200046, 18395661870, 18364442704, 18332538045, 18299943208,
  18266653312, 18232663273, 18197967783, 18162561300, 18126438026, 18089591957, 18052016703, 18013705552, 17974651441, 17934846918,
  17894284104, 17852954651, 17810849685, 17767959766, 17724274745, 17679783708, 17634474859, 17588335361, 17541351151, 17493506654,
  17444784438, 17395164684, 17344623552, 17293698055, 17242386489, 17190687122, 17138598214, 17086179604, 17033458538, 16980340594,
  16926823970, 16872902578, 16818578842, 16763850903, 16708716880, 16653174874, 16597218577, 16540850439, 16484068501, 16426870780,
  16369255275, 16311215441, 16252744648, 16193849938, 16134538438, 16074789537, 16014596376, 15953975502, 15892920024, 15831432481,
  15769534562, 15707190492, 15644393127, 15581144959, 15517453415, 15453306290, 15388701154, 15323635539, 15258106967, 15192112918,
  15125655946, 15058733503, 14991337835, 14923466286, 14855121444, 14786300620, 14717011735, 14647241406, 14576970647, 14506207396,
  14434948770, 14363285461, 14291043166, 14218302169, 14145059454, 14071311966, 13997056606, 13922290233, 13847009662, 13771211664,
  13694887060, 13618038435, 13540662417, 13462755585, 13384314468, 13305335544, 13225809046, 13145737543, 13065117351, 12983944739,
  12902215896, 12819920495, 12737061092, 12653633719, 12569634315, 12485058768, 12399902899, 12314162459, 12227833128, 12140903587,
  12053376304, 11965246736, 11876510259, 11787162168, 11697197676, 11606699684, 11515736565, 11424126974, 11331880519, 11238976914,
  11145410653, 11051191517, 10956298412, 10860725538, 10764562005, 10667706614, 10570153177, 10471895411, 10372926871, 10273240994,
  10172831094, 10071707462, 9969845927, 9867239358, 9763880431, 9659779692, 9554911452, 9449267911, 9342859768, 9235660074,
  9127718013, 9018986715, 8909437913, 8799062590, 8687851457, 8575795006, 8462904334, 8349148517, 8234517260, 8119000008,
  8002585866, 7885286131, 7767066774, 7647915922, 7527821369, 7406804840, 7284837166, 7161852946, 7037892708, 6912929959,
  6786927562, 6659911354, 6531821151, 6402692351, 6272450534, 6141116873, 6008662547, 5875066702, 5740313397, 5604378324,
  5467235970, 5328867399, 5189248936, 5048356039, 4906164936, 4762643267, 4617786943, 4471540576, 4323872277, 4174748420,
  4024133201, 3871988346, 3718273991, 3562946488, 3405960309, 3247266003, 3086821997, 2924556287, 2760406917, 2594306679,
  2426181847, 2255951495, 2083526922, 1908809241, 1731692501, 1552045131, 1369725568, 1184570942, 996390645, 804960723,
  610007368, 411195219, 208096648, 0]

private def c172_out : List Nat :=
[0, 150255532, 299916992, 448984331, 597457507, 745336485, 892621237, 1039311740, 1185407978, 1330909940,
  1475817622, 1620131025, 1763850157, 1906975029, 2049505660, 2191442071, 2332784291, 2473532353, 2613686296, 2753246163,
  2892212002, 3030583865, 3168361808, 3305545892, 3442136181, 3578132743, 3713535651, 3848344979, 3982560806, 4116183214,
  4249212289, 4381648119, 4513490796, 4644740413, 4775397068, 4905460862, 5034931896, 5163810274, 5292096102, 5419789492,
  5546890555, 5673399403, 5799316150, 5924640912, 6049373806, 6173514951, 6297064467, 6420022475, 6542389097, 6664164455,
  6785348673, 6905941875, 7025944186, 7145355730, 7264176633, 7382407019, 7500047013, 7617096740, 7733556325, 7849425892,
  7964705563, 8079395462, 8193495710, 8307006428, 8419927735, 8532259751, 8644002592, 8755156374, 8865721210, 8975697213,
  9085084493, 9193883158, 9302093313, 9409715065, 9516748524, 9623193796, 9729050984, 9834320188, 9939001504, 10043095025,
  10146600839, 10249519031, 10351849685, 10453592880, 10554748691, 10655317187, 10755298432, 10854692486, 10953499404, 11051719234,
  11149352020, 11246397800, 11342856606, 11438728463, 11534013392, 11628711405, 11722822510, 11816346707, 11909283990, 12001634347,
  12093397758, 12184574196, 12275163625, 12365166001, 12454581273, 12543409379, 12631650250, 12719303807, 12806369962, 12892848617,
  12978739664, 13064042985, 13148758452, 13232885926, 13316425257, 13399376284, 13481738834, 13563512722, 13644697749, 13725293705,
  13805300366, 13884717494, 13963544839, 14041782134, 14119429098, 14196485436, 14272950835, 14348824968, 14424107489, 14498798036,
  14572896228, 14646401665, 14719313929, 14791632582, 14863357165, 14934487198, 15005022178, 15074961580, 15144304853, 15213051422,
  15281200686, 15348752016, 15415704755, 15482058216, 15547811680, 15612964397, 15677515580, 15741464408, 15804810020, 15867551514,
  15929687945, 15991218322, 16052141605, 16112456701, 16172162460, 16231257670, 16289741051, 16347611249, 16404866828, 16461506257,
  16517527901, 16572929995, 16627713906, 16681880984, 16735432560, 16788369948, 16840694802, 16892408925, 16943513560, 16994009933,
  17043899227, 17093182632, 17141861321, 17189936448, 17237409151, 17284280523, 17330551667, 17376223666, 17421297586, 17465774475,
  17509655338, 17552941134, 17595632858, 17637731541, 17679238087, 17720153357, 17760478301, 17800213825, 17839360844, 17877920393,
  17915893294, 17953280322, 17990082263, 18026299940, 18061934102, 18096985478, 18131454779, 18165342698, 18198649909, 18231377096,
  18263524926, 18295094016, 18326084963, 18356498377, 18386334849, 18415595012, 18444279417, 18472388502, 18499922749, 18526882619,
  18553269100, 18579082159, 18604322230, 18628989727, 18653085045, 18676608558, 18699560619, 18721941560, 18743751695, 18764991280,
  18785660585, 18805759860, 18825289333, 18844249210, 18862639677, 18880460860, 18897712900, 18914395916, 18930510005, 18946055241,
  18961031637, 18975439221, 18989277998, 19002547949, 19015249032, 19027381180, 19038944302, 19049938283, 19060362942, 19070218114,
  19079503608, 19088219207, 19096364670, 19103939727, 19110944592, 19117379877, 19123245135, 19128539976, 19133263897, 19137416364,
  19140996904, 19144004924, 19146439800, 19148301431, 19149589126, 19150302164, 19150439792, 19150001222, 19148985633, 19147392171,
  19145220046, 19142468333, 19139136069, 19135222256, 19130725961, 19125646109, 19119981586, 19113731345, 19106894189, 19099469215,
  19091455251, 19082850970, 19073654997, 19063865914, 19053482254, 19042502624, 19030925459, 19018749143, 19005972008, 18992592333,
  18978608473, 18964018593, 18948820802, 18933013147, 18916593813, 18899560827, 18881911846, 18863644777, 18844757385, 18825247233,
  18805112046, 18784349215, 18762956350, 18740930643, 18718269425, 18694969876, 18671029071, 18646444008, 18621211562, 18595328478,
  18568791409, 18541596891, 18513741337, 18485221042, 18456032135, 18426170744, 18395632697, 18364413661, 18332509133, 18299914427,
  18266624663, 18232634757, 18197939401, 18162533053, 18126409915, 18089563982, 18051988865, 18013677852, 17974623880, 17934819496,
  17894256823, 17852927512, 17810822688, 17767932912, 17724248034, 17679757141, 17634448437, 17588309085, 17541325021, 17493480672,
  17444758604, 17395138999, 17344598016, 17293672669, 17242361252, 17190662034, 17138573275, 17086154814, 17033433897, 16980316103,
  16926799629, 16872878386, 16818554799, 16763827009, 16708693136, 16653151279, 16597195131, 16540827143, 16484045354, 16426847783,
  16369232428, 16311192743, 16252722099, 16193827538, 16134516187, 16074767435, 16014574423, 15953953698, 15892898369, 15831410975,
  15769513206, 15707169285, 15644372069, 15581124050, 15517432655, 15453285679, 15388680692, 15323615226, 15258086803, 15192092903,
  15125636081, 15058713787, 14991318268, 14923446868, 14855102175, 14786281501, 14716992765, 14647222586, 14576951976, 14506188875,
  14434930398, 14363267239, 14291025094, 14218284246, 14145041680, 14071294341, 13997039130, 13922272906, 13846992484, 13771194635,
  13694870181, 13618021705, 13540645836, 13462739153, 13384298186, 13305319411, 13225793063, 13145721710, 13065101667, 12983929205,
  12902200511, 12819905260, 12737046007, 12653618783, 12569619529, 12485044132, 12399888412, 12314148121, 12227818939, 12140889547,
  12053362413, 11965232994, 11876496666, 11787148724, 11697184381, 11606686539, 11515723569, 11424114128, 11331867822, 11238964366,
  11145398255, 11051179269, 10956286314, 10860713589, 10764550206, 10667694964, 10570141676, 10471884059, 10372915668, 10273229940,
  10172820190, 10071696707, 9969835321, 9867228902, 9763870125, 9659769535, 9554901444, 9449258052, 9342850058, 9235650514,
  9127708602, 9018977453, 8909428800, 8799053627, 8687842644, 8575786342, 8462895819, 8349140151, 8234509043, 8118991940,
  8002577948, 7885278363, 7767059155, 7647908452, 7527814048, 7406797668, 7284830144, 7161846073, 7037885985, 6912923385,
  6786921137, 6659905078, 6531815024, 6402686374, 6272444706, 6141111194, 6008657017, 5875061322, 5740308167, 5604373244,
  5467231039, 5328862618, 5189244305, 5048351557, 4906160603, 4762639084, 4617782909, 4471536692, 4323868542, 4174744835,
  4024129765, 3871985060, 3718270855, 3562943502, 3405957472, 3247263315, 3086819458, 2924553897, 2760404676, 2594304587,
  2426179904, 2255949701, 2083525277, 1908807746, 1731691156, 1552043935, 1369724522, 1184570046, 996389898, 804960126,
  610006920, 411194920, 208096498, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 503 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 373 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 92176176 92890720 1000000 tailC_130_1024 373 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 235994037466 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    235994037466 * 714544 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 503, (runPrimalTours 503 130 1024 80 (gsInitList180 503)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 503) (b := 130) (epsP := 1024) (s_sub_b := 373) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 92176176) (bp := 92890720) (p := 714544) (q := 1000000)
    (D := 1000000000) (A := 235994037466) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 503 171 44000 7 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 332) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 503 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 331) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 503 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 331) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 503 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 503 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 503 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 503 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 503 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 503 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 503 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 503 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 150255530 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 503 W14_D_FIN W14_EPS_172 (runCone 503 w14OuterCone c172_out) = 150255530 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 150255530 D24 (880574 * 880574) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 503 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 503 503 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 503 503 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 503, (gsSchedUQ24_180 503 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 503 w14OuterStages = (runPrimalTours 503 172 W14_EPS_172 23 (runPrimalTours 503 171 W14_EPS_172 7 (runPrimalTours 503 130 W14_EPS_PRE 80 (gsInitList180 503)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 503 w14OuterStages = (runPrimalTours 503 172 44000 23 (runPrimalTours 503 171 44000 7 (runPrimalTours 503 130 1024 80 (gsInitList180 503)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 503, (runPrimalTours 503 171 44000 7 (runPrimalTours 503 130 1024 80 (gsInitList180 503))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 503 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 503) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 503) (le_refl 503)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 503) (le_refl 503)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 150255530 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 503 W14_D_FIN W14_EPS_172
            (runCone 503 w14OuterCone (gsSchedUQ24_180 503 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 503 W14_D_FIN W14_EPS_172 (runCone 503 w14OuterCone c172_out) := hmono_n
      _ = 150255530 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((150255530 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((880574 * 880574 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
