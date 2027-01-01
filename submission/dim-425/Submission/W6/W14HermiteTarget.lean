import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 425` Hermite Multiplier (`gamma = 446648 / 10000 = 44.664800`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x20` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `127479405` (`gamma_exact = 44.664648 <= 44.664800`).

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
def W14_GAMMA_NUM : Nat := 446648
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 20 W14_EPS_172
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
[0, 1070976512, 2136901248, 3197774208, 4253595392, 5304364800, 6350082432, 7390748288, 8426362368, 9456924672,
  10482435200, 11502893952, 12518300928, 13528656128, 14533959552, 15534211200, 16529411072, 17519559168, 18504655488, 19484700032,
  20459692800, 21429633792, 22394523008, 23354360448, 24309146112, 25258880000, 26203562112, 27143192448, 28077771008, 29007297792,
  29931772800, 30851196032, 31765567488, 32674887168, 33579155072, 34478371200, 35372535552, 36261648128, 37145708928, 38024717952,
  38898675200, 39767580672, 40631434368, 41490236288, 42343986432, 43192684800, 44036331392, 44874926208, 45708469248, 46536960512,
  47360400000, 48178787712, 48992123648, 49800407808, 50603640192, 51401820800, 52194949632, 52983026688, 53766051968, 54544025472,
  55316947200, 56084817152, 56847635328, 57605401728, 58358116352, 59105779200, 59848390272, 60585949568, 61318457088, 62045912832,
  62768316800, 63485668992, 64197969408, 64905218048, 65607414912, 66304560000, 66996653312, 67683694848, 68365684608, 69042622592,
  69714508800, 70381343232, 71043125888, 71699856768, 72351535872, 72998163200, 73639738752, 74276262528, 74907734528, 75534154752,
  76155523200, 76771839872, 77383104768, 77989317888, 78590479232, 79186588800, 79777646592, 80363652608, 80944606848, 81520509312,
  82091360000, 82657158912, 83217906048, 83773601408, 84324244992, 84869836800, 85410376832, 85945865088, 86476301568, 87001686272,
  87522019200, 88037300352, 88547529728, 89052707328, 89552833152, 90047907200, 90537929472, 91022899968, 91502818688, 91977685632,
  92447500800, 92912264192, 93371975808, 93826635648, 94276243712, 94720800000, 95160304512, 95594757248, 96024158208, 96448507392,
  96867804800, 97282050432, 97691244288, 98095386368, 98494476672, 98888515200, 99277501952, 99661436928, 100040320128, 100414151552,
  100782931200, 101146659072, 101505335168, 101858959488, 102207532032, 102551052800, 102889521792, 103222939008, 103551304448, 103874618112,
  104192880000, 104506090112, 104814248448, 105117355008, 105415409792, 105708412800, 105996364032, 106279263488, 106557111168, 106829907072,
  107097651200, 107360343552, 107617984128, 107870572928, 108118109952, 108360595200, 108598028672, 108830410368, 109057740288, 109280018432,
  109497244800, 109709419392, 109916542208, 110118613248, 110315632512, 110507600000, 110694515712, 110876379648, 111053191808, 111224952192,
  111391660800, 111553317632, 111709922688, 111861475968, 112007977472, 112149427200, 112285825152, 112417171328, 112543465728, 112664708352,
  112780899200, 112892038272, 112998125568, 113099161088, 113195144832, 113286076800, 113371956992, 113452785408, 113528562048, 113599286912,
  113664960000, 113725581312, 113781150848, 113831668608, 113877134592, 113917548800, 113952911232, 113983221888, 114008480768, 114028687872,
  114043843200, 114053946752, 114058998528, 114058998528, 114053946752, 114043843200, 114028687872, 114008480768, 113983221888, 113952911232,
  113917548800, 113877134592, 113831668608, 113781150848, 113725581312, 113664960000, 113599286912, 113528562048, 113452785408, 113371956992,
  113286076800, 113195144832, 113099161088, 112998125568, 112892038272, 112780899200, 112664708352, 112543465728, 112417171328, 112285825152,
  112149427200, 112007977472, 111861475968, 111709922688, 111553317632, 111391660800, 111224952192, 111053191808, 110876379648, 110694515712,
  110507600000, 110315632512, 110118613248, 109916542208, 109709419392, 109497244800, 109280018432, 109057740288, 108830410368, 108598028672,
  108360595200, 108118109952, 107870572928, 107617984128, 107360343552, 107097651200, 106829907072, 106557111168, 106279263488, 105996364032,
  105708412800, 105415409792, 105117355008, 104814248448, 104506090112, 104192880000, 103874618112, 103551304448, 103222939008, 102889521792,
  102551052800, 102207532032, 101858959488, 101505335168, 101146659072, 100782931200, 100414151552, 100040320128, 99661436928, 99277501952,
  98888515200, 98494476672, 98095386368, 97691244288, 97282050432, 96867804800, 96448507392, 96024158208, 95594757248, 95160304512,
  94720800000, 94276243712, 93826635648, 93371975808, 92912264192, 92447500800, 91977685632, 91502818688, 91022899968, 90537929472,
  90047907200, 89552833152, 89052707328, 88547529728, 88037300352, 87522019200, 87001686272, 86476301568, 85945865088, 85410376832,
  84869836800, 84324244992, 83773601408, 83217906048, 82657158912, 82091360000, 81520509312, 80944606848, 80363652608, 79777646592,
  79186588800, 78590479232, 77989317888, 77383104768, 76771839872, 76155523200, 75534154752, 74907734528, 74276262528, 73639738752,
  72998163200, 72351535872, 71699856768, 71043125888, 70381343232, 69714508800, 69042622592, 68365684608, 67683694848, 66996653312,
  66304560000, 65607414912, 64905218048, 64197969408, 63485668992, 62768316800, 62045912832, 61318457088, 60585949568, 59848390272,
  59105779200, 58358116352, 57605401728, 56847635328, 56084817152, 55316947200, 54544025472, 53766051968, 52983026688, 52194949632,
  51401820800, 50603640192, 49800407808, 48992123648, 48178787712, 47360400000, 46536960512, 45708469248, 44874926208, 44036331392,
  43192684800, 42343986432, 41490236288, 40631434368, 39767580672, 38898675200, 38024717952, 37145708928, 36261648128, 35372535552,
  34478371200, 33579155072, 32674887168, 31765567488, 30851196032, 29931772800, 29007297792, 28077771008, 27143192448, 26203562112,
  25258880000, 24309146112, 23354360448, 22394523008, 21429633792, 20459692800, 19484700032, 18504655488, 17519559168, 16529411072,
  15534211200, 14533959552, 13528656128, 12518300928, 11502893952, 10482435200, 9456924672, 8426362368, 7390748288, 6350082432,
  5304364800, 4253595392, 3197774208, 2136901248, 1070976512, 0]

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
[0, 153881647, 307044841, 459489605, 611215959, 762223921, 912513506, 1062084726, 1210937590, 1359072104,
  1506488271, 1653186090, 1799165555, 1944426658, 2088969386, 2232793721, 2375899640, 2518287115, 2659956113, 2800906596,
  2941138519, 3080651830, 3219446472, 3357522380, 3494879482, 3631517698, 3767436939, 3902637109, 4037118101, 4170879799,
  4303922077, 4436244798, 4567847813, 4698730961, 4828894067, 4958336942, 5087059382, 5215061167, 5342342058, 5468901836,
  5594740298, 5719857260, 5844252553, 5967926025, 6090877539, 6213106979, 6334614240, 6455399231, 6575461876, 6694802113,
  6813419893, 6931315181, 7048487955, 7164938205, 7280665933, 7395671152, 7509953888, 7623514177, 7736352065, 7848467609,
  7959860875, 8070531940, 8180480888, 8289707813, 8398212817, 8505996010, 8613057509, 8719397439, 8825015932, 8929913127,
  9034089168, 9137544205, 9240278394, 9342291897, 9443584879, 9544157510, 9644009964, 9743142419, 9841555057, 9939248068,
  10036221653, 10132476016, 10228011361, 10322827894, 10416925821, 10510305349, 10602966683, 10694910028, 10786135594, 10876643589,
  10966434219, 11055507687, 11143864195, 11231503940, 11318427116, 11404633915, 11490124524, 11574899126, 11658957899, 11742301017,
  11824928648, 11906840954, 11988038092, 12068520211, 12148287457, 12227339969, 12305677878, 12383301307, 12460210369, 12536405168,
  12611885800, 12686652350, 12760704892, 12834043488, 12906668190, 12978579039, 13049776062, 13120259273, 13190028672, 13259084248,
  13327425976, 13395053812, 13461967699, 13528167563, 13593653311, 13658424836, 13722482009, 13785824686, 13848452700, 13910365865,
  13971563975, 14032046800, 14091814088, 14150865564, 14209200928, 14266819854, 14323721990, 14379906957, 14435374346, 14490123719,
  14544154609, 14597466515, 14650058904, 14701931206, 14753082815, 14803513086, 14853221335, 14902206834, 14950468813, 14998006454,
  15044818892, 15090905210, 15136264438, 15180895546, 15224797446, 15267968984, 15310408937, 15352116009, 15393088826, 15433325929,
  15472825766, 15511586686, 15549606929, 15586884612, 15623417719, 15659204080, 15694241352, 15728526979, 15762063084, 15794851835,
  15826895280, 15858195306, 15888753845, 15918572793, 15947654729, 15976000872, 16003613047, 16030493044, 16056642616, 16082063476,
  16106757303, 16130725736, 16153970378, 16176492749, 16198294377, 16219376751, 16239741325, 16259389513, 16278322692, 16296542152,
  16314049195, 16330845083, 16346931041, 16362308254, 16376977819, 16390940844, 16404198398, 16416751511, 16428601173, 16439748335,
  16450193908, 16459938761, 16468983672, 16477329430, 16484976783, 16491926439, 16498179064, 16503735282, 16508596350, 16512764041,
  16516238719, 16519020820, 16521110621, 16522508354, 16523214324, 16523228672, 16522551493, 16521183567, 16519124890, 16516375410,
  16512935027, 16508803593, 16503980910, 16498466730, 16492260887, 16485363030, 16477772755, 16469489607, 16460513213, 16450843007,
  16440478368, 16429418760, 16417663446, 16405212072, 16392063926, 16378218085, 16363673564, 16348429313, 16332484218, 16315837258,
  16298487184, 16280432675, 16261672341, 16242204719, 16222028443, 16201141897, 16179543385, 16157231131, 16134203541, 16110458807,
  16085994633, 16060809053, 16034899912, 16008264786, 15980901468, 15952807307, 15923979943, 15894416463, 15864114138, 15833070041,
  15801281105, 15768744166, 15735455896, 15701412798, 15666611256, 15631047499, 15594717599, 15557617473, 15519742823, 15481089351,
  15441652368, 15401426976, 15360408057, 15318590256, 15275967966, 15232535318, 15188286152, 15143214006, 15097312089, 15050573343,
  15002990212, 14954554721, 14905258443, 14855092449, 14804047258, 14752112782, 14699278253, 14645532173, 14590862124, 14535254699,
  14478695348, 14421168175, 14362655693, 14303138461, 14242594635, 14180999304, 14118322771, 14055170590, 13991550683, 13927449671,
  13862848570, 13797755321, 13732167043, 13666174432, 13599603187, 13532533595, 13464962643, 13396887279, 13328304407, 13259210890,
  13189603545, 13119479147, 13048828520, 12977654252, 12905952975, 12833721271, 12760955673, 12687652662, 12613802475, 12539407685,
  12464464611, 12388969527, 12312918624, 12236301581, 12159120957, 12081372788, 12003053019, 11924157541, 11844682179, 11764622689,
  11683974755, 11602727064, 11520882088, 11438435289, 11355382048, 11271717665, 11187437359, 11102624036, 11017346074, 10931422135,
  10844861831, 10757644883, 10669765790, 10581234340, 10492029445, 10402145312, 10311671057, 10220505488, 10128642424, 10036075589,
  9942798545, 9848804737, 9754087488, 9658657095, 9562489395, 9465577267, 9367913395, 9269508334, 9170336403, 9070389813,
  8969679272, 8868177842, 8765934716, 8662903035, 8559054543, 8454380235, 8348870833, 8242516841, 8135329369, 8027277506,
  7918350970, 7808539221, 7697831378, 7586238753, 7473727332, 7360285258, 7245900343, 7130594329, 7014338066, 6897066171,
  6778819192, 6659570657, 6539283451, 6417983433, 6295610443, 6172199905, 6047677424, 5922064201, 5795331444, 5667458330,
  5538428949, 5408219028, 5276803090, 5144162238, 5010272837, 4875110387, 4738651164, 4600862857, 4461741430, 4321231552,
  4179301394, 4035917398, 3891043830, 3744642495, 3596673613, 3447093629, 3295857118, 3142914741, 2988225052, 2831716187,
  2673326348, 2512988506, 2350629139, 2186167558, 2019515338, 1850573917, 1679237735, 1505375697, 1328846838, 1149489056,
  967112765, 781495444, 592365433, 399390954, 202151540, 0]

private def eVec130 : List Nat :=
[0, 11742697, 23426938, 35052314, 46618421, 58124862, 69571243, 80957176, 92282278, 103546172,
  114748483, 125888844, 136966892, 147982268, 158934620, 169823599, 180648861, 191410068, 202106885, 212738985,
  223306042, 233807737, 244243755, 254613787, 264917527, 275154673, 285324931, 295428008, 305463618, 315431479,
  325331313, 335162846, 344925810, 354619940, 364244978, 373800666, 383286756, 392702999, 402049154, 411324987,
  420530270, 429664785, 438728320, 447720672, 456641643, 465491045, 474268695, 482974417, 491608044, 500169414,
  508658372, 517074771, 525418469, 533689330, 541887226, 550012035, 558063641, 566041934, 573946809, 581778169,
  589535921, 597219980, 604830263, 612366696, 619829210, 627217740, 634532227, 641772618, 648938864, 656030923,
  663048755, 669992329, 676861615, 683656590, 690377236, 697023538, 703595487, 710093078, 716516311, 722865189,
  729139722, 735339922, 741465805, 747517393, 753494710, 759397786, 765226654, 770981351, 776661916, 782268396,
  787800837, 793259292, 798643817, 803954470, 809191313, 814354412, 819443837, 824459660, 829401957, 834270806,
  839066290, 843788494, 848437505, 853013416, 857516320, 861946313, 866303497, 870587973, 874799846, 878939226,
  883006221, 887000946, 890923516, 894774049, 898552666, 902259490, 905894647, 909458264, 912950472, 916371402,
  919721189, 922999970, 926207883, 929345069, 932411671, 935407834, 938333705, 941189431, 943975165, 946691057,
  949337263, 951913938, 954421239, 956859327, 959228362, 961528506, 963759925, 965922783, 968017248, 970043488,
  972001675, 973891979, 975714573, 977469632, 979157332, 980777849, 982331362, 983818051, 985238094, 986591676,
  987878978, 989100186, 990255483, 991345056, 992369093, 993327782, 994221312, 995049873, 995813657, 996512855,
  997147661, 997718269, 998224872, 998667667, 999046849, 999362617, 999615166, 999804696, 999931692, 999996634,
  1000000000, 999942264, 999823895, 999645360, 999407122, 999109640, 998753369, 998338763, 997866269, 997336334,
  996749398, 996105901, 995406276, 994650958, 993840372, 992974946, 992055100, 991081253, 990053820, 988973215,
  987839845, 986654117, 985416433, 984127193, 982786794, 981395630, 979954089, 978462562, 976921430, 975331077,
  973691881, 972004218, 970268460, 968484978, 966654138, 964776305, 962851840, 960881102, 958864447, 956802228,
  954694796, 952542498, 950345680, 948104684, 945819850, 943491515, 941120014, 938705678, 936248838, 933749819,
  931208948, 928626545, 926002930, 923338420, 920633330, 917887972, 915102655, 912277687, 909413373, 906510016,
  903567915, 900587370, 897568675, 894512125, 891418010, 888286619, 885118239, 881913155, 878671649, 875394001,
  872080489, 868731389, 865346974, 861927517, 858473287, 854984552, 851461576, 847904623, 844313956, 840689832,
  837032509, 833342243, 829619287, 825863893, 822076310, 818256785, 814405565, 810522893, 806609011, 802664160,
  798688576, 794682498, 790646159, 786579793, 782483629, 778357898, 774202827, 770018641, 765805564, 761563820,
  757293627, 752995206, 748668773, 744314543, 739932731, 735523549, 731087207, 726623914, 722133878, 717617304,
  713074396, 708505356, 703910387, 699289687, 694643455, 689971886, 685275176, 680553517, 675807103, 671036122,
  666240766, 661421219, 656577670, 651710302, 646819299, 641904843, 636967114, 632029385, 627091656, 622153927,
  617216198, 612278469, 607340740, 602403011, 597465282, 592527553, 587589824, 582652095, 577714366, 572776637,
  567838908, 562901179, 557963450, 553025721, 548087992, 543150263, 538212534, 533274805, 528337076, 523399347,
  518461618, 513523889, 508586160, 503648431, 498710702, 493772973, 488835244, 483897515, 478959786, 474022057,
  469084328, 464146599, 459208870, 454271141, 449333412, 444395683, 439457954, 434520225, 429582496, 424644767,
  419707038, 414769309, 409831580, 404893851, 399956122, 395018393, 390080664, 385142935, 380205206, 375267477,
  370329748, 365392019, 360454290, 355516560, 350578830, 345641100, 340703370, 335765640, 330827910, 325890180,
  320952450, 316014720, 311076990, 306139260, 301201530, 296263800, 291326070, 286388340, 281450610, 276512880,
  271575150, 266637420, 261699690, 256761960, 251824230, 246886500, 241948770, 237011040, 232073310, 227135580,
  222197850, 217260120, 212322390, 207384660, 202446930, 197509200, 192571470, 187633740, 182696010, 177758280,
  172820550, 167882820, 162945090, 158007360, 153069630, 148131900, 143194170, 138256440, 133318710, 128380980,
  123443250, 118505520, 113567790, 108630060, 103692330, 98754600, 93816870, 88879140, 83941410, 79003680,
  74065950, 69128220, 64190490, 59252760, 54315030, 49377300, 44439570, 39501840, 34564110, 29626380,
  24688650, 19750920, 14813190, 9875460, 4937730, 0]

private def u130 : List Nat :=
[0, 153881648, 307044842, 459489606, 611215960, 762223922, 912513507, 1062084727, 1210937591, 1359072105,
  1506488272, 1653186091, 1799165556, 1944426659, 2088969387, 2232793722, 2375899641, 2518287116, 2659956114, 2800906597,
  2941138520, 3080651831, 3219446473, 3357522381, 3494879483, 3631517699, 3767436940, 3902637110, 4037118102, 4170879800,
  4303922078, 4436244799, 4567847814, 4698730962, 4828894068, 4958336943, 5087059383, 5215061168, 5342342059, 5468901837,
  5594740299, 5719857261, 5844252554, 5967926026, 6090877540, 6213106980, 6334614241, 6455399232, 6575461877, 6694802114,
  6813419894, 6931315182, 7048487956, 7164938206, 7280665934, 7395671153, 7509953889, 7623514178, 7736352066, 7848467610,
  7959860876, 8070531941, 8180480889, 8289707814, 8398212818, 8505996011, 8613057510, 8719397440, 8825015933, 8929913128,
  9034089169, 9137544206, 9240278395, 9342291898, 9443584880, 9544157511, 9644009965, 9743142420, 9841555058, 9939248069,
  10036221654, 10132476017, 10228011362, 10322827895, 10416925822, 10510305350, 10602966684, 10694910029, 10786135595, 10876643590,
  10966434220, 11055507688, 11143864196, 11231503941, 11318427117, 11404633916, 11490124525, 11574899127, 11658957900, 11742301018,
  11824928649, 11906840955, 11988038093, 12068520212, 12148287458, 12227339970, 12305677879, 12383301308, 12460210370, 12536405169,
  12611885801, 12686652351, 12760704893, 12834043489, 12906668191, 12978579040, 13049776063, 13120259274, 13190028673, 13259084249,
  13327425977, 13395053813, 13461967700, 13528167564, 13593653312, 13658424837, 13722482010, 13785824687, 13848452701, 13910365866,
  13971563976, 14032046801, 14091814089, 14150865565, 14209200929, 14266819855, 14323721991, 14379906958, 14435374347, 14490123720,
  14544154610, 14597466516, 14650058905, 14701931207, 14753082816, 14803513087, 14853221336, 14902206835, 14950468814, 14998006455,
  15044818893, 15090905211, 15136264439, 15180895547, 15224797447, 15267968985, 15310408938, 15352116010, 15393088827, 15433325930,
  15472825767, 15511586687, 15549606930, 15586884613, 15623417720, 15659204081, 15694241353, 15728526980, 15762063085, 15794851836,
  15826895281, 15858195307, 15888753846, 15918572794, 15947654730, 15976000873, 16003613048, 16030493045, 16056642617, 16082063477,
  16106757304, 16130725737, 16153970379, 16176492750, 16198294378, 16219376752, 16239741326, 16259389514, 16278322693, 16296542153,
  16314049196, 16330845084, 16346931042, 16362308255, 16376977820, 16390940845, 16404198399, 16416751512, 16428601174, 16439748336,
  16450193909, 16459938762, 16468983673, 16477329431, 16484976784, 16491926440, 16498179065, 16503735283, 16508596351, 16512764042,
  16516238720, 16519020821, 16521110622, 16522508355, 16523214325, 16523228673, 16522551494, 16521183568, 16519124891, 16516375411,
  16512935028, 16508803594, 16503980911, 16498466731, 16492260888, 16485363031, 16477772756, 16469489608, 16460513214, 16450843008,
  16440478369, 16429418761, 16417663447, 16405212073, 16392063927, 16378218086, 16363673565, 16348429314, 16332484219, 16315837259,
  16298487185, 16280432676, 16261672342, 16242204720, 16222028444, 16201141898, 16179543386, 16157231132, 16134203542, 16110458808,
  16085994634, 16060809054, 16034899913, 16008264787, 15980901469, 15952807308, 15923979944, 15894416464, 15864114139, 15833070042,
  15801281106, 15768744167, 15735455897, 15701412799, 15666611257, 15631047500, 15594717600, 15557617474, 15519742824, 15481089352,
  15441652369, 15401426977, 15360408058, 15318590257, 15275967967, 15232535319, 15188286153, 15143214007, 15097312090, 15050573344,
  15002990213, 14954554722, 14905258444, 14855092450, 14804047259, 14752112783, 14699278254, 14645532174, 14590862125, 14535254700,
  14478695349, 14421168176, 14362655694, 14303138462, 14242594636, 14180999305, 14118322772, 14055170591, 13991550684, 13927449672,
  13862848571, 13797755322, 13732167044, 13666174433, 13599603188, 13532533596, 13464962644, 13396887280, 13328304408, 13259210891,
  13189603546, 13119479148, 13048828521, 12977654253, 12905952976, 12833721272, 12760955674, 12687652663, 12613802476, 12539407686,
  12464464612, 12388969528, 12312918625, 12236301582, 12159120958, 12081372789, 12003053020, 11924157542, 11844682180, 11764622690,
  11683974756, 11602727065, 11520882089, 11438435290, 11355382049, 11271717666, 11187437360, 11102624037, 11017346075, 10931422136,
  10844861832, 10757644884, 10669765791, 10581234341, 10492029446, 10402145313, 10311671058, 10220505489, 10128642425, 10036075590,
  9942798546, 9848804738, 9754087489, 9658657096, 9562489396, 9465577268, 9367913396, 9269508335, 9170336404, 9070389814,
  8969679273, 8868177843, 8765934717, 8662903036, 8559054544, 8454380236, 8348870834, 8242516842, 8135329370, 8027277507,
  7918350971, 7808539222, 7697831379, 7586238754, 7473727333, 7360285259, 7245900344, 7130594330, 7014338067, 6897066172,
  6778819193, 6659570658, 6539283452, 6417983434, 6295610444, 6172199906, 6047677425, 5922064202, 5795331445, 5667458331,
  5538428950, 5408219029, 5276803091, 5144162239, 5010272838, 4875110388, 4738651165, 4600862858, 4461741431, 4321231553,
  4179301395, 4035917399, 3891043831, 3744642496, 3596673614, 3447093630, 3295857119, 3142914742, 2988225053, 2831716188,
  2673326349, 2512988507, 2350629140, 2186167559, 2019515339, 1850573918, 1679237736, 1505375698, 1328846839, 1149489057,
  967112766, 781495445, 592365434, 399390955, 202151541, 0]

private def c172_m0 : List Nat :=
[0, 127479732, 254371756, 380676156, 506393016, 631522414, 756064425, 880019119, 1003386561, 1126166810,
  1248359920, 1369965940, 1490984914, 1611416880, 1731261869, 1850519907, 1969191015, 2087275205, 2204772484, 2321682852,
  2438006304, 2553742828, 2668892404, 2783455005, 2897430595, 3010819130, 3123620558, 3235834818, 3347461841, 3458501548,
  3568953850, 3678818649, 3788095838, 3896785299, 4004886904, 4112400513, 4219325978, 4325663136, 4431411815, 4536571829,
  4641142980, 4745125058, 4848517838, 4951321084, 5053534543, 5155157950, 5256191024, 5356633470, 5456484975, 5555745211,
  5654413833, 5752490478, 5849974766, 5946866297, 6043164653, 6138869395, 6233980065, 6328496182, 6422417244, 6515742726,
  6608472077, 6700604722, 6792140059, 6883077460, 6973416268, 7063155795, 7152295323, 7240834101, 7328771344, 7416106229,
  7502837895, 7588965441, 7674487922, 7759404347, 7843713676, 7927414815, 8010506615, 8092987863, 8174857280, 8256113512,
  8336755122, 8416780581, 8496188253, 8574976372, 8653146306, 8730699404, 8807636998, 8883960402, 8959671270, 9034771405,
  9109262049, 9183144429, 9256419728, 9329089136, 9401153825, 9472614951, 9543473650, 9613731017, 9683388153, 9752446142,
  9820906050, 9888768925, 9956035771, 10022707548, 10088785251, 10154269911, 10219162433, 10283463677, 10347174593, 10410296087,
  10472829074, 10534774589, 10596133454, 10656906444, 10717094345, 10776697980, 10835718098, 10894155428, 10952010682, 11009284552,
  11065977712, 11122090847, 11177624622, 11232579655, 11286956544, 11340755898, 11393978308, 11446624407, 11498694746, 11550189764,
  11601109942, 11651455742, 11701228150, 11750427134, 11799053129, 11847106549, 11894587788, 11941497220, 11987835198, 12033602055,
  12078798104, 12123423601, 12167478817, 12210964001, 12253879382, 12296225166, 12338001537, 12379208623, 12419846565, 12459915481,
  12499415469, 12538346602, 12576708893, 12614502371, 12651727040, 12688382882, 12724469854, 12759987890, 12794936898, 12829316764,
  12863127306, 12896368360, 12929039734, 12961141213, 12992672553, 13023633486, 13054024226, 13083845384, 13113096514, 13141777226,
  13169887016, 13197425351, 13224391758, 13250785643, 13276606383, 13301853876, 13326527432, 13350626330, 13374149816, 13397097103,
  13419467370, 13441259763, 13462473492, 13483107631, 13503161218, 13522633254, 13541522808, 13559828803, 13577550125, 13594685728,
  13611234416, 13627195284, 13642567161, 13657348719, 13671538585, 13685135339, 13698137515, 13710543720, 13722352388, 13733561904,
  13744170601, 13754176757, 13763578726, 13772374674, 13780562710, 13788140880, 13795107371, 13801460208, 13807197049, 13812315802,
  13816814231, 13820689898, 13823940529, 13826563515, 13828556466, 13829916574, 13830641170, 13830727434, 13830172440, 13828973187,
  13827126551, 13824629275, 13821478014, 13817669303, 13813199554, 13808065064, 13802261961, 13795786373, 13788634128, 13780800893,
  13772282165, 13763073258, 13753169292, 13742565183, 13731255623, 13719235070, 13706497726, 13693037586, 13678848261, 13663923040,
  13648254858, 13631836264, 13614659379, 13596715855, 13577996818, 13558492828, 13538193735, 13517088627, 13495165706, 13472412136,
  13448813854, 13424355285, 13399018996, 13372785170, 13345629966, 13318090397, 13290164758, 13261851318, 13233148337, 13204115654,
  13174780515, 13145048499, 13114917803, 13084382338, 13053444529, 13022102517, 12990354422, 12958198343, 12925627973, 12892645763,
  12859249752, 12825437959, 12791208382, 12756554475, 12721469609, 12685960826, 12650035253, 12613672279, 12576865045, 12539630098,
  12501960547, 12463858931, 12425346940, 12386388797, 12346977359, 12307115118, 12266809501, 12226048303, 12184829095, 12143149407,
  12101006762, 12058398640, 12015327596, 11971791081, 11927781341, 11883295720, 11838336805, 11792901909, 11746998951, 11700614550,
  11653729718, 11606352395, 11558479696, 11510202315, 11461345948, 11411990878, 11362134091, 11311772530, 11260903097, 11209522651,
  11157628008, 11105215937, 11052277261, 10998814563, 10944824472, 10890303567, 10835248378, 10779655381, 10723514811, 10666829236,
  10609594971, 10551808287, 10493465371, 10434555898, 10375082423, 10315040977, 10254427501, 10193237882, 10131467940, 10069113427,
  10006170023, 9942626409, 9878485053, 9813741412, 9748390862, 9682428698, 9615850133, 9548738069, 9481160877, 9412937214,
  9344076686, 9274559009, 9204378676, 9133545468, 9062038291, 8989851345, 8917073740, 8843604276, 8769436766, 8694564927,
  8618982314, 8542682364, 8465658392, 8387920687, 8309445079, 8230224438, 8150251439, 8069536627, 7988054314, 7905796700,
  7822774484, 7738960718, 7654404584, 7569059213, 7482896338, 7395906943, 7308081738, 7219411214, 7129906469, 7039536579,
  6948291249, 6856159924, 6763131710, 6669217903, 6574384473, 6478619548, 6381910923, 6284280321, 6185698575, 6086100283,
  5985525973, 5883949151, 5781332681, 5677702400, 5572998124, 5467255252, 5360399362, 5252451628, 5143383229, 5033173312,
  4921805935, 4809256790, 4695500363, 4580517720, 4464285185, 4346778215, 4227973039, 4107837298, 3986366902, 3863506463,
  3739224091, 3613486162, 3486256870, 3357497943, 3227169516, 3095227941, 2961627689, 2826319310, 2689261231, 2550381448,
  2409618005, 2266903694, 2122164789, 1975320364, 1826281718, 1674949965, 1521219153, 1364957710, 1206024075, 1044255377,
  879461008, 711417014, 539849586, 364423364, 184710720, 0]

private def c172_out : List Nat :=
[0, 127479407, 254371108, 380675187, 506391728, 631520810, 756062507, 880016889, 1003384021, 1126163962,
  1248356766, 1369962483, 1490981156, 1611412823, 1731257515, 1850515259, 1969186074, 2087269974, 2204766966, 2321677049,
  2438000218, 2553736461, 2668885759, 2783448084, 2897423400, 3010811663, 3123612821, 3235826814, 3347453572, 3458493016,
  3568945057, 3678809598, 3788086532, 3896775740, 4004877093, 4112390453, 4219315671, 4325652585, 4431401021, 4536560795,
  4641131708, 4745113550, 4848506097, 4951309112, 5053522343, 5155145524, 5256178375, 5356620599, 5456471885, 5555731904,
  5654400311, 5752476744, 5849960822, 5946852146, 6043150297, 6138854836, 6233965305, 6328481224, 6422402090, 6515727378,
  6608456537, 6700588993, 6792124144, 6883061361, 6973399986, 7063139333, 7152278684, 7240817287, 7328754357, 7416089071,
  7502820569, 7588947949, 7674470266, 7759386529, 7843695698, 7927396680, 8010488325, 8092969421, 8174838688, 8256094772,
  8336736237, 8416761553, 8496169084, 8574957064, 8653126862, 8730679826, 8807617289, 8883940564, 8959651305, 9034751314,
  9109241835, 9183124094, 9256399274, 9329068565, 9401133140, 9472594153, 9543452742, 9613710001, 9683367031, 9752424916,
  9820884722, 9888747497, 9956014246, 10022685928, 10088763538, 10154248107, 10219140539, 10283441695, 10347152525, 10410273935,
  10472806840, 10534752275, 10596111062, 10656883976, 10717071803, 10776675366, 10835695414, 10894132676, 10951987863, 11009261668,
  11065954765, 11122067839, 11177601555, 11232556531, 11286933364, 11340732664, 11393955022, 11446601071, 11498671362, 11550166333,
  11601086466, 11651432222, 11701204589, 11750403533, 11799029490, 11847082873, 11894564077, 11941473475, 11987811422, 12033578249,
  12078774270, 12123399741, 12167454932, 12210940093, 12253855452, 12296201215, 12337977568, 12379184637, 12419822563, 12459891465,
  12499391440, 12538322562, 12576684844, 12614478314, 12651702977, 12688358814, 12724445783, 12759963817, 12794912825, 12829292692,
  12863103237, 12896344295, 12929015675, 12961117160, 12992648508, 13023609451, 13054000202, 13083821373, 13113072516, 13141753243,
  13169863050, 13197401403, 13224367829, 13250761735, 13276582497, 13301830013, 13326503594, 13350602518, 13374126031, 13397073347,
  13419443644, 13441236068, 13462449829, 13483084002, 13503137624, 13522609696, 13541499287, 13559805321, 13577526683, 13594662328,
  13611211058, 13627171970, 13642543892, 13657325496, 13671515409, 13685112212, 13698114438, 13710520694, 13722329414, 13733538984,
  13744147735, 13754153946, 13763555972, 13772351978, 13780540072, 13788118302, 13795084854, 13801437753, 13807174658, 13812293475,
  13816791969, 13820667702, 13823918401, 13826541455, 13828534476, 13829894655, 13830619323, 13830705660, 13830150740, 13828951562,
  13827105002, 13824607803, 13821456620, 13817647988, 13813178320, 13808043911, 13802240890, 13795765385, 13788613224, 13780780074,
  13772261432, 13763052612, 13753148734, 13742544714, 13731235244, 13719214781, 13706477529, 13693017482, 13678828251, 13663903124,
  13648235037, 13631816539, 13614639751, 13596696325, 13577977386, 13558473495, 13538174503, 13517069496, 13495146678, 13472393212,
  13448795034, 13424336570, 13399000387, 13372766667, 13345611570, 13318072108, 13290146577, 13261833245, 13233130372, 13204097797,
  13174762766, 13145030857, 13114900268, 13084364911, 13053427210, 13022085306, 12990337318, 12958181347, 12925611085, 12892628982,
  12859233079, 12825421393, 12791191923, 12756538124, 12721453366, 12685944691, 12650019226, 12613656360, 12576849234, 12539614395,
  12501944952, 12463843443, 12425331559, 12386373524, 12346962194, 12307100061, 12266794552, 12226033462, 12184814361, 12143134781,
  12100992244, 12058384230, 12015313293, 11971776885, 11927767252, 11883281738, 11838322931, 11792888142, 11746985292, 11700600998,
  11653716274, 11606339058, 11558466467, 11510189193, 11461332933, 11411977971, 11362121291, 11311759838, 11260890513, 11209510175,
  11157615639, 11105203676, 11052265107, 10998802517, 10944812534, 10890291737, 10835236655, 10779643766, 10723503303, 10666817835,
  10609583678, 10551797101, 10493454293, 10434544927, 10375071559, 10315030221, 10254416852, 10193227340, 10131457506, 10069103101,
  10006159805, 9942616299, 9878475051, 9813731518, 9748381076, 9682419020, 9615840563, 9548728606, 9481151522, 9412927966,
  9344067546, 9274549976, 9204369750, 9133536649, 9062029579, 8989842740, 8917065242, 8843595886, 8769428484, 8694556753,
  8618974248, 8542674406, 8465650541, 8387912944, 8309437444, 8230216910, 8150244018, 8069529314, 7988047109, 7905789603,
  7822767495, 7738953836, 7654397810, 7569052547, 7482889780, 7395900492, 7308075394, 7219404978, 7129900341, 7039530559,
  6948285337, 6856154120, 6763126013, 6669212313, 6574378991, 6478614174, 6381905656, 6284275162, 6185693523, 6086095338,
  5985521135, 5883944421, 5781328059, 5677697886, 5572993717, 5467250952, 5360395170, 5252447543, 5143379252, 5033169442,
  4921802172, 4809253134, 4695496815, 4580514279, 4464281851, 4346774989, 4227969921, 4107834287, 3986363998, 3863503666,
  3739221402, 3613483580, 3486254396, 3357495576, 3227167256, 3095225788, 2961625644, 2826317373, 2689259402, 2550379727,
  2409616392, 2266902189, 2122163392, 1975319075, 1826280537, 1674948891, 1521218186, 1364956851, 1206023323, 1044254732,
  879460470, 711416583, 539849263, 364423149, 184710613, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 425 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 295 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 80226261 80848170 1000000 tailC_130_1024 295 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 175956354844 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    175956354844 * 621909 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 425, (runPrimalTours 425 130 1024 60 (gsInitList180 425)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 425) (b := 130) (epsP := 1024) (s_sub_b := 295) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 80226261) (bp := 80848170) (p := 621909) (q := 1000000)
    (D := 1000000000) (A := 175956354844) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 425 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 253) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 425 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 253) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 425 172 44000 20 u130 = c172_out := by
  have ha0 : runPrimalTours 425 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 425 172 44000 20 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 425 172 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 425 172 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 425 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 425 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 425 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 127479405 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 425 W14_D_FIN W14_EPS_172 (runCone 425 w14OuterCone c172_out) = 127479405 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 127479405 D24 (446648 * 446648) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 425 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 425 425 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 425 425 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 425, (gsSchedUQ24_180 425 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 425 w14OuterStages = (runPrimalTours 425 172 W14_EPS_172 20 (runPrimalTours 425 130 W14_EPS_PRE 60 (gsInitList180 425))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 425 w14OuterStages = (runPrimalTours 425 172 44000 20 (runPrimalTours 425 130 1024 60 (gsInitList180 425))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 425 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 425) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 425) (le_refl 425)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 425) (le_refl 425)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 127479405 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 425 W14_D_FIN W14_EPS_172
            (runCone 425 w14OuterCone (gsSchedUQ24_180 425 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 425 W14_D_FIN W14_EPS_172 (runCone 425 w14OuterCone c172_out) := hmono_n
      _ = 127479405 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((127479405 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((446648 * 446648 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
