import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 431` Hermite Multiplier (`gamma = 470210 / 10000 = 47.021000`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x21` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `129204334` (`gamma_exact = 47.020760 <= 47.021000`).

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
def W14_GAMMA_NUM : Nat := 470210
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 21 W14_EPS_172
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
[0, 1086131840, 2167211904, 3243240192, 4314216704, 5380141440, 6441014400, 7496835584, 8547604992, 9593322624,
  10633988480, 11669602560, 12700164864, 13725675392, 14746134144, 15761541120, 16771896320, 17777199744, 18777451392, 19772651264,
  20762799360, 21747895680, 22727940224, 23702932992, 24672873984, 25637763200, 26597600640, 27552386304, 28502120192, 29446802304,
  30386432640, 31321011200, 32250537984, 33175012992, 34094436224, 35008807680, 35918127360, 36822395264, 37721611392, 38615775744,
  39504888320, 40388949120, 41267958144, 42141915392, 43010820864, 43874674560, 44733476480, 45587226624, 46435924992, 47279571584,
  48118166400, 48951709440, 49780200704, 50603640192, 51422027904, 52235363840, 53043648000, 53846880384, 54645060992, 55438189824,
  56226266880, 57009292160, 57787265664, 58560187392, 59328057344, 60090875520, 60848641920, 61601356544, 62349019392, 63091630464,
  63829189760, 64561697280, 65289153024, 66011556992, 66728909184, 67441209600, 68148458240, 68850655104, 69547800192, 70239893504,
  70926935040, 71608924800, 72285862784, 72957748992, 73624583424, 74286366080, 74943096960, 75594776064, 76241403392, 76882978944,
  77519502720, 78150974720, 78777394944, 79398763392, 80015080064, 80626344960, 81232558080, 81833719424, 82429828992, 83020886784,
  83606892800, 84187847040, 84763749504, 85334600192, 85900399104, 86461146240, 87016841600, 87567485184, 88113076992, 88653617024,
  89189105280, 89719541760, 90244926464, 90765259392, 91280540544, 91790769920, 92295947520, 92796073344, 93291147392, 93781169664,
  94266140160, 94746058880, 95220925824, 95690740992, 96155504384, 96615216000, 97069875840, 97519483904, 97964040192, 98403544704,
  98837997440, 99267398400, 99691747584, 100111044992, 100525290624, 100934484480, 101338626560, 101737716864, 102131755392, 102520742144,
  102904677120, 103283560320, 103657391744, 104026171392, 104389899264, 104748575360, 105102199680, 105450772224, 105794292992, 106132761984,
  106466179200, 106794544640, 107117858304, 107436120192, 107749330304, 108057488640, 108360595200, 108658649984, 108951652992, 109239604224,
  109522503680, 109800351360, 110073147264, 110340891392, 110603583744, 110861224320, 111113813120, 111361350144, 111603835392, 111841268864,
  112073650560, 112300980480, 112523258624, 112740484992, 112952659584, 113159782400, 113361853440, 113558872704, 113750840192, 113937755904,
  114119619840, 114296432000, 114468192384, 114634900992, 114796557824, 114953162880, 115104716160, 115251217664, 115392667392, 115529065344,
  115660411520, 115786705920, 115907948544, 116024139392, 116135278464, 116241365760, 116342401280, 116438385024, 116529316992, 116615197184,
  116696025600, 116771802240, 116842527104, 116908200192, 116968821504, 117024391040, 117074908800, 117120374784, 117160788992, 117196151424,
  117226462080, 117251720960, 117271928064, 117287083392, 117297186944, 117302238720, 117302238720, 117297186944, 117287083392, 117271928064,
  117251720960, 117226462080, 117196151424, 117160788992, 117120374784, 117074908800, 117024391040, 116968821504, 116908200192, 116842527104,
  116771802240, 116696025600, 116615197184, 116529316992, 116438385024, 116342401280, 116241365760, 116135278464, 116024139392, 115907948544,
  115786705920, 115660411520, 115529065344, 115392667392, 115251217664, 115104716160, 114953162880, 114796557824, 114634900992, 114468192384,
  114296432000, 114119619840, 113937755904, 113750840192, 113558872704, 113361853440, 113159782400, 112952659584, 112740484992, 112523258624,
  112300980480, 112073650560, 111841268864, 111603835392, 111361350144, 111113813120, 110861224320, 110603583744, 110340891392, 110073147264,
  109800351360, 109522503680, 109239604224, 108951652992, 108658649984, 108360595200, 108057488640, 107749330304, 107436120192, 107117858304,
  106794544640, 106466179200, 106132761984, 105794292992, 105450772224, 105102199680, 104748575360, 104389899264, 104026171392, 103657391744,
  103283560320, 102904677120, 102520742144, 102131755392, 101737716864, 101338626560, 100934484480, 100525290624, 100111044992, 99691747584,
  99267398400, 98837997440, 98403544704, 97964040192, 97519483904, 97069875840, 96615216000, 96155504384, 95690740992, 95220925824,
  94746058880, 94266140160, 93781169664, 93291147392, 92796073344, 92295947520, 91790769920, 91280540544, 90765259392, 90244926464,
  89719541760, 89189105280, 88653617024, 88113076992, 87567485184, 87016841600, 86461146240, 85900399104, 85334600192, 84763749504,
  84187847040, 83606892800, 83020886784, 82429828992, 81833719424, 81232558080, 80626344960, 80015080064, 79398763392, 78777394944,
  78150974720, 77519502720, 76882978944, 76241403392, 75594776064, 74943096960, 74286366080, 73624583424, 72957748992, 72285862784,
  71608924800, 70926935040, 70239893504, 69547800192, 68850655104, 68148458240, 67441209600, 66728909184, 66011556992, 65289153024,
  64561697280, 63829189760, 63091630464, 62349019392, 61601356544, 60848641920, 60090875520, 59328057344, 58560187392, 57787265664,
  57009292160, 56226266880, 55438189824, 54645060992, 53846880384, 53043648000, 52235363840, 51422027904, 50603640192, 49780200704,
  48951709440, 48118166400, 47279571584, 46435924992, 45587226624, 44733476480, 43874674560, 43010820864, 42141915392, 41267958144,
  40388949120, 39504888320, 38615775744, 37721611392, 36822395264, 35918127360, 35008807680, 34094436224, 33175012992, 32250537984,
  31321011200, 30386432640, 29446802304, 28502120192, 27552386304, 26597600640, 25637763200, 24672873984, 23702932992, 22727940224,
  21747895680, 20762799360, 19772651264, 18777451392, 17777199744, 16771896320, 15761541120, 14746134144, 13725675392, 12700164864,
  11669602560, 10633988480, 9593322624, 8547604992, 7496835584, 6441014400, 5380141440, 4314216704, 3243240192, 2167211904,
  1086131840, 0]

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
[0, 156015727, 311312828, 465891336, 619751282, 772892696, 925315606, 1077020039, 1228006020, 1378273571,
  1527822712, 1676653461, 1824765832, 1972159838, 2118835489, 2264792790, 2410031744, 2554552349, 2698354601, 2841438491,
  2983804006, 3125451127, 3266379833, 3406590095, 3546081880, 3684855150, 3822909859, 3960245957, 4096863386, 4232762081,
  4367941970, 4502402972, 4636145000, 4769167957, 4901471736, 5033056221, 5163921286, 5294066794, 5423492596, 5552198530,
  5680184422, 5807450084, 5933995311, 6059819883, 6184923561, 6309306125, 6432967374, 6555907123, 6678125203, 6799621462,
  6920395763, 7040447990, 7159778038, 7278385816, 7396271248, 7513434272, 7629874839, 7745592914, 7860588475, 7974861512,
  8088412027, 8201240033, 8313345556, 8424728631, 8535389306, 8645327637, 8754543690, 8863037541, 8970809276, 9077858988,
  9184186779, 9289792759, 9394677045, 9498839762, 9602281042, 9705001024, 9806999851, 9908277675, 10008834651, 10108670940,
  10207786708, 10306182125, 10403857366, 10500812608, 10597048033, 10692563830, 10787360202, 10881437351, 10974795483, 11067434803,
  11159355517, 11250557831, 11341041952, 11430808084, 11519856437, 11608187219, 11695800636, 11782696891, 11868876185, 11954338716,
  12039084679, 12123114265, 12206427661, 12289025050, 12370906610, 12452072515, 12532522933, 12612258026, 12691277950, 12769582855,
  12847172887, 12924048186, 13000208882, 13075655098, 13150386947, 13224404533, 13297707952, 13370297288, 13442172616, 13513333999,
  13583781488, 13653515123, 13722534932, 13790840930, 13858433116, 13925311479, 13991475994, 14056926617, 14121663291, 14185685942,
  14248994477, 14311588789, 14373468749, 14434634213, 14495085014, 14554820966, 14613841862, 14672147473, 14729737548, 14786611811,
  14842769962, 14898211675, 14952936598, 15006944352, 15060234528, 15112806688, 15164660365, 15215795058, 15266210234, 15315905323,
  15364879718, 15413132776, 15460663811, 15507472097, 15553556863, 15598917291, 15643552516, 15687461621, 15730643635, 15773097530,
  15814822217, 15855816541, 15896079281, 15935609140, 15974404744, 16012464634, 16049787258, 16086370965, 16122213995, 16157314465,
  16191670359, 16225279507, 16258139565, 16290247979, 16321606871, 16352218409, 16382084641, 16411207454, 16439588780, 16467230515,
  16494135238, 16520304167, 16545739129, 16570441913, 16594414271, 16617657918, 16640174532, 16661965752, 16683033181, 16703378339,
  16723002753, 16741907914, 16760095275, 16777566250, 16794322215, 16810364462, 16825694292, 16840312967, 16854221712, 16867421712,
  16879914063, 16891699875, 16902780216, 16913156116, 16922828565, 16931798514, 16940066873, 16947634513, 16954502210, 16960670754,
  16966140894, 16970913337, 16974988749, 16978367754, 16981051609, 16983042087, 16984339552, 16984944440, 16984857028, 16984077547,
  16982606304, 16980443438, 16977589046, 16974043907, 16969808017, 16964881324, 16959263728, 16952955081, 16945955185, 16938263792,
  16929880736, 16920805666, 16911038178, 16900577816, 16889424209, 16877576790, 16865034937, 16851798116, 16837865589, 16823237002,
  16807911643, 16791888589, 16775166854, 16757745390, 16739623081, 16720798908, 16701271620, 16681039898, 16660102351, 16638457516,
  16616104027, 16593040267, 16569264542, 16544775075, 16519570272, 16493648325, 16467006938, 16439644145, 16411557791, 16382745452,
  16353204921, 16322933547, 16291928970, 16260188277, 16227708739, 16194487429, 16160521280, 16125807128, 16090341645, 16054121334,
  16017142579, 15979401609, 15940894496, 15901617157, 15861565293, 15820734608, 15779120412, 15736717807, 15693521675, 15649526661,
  15604727158, 15559117297, 15512690918, 15465441559, 15417362429, 15368446470, 15318686125, 15268073421, 15216599930, 15164256723,
  15111034319, 15056922630, 15001910888, 14945987594, 14889140332, 14831355694, 14772619130, 14712914744, 14652225049, 14590530604,
  14527809564, 14464037020, 14399183274, 14333853880, 14268056760, 14201778535, 14135000220, 14067729758, 13999964267, 13931794443,
  13863045985, 13793799180, 13724051015, 13653798438, 13583038353, 13511767623, 13439983065, 13367681454, 13294853614, 13221502133,
  13147623642, 13073214725, 12998271914, 12922791689, 12846764289, 12770192286, 12693071998, 12615399701, 12537171585, 12458377329,
  12379019492, 12299094110, 12218597127, 12137524435, 12055871859, 11973635156, 11890810009, 11807385104, 11723362915, 11638738903,
  11553508449, 11467666853, 11381209334, 11294218798, 11206763623, 11118662471, 11029924954, 10940530792, 10850474486, 10759765823,
  10668383715, 10576322369, 10483670901, 10390328119, 10296287842, 10201543794, 10106089537, 10009918516, 9913024053, 9815416446,
  9717071533, 9617982192, 9518141107, 9417558832, 9316209688, 9214085885, 9111198131, 9007519488, 8903099148, 8797890253,
  8691864548, 8585013027, 8477326412, 8368795207, 8259430522, 8149201446, 8038097697, 7926108735, 7813223679, 7699453841,
  7584765206, 7469145919, 7352583791, 7235100564, 7116667088, 6997217980, 6876793788, 6755368040, 6632903621, 6509426390,
  6384876187, 6259288436, 6132588742, 6004798305, 5875888334, 5745838007, 5614631413, 5482244279, 5348651128, 5213833062,
  5077766447, 4940426784, 4801790348, 4661824828, 4520526188, 4377839097, 4233731726, 4088170516, 3941119734, 3792541186,
  3642395091, 3490637894, 3337224170, 3182104580, 3025237678, 2866551600, 2705984547, 2543469492, 2378932912, 2212294118,
  2043464684, 1872346050, 1698832654, 1522793403, 1344087331, 1162552335, 977998831, 790204297, 598897073, 403745380,
  204328753, 0]

private def eVec130 : List Nat :=
[0, 11508069, 22960477, 34356832, 45696743, 56979826, 68205702, 79373996, 90484338, 101536364,
  112529712, 123464028, 134338960, 145154162, 155909292, 166604013, 177237994, 187810906, 198322426, 208772236,
  219160021, 229485472, 239748285, 249948158, 260084796, 270157907, 280167204, 290112403, 299993228, 309809403,
  319560660, 329246732, 338867358, 348422282, 357911252, 367334018, 376690337, 385979969, 395202677, 404358231,
  413446402, 422466968, 431419708, 440304408, 449120855, 457868847, 466548185, 475158681, 483700151, 492172419,
  500575316, 508908681, 517172356, 525366192, 533490047, 541543784, 549527273, 557440388, 565283014, 573055036,
  580756349, 588386852, 595946451, 603435057, 610852585, 618198959, 625474105, 632677956, 639810451, 646871531,
  653861147, 660779249, 667625798, 674400756, 681104091, 687735775, 694295786, 700784105, 707200720, 713545620,
  719818802, 726020264, 732150010, 738208049, 744194392, 750109056, 755952061, 761723430, 767423192, 773051378,
  778608025, 784093170, 789506858, 794849134, 800120048, 805319654, 810448008, 815505171, 820491206, 825406179,
  830250161, 835023224, 839725444, 844356901, 848917676, 853407854, 857827524, 862176776, 866455703, 870664402,
  874802971, 878871511, 882870128, 886798927, 890658018, 894447512, 898167524, 901818168, 905399565, 908911835,
  912355102, 915729490, 919035127, 922272143, 925440669, 928540840, 931572791, 934536659, 937432585, 940260710,
  943021176, 945714131, 948339719, 950898090, 953389395, 955813784, 958171413, 960462435, 962687009, 964845292,
  966937444, 968963626, 970924002, 972818734, 974647990, 976411935, 978110737, 979744567, 981313594, 982817991,
  984257931, 985633588, 986945137, 988192755, 989376619, 990496908, 991553802, 992547481, 993478126, 994345921,
  995151049, 995893694, 996574042, 997192278, 997748589, 998243163, 998676189, 999047856, 999358353, 999607872,
  999796604, 999924741, 999992475, 1000000000, 999947779, 999836271, 999665933, 999437217, 999150573, 998806445,
  998405276, 997947504, 997433566, 996863893, 996238914, 995559055, 994824737, 994036379, 993194397, 992299204,
  991351209, 990350818, 989298435, 988194458, 987039285, 985833310, 984576924, 983270514, 981914465, 980509159,
  979054974, 977552288, 976001473, 974402899, 972756933, 971063940, 969324283, 967538319, 965706405, 963828895,
  961906138, 959938484, 957926278, 955869862, 953769577, 951625759, 949438744, 947208864, 944936449, 942621825,
  940265319, 937867251, 935427942, 932947708, 930426865, 927865725, 925264597, 922623791, 919943610, 917224357,
  914466334, 911669838, 908835165, 905962610, 903052463, 900105013, 897120548, 894099352, 891041708, 887947896,
  884818195, 881652880, 878452225, 875216503, 871945982, 868640932, 865301616, 861928300, 858521243, 855080707,
  851606948, 848100223, 844560784, 840988883, 837384770, 833748693, 830080898, 826381628, 822651126, 818889632,
  815097384, 811274620, 807421573, 803538477, 799625562, 795683059, 791711194, 787710194, 783680283, 779621683,
  775534615, 771419297, 767275948, 763104782, 758906015, 754679857, 750426520, 746146212, 741839142, 737505516,
  733145536, 728759407, 724347329, 719909501, 715446123, 710957391, 706443498, 701904640, 697341008, 692752793,
  688140183, 683503367, 678842531, 674157859, 669449535, 664717740, 659962656, 655184461, 650383333, 645559449,
  640712983, 635844110, 630953002, 626061894, 621170786, 616279678, 611388570, 606497462, 601606354, 596715246,
  591824138, 586933030, 582041922, 577150814, 572259706, 567368598, 562477490, 557586382, 552695274, 547804166,
  542913058, 538021950, 533130842, 528239734, 523348626, 518457518, 513566410, 508675302, 503784194, 498893086,
  494001978, 489110870, 484219762, 479328654, 474437546, 469546438, 464655330, 459764222, 454873114, 449982006,
  445090898, 440199790, 435308682, 430417574, 425526466, 420635358, 415744250, 410853142, 405962034, 401070926,
  396179818, 391288710, 386397602, 381506494, 376615386, 371724278, 366833170, 361942062, 357050954, 352159846,
  347268738, 342377630, 337486521, 332595412, 327704303, 322813194, 317922085, 313030976, 308139867, 303248758,
  298357649, 293466540, 288575431, 283684322, 278793213, 273902104, 269010995, 264119886, 259228777, 254337668,
  249446559, 244555450, 239664341, 234773232, 229882123, 224991014, 220099905, 215208796, 210317687, 205426578,
  200535469, 195644360, 190753251, 185862142, 180971033, 176079924, 171188815, 166297706, 161406597, 156515488,
  151624379, 146733270, 141842161, 136951052, 132059943, 127168834, 122277725, 117386616, 112495507, 107604398,
  102713289, 97822180, 92931071, 88039962, 83148853, 78257744, 73366635, 68475526, 63584417, 58693308,
  53802199, 48911090, 44019981, 39128872, 34237763, 29346654, 24455545, 19564436, 14673327, 9782218,
  4891109, 0]

private def u130 : List Nat :=
[0, 156015728, 311312829, 465891337, 619751283, 772892697, 925315607, 1077020040, 1228006021, 1378273572,
  1527822713, 1676653462, 1824765833, 1972159839, 2118835490, 2264792791, 2410031745, 2554552350, 2698354602, 2841438492,
  2983804007, 3125451128, 3266379834, 3406590096, 3546081881, 3684855151, 3822909860, 3960245958, 4096863387, 4232762082,
  4367941971, 4502402973, 4636145001, 4769167958, 4901471737, 5033056222, 5163921287, 5294066795, 5423492597, 5552198531,
  5680184423, 5807450085, 5933995312, 6059819884, 6184923562, 6309306126, 6432967375, 6555907124, 6678125204, 6799621463,
  6920395764, 7040447991, 7159778039, 7278385817, 7396271249, 7513434273, 7629874840, 7745592915, 7860588476, 7974861513,
  8088412028, 8201240034, 8313345557, 8424728632, 8535389307, 8645327638, 8754543691, 8863037542, 8970809277, 9077858989,
  9184186780, 9289792760, 9394677046, 9498839763, 9602281043, 9705001025, 9806999852, 9908277676, 10008834652, 10108670941,
  10207786709, 10306182126, 10403857367, 10500812609, 10597048034, 10692563831, 10787360203, 10881437352, 10974795484, 11067434804,
  11159355518, 11250557832, 11341041953, 11430808085, 11519856438, 11608187220, 11695800637, 11782696892, 11868876186, 11954338717,
  12039084680, 12123114266, 12206427662, 12289025051, 12370906611, 12452072516, 12532522934, 12612258027, 12691277951, 12769582856,
  12847172888, 12924048187, 13000208883, 13075655099, 13150386948, 13224404534, 13297707953, 13370297289, 13442172617, 13513334000,
  13583781489, 13653515124, 13722534933, 13790840931, 13858433117, 13925311480, 13991475995, 14056926618, 14121663292, 14185685943,
  14248994478, 14311588790, 14373468750, 14434634214, 14495085015, 14554820967, 14613841863, 14672147474, 14729737549, 14786611812,
  14842769963, 14898211676, 14952936599, 15006944353, 15060234529, 15112806689, 15164660366, 15215795059, 15266210235, 15315905324,
  15364879719, 15413132777, 15460663812, 15507472098, 15553556864, 15598917292, 15643552517, 15687461622, 15730643636, 15773097531,
  15814822218, 15855816542, 15896079282, 15935609141, 15974404745, 16012464635, 16049787259, 16086370966, 16122213996, 16157314466,
  16191670360, 16225279508, 16258139566, 16290247980, 16321606872, 16352218410, 16382084642, 16411207455, 16439588781, 16467230516,
  16494135239, 16520304168, 16545739130, 16570441914, 16594414272, 16617657919, 16640174533, 16661965753, 16683033182, 16703378340,
  16723002754, 16741907915, 16760095276, 16777566251, 16794322216, 16810364463, 16825694293, 16840312968, 16854221713, 16867421713,
  16879914064, 16891699876, 16902780217, 16913156117, 16922828566, 16931798515, 16940066874, 16947634514, 16954502211, 16960670755,
  16966140895, 16970913338, 16974988750, 16978367755, 16981051610, 16983042088, 16984339553, 16984944441, 16984857029, 16984077548,
  16982606305, 16980443439, 16977589047, 16974043908, 16969808018, 16964881325, 16959263729, 16952955082, 16945955186, 16938263793,
  16929880737, 16920805667, 16911038179, 16900577817, 16889424210, 16877576791, 16865034938, 16851798117, 16837865590, 16823237003,
  16807911644, 16791888590, 16775166855, 16757745391, 16739623082, 16720798909, 16701271621, 16681039899, 16660102352, 16638457517,
  16616104028, 16593040268, 16569264543, 16544775076, 16519570273, 16493648326, 16467006939, 16439644146, 16411557792, 16382745453,
  16353204922, 16322933548, 16291928971, 16260188278, 16227708740, 16194487430, 16160521281, 16125807129, 16090341646, 16054121335,
  16017142580, 15979401610, 15940894497, 15901617158, 15861565294, 15820734609, 15779120413, 15736717808, 15693521676, 15649526662,
  15604727159, 15559117298, 15512690919, 15465441560, 15417362430, 15368446471, 15318686126, 15268073422, 15216599931, 15164256724,
  15111034320, 15056922631, 15001910889, 14945987595, 14889140333, 14831355695, 14772619131, 14712914745, 14652225050, 14590530605,
  14527809565, 14464037021, 14399183275, 14333853881, 14268056761, 14201778536, 14135000221, 14067729759, 13999964268, 13931794444,
  13863045986, 13793799181, 13724051016, 13653798439, 13583038354, 13511767624, 13439983066, 13367681455, 13294853615, 13221502134,
  13147623643, 13073214726, 12998271915, 12922791690, 12846764290, 12770192287, 12693071999, 12615399702, 12537171586, 12458377330,
  12379019493, 12299094111, 12218597128, 12137524436, 12055871860, 11973635157, 11890810010, 11807385105, 11723362916, 11638738904,
  11553508450, 11467666854, 11381209335, 11294218799, 11206763624, 11118662472, 11029924955, 10940530793, 10850474487, 10759765824,
  10668383716, 10576322370, 10483670902, 10390328120, 10296287843, 10201543795, 10106089538, 10009918517, 9913024054, 9815416447,
  9717071534, 9617982193, 9518141108, 9417558833, 9316209689, 9214085886, 9111198132, 9007519489, 8903099149, 8797890254,
  8691864549, 8585013028, 8477326413, 8368795208, 8259430523, 8149201447, 8038097698, 7926108736, 7813223680, 7699453842,
  7584765207, 7469145920, 7352583792, 7235100565, 7116667089, 6997217981, 6876793789, 6755368041, 6632903622, 6509426391,
  6384876188, 6259288437, 6132588743, 6004798306, 5875888335, 5745838008, 5614631414, 5482244280, 5348651129, 5213833063,
  5077766448, 4940426785, 4801790349, 4661824829, 4520526189, 4377839098, 4233731727, 4088170517, 3941119735, 3792541187,
  3642395092, 3490637895, 3337224171, 3182104581, 3025237679, 2866551601, 2705984548, 2543469493, 2378932913, 2212294119,
  2043464685, 1872346051, 1698832655, 1522793404, 1344087332, 1162552336, 977998832, 790204298, 598897074, 403745381,
  204328754, 0]

private def c172_m0 : List Nat :=
[0, 129204796, 257821296, 385849605, 513289827, 640142062, 766406406, 892082952, 1017171789, 1141673001,
  1265586672, 1388912881, 1511651702, 1633803205, 1755367454, 1876344509, 1996734425, 2116537250, 2235753028, 2354381797,
  2472423588, 2589878428, 2706746336, 2823027326, 2938721404, 3053828571, 3168348821, 3282282142, 3395628514, 3508387910,
  3620560294, 3732145622, 3843143842, 3953554893, 4063378706, 4172615202, 4281264292, 4389325879, 4496799855, 4603686102,
  4709984491, 4815694884, 4920817132, 5025351072, 5129296532, 5232653326, 5335421256, 5437600112, 5539189670, 5640189693,
  5740599928, 5840420110, 5939649959, 6038289178, 6136337455, 6233794463, 6330659856, 6426933271, 6522614328, 6617702628,
  6712197751, 6806099260, 6899406696, 6992119578, 7084237404, 7175759649, 7266685762, 7357015168, 7446747266, 7535881427,
  7624416993, 7712353278, 7799689563, 7886425097, 7972559095, 8058090734, 8143019154, 8227343453, 8311062686, 8394175862,
  8476681941, 8558579829, 8639868377, 8720546373, 8800612537, 8880065515, 8958903870, 9037126073, 9114730488, 9191715349,
  9268082024, 9343831863, 9418966197, 9493486340, 9567393946, 9640690818, 9713378199, 9785457315, 9856929349, 9927795491,
  9998056914, 10067714772, 10136770203, 10205224301, 10273078167, 10340332885, 10406989521, 10473049124, 10538512697, 10603381201,
  10667655630, 10731337015, 10794426261, 10856924228, 10918831867, 10980150083, 11040879791, 11101022026, 11160577611, 11219547320,
  11277931939, 11335732292, 11392949127, 11449583174, 11505635143, 11561105728, 11615995602, 11670305450, 11724035938, 11777187683,
  11829761283, 11881757348, 11933176468, 11984019276, 12034286324, 12083978050, 12133094935, 12181637442, 12229606557, 12277002247,
  12323824947, 12370075071, 12415753013, 12460859148, 12505393829, 12549357388, 12592750138, 12635572336, 12677824252, 12719506136,
  12760618216, 12801160698, 12841133767, 12880537550, 12919372188, 12957637800, 12995334483, 13032462310, 13069021295, 13105011466,
  13140432828, 13175285362, 13209569026, 13243283753, 13276429452, 13309006008, 13341013240, 13372450983, 13403319046, 13433617213,
  13463345241, 13492502861, 13521090288, 13549108132, 13576555947, 13603433344, 13629739819, 13655474838, 13680637928, 13705228496,
  13729245919, 13752690094, 13775560332, 13797855911, 13819576078, 13840720045, 13861286992, 13881276064, 13900686471, 13919517288,
  13937767553, 13955436266, 13972522496, 13989025168, 14004943166, 14020275445, 14035020807, 14049178349, 14062746900, 14075725132,
  14088111671, 14099905098, 14111103946, 14121706822, 14131712162, 14141118349, 14149923716, 14158126542, 14165725181, 14172717799,
  14179102503, 14184877342, 14190040501, 14194590006, 14198523515, 14201838934, 14204534029, 14206606362, 14208053659, 14208873310,
  14209062925, 14208619697, 14207540957, 14205823885, 14203465554, 14200462964, 14196812990, 14192512376, 14187557776, 14181945726,
  14175672638, 14168734808, 14161128365, 14152849437, 14143893851, 14134257275, 14123935205, 14112922957, 14101215649, 14088808198,
  14075695295, 14061871398, 14047330711, 14032067227, 14016074558, 13999345992, 13981874465, 13963652526, 13944672296, 13924925426,
  13904403042, 13883095705, 13860993265, 13838084809, 13814358541, 13789801624, 13764399994, 13738138077, 13710998440, 13682961265,
  13654002711, 13624659792, 13594930804, 13564814015, 13534307685, 13503471653, 13472333165, 13440797799, 13408863753, 13376524939,
  13343783781, 13310638420, 13277086975, 13243127547, 13208753828, 13173968269, 13138768909, 13103153766, 13067120839, 13030663583,
  12993775368, 12956463236, 12918734314, 12880567991, 12841957408, 12802919112, 12763446212, 12723541247, 12683225906, 12642464414,
  12601249627, 12559584037, 12517475071, 12474910524, 12431887966, 12388404929, 12344458935, 12300047464, 12255173071, 12209833206,
  12164020116, 12117731145, 12070968881, 12023730635, 11976024328, 11927836577, 11879148396, 11829967723, 11780291675, 11730210944,
  11679551227, 11628392808, 11576732671, 11524567761, 11471894979, 11418711184, 11365013191, 11310797771, 11256055745, 11200789698,
  11144996258, 11088672004, 11031813465, 10974417119, 10916473199, 10857984274, 10798946660, 10739356626, 10679210361, 10618497539,
  10557220714, 10495375919, 10432959093, 10369966124, 10306392833, 10242234971, 10177488218, 10112141255, 10046196550, 9979649560,
  9912495661, 9844730148, 9776348234, 9707432820, 9638052279, 9568025266, 9497361389, 9426040362, 9354056679, 9281420121,
  9208109594, 9134119298, 9059538343, 8984265530, 8908294671, 8831619483, 8754233521, 8676130222, 8597302900, 8517761846,
  8437482889, 8356458898, 8274682549, 8192164388, 8108878726, 8024817763, 7939992198, 7854375082, 7768015599, 7680866879,
  7592900655, 7504107910, 7414479355, 7324005482, 7232697388, 7140524149, 7047475470, 6953540796, 6858709232, 6762992075,
  6666355296, 6568787022, 6470275047, 6370841096, 6270456000, 6169054358, 6066676698, 5963296527, 5858876708, 5753443078,
  5646935453, 5539389231, 5430729992, 5320978909, 5210107161, 5098093894, 4984923167, 4870570672, 4755010896, 4638224903,
  4520189018, 4400878699, 4280270174, 4158331083, 4035057337, 3910393548, 3784307827, 3656766548, 3527733907, 3397171630,
  3265039853, 3131294928, 2995891327, 2858779599, 2719918171, 2579235039, 2436668247, 2292150587, 2145608333, 1996960559,
  1846118564, 1692983461, 1537449299, 1379384507, 1218647522, 1055075474, 888477755, 718630411, 545259634, 368030063,
  186514070, 0]

private def c172_out : List Nat :=
[0, 129204336, 257820378, 385848233, 513288004, 640139791, 766403690, 892079794, 1017168191, 1141668967,
  1265582204, 1388907982, 1511646376, 1633797455, 1755361283, 1876337920, 1996727421, 2116529834, 2235745203, 2354373566,
  2472414955, 2589869396, 2706736908, 2823017505, 2938711193, 3053817973, 3168337839, 3282270779, 3395616773, 3508375794,
  3620547806, 3732132766, 3843130621, 3953541311, 4063364766, 4172600907, 4281249645, 4389310883, 4496784513, 4603670417,
  4709968467, 4815678524, 4920800439, 5025334049, 5129279182, 5232635653, 5335403263, 5437581802, 5539171046, 5640170758,
  5740580686, 5840400564, 5939630111, 6038269032, 6136317014, 6233773730, 6330638834, 6426911964, 6522592739, 6617680759,
  6712175607, 6806076843, 6899384009, 6992096625, 7084214188, 7175736173, 7266662029, 7356991181, 7446723028, 7535856941,
  7624392263, 7712328307, 7799664355, 7886399655, 7972533422, 8058064833, 8142993028, 8227317105, 8311036119, 8394149079,
  8476654945, 8558552624, 8639840966, 8720518759, 8800584723, 8880037504, 8958875666, 9037097679, 9114701907, 9191686584,
  9268053079, 9343802740, 9418936900, 9493456872, 9567364310, 9640661016, 9713348234, 9785427190, 9856899067, 9927765055,
  9998026327, 10067684037, 10136739323, 10205193279, 10273047006, 10340301588, 10406958091, 10473017563, 10538481009, 10603349388,
  10667623695, 10731304961, 10794394090, 10856891943, 10918799470, 10980117577, 11040847179, 11100989311, 11160544795, 11219514406,
  11277898930, 11335699190, 11392915935, 11449549894, 11505601778, 11561072280, 11615962074, 11670271845, 11724002258, 11777153931,
  11829727461, 11881723459, 11933142514, 11983985260, 12034252248, 12083943916, 12133060746, 12181603200, 12229572264, 12276967906,
  12323790560, 12370040640, 12415718541, 12460824637, 12505359281, 12549322806, 12592715524, 12635537692, 12677789580, 12719471438,
  12760583494, 12801125955, 12841099005, 12880502771, 12919337394, 12957602994, 12995299666, 13032427485, 13068986464, 13104976631,
  13140397991, 13175250525, 13209534191, 13243248922, 13276394627, 13308971191, 13340978433, 13372416188, 13403284265, 13433582448,
  13463310494, 13492468134, 13521055583, 13549073451, 13576521292, 13603398717, 13629705221, 13655440272, 13680603395, 13705193998,
  13729211457, 13752655671, 13775525949, 13797821570, 13819541781, 13840685794, 13861252788, 13881241909, 13900652368, 13919483238,
  13937733557, 13955402327, 13972488615, 13988991346, 14004909406, 14020241748, 14034987175, 14049144784, 14062713404, 14075691706,
  14088078316, 14099871816, 14111070739, 14121673692, 14131679110, 14141085377, 14149890825, 14158093733, 14165692456, 14172685159,
  14179069951, 14184844879, 14190008128, 14194557725, 14198491327, 14201806841, 14204502032, 14206574463, 14208021859, 14208841611,
  14209031329, 14208588205, 14207509570, 14205792604, 14203434382, 14200431902, 14196782039, 14192481538, 14187527052, 14181915117,
  14175642146, 14168704434, 14161098110, 14152819302, 14143863838, 14134227385, 14123905440, 14112893317, 14101186136, 14088778813,
  14075666040, 14061842275, 14047301720, 14032038370, 14016045836, 13999317406, 13981846017, 13963624216, 13944644126, 13924897398,
  13904375157, 13883067964, 13860965669, 13838057360, 13814331239, 13789774470, 13764372989, 13738111223, 13710971738, 13682934716,
  13653976316, 13624633552, 13594904718, 13564788083, 13534281907, 13503446029, 13472307695, 13440772484, 13408838593, 13376499933,
  13343758929, 13310613722, 13277062432, 13243103158, 13208729593, 13173944188, 13138744982, 13103129994, 13067097222, 13030640120,
  12993752059, 12956440081, 12918711313, 12880545144, 12841934715, 12802896573, 12763423827, 12723519016, 12683203830, 12642442492,
  12601227859, 12559562423, 12517453611, 12474889218, 12431866815, 12388383932, 12344438092, 12300026775, 12255152536, 12209812825,
  12163999889, 12117711073, 12070948963, 12023710872, 11976004719, 11927817123, 11879129096, 11829948578, 11780272684, 11730192108,
  11679532546, 11628374281, 11576714298, 11524549542, 11471876914, 11418693273, 11364995435, 11310780169, 11256038298, 11200772405,
  11144979119, 11088655019, 11031796635, 10974400443, 10916456678, 10857967908, 10798930448, 10739340569, 10679194458, 10618481790,
  10557205120, 10495360479, 10432943808, 10369950994, 10306377857, 10242220149, 10177473550, 10112126741, 10046182190, 9979635354,
  9912481609, 9844716250, 9776334490, 9707419231, 9638038844, 9568011986, 9497348263, 9426027391, 9354043863, 9281407460,
  9208097088, 9134106947, 9059526147, 8984253488, 8908282783, 8831607749, 8754221941, 8676118796, 8597291629, 8517750729,
  8437471926, 8356448090, 8274671896, 8192153889, 8108868381, 8024807572, 7939982161, 7854365200, 7768005871, 7680857305,
  7592891235, 7504098645, 7414470245, 7323996526, 7232688586, 7140515501, 7047466976, 6953532456, 6858701047, 6762984045,
  6666347420, 6568779300, 6470267479, 6370833682, 6270448741, 6169047253, 6066669748, 5963289731, 5858870066, 5753436590,
  5646929119, 5539383052, 5430723967, 5320973038, 5210101444, 5098088332, 4984917760, 4870565420, 4755005798, 4638219960,
  4520184230, 4400874065, 4280265694, 4158326758, 4035053167, 3910389533, 3784303966, 3656762842, 3527730355, 3397168233,
  3265036611, 3131291841, 2995888394, 2858776820, 2719915546, 2579232568, 2436665930, 2292148424, 2145606324, 1996958704,
  1846116863, 1692981915, 1537447908, 1379383270, 1218646440, 1055074547, 888476983, 718629794, 545259171, 368029754,
  186513915, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 431 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 301 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 81317343 81947710 1000000 tailC_130_1024 301 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 180286942491 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    180286942491 * 630367 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 431, (runPrimalTours 431 130 1024 60 (gsInitList180 431)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 431) (b := 130) (epsP := 1024) (s_sub_b := 301) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 81317343) (bp := 81947710) (p := 630367) (q := 1000000)
    (D := 1000000000) (A := 180286942491) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 431 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 259) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 431 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 259) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 431 172 44000 21 u130 = c172_out := by
  have ha0 : runPrimalTours 431 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 431 172 44000 21 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 431 172 44000 t u130) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 431 172 44000 14 7 u130).trans
        ((congrArg (runPrimalTours 431 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 431 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 431 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 129204334 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 431 W14_D_FIN W14_EPS_172 (runCone 431 w14OuterCone c172_out) = 129204334 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 129204334 D24 (470210 * 470210) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 431 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 431 431 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 431 431 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 431, (gsSchedUQ24_180 431 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 431 w14OuterStages = (runPrimalTours 431 172 W14_EPS_172 21 (runPrimalTours 431 130 W14_EPS_PRE 60 (gsInitList180 431))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 431 w14OuterStages = (runPrimalTours 431 172 44000 21 (runPrimalTours 431 130 1024 60 (gsInitList180 431))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 431 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 431) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 431) (le_refl 431)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 431) (le_refl 431)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 129204334 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 431 W14_D_FIN W14_EPS_172
            (runCone 431 w14OuterCone (gsSchedUQ24_180 431 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 431 W14_D_FIN W14_EPS_172 (runCone 431 w14OuterCone c172_out) := hmono_n
      _ = 129204334 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((129204334 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((470210 * 470210 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
