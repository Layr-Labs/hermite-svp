import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 435` Hermite Multiplier (`gamma = 486644 / 10000 = 48.664400`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x21` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `130356970` (`gamma_exact = 48.664044 <= 48.664400`).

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
def W14_GAMMA_NUM : Nat := 486644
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
[0, 1096235392, 2187419008, 3273550848, 4354630912, 5430659200, 6501635712, 7567560448, 8628433408, 9684254592,
  10735024000, 11780741632, 12821407488, 13857021568, 14887583872, 15913094400, 16933553152, 17948960128, 18959315328, 19964618752,
  20964870400, 21960070272, 22950218368, 23935314688, 24915359232, 25890352000, 26860292992, 27825182208, 28785019648, 29739805312,
  30689539200, 31634221312, 32573851648, 33508430208, 34437956992, 35362432000, 36281855232, 37196226688, 38105546368, 39009814272,
  39909030400, 40803194752, 41692307328, 42576368128, 43455377152, 44329334400, 45198239872, 46062093568, 46920895488, 47774645632,
  48623344000, 49466990592, 50305585408, 51139128448, 51967619712, 52791059200, 53609446912, 54422782848, 55231067008, 56034299392,
  56832480000, 57625608832, 58413685888, 59196711168, 59974684672, 60747606400, 61515476352, 62278294528, 63036060928, 63788775552,
  64536438400, 65279049472, 66016608768, 66749116288, 67476572032, 68198976000, 68916328192, 69628628608, 70335877248, 71038074112,
  71735219200, 72427312512, 73114354048, 73796343808, 74473281792, 75145168000, 75812002432, 76473785088, 77130515968, 77782195072,
  78428822400, 79070397952, 79706921728, 80338393728, 80964813952, 81586182400, 82202499072, 82813763968, 83419977088, 84021138432,
  84617248000, 85208305792, 85794311808, 86375266048, 86951168512, 87522019200, 88087818112, 88648565248, 89204260608, 89754904192,
  90300496000, 90841036032, 91376524288, 91906960768, 92432345472, 92952678400, 93467959552, 93978188928, 94483366528, 94983492352,
  95478566400, 95968588672, 96453559168, 96933477888, 97408344832, 97878160000, 98342923392, 98802635008, 99257294848, 99706902912,
  100151459200, 100590963712, 101025416448, 101454817408, 101879166592, 102298464000, 102712709632, 103121903488, 103526045568, 103925135872,
  104319174400, 104708161152, 105092096128, 105470979328, 105844810752, 106213590400, 106577318272, 106935994368, 107289618688, 107638191232,
  107981712000, 108320180992, 108653598208, 108981963648, 109305277312, 109623539200, 109936749312, 110244907648, 110548014208, 110846068992,
  111139072000, 111427023232, 111709922688, 111987770368, 112260566272, 112528310400, 112791002752, 113048643328, 113301232128, 113548769152,
  113791254400, 114028687872, 114261069568, 114488399488, 114710677632, 114927904000, 115140078592, 115347201408, 115549272448, 115746291712,
  115938259200, 116125174912, 116307038848, 116483851008, 116655611392, 116822320000, 116983976832, 117140581888, 117292135168, 117438636672,
  117580086400, 117716484352, 117847830528, 117974124928, 118095367552, 118211558400, 118322697472, 118428784768, 118529820288, 118625804032,
  118716736000, 118802616192, 118883444608, 118959221248, 119029946112, 119095619200, 119156240512, 119211810048, 119262327808, 119307793792,
  119348208000, 119383570432, 119413881088, 119439139968, 119459347072, 119474502400, 119484605952, 119489657728, 119489657728, 119484605952,
  119474502400, 119459347072, 119439139968, 119413881088, 119383570432, 119348208000, 119307793792, 119262327808, 119211810048, 119156240512,
  119095619200, 119029946112, 118959221248, 118883444608, 118802616192, 118716736000, 118625804032, 118529820288, 118428784768, 118322697472,
  118211558400, 118095367552, 117974124928, 117847830528, 117716484352, 117580086400, 117438636672, 117292135168, 117140581888, 116983976832,
  116822320000, 116655611392, 116483851008, 116307038848, 116125174912, 115938259200, 115746291712, 115549272448, 115347201408, 115140078592,
  114927904000, 114710677632, 114488399488, 114261069568, 114028687872, 113791254400, 113548769152, 113301232128, 113048643328, 112791002752,
  112528310400, 112260566272, 111987770368, 111709922688, 111427023232, 111139072000, 110846068992, 110548014208, 110244907648, 109936749312,
  109623539200, 109305277312, 108981963648, 108653598208, 108320180992, 107981712000, 107638191232, 107289618688, 106935994368, 106577318272,
  106213590400, 105844810752, 105470979328, 105092096128, 104708161152, 104319174400, 103925135872, 103526045568, 103121903488, 102712709632,
  102298464000, 101879166592, 101454817408, 101025416448, 100590963712, 100151459200, 99706902912, 99257294848, 98802635008, 98342923392,
  97878160000, 97408344832, 96933477888, 96453559168, 95968588672, 95478566400, 94983492352, 94483366528, 93978188928, 93467959552,
  92952678400, 92432345472, 91906960768, 91376524288, 90841036032, 90300496000, 89754904192, 89204260608, 88648565248, 88087818112,
  87522019200, 86951168512, 86375266048, 85794311808, 85208305792, 84617248000, 84021138432, 83419977088, 82813763968, 82202499072,
  81586182400, 80964813952, 80338393728, 79706921728, 79070397952, 78428822400, 77782195072, 77130515968, 76473785088, 75812002432,
  75145168000, 74473281792, 73796343808, 73114354048, 72427312512, 71735219200, 71038074112, 70335877248, 69628628608, 68916328192,
  68198976000, 67476572032, 66749116288, 66016608768, 65279049472, 64536438400, 63788775552, 63036060928, 62278294528, 61515476352,
  60747606400, 59974684672, 59196711168, 58413685888, 57625608832, 56832480000, 56034299392, 55231067008, 54422782848, 53609446912,
  52791059200, 51967619712, 51139128448, 50305585408, 49466990592, 48623344000, 47774645632, 46920895488, 46062093568, 45198239872,
  44329334400, 43455377152, 42576368128, 41692307328, 40803194752, 39909030400, 39009814272, 38105546368, 37196226688, 36281855232,
  35362432000, 34437956992, 33508430208, 32573851648, 31634221312, 30689539200, 29739805312, 28785019648, 27825182208, 26860292992,
  25890352000, 24915359232, 23935314688, 22950218368, 21960070272, 20964870400, 19964618752, 18959315328, 17948960128, 16933553152,
  15913094400, 14887583872, 13857021568, 12821407488, 11780741632, 10735024000, 9684254592, 8628433408, 7567560448, 6501635712,
  5430659200, 4354630912, 3273550848, 2187419008, 1096235392, 0]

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
[0, 157439435, 314160101, 470162035, 625445274, 780009852, 933855804, 1086983163, 1239391960, 1391082225,
  1542053986, 1692307270, 1841842102, 1990658504, 2138756496, 2286136096, 2432797318, 2578740175, 2723964677, 2868470829,
  3012258634, 3155328090, 3297679193, 3439311934, 3580226300, 3720422272, 3859899828, 3998658941, 4136699577, 4274021698,
  4410625258, 4546510207, 4681676487, 4816124033, 4949852773, 5082862626, 5215153505, 5346725312, 5477577942, 5607711278,
  5737125194, 5865819553, 5993794206, 6121048991, 6247583734, 6373398247, 6498492325, 6622865748, 6746518277, 6869449692,
  6991659792, 7113148392, 7233915323, 7353960433, 7473283585, 7591884663, 7709763562, 7826920191, 7943354474, 8059066349,
  8174055767, 8288322693, 8401867105, 8514688993, 8626788359, 8738165216, 8848819590, 8958751516, 9067961041, 9176448223,
  9284213127, 9391255829, 9497576415, 9603174978, 9708051620, 9812206451, 9915639588, 10018351156, 10120341287, 10221610119,
  10322157797, 10421984472, 10521090299, 10619475439, 10717140058, 10814084326, 10910308418, 11005812511, 11100596787, 11194661435,
  11288006658, 11380632658, 11472539641, 11563727812, 11654197377, 11743948542, 11832981514, 11921296497, 12008893701, 12095773334,
  12181935602, 12267380708, 12352108853, 12436120235, 12519415049, 12601993486, 12683855733, 12765001973, 12845432384, 12925147140,
  13004146409, 13082430353, 13159999128, 13236852884, 13312991767, 13388415917, 13463125464, 13537120531, 13610401231, 13682967668,
  13754819938, 13825958125, 13896382304, 13966092538, 14035088878, 14103371364, 14170940024, 14237794872, 14303935909, 14369363123,
  14434076489, 14498075963, 14561361488, 14623932989, 14685790375, 14746933538, 14807362349, 14867076664, 14926076316, 14984361119,
  15041930866, 15098785328, 15154924254, 15210347368, 15265054370, 15319044934, 15372318708, 15424875312, 15476714339, 15527835350,
  15578237878, 15627921422, 15676885448, 15725129387, 15772652633, 15819454542, 15865534428, 15910891565, 15955525181, 15999434460,
  16042618536, 16085076492, 16126807357, 16167810103, 16208083640, 16247626815, 16286438406, 16324517116, 16361861571, 16398470312,
  16434341787, 16469474345, 16503866225, 16537515546, 16570420291, 16602578290, 16633987199, 16664644464, 16694552207, 16723712596,
  16752127679, 16779799343, 16806729520, 16832920106, 16858373680, 16883091460, 16907075273, 16930326908, 16952848117, 16974640615,
  16995706079, 17016046150, 17035662430, 17054556439, 17072729704, 17090183716, 17106919927, 17122939753, 17138244569, 17152835667,
  17166714348, 17179881874, 17192339469, 17204088319, 17215129521, 17225464183, 17235093375, 17244018126, 17252239426, 17259758226,
  17266575436, 17272691927, 17278108475, 17282825870, 17286844861, 17290166155, 17292790418, 17294718274, 17295950980, 17296490308,
  17296336624, 17295490363, 17293951802, 17291721172, 17288798779, 17285184764, 17280879223, 17275882935, 17270195896, 17263818054,
  17256749309, 17248989513, 17240538468, 17231395926, 17221561721, 17211035502, 17199816865, 17187905354, 17175300598, 17162002030,
  17148009028, 17133321058, 17117937381, 17101857644, 17085081136, 17067606933, 17049434049, 17030561435, 17010987977, 16990712655,
  16969734218, 16948051347, 16925662651, 16902566666, 16878762028, 16854247119, 16829020245, 16803079629, 16776423676, 16749050580,
  16720958044, 16692144102, 16662606599, 16632343111, 16601351431, 16569628907, 16537173181, 16503981338, 16470050651, 16435378192,
  16399960894, 16363795593, 16326878961, 16289207501, 16250777596, 16211585477, 16171627214, 16130898726, 16089395713, 16047113879,
  16004048534, 15960194780, 15915547498, 15870101334, 15823850682, 15776789671, 15728912142, 15680211634, 15630681355, 15580314247,
  15529102753, 15477038900, 15424114260, 15370319904, 15315646351, 15260083513, 15203620621, 15146246178, 15087947766, 15028711979,
  14968524266, 14907368730, 14845227886, 14782082291, 14717910102, 14652686409, 14586381514, 14519600971, 14452352702, 14384623328,
  14316393864, 14247672253, 14178455613, 14108834640, 14038635033, 13967937078, 13896737764, 13825034038, 13752822804, 13680100924,
  13606865217, 13533112456, 13458833467, 13384030837, 13308701197, 13232841131, 13156447171, 13079515797, 13002037248, 12924014096,
  12845442659, 12766319212, 12686639947, 12606394542, 12525585556, 12444209025, 12362260893, 12279737052, 12196633327, 12112945475,
  12028669179, 11943793125, 11858319786, 11772244625, 11685563022, 11598270277, 11510361609, 11421919924, 11333013600, 11243461298,
  11153272631, 11062427320, 10970919865, 10878760053, 10785926796, 10692414300, 10598311683, 10503517751, 10408026324, 10311831126,
  10214925720, 10117303550, 10018957938, 9919899182, 9820103120, 9719562630, 9618270396, 9516236972, 9413436679, 9309861727,
  9205522823, 9100393030, 8994521541, 8887861497, 8780384643, 8672081973, 8562944209, 8452961855, 8342146021, 8230465796,
  8117910898, 8004470787, 7890134582, 7774913595, 7658773811, 7541703375, 7423690098, 7304755722, 7184871097, 7063970840,
  6942095499, 6819218602, 6695303034, 6570374654, 6444373302, 6317334402, 6189183558, 6059941972, 5929580852, 5798079376,
  5665421633, 5531583350, 5396539050, 5260269835, 5122752071, 4983961259, 4843873673, 4702457004, 4559707214, 4415568973,
  4270010453, 4122998094, 3974496163, 3824466465, 3672869221, 3519660875, 3364796002, 3208225263, 3049907212, 2889769985,
  2727751783, 2563785579, 2397797850, 2229707907, 2059427324, 1886857541, 1711892996, 1534402595, 1354245374, 1171259229,
  985254576, 796008893, 603250520, 406647678, 205779902, 0]

private def eVec130 : List Nat :=
[0, 11356712, 22659524, 33908051, 45101913, 56240735, 67324145, 78351777, 89323270, 100238267,
  111096415, 121897366, 132640777, 143326309, 153953627, 164522403, 175032310, 185483028, 195874240, 206205634,
  216476903, 226687743, 236837856, 246926946, 256954724, 266920904, 276825204, 286667346, 296447058, 306164071,
  315818120, 325408944, 334936287, 344399897, 353799526, 363134929, 372405868, 381612105, 390753409, 399829553,
  408840312, 417785466, 426664800, 435478101, 444225162, 452905778, 461519749, 470066878, 478546972, 486959846,
  495305321, 503583224, 511793389, 519935659, 528009879, 536015904, 543953593, 551822814, 559623438, 567355343,
  575018414, 582612541, 590137619, 597593551, 604980244, 612297609, 619545566, 626724037, 633832952, 640872243,
  647841852, 654741721, 661571799, 668332042, 675022407, 681642858, 688193364, 694673897, 701084436, 707424961,
  713695460, 719895923, 726026345, 732086726, 738077069, 743997382, 749847675, 755627965, 761338271, 766978617,
  772549028, 778049537, 783480177, 788840987, 794132008, 799353285, 804504867, 809586805, 814599156, 819541976,
  824415329, 829219279, 833953893, 838619244, 843215405, 847742453, 852200467, 856589532, 860909732, 865161156,
  869343894, 873458041, 877503694, 881480950, 885389911, 889230682, 893003368, 896708079, 900344926, 903914022,
  907415482, 910849426, 914215972, 917515244, 920747366, 923912464, 927010666, 930042104, 933006910, 935905217,
  938737162, 941502884, 944202522, 946836218, 949404115, 951906358, 954343094, 956714472, 959020641, 961261752,
  963437959, 965549417, 967596281, 969578709, 971496859, 973350892, 975140969, 976867254, 978529910, 980129102,
  981664998, 983137765, 984547571, 985894588, 987178986, 988400938, 989560616, 990658196, 991693852, 992667761,
  993580100, 994431048, 995220783, 995949486, 996617337, 997224519, 997771213, 998257602, 998683872, 999050206,
  999356790, 999603810, 999791453, 999919907, 999989360, 1000000000, 999952017, 999845600, 999681200, 999459261,
  999180227, 998844538, 998452628, 998004930, 997501873, 996943884, 996331384, 995664794, 994944528, 994171001,
  993344621, 992465796, 991534928, 990552418, 989518664, 988434059, 987298994, 986113859, 984879037, 983594912,
  982261861, 980880263, 979450490, 977972912, 976447898, 974875813, 973257018, 971591872, 969880733, 968123954,
  966321887, 964474878, 962583275, 960647421, 958667655, 956644315, 954577738, 952468254, 950316195, 948121887,
  945885657, 943607825, 941288713, 938928638, 936527915, 934086856, 931605772, 929084971, 926524758, 923925437,
  921287308, 918610670, 915895818, 913143048, 910352651, 907524915, 904660129, 901758577, 898820542, 895846305,
  892836145, 889790337, 886709155, 883592873, 880441759, 877256083, 874036109, 870782101, 867494322, 864173031,
  860818486, 857430943, 854010655, 850557874, 847072851, 843555834, 840007067, 836426797, 832815264, 829172710,
  825499374, 821795491, 818061297, 814297025, 810502906, 806679171, 802826046, 798943759, 795032532, 791092590,
  787124152, 783127438, 779102666, 775050051, 770969807, 766862148, 762727283, 758565422, 754376774, 750161543,
  745919934, 741652151, 737358394, 733038864, 728693758, 724323274, 719927607, 715506949, 711061495, 706591433,
  702096955, 697578246, 693035495, 688468885, 683878600, 679264823, 674627734, 669967512, 665284336, 660578382,
  655849825, 651098838, 646325596, 641530268, 636713025, 631874035, 627013466, 622152897, 617292328, 612431759,
  607571190, 602710621, 597850052, 592989483, 588128914, 583268345, 578407776, 573547207, 568686638, 563826069,
  558965500, 554104931, 549244362, 544383793, 539523224, 534662655, 529802086, 524941517, 520080948, 515220379,
  510359810, 505499241, 500638672, 495778103, 490917534, 486056965, 481196396, 476335827, 471475258, 466614689,
  461754120, 456893551, 452032982, 447172413, 442311844, 437451275, 432590706, 427730137, 422869568, 418008999,
  413148430, 408287861, 403427292, 398566723, 393706154, 388845585, 383985016, 379124447, 374263878, 369403309,
  364542740, 359682171, 354821602, 349961033, 345100464, 340239895, 335379326, 330518757, 325658188, 320797619,
  315937050, 311076480, 306215910, 301355340, 296494770, 291634200, 286773630, 281913060, 277052490, 272191920,
  267331350, 262470780, 257610210, 252749640, 247889070, 243028500, 238167930, 233307360, 228446790, 223586220,
  218725650, 213865080, 209004510, 204143940, 199283370, 194422800, 189562230, 184701660, 179841090, 174980520,
  170119950, 165259380, 160398810, 155538240, 150677670, 145817100, 140956530, 136095960, 131235390, 126374820,
  121514250, 116653680, 111793110, 106932540, 102071970, 97211400, 92350830, 87490260, 82629690, 77769120,
  72908550, 68047980, 63187410, 58326840, 53466270, 48605700, 43745130, 38884560, 34023990, 29163420,
  24302850, 19442280, 14581710, 9721140, 4860570, 0]

private def u130 : List Nat :=
[0, 157439436, 314160102, 470162036, 625445275, 780009853, 933855805, 1086983164, 1239391961, 1391082226,
  1542053987, 1692307271, 1841842103, 1990658505, 2138756497, 2286136097, 2432797319, 2578740176, 2723964678, 2868470830,
  3012258635, 3155328091, 3297679194, 3439311935, 3580226301, 3720422273, 3859899829, 3998658942, 4136699578, 4274021699,
  4410625259, 4546510208, 4681676488, 4816124034, 4949852774, 5082862627, 5215153506, 5346725313, 5477577943, 5607711279,
  5737125195, 5865819554, 5993794207, 6121048992, 6247583735, 6373398248, 6498492326, 6622865749, 6746518278, 6869449693,
  6991659793, 7113148393, 7233915324, 7353960434, 7473283586, 7591884664, 7709763563, 7826920192, 7943354475, 8059066350,
  8174055768, 8288322694, 8401867106, 8514688994, 8626788360, 8738165217, 8848819591, 8958751517, 9067961042, 9176448224,
  9284213128, 9391255830, 9497576416, 9603174979, 9708051621, 9812206452, 9915639589, 10018351157, 10120341288, 10221610120,
  10322157798, 10421984473, 10521090300, 10619475440, 10717140059, 10814084327, 10910308419, 11005812512, 11100596788, 11194661436,
  11288006659, 11380632659, 11472539642, 11563727813, 11654197378, 11743948543, 11832981515, 11921296498, 12008893702, 12095773335,
  12181935603, 12267380709, 12352108854, 12436120236, 12519415050, 12601993487, 12683855734, 12765001974, 12845432385, 12925147141,
  13004146410, 13082430354, 13159999129, 13236852885, 13312991768, 13388415918, 13463125465, 13537120532, 13610401232, 13682967669,
  13754819939, 13825958126, 13896382305, 13966092539, 14035088879, 14103371365, 14170940025, 14237794873, 14303935910, 14369363124,
  14434076490, 14498075964, 14561361489, 14623932990, 14685790376, 14746933539, 14807362350, 14867076665, 14926076317, 14984361120,
  15041930867, 15098785329, 15154924255, 15210347369, 15265054371, 15319044935, 15372318709, 15424875313, 15476714340, 15527835351,
  15578237879, 15627921423, 15676885449, 15725129388, 15772652634, 15819454543, 15865534429, 15910891566, 15955525182, 15999434461,
  16042618537, 16085076493, 16126807358, 16167810104, 16208083641, 16247626816, 16286438407, 16324517117, 16361861572, 16398470313,
  16434341788, 16469474346, 16503866226, 16537515547, 16570420292, 16602578291, 16633987200, 16664644465, 16694552208, 16723712597,
  16752127680, 16779799344, 16806729521, 16832920107, 16858373681, 16883091461, 16907075274, 16930326909, 16952848118, 16974640616,
  16995706080, 17016046151, 17035662431, 17054556440, 17072729705, 17090183717, 17106919928, 17122939754, 17138244570, 17152835668,
  17166714349, 17179881875, 17192339470, 17204088320, 17215129522, 17225464184, 17235093376, 17244018127, 17252239427, 17259758227,
  17266575437, 17272691928, 17278108476, 17282825871, 17286844862, 17290166156, 17292790419, 17294718275, 17295950981, 17296490309,
  17296336625, 17295490364, 17293951803, 17291721173, 17288798780, 17285184765, 17280879224, 17275882936, 17270195897, 17263818055,
  17256749310, 17248989514, 17240538469, 17231395927, 17221561722, 17211035503, 17199816866, 17187905355, 17175300599, 17162002031,
  17148009029, 17133321059, 17117937382, 17101857645, 17085081137, 17067606934, 17049434050, 17030561436, 17010987978, 16990712656,
  16969734219, 16948051348, 16925662652, 16902566667, 16878762029, 16854247120, 16829020246, 16803079630, 16776423677, 16749050581,
  16720958045, 16692144103, 16662606600, 16632343112, 16601351432, 16569628908, 16537173182, 16503981339, 16470050652, 16435378193,
  16399960895, 16363795594, 16326878962, 16289207502, 16250777597, 16211585478, 16171627215, 16130898727, 16089395714, 16047113880,
  16004048535, 15960194781, 15915547499, 15870101335, 15823850683, 15776789672, 15728912143, 15680211635, 15630681356, 15580314248,
  15529102754, 15477038901, 15424114261, 15370319905, 15315646352, 15260083514, 15203620622, 15146246179, 15087947767, 15028711980,
  14968524267, 14907368731, 14845227887, 14782082292, 14717910103, 14652686410, 14586381515, 14519600972, 14452352703, 14384623329,
  14316393865, 14247672254, 14178455614, 14108834641, 14038635034, 13967937079, 13896737765, 13825034039, 13752822805, 13680100925,
  13606865218, 13533112457, 13458833468, 13384030838, 13308701198, 13232841132, 13156447172, 13079515798, 13002037249, 12924014097,
  12845442660, 12766319213, 12686639948, 12606394543, 12525585557, 12444209026, 12362260894, 12279737053, 12196633328, 12112945476,
  12028669180, 11943793126, 11858319787, 11772244626, 11685563023, 11598270278, 11510361610, 11421919925, 11333013601, 11243461299,
  11153272632, 11062427321, 10970919866, 10878760054, 10785926797, 10692414301, 10598311684, 10503517752, 10408026325, 10311831127,
  10214925721, 10117303551, 10018957939, 9919899183, 9820103121, 9719562631, 9618270397, 9516236973, 9413436680, 9309861728,
  9205522824, 9100393031, 8994521542, 8887861498, 8780384644, 8672081974, 8562944210, 8452961856, 8342146022, 8230465797,
  8117910899, 8004470788, 7890134583, 7774913596, 7658773812, 7541703376, 7423690099, 7304755723, 7184871098, 7063970841,
  6942095500, 6819218603, 6695303035, 6570374655, 6444373303, 6317334403, 6189183559, 6059941973, 5929580853, 5798079377,
  5665421634, 5531583351, 5396539051, 5260269836, 5122752072, 4983961260, 4843873674, 4702457005, 4559707215, 4415568974,
  4270010454, 4122998095, 3974496164, 3824466466, 3672869222, 3519660876, 3364796003, 3208225264, 3049907213, 2889769986,
  2727751784, 2563785580, 2397797851, 2229707908, 2059427325, 1886857542, 1711892997, 1534402596, 1354245375, 1171259230,
  985254577, 796008894, 603250521, 406647679, 205779903, 0]

private def c172_m0 : List Nat :=
[0, 130357546, 260126365, 389306565, 517898252, 645901533, 773316517, 900143310, 1026382015, 1152032732,
  1277095558, 1401570585, 1525457902, 1648757593, 1771469742, 1893594428, 2015131726, 2136081705, 2256444430, 2376219960,
  2495408350, 2614009648, 2732023899, 2849451140, 2966291402, 3082544712, 3198211090, 3313290549, 3427783095, 3541688729,
  3655007445, 3767739232, 3879884069, 3991441929, 4102412777, 4212796568, 4322593250, 4431802763, 4540425037, 4648459993,
  4755907543, 4862767589, 4969040023, 5074724727, 5179821573, 5284330422, 5388251125, 5491583520, 5594327434, 5696482681,
  5798049064, 5899026372, 5999414381, 6099212854, 6198421539, 6297040170, 6395068467, 6492506133, 6589352857, 6685608310,
  6781272148, 6876344007, 6970823507, 7064710249, 7158003814, 7250703764, 7342809640, 7434320962, 7525237227, 7615557910,
  7705282461, 7794410304, 7882940838, 7970873434, 8058207435, 8144942154, 8231076872, 8316610839, 8401543269, 8485873339,
  8569600189, 8652722917, 8735240579, 8817152183, 8898456689, 8979153004, 9059239978, 9138716399, 9217580987, 9295832389,
  9373469167, 9450489793, 9526892630, 9602675913, 9677841009, 9752389268, 9826322021, 9899640583, 9972346607, 10044441896,
  10115927693, 10186805224, 10257075673, 10326740229, 10395800065, 10464256336, 10532110179, 10599362688, 10666014965, 10732068094,
  10797523140, 10862381152, 10926643134, 10990310046, 11053382882, 11115862674, 11177750326, 11239046698, 11299752742, 11359869362,
  11419397473, 11478338111, 11536692098, 11594460209, 11651643229, 11708241983, 11764257218, 11819689664, 11874540032, 11928809015,
  11982497287, 12035605532, 12088134417, 12140084558, 12191456554, 12242251014, 12292468529, 12342109731, 12391175173, 12439665292,
  12487580570, 12534921468, 12581688974, 12627883055, 12673504145, 12718552659, 12763028991, 12806933514, 12850266583, 12893028530,
  12935219667, 12976840251, 13017890553, 13058370823, 13098281288, 13137622155, 13176393608, 13214595775, 13252228796, 13289292791,
  13325787856, 13361714065, 13397071432, 13431859984, 13466079727, 13499730641, 13532812684, 13565325790, 13597269868, 13628644802,
  13659450412, 13689686532, 13719352972, 13748449515, 13776975919, 13804931914, 13832317716, 13859133935, 13885380124, 13911055895,
  13936160743, 13960694135, 13984655598, 14008044538, 14030860332, 14053102878, 14074771487, 14095865437, 14116383974, 14136326311,
  14155691627, 14174479068, 14192687844, 14210317029, 14227365661, 14243832741, 14259717338, 14275018376, 14289734740, 14303865384,
  14317409112, 14330365019, 14342731935, 14354508531, 14365693434, 14376285224, 14386282435, 14395683674, 14404487376, 14412691925,
  14420295654, 14427296841, 14433693841, 14439484819, 14444667883, 14449241082, 14453202600, 14456550464, 14459282331, 14461396109,
  14462889562, 14463760252, 14464005906, 14463623914, 14462611886, 14460967015, 14458686631, 14455767914, 14452207939, 14448003704,
  14443152085, 14437649826, 14431493581, 14424679885, 14417205151, 14409065675, 14400257585, 14390777009, 14380619776, 14369781552,
  14358257834, 14346043937, 14333134980, 14319525880, 14305211328, 14290185782, 14274443445, 14257978311, 14240783992, 14222853775,
  14204180597, 14184757006, 14164575124, 14143626603, 14121902567, 14099393578, 14076089486, 14051979377, 14027051455, 14001292884,
  13974689600, 13947226029, 13918884737, 13889645907, 13859485698, 13828941125, 13798010482, 13766692038, 13734984053, 13702946366,
  13670606223, 13637869203, 13604733502, 13571193033, 13537250220, 13502903204, 13468150104, 13432989021, 13397413647, 13361426433,
  13325025418, 13288208621, 13250974040, 13213315129, 13175225259, 13136711472, 13097780895, 13058412917, 13018600679, 12978360728,
  12937686173, 12896579553, 12855062557, 12813099410, 12770682968, 12727815723, 12684505102, 12640738900, 12596514687, 12551829995,
  12506682346, 12461069220, 12414993172, 12368451652, 12321436907, 12273946281, 12225982362, 12177542461, 12128634499, 12079245093,
  12029355257, 11978972929, 11928095226, 11876812841, 11824951470, 11772591396, 11719729604, 11666363039, 11612488602, 11558103152,
  11503203504, 11447786429, 11391842748, 11335375046, 11278379951, 11220854042, 11162793848, 11104195847, 11045050272, 10985359693,
  10925120424, 10864328736, 10802980816, 10741066339, 10678587860, 10615541410, 10551922929, 10487728305, 10422953359, 10357593842,
  10291645434, 10225096816, 10157950456, 10090201811, 10021846257, 9952879089, 9883295520, 9813178451, 9742596255, 9671367587,
  9599502055, 9526979373, 9453794035, 9379955823, 9305443641, 9230251690, 9154469080, 9077994612, 9000822098, 8922945255,
  8844357638, 8765052684, 8685023708, 8604280999, 8522800387, 8440574741, 8357596737, 8273876921, 8189389604, 8104126986,
  8018099766, 7931280995, 7843719857, 7755369482, 7666201603, 7576207203, 7485376993, 7393701465, 7301191716, 7207816822,
  7113566488, 7018430159, 6922396941, 6825478129, 6727639695, 6628869766, 6529156136, 6428520530, 6326933779, 6224330482,
  6120751167, 6016169341, 5910547867, 5803912582, 5696203302, 5587455426, 5477594532, 5366641794, 5254568391, 5141353470,
  5026981088, 4911426938, 4794665507, 4676677859, 4557440319, 4436928345, 4315118165, 4191977419, 4067502018, 3941636575,
  3814349199, 3685606266, 3555371970, 3423608038, 3290274606, 3155328026, 3018722770, 2880409387, 2740346304, 2598461517,
  2454693070, 2308973755, 2161229846, 2011380417, 1859336767, 1705000009, 1548264193, 1388997746, 1227059106, 1062285403,
  894486029, 723437031, 548864599, 370433373, 187715725, 0]

private def c172_out : List Nat :=
[0, 130356972, 260125221, 389304855, 517895979, 645898700, 773313128, 900139369, 1026377526, 1152027699,
  1277089984, 1401564473, 1525451256, 1648750417, 1771462040, 1893586204, 2015122983, 2136072447, 2256434661, 2376209684,
  2495397570, 2613998369, 2732012124, 2849438873, 2966278648, 3082531474, 3198197372, 3313276354, 3427768428, 3541673593,
  3654991845, 3767723171, 3879867551, 3991424958, 4102395356, 4212778701, 4322574942, 4431784017, 4540405857, 4648440383,
  4755887507, 4862747131, 4969019147, 5074703437, 5179799873, 5284308315, 5388228615, 5491560611, 5594304130, 5696458986,
  5798024982, 5899001907, 5999389536, 6099187633, 6198395946, 6297014209, 6395042142, 6492479448, 6589325816, 6685580917,
  6781244407, 6876315922, 6970795082, 7064681488, 7157974721, 7250674343, 7342779895, 7434290896, 7525206845, 7615527215,
  7705251457, 7794378995, 7882909228, 7970841527, 8058175235, 8144909664, 8231044097, 8316577782, 8401509934, 8485839731,
  8569566311, 8652688773, 8735206172, 8817117518, 8898421770, 8979117835, 9059204563, 9138680741, 9217545090, 9295796257,
  9373432804, 9450453202, 9526855815, 9602638878, 9677803758, 9752351805, 9826284350, 9899602707, 9972308530, 10044403622,
  10115889226, 10186766568, 10257036830, 10326701204, 10395760861, 10464216957, 10532070629, 10599322970, 10665975082, 10732028049,
  10797482937, 10862340795, 10926602626, 10990269390, 11053342082, 11115821733, 11177709248, 11239005486, 11299711399, 11359827892,
  11419355879, 11478296397, 11536650266, 11594418263, 11651601172, 11708199818, 11764214948, 11819647292, 11874497562, 11928766450,
  11982454629, 12035562785, 12088091583, 12140041641, 12191413557, 12242207940, 12292425380, 12342066511, 12391131884, 12439621937,
  12487537152, 12534877991, 12581645440, 12627839467, 12673460506, 12718508972, 12762985258, 12806889739, 12850222768, 12892984678,
  12935175781, 12976796334, 13017846608, 13058326851, 13098237292, 13137578138, 13176349573, 13214551724, 13252184733, 13289248718,
  13325743776, 13361669980, 13397027344, 13431815896, 13466035641, 13499686560, 13532768611, 13565281727, 13597225817, 13628600766,
  13659406393, 13689642533, 13719308995, 13748405563, 13776931994, 13804888019, 13832273853, 13859090106, 13885336332, 13911012142,
  13936117031, 13960650467, 13984611976, 14008000964, 14030816808, 14053059407, 14074728070, 14095822077, 14116340673, 14136283071,
  14155648451, 14174435958, 14192644802, 14210274057, 14227322761, 14243789916, 14259674590, 14274975707, 14289692152, 14303822879,
  14317366691, 14330322685, 14342689690, 14354466377, 14365651372, 14376243257, 14386240565, 14395641903, 14404445706, 14412650358,
  14420254191, 14427255485, 14433652593, 14439443682, 14444626859, 14449200172, 14453161806, 14456509788, 14459241775, 14461355674,
  14462849250, 14463720066, 14463965847, 14463583984, 14462572087, 14460927348, 14458647099, 14455728518, 14452168681, 14447964586,
  14443113108, 14437610992, 14431454891, 14424641341, 14417166755, 14409027428, 14400219489, 14390739066, 14380581987, 14369743919,
  14358220359, 14346006622, 14333097826, 14319488888, 14305174500, 14290149120, 14274406950, 14257941985, 14240747836, 14222817791,
  14204144787, 14184721372, 14164539667, 14143591324, 14121867468, 14099358660, 14076054750, 14051944826, 14027017090, 14001258706,
  13974655610, 13947192229, 13918851129, 13889612492, 13859452477, 13828908098, 13797977649, 13766659399, 13734951608, 13702914115,
  13670574166, 13637837340, 13604701834, 13571161559, 13537218940, 13502872118, 13468119213, 13432958324, 13397383144, 13361396124,
  13324995303, 13288178700, 13250944313, 13213285596, 13175195920, 13136682327, 13097751944, 13058384160, 13018572116, 12978332359,
  12937657998, 12896551572, 12855034771, 12813071818, 12770655570, 12727788519, 12684478092, 12640712084, 12596488066, 12551803568,
  12506656113, 12461043181, 12414967327, 12368426001, 12321411451, 12273921020, 12225957295, 12177517589, 12128609821, 12079220610,
  12029330968, 11978948835, 11928071326, 11876789135, 11824927958, 11772568078, 11719706481, 11666340110, 11612465867, 11558080611,
  11503181158, 11447764277, 11391820791, 11335353283, 11278358382, 11220832667, 11162772668, 11104174861, 11045029481, 10985339096,
  10925100021, 10864308527, 10802960801, 10741046518, 10678568233, 10615521977, 10551903691, 10487709262, 10422934510, 10357575187,
  10291626973, 10225078549, 10157932383, 10090183932, 10021828572, 9952861598, 9883278223, 9813161349, 9742579347, 9671350874,
  9599485536, 9526963049, 9453777906, 9379939888, 9305427901, 9230236145, 9154453730, 9077979456, 9000807136, 8922930487,
  8844343064, 8765038304, 8685009522, 8604267007, 8522786589, 8440561138, 8357583329, 8273863707, 8189376584, 8104114160,
  8018087134, 7931268558, 7843707614, 7755357433, 7666189748, 7576195543, 7485365528, 7393690194, 7301180639, 7207805939,
  7113555799, 7018419664, 6922386640, 6825468023, 6727629783, 6628860048, 6529146613, 6428511201, 6326924645, 6224321543,
  6120742423, 6016160791, 5910539511, 5803904420, 5696195334, 5587447652, 5477586952, 5366634408, 5254561199, 5141346472,
  5026974285, 4911420330, 4794659093, 4676671640, 4557434295, 4436922515, 4315112529, 4191971978, 4067496772, 3941631523,
  3814344341, 3685601602, 3555367500, 3423603763, 3290270526, 3155324141, 3018719079, 2880405890, 2740343001, 2598458408,
  2454690155, 2308971034, 2161227319, 2011378084, 1859334628, 1704998065, 1548262443, 1388996190, 1227057745, 1062284237,
  894485058, 723436254, 548864016, 370432984, 187715530, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 435 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 305 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 82026714 82662580 1000000 tailC_130_1024 305 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 183199807842 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    183199807842 * 635866 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 435, (runPrimalTours 435 130 1024 60 (gsInitList180 435)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 435) (b := 130) (epsP := 1024) (s_sub_b := 305) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 82026714) (bp := 82662580) (p := 635866) (q := 1000000)
    (D := 1000000000) (A := 183199807842) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 435 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 263) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 435 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 263) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 435 172 44000 21 u130 = c172_out := by
  have ha0 : runPrimalTours 435 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 435 172 44000 21 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 435 172 44000 t u130) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 435 172 44000 14 7 u130).trans
        ((congrArg (runPrimalTours 435 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 435 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 435 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 130356970 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 435 W14_D_FIN W14_EPS_172 (runCone 435 w14OuterCone c172_out) = 130356970 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 130356970 D24 (486644 * 486644) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 435 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 435 435 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 435 435 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 435, (gsSchedUQ24_180 435 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 435 w14OuterStages = (runPrimalTours 435 172 W14_EPS_172 21 (runPrimalTours 435 130 W14_EPS_PRE 60 (gsInitList180 435))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 435 w14OuterStages = (runPrimalTours 435 172 44000 21 (runPrimalTours 435 130 1024 60 (gsInitList180 435))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 435 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 435) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 435) (le_refl 435)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 435) (le_refl 435)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 130356970 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 435 W14_D_FIN W14_EPS_172
            (runCone 435 w14OuterCone (gsSchedUQ24_180 435 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 435 W14_D_FIN W14_EPS_172 (runCone 435 w14OuterCone c172_out) := hmono_n
      _ = 130356970 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((130356970 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((486644 * 486644 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
