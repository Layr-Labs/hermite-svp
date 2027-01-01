import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 437` Hermite Multiplier (`gamma = 495088 / 10000 = 49.508800`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x21` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `130934107` (`gamma_exact = 49.508307 <= 49.508800`).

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
def W14_GAMMA_NUM : Nat := 495088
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
[0, 1101287168, 2197522560, 3288706176, 4374838016, 5455918080, 6531946368, 7602922880, 8668847616, 9729720576,
  10785541760, 11836311168, 12882028800, 13922694656, 14958308736, 15988871040, 17014381568, 18034840320, 19050247296, 20060602496,
  21065905920, 22066157568, 23061357440, 24051505536, 25036601856, 26016646400, 26991639168, 27961580160, 28926469376, 29886306816,
  30841092480, 31790826368, 32735508480, 33675138816, 34609717376, 35539244160, 36463719168, 37383142400, 38297513856, 39206833536,
  40111101440, 41010317568, 41904481920, 42793594496, 43677655296, 44556664320, 45430621568, 46299527040, 47163380736, 48022182656,
  48875932800, 49724631168, 50568277760, 51406872576, 52240415616, 53068906880, 53892346368, 54710734080, 55524070016, 56332354176,
  57135586560, 57933767168, 58726896000, 59514973056, 60297998336, 61075971840, 61848893568, 62616763520, 63379581696, 64137348096,
  64890062720, 65637725568, 66380336640, 67117895936, 67850403456, 68577859200, 69300263168, 70017615360, 70729915776, 71437164416,
  72139361280, 72836506368, 73528599680, 74215641216, 74897630976, 75574568960, 76246455168, 76913289600, 77575072256, 78231803136,
  78883482240, 79530109568, 80171685120, 80808208896, 81439680896, 82066101120, 82687469568, 83303786240, 83915051136, 84521264256,
  85122425600, 85718535168, 86309592960, 86895598976, 87476553216, 88052455680, 88623306368, 89189105280, 89749852416, 90305547776,
  90856191360, 91401783168, 91942323200, 92477811456, 93008247936, 93533632640, 94053965568, 94569246720, 95079476096, 95584653696,
  96084779520, 96579853568, 97069875840, 97554846336, 98034765056, 98509632000, 98979447168, 99444210560, 99903922176, 100358582016,
  100808190080, 101252746368, 101692250880, 102126703616, 102556104576, 102980453760, 103399751168, 103813996800, 104223190656, 104627332736,
  105026423040, 105420461568, 105809448320, 106193383296, 106572266496, 106946097920, 107314877568, 107678605440, 108037281536, 108390905856,
  108739478400, 109082999168, 109421468160, 109754885376, 110083250816, 110406564480, 110724826368, 111038036480, 111346194816, 111649301376,
  111947356160, 112240359168, 112528310400, 112811209856, 113089057536, 113361853440, 113629597568, 113892289920, 114149930496, 114402519296,
  114650056320, 114892541568, 115129975040, 115362356736, 115589686656, 115811964800, 116029191168, 116241365760, 116448488576, 116650559616,
  116847578880, 117039546368, 117226462080, 117408326016, 117585138176, 117756898560, 117923607168, 118085264000, 118241869056, 118393422336,
  118539923840, 118681373568, 118817771520, 118949117696, 119075412096, 119196654720, 119312845568, 119423984640, 119530071936, 119631107456,
  119727091200, 119818023168, 119903903360, 119984731776, 120060508416, 120131233280, 120196906368, 120257527680, 120313097216, 120363614976,
  120409080960, 120449495168, 120484857600, 120515168256, 120540427136, 120560634240, 120575789568, 120585893120, 120590944896, 120590944896,
  120585893120, 120575789568, 120560634240, 120540427136, 120515168256, 120484857600, 120449495168, 120409080960, 120363614976, 120313097216,
  120257527680, 120196906368, 120131233280, 120060508416, 119984731776, 119903903360, 119818023168, 119727091200, 119631107456, 119530071936,
  119423984640, 119312845568, 119196654720, 119075412096, 118949117696, 118817771520, 118681373568, 118539923840, 118393422336, 118241869056,
  118085264000, 117923607168, 117756898560, 117585138176, 117408326016, 117226462080, 117039546368, 116847578880, 116650559616, 116448488576,
  116241365760, 116029191168, 115811964800, 115589686656, 115362356736, 115129975040, 114892541568, 114650056320, 114402519296, 114149930496,
  113892289920, 113629597568, 113361853440, 113089057536, 112811209856, 112528310400, 112240359168, 111947356160, 111649301376, 111346194816,
  111038036480, 110724826368, 110406564480, 110083250816, 109754885376, 109421468160, 109082999168, 108739478400, 108390905856, 108037281536,
  107678605440, 107314877568, 106946097920, 106572266496, 106193383296, 105809448320, 105420461568, 105026423040, 104627332736, 104223190656,
  103813996800, 103399751168, 102980453760, 102556104576, 102126703616, 101692250880, 101252746368, 100808190080, 100358582016, 99903922176,
  99444210560, 98979447168, 98509632000, 98034765056, 97554846336, 97069875840, 96579853568, 96084779520, 95584653696, 95079476096,
  94569246720, 94053965568, 93533632640, 93008247936, 92477811456, 91942323200, 91401783168, 90856191360, 90305547776, 89749852416,
  89189105280, 88623306368, 88052455680, 87476553216, 86895598976, 86309592960, 85718535168, 85122425600, 84521264256, 83915051136,
  83303786240, 82687469568, 82066101120, 81439680896, 80808208896, 80171685120, 79530109568, 78883482240, 78231803136, 77575072256,
  76913289600, 76246455168, 75574568960, 74897630976, 74215641216, 73528599680, 72836506368, 72139361280, 71437164416, 70729915776,
  70017615360, 69300263168, 68577859200, 67850403456, 67117895936, 66380336640, 65637725568, 64890062720, 64137348096, 63379581696,
  62616763520, 61848893568, 61075971840, 60297998336, 59514973056, 58726896000, 57933767168, 57135586560, 56332354176, 55524070016,
  54710734080, 53892346368, 53068906880, 52240415616, 51406872576, 50568277760, 49724631168, 48875932800, 48022182656, 47163380736,
  46299527040, 45430621568, 44556664320, 43677655296, 42793594496, 41904481920, 41010317568, 40111101440, 39206833536, 38297513856,
  37383142400, 36463719168, 35539244160, 34609717376, 33675138816, 32735508480, 31790826368, 30841092480, 29886306816, 28926469376,
  27961580160, 26991639168, 26016646400, 25036601856, 24051505536, 23061357440, 22066157568, 21065905920, 20060602496, 19050247296,
  18034840320, 17014381568, 15988871040, 14958308736, 13922694656, 12882028800, 11836311168, 10785541760, 9729720576, 8668847616,
  7602922880, 6531946368, 5455918080, 4374838016, 3288706176, 2197522560, 1101287168, 0]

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
[0, 158151606, 315584367, 472298321, 628293506, 783569959, 938127716, 1091966813, 1245087284, 1397489161,
  1549172476, 1700137260, 1850383540, 1999911343, 2148720693, 2296811613, 2444184124, 2590838242, 2736773983, 2881991359,
  3026490379, 3170271050, 3313333373, 3455677348, 3597302970, 3738210230, 3878399114, 4017869605, 4156621680, 4294655312,
  4431970467, 4568567106, 4704445185, 4839604653, 4974045451, 5107767515, 5240770773, 5373055145, 5504620543, 5635466869,
  5765594018, 5895001873, 6023690308, 6151659186, 6278908358, 6405437662, 6531246924, 6656335955, 6780704552, 6904352493,
  7027279541, 7149485475, 7270970094, 7391733212, 7511774662, 7631094290, 7749691961, 7867567558, 7984720976, 8101152124,
  8216860926, 8331847319, 8446111256, 8559652701, 8672471632, 8784568038, 8895941922, 9006593298, 9116522190, 9225728635,
  9334212679, 9441974379, 9549013802, 9655331023, 9760926127, 9865799208, 9969950368, 10073379717, 10176087373, 10278073460,
  10379338110, 10479881461, 10579703658, 10678804851, 10777185197, 10874844856, 10971783994, 11068002781, 11163501391, 11258280003,
  11352338797, 11445677964, 11538297705, 11630198224, 11721379726, 11811842416, 11901586500, 11990612184, 12078919674, 12166509176,
  12253380899, 12339535051, 12424971837, 12509691462, 12593694126, 12676980027, 12759549359, 12841402314, 12922539080, 13002959839,
  13082664769, 13161654044, 13239927832, 13317486295, 13394329589, 13470457864, 13545871266, 13620569934, 13694554000, 13767823585,
  13840378804, 13912219760, 13983346548, 14053759254, 14123457952, 14192442705, 14260713564, 14328270569, 14395113748, 14461243115,
  14526658671, 14591360404, 14655348288, 14718622281, 14781182324, 14843028344, 14904160249, 14964577930, 15024281260, 15083270093,
  15141544264, 15199103586, 15255947852, 15312076833, 15367490277, 15422187909, 15476169429, 15529434512, 15581982805, 15633813928,
  15684927474, 15735323004, 15785000050, 15833958113, 15882196658, 15929715116, 15976512881, 16022589308, 16067943713, 16112575369,
  16156483504, 16199667302, 16242125897, 16283858372, 16324863756, 16365141021, 16404689077, 16443506771, 16481592880, 16518946109,
  16555565083, 16591448342, 16626594336, 16661001413, 16694667812, 16727591652, 16759770915, 16791203433, 16821886861, 16851818644,
  16881000906, 16909435814, 16937125416, 16964071598, 16990276293, 17015741398, 17040469491, 17064461790, 17087720122, 17110246276,
  17132042004, 17153109021, 17173449004, 17193063594, 17211954392, 17230122919, 17247570703, 17264299234, 17280309964, 17295604308,
  17310183643, 17324049260, 17337202459, 17349644504, 17361376618, 17372399987, 17382715708, 17392324889, 17401228599, 17409427868,
  17416923687, 17423717005, 17429808734, 17435199744, 17439890811, 17443882725, 17447176235, 17449772048, 17451670830, 17452873205,
  17453380429, 17453194276, 17452315111, 17450743369, 17448479326, 17445523215, 17441875341, 17437535845, 17432504822, 17426783052,
  17420370531, 17413267207, 17405472981, 17396987703, 17387811176, 17377943153, 17367383467, 17356131766, 17344187648, 17331550656,
  17318220418, 17304196369, 17289477886, 17274064434, 17257955276, 17241150058, 17223648068, 17205448383, 17186550018, 17166951923,
  17146652984, 17125652181, 17103948263, 17081539911, 17058425734, 17034604268, 17010074148, 16984833758, 16958881402, 16932215305,
  16904833871, 16876735293, 16847917276, 16818377853, 16788114868, 16757125898, 16725408737, 16692960732, 16659779524, 16625862200,
  16591206032, 16555808091, 16519665312, 16482774529, 16445132416, 16406735474, 16367580088, 16327662488, 16286978744, 16245524774,
  16203296280, 16160288965, 16116498139, 16071918904, 16026546141, 15980374496, 15933398362, 15885611870, 15837008860, 15787582870,
  15737327109, 15686234519, 15634297544, 15581508210, 15527858088, 15473338250, 15417939215, 15361650896, 15304462523, 15246362599,
  15187338706, 15127377438, 15066464244, 15004583227, 14941716901, 14877845825, 14812948155, 14746998980, 14679968604, 14612462579,
  14544488829, 14476033973, 14407079028, 14337631935, 14267689813, 14197343358, 14126418270, 14054994834, 13983070039, 13910640831,
  13837704116, 13764256755, 13690295567, 13615817325, 13540812854, 13465284742, 13389229621, 13312644073, 13235524631, 13157867776,
  13079663745, 13000915111, 12921618193, 12841769265, 12761364519, 12680393633, 12598859166, 12516757154, 12434083541, 12350834219,
  12267005013, 12182591679, 12097589902, 12011988367, 11925789547, 11838988904, 11751581819, 11663563593, 11574929443, 11485762276,
  11396130471, 11305852688, 11214938540, 11123367748, 11031134812, 10938249519, 10844690781, 10750452804, 10655624705, 10560105292,
  10463888384, 10366967705, 10269336818, 10170989167, 10071918074, 9972133837, 9871612294, 9770346323, 9668328607, 9565569702,
  9462043928, 9357743494, 9252679109, 9146823835, 9040226865, 8932841340, 8824639004, 8715610852, 8605747607, 8495039772,
  8383498457, 8271092750, 8157812371, 8043646778, 7928585092, 7812638623, 7695773358, 7577977441, 7459238683, 7339578826,
  7218968719, 7097342980, 6974742158, 6851139779, 6726498729, 6600844867, 6474118033, 6346353652, 6217477327, 6087510260,
  5956423659, 5824196701, 5690813477, 5556249713, 5420479931, 5283485235, 5145241990, 5005725696, 4864912629, 4722770479,
  4579295208, 4434431486, 4288147484, 4140409644, 3991182232, 3840427053, 3688104327, 3534170500, 3378580145, 3221283925,
  3062240392, 2901377684, 2738634001, 2573942315, 2407229105, 2238413681, 2067407617, 1894112352, 1718422326, 1540206444,
  1359323742, 1175612116, 988881982, 798910818, 605426964, 408098641, 206505383, 0]

private def eVec130 : List Nat :=
[0, 11282499, 22511949, 33687970, 44810186, 55878225, 66891721, 77850311, 88753639, 99601350,
  110393096, 121128533, 131807321, 142429125, 152993614, 163500462, 173949347, 184339950, 194671960, 204945067,
  215158966, 225313357, 235407944, 245442436, 255416545, 265329988, 275182486, 284973763, 294703551, 304371581,
  313977592, 323521326, 333002528, 342420948, 351776341, 361068465, 370297080, 379461955, 388562858, 397599564,
  406571851, 415479500, 424322297, 433100031, 441812497, 450459492, 459040815, 467556273, 476005674, 484388830,
  492705557, 500955678, 509139022, 517255426, 525304731, 533286787, 541201449, 549048578, 556828042, 564539713,
  572183473, 579759205, 587266801, 594706158, 602077179, 609379770, 616613846, 623779326, 630876133, 637904198,
  644863453, 651753840, 658575302, 665327789, 672011255, 678625660, 685170967, 691647146, 698054168, 704392011,
  710660658, 716860095, 722990312, 729051305, 735043072, 740965617, 746818947, 752603073, 758318010, 763963778,
  769540399, 775047899, 780486310, 785855664, 791156000, 796387358, 801549783, 806643322, 811668026, 816623951,
  821511153, 826329694, 831079637, 835761050, 840374002, 844918568, 849394821, 853802843, 858142713, 862414517,
  866618342, 870754278, 874822418, 878822855, 882755689, 886621020, 890418949, 894149582, 897813026, 901409392,
  904938791, 908401338, 911797148, 915126342, 918389038, 921585361, 924715435, 927779388, 930777347, 933709444,
  936575812, 939376584, 942111898, 944781892, 947386705, 949926480, 952401358, 954811486, 957157011, 959438079,
  961654840, 963807447, 965896051, 967920807, 969881871, 971779398, 973613548, 975384479, 977092354, 978737333,
  980319581, 981839262, 983296542, 984691587, 986024567, 987295649, 988505004, 989652803, 990739220, 991764426,
  992728596, 993631906, 994474531, 995256649, 995978437, 996640074, 997241740, 997783614, 998265878, 998688714,
  999052305, 999356833, 999602483, 999789439, 999917886, 999988011, 1000000000, 999954040, 999850318, 999689024,
  999470599, 999195483, 998864112, 998476920, 998034335, 997536783, 996984688, 996378468, 995718541, 995005319,
  994239212, 993420628, 992549969, 991627636, 990654028, 989629538, 988554557, 987429474, 986254675, 985030542,
  983757454, 982435788, 981065918, 979648214, 978183045, 976670775, 975111767, 973506381, 971854972, 970157895,
  968415502, 966628141, 964796158, 962919896, 960999696, 959035896, 957028830, 954978833, 952886234, 950751360,
  948574538, 946356090, 944096335, 941795593, 939454177, 937072401, 934650575, 932189008, 929688005, 927147870,
  924568902, 921951403, 919295666, 916601988, 913870659, 911101969, 908296206, 905453654, 902574597, 899659316,
  896708089, 893721193, 890698902, 887641489, 884549222, 881422372, 878261203, 875065980, 871836964, 868574416,
  865278594, 861949753, 858588147, 855194029, 851767649, 848309254, 844819091, 841297405, 837744437, 834160429,
  830545620, 826900245, 823224541, 819518740, 815783075, 812017775, 808223067, 804399178, 800546333, 796664754,
  792754662, 788816277, 784849817, 780855496, 776833530, 772784131, 768707510, 764603877, 760473440, 756316404,
  752132974, 747923353, 743687743, 739426343, 735139353, 730826968, 726489385, 722126796, 717739395, 713327372,
  708890917, 704430218, 699945460, 695436829, 690904510, 686348683, 681769530, 677167230, 672541961, 667893901,
  663223224, 658530104, 653814714, 649077225, 644317807, 639536629, 634733859, 629909662, 625064204, 620218746,
  615373288, 610527830, 605682372, 600836914, 595991456, 591145998, 586300539, 581455080, 576609621, 571764162,
  566918703, 562073244, 557227785, 552382326, 547536867, 542691408, 537845949, 533000490, 528155031, 523309572,
  518464113, 513618654, 508773195, 503927736, 499082277, 494236818, 489391359, 484545900, 479700441, 474854982,
  470009523, 465164064, 460318605, 455473146, 450627687, 445782228, 440936769, 436091310, 431245851, 426400392,
  421554933, 416709474, 411864015, 407018556, 402173097, 397327638, 392482179, 387636720, 382791261, 377945802,
  373100343, 368254884, 363409425, 358563966, 353718507, 348873048, 344027589, 339182130, 334336671, 329491212,
  324645753, 319800294, 314954835, 310109376, 305263917, 300418458, 295572999, 290727540, 285882081, 281036622,
  276191163, 271345704, 266500245, 261654786, 256809327, 251963868, 247118409, 242272950, 237427491, 232582032,
  227736573, 222891114, 218045655, 213200196, 208354737, 203509278, 198663819, 193818360, 188972901, 184127442,
  179281983, 174436524, 169591065, 164745606, 159900147, 155054688, 150209229, 145363770, 140518311, 135672852,
  130827393, 125981934, 121136475, 116291016, 111445557, 106600098, 101754639, 96909180, 92063721, 87218262,
  82372803, 77527344, 72681885, 67836426, 62990967, 58145508, 53300049, 48454590, 43609131, 38763672,
  33918213, 29072754, 24227295, 19381836, 14536377, 9690918, 4845459, 0]

private def u130 : List Nat :=
[0, 158151607, 315584368, 472298322, 628293507, 783569960, 938127717, 1091966814, 1245087285, 1397489162,
  1549172477, 1700137261, 1850383541, 1999911344, 2148720694, 2296811614, 2444184125, 2590838243, 2736773984, 2881991360,
  3026490380, 3170271051, 3313333374, 3455677349, 3597302971, 3738210231, 3878399115, 4017869606, 4156621681, 4294655313,
  4431970468, 4568567107, 4704445186, 4839604654, 4974045452, 5107767516, 5240770774, 5373055146, 5504620544, 5635466870,
  5765594019, 5895001874, 6023690309, 6151659187, 6278908359, 6405437663, 6531246925, 6656335956, 6780704553, 6904352494,
  7027279542, 7149485476, 7270970095, 7391733213, 7511774663, 7631094291, 7749691962, 7867567559, 7984720977, 8101152125,
  8216860927, 8331847320, 8446111257, 8559652702, 8672471633, 8784568039, 8895941923, 9006593299, 9116522191, 9225728636,
  9334212680, 9441974380, 9549013803, 9655331024, 9760926128, 9865799209, 9969950369, 10073379718, 10176087374, 10278073461,
  10379338111, 10479881462, 10579703659, 10678804852, 10777185198, 10874844857, 10971783995, 11068002782, 11163501392, 11258280004,
  11352338798, 11445677965, 11538297706, 11630198225, 11721379727, 11811842417, 11901586501, 11990612185, 12078919675, 12166509177,
  12253380900, 12339535052, 12424971838, 12509691463, 12593694127, 12676980028, 12759549360, 12841402315, 12922539081, 13002959840,
  13082664770, 13161654045, 13239927833, 13317486296, 13394329590, 13470457865, 13545871267, 13620569935, 13694554001, 13767823586,
  13840378805, 13912219761, 13983346549, 14053759255, 14123457953, 14192442706, 14260713565, 14328270570, 14395113749, 14461243116,
  14526658672, 14591360405, 14655348289, 14718622282, 14781182325, 14843028345, 14904160250, 14964577931, 15024281261, 15083270094,
  15141544265, 15199103587, 15255947853, 15312076834, 15367490278, 15422187910, 15476169430, 15529434513, 15581982806, 15633813929,
  15684927475, 15735323005, 15785000051, 15833958114, 15882196659, 15929715117, 15976512882, 16022589309, 16067943714, 16112575370,
  16156483505, 16199667303, 16242125898, 16283858373, 16324863757, 16365141022, 16404689078, 16443506772, 16481592881, 16518946110,
  16555565084, 16591448343, 16626594337, 16661001414, 16694667813, 16727591653, 16759770916, 16791203434, 16821886862, 16851818645,
  16881000907, 16909435815, 16937125417, 16964071599, 16990276294, 17015741399, 17040469492, 17064461791, 17087720123, 17110246277,
  17132042005, 17153109022, 17173449005, 17193063595, 17211954393, 17230122920, 17247570704, 17264299235, 17280309965, 17295604309,
  17310183644, 17324049261, 17337202460, 17349644505, 17361376619, 17372399988, 17382715709, 17392324890, 17401228600, 17409427869,
  17416923688, 17423717006, 17429808735, 17435199745, 17439890812, 17443882726, 17447176236, 17449772049, 17451670831, 17452873206,
  17453380430, 17453194277, 17452315112, 17450743370, 17448479327, 17445523216, 17441875342, 17437535846, 17432504823, 17426783053,
  17420370532, 17413267208, 17405472982, 17396987704, 17387811177, 17377943154, 17367383468, 17356131767, 17344187649, 17331550657,
  17318220419, 17304196370, 17289477887, 17274064435, 17257955277, 17241150059, 17223648069, 17205448384, 17186550019, 17166951924,
  17146652985, 17125652182, 17103948264, 17081539912, 17058425735, 17034604269, 17010074149, 16984833759, 16958881403, 16932215306,
  16904833872, 16876735294, 16847917277, 16818377854, 16788114869, 16757125899, 16725408738, 16692960733, 16659779525, 16625862201,
  16591206033, 16555808092, 16519665313, 16482774530, 16445132417, 16406735475, 16367580089, 16327662489, 16286978745, 16245524775,
  16203296281, 16160288966, 16116498140, 16071918905, 16026546142, 15980374497, 15933398363, 15885611871, 15837008861, 15787582871,
  15737327110, 15686234520, 15634297545, 15581508211, 15527858089, 15473338251, 15417939216, 15361650897, 15304462524, 15246362600,
  15187338707, 15127377439, 15066464245, 15004583228, 14941716902, 14877845826, 14812948156, 14746998981, 14679968605, 14612462580,
  14544488830, 14476033974, 14407079029, 14337631936, 14267689814, 14197343359, 14126418271, 14054994835, 13983070040, 13910640832,
  13837704117, 13764256756, 13690295568, 13615817326, 13540812855, 13465284743, 13389229622, 13312644074, 13235524632, 13157867777,
  13079663746, 13000915112, 12921618194, 12841769266, 12761364520, 12680393634, 12598859167, 12516757155, 12434083542, 12350834220,
  12267005014, 12182591680, 12097589903, 12011988368, 11925789548, 11838988905, 11751581820, 11663563594, 11574929444, 11485762277,
  11396130472, 11305852689, 11214938541, 11123367749, 11031134813, 10938249520, 10844690782, 10750452805, 10655624706, 10560105293,
  10463888385, 10366967706, 10269336819, 10170989168, 10071918075, 9972133838, 9871612295, 9770346324, 9668328608, 9565569703,
  9462043929, 9357743495, 9252679110, 9146823836, 9040226866, 8932841341, 8824639005, 8715610853, 8605747608, 8495039773,
  8383498458, 8271092751, 8157812372, 8043646779, 7928585093, 7812638624, 7695773359, 7577977442, 7459238684, 7339578827,
  7218968720, 7097342981, 6974742159, 6851139780, 6726498730, 6600844868, 6474118034, 6346353653, 6217477328, 6087510261,
  5956423660, 5824196702, 5690813478, 5556249714, 5420479932, 5283485236, 5145241991, 5005725697, 4864912630, 4722770480,
  4579295209, 4434431487, 4288147485, 4140409645, 3991182233, 3840427054, 3688104328, 3534170501, 3378580146, 3221283926,
  3062240393, 2901377685, 2738634002, 2573942316, 2407229106, 2238413682, 2067407618, 1894112353, 1718422327, 1540206445,
  1359323743, 1175612117, 988881983, 798910819, 605426965, 408098642, 206505384, 0]

private def c172_m0 : List Nat :=
[0, 130934749, 261280549, 391037511, 520205746, 648785361, 776776463, 904179158, 1030993556, 1157219762,
  1282857880, 1407908010, 1532370248, 1656244686, 1779531414, 1902230516, 2024342076, 2145866172, 2266802880, 2387152268,
  2506914402, 2626089341, 2744677139, 2862677845, 2980091503, 3096918151, 3213157820, 3328810536, 3443876320, 3558355184,
  3672247135, 3785552173, 3898270293, 4010401483, 4121945723, 4232902986, 4343273236, 4453056429, 4562252513, 4670861427,
  4778883102, 4886317458, 4993164407, 5099423852, 5205095685, 5310179788, 5414676032, 5518584279, 5621904379, 5724636171,
  5826779481, 5928334124, 6029299902, 6129676605, 6229464008, 6328661875, 6427269954, 6525287978, 6622715668, 6719552727,
  6815798843, 6911453688, 7006516917, 7100988167, 7194867058, 7288153190, 7380846145, 7472945484, 7564450749, 7655361460,
  7745677113, 7835397184, 7924521122, 8013048352, 8100978272, 8188310254, 8275043641, 8361177745, 8446711848, 8531645199,
  8615977013, 8699706467, 8782832700, 8865354811, 8947271855, 9028582841, 9109286729, 9189382425, 9268868780, 9347744582,
  9426008550, 9503659331, 9580695489, 9657115493, 9732917708, 9808100369, 9882664842, 9956612478, 10029944608, 10102662546,
  10174767946, 10246262610, 10317147783, 10387424689, 10457094512, 10526158442, 10594617652, 10662473297, 10729726513, 10796378395,
  10862430044, 10927882544, 10992736962, 11056994345, 11120655698, 11183721980, 11246194186, 11308073348, 11369360370, 11430056111,
  11490161523, 11549677511, 11608604990, 11666944996, 11724698350, 11781865828, 11838448215, 11894446335, 11949860936, 12004692748,
  12058942482, 12112610830, 12165698466, 12218206076, 12270134325, 12321483830, 12372255189, 12422449012, 12472065889, 12521106454,
  12569571258, 12617460739, 12664775378, 12711515638, 12757682505, 12803275946, 12848296396, 12892744270, 12936619961, 12979923844,
  13022656272, 13064817578, 13106408074, 13147428017, 13187877677, 13227757304, 13267067126, 13305807350, 13343978160, 13381579683,
  13418612061, 13455075412, 13490969833, 13526295398, 13561052120, 13595240027, 13628859124, 13661909393, 13694390791, 13726303251,
  13757646682, 13788420969, 13818625932, 13848261405, 13877327197, 13905823092, 13933748848, 13961104195, 13987889348, 14014104918,
  14039750458, 14064825580, 14089329779, 14113262522, 14136623335, 14159411625, 14181626769, 14203268665, 14224336623, 14244829922,
  14264747807, 14284089492, 14302854156, 14321040945, 14338649069, 14355677602, 14372125582, 14387992010, 14403275954, 14417976339,
  14432092050, 14445622041, 14458565115, 14470920368, 14482686630, 14493862571, 14504446819, 14514437954, 14523834510, 14532635094,
  14540838141, 14548442035, 14555445108, 14561845639, 14567641982, 14572832304, 14577414712, 14581387254, 14584748115, 14587495322,
  14589626532, 14591139652, 14592032447, 14592302479, 14591947475, 14590964824, 14589352138, 14587106608, 14584225565, 14580706189,
  14576545555, 14571740661, 14566288382, 14560185463, 14553428558, 14546014202, 14537938807, 14529198670, 14519789919, 14509708682,
  14498950788, 14487511903, 14475387524, 14462572965, 14449063346, 14434853584, 14419938370, 14404312161, 14387969161, 14370903365,
  14353108383, 14334577503, 14315303662, 14295279408, 14274496863, 14252947678, 14230622978, 14207513325, 14183608569, 14158897796,
  14133369210, 14107009974, 14079806025, 14051741789, 14022799832, 13992960337, 13962199463, 13931054224, 13899522916, 13867603807,
  13835295157, 13802656805, 13769715997, 13736378311, 13702641945, 13668500810, 13633957332, 13599009651, 13563655886, 13527894138,
  13491718098, 13455130218, 13418128538, 13380711075, 13342875828, 13304616252, 13265925716, 13226811264, 13187280022, 13147311378,
  13106898475, 13066057859, 13024782639, 12983075353, 12940957692, 12898393880, 12855376773, 12811908863, 12767997577, 12723630710,
  12678805832, 12633520475, 12587772161, 12541558370, 12494881656, 12447739471, 12400124061, 12352032770, 12303468186, 12254427620,
  12204918993, 12154928922, 12104438421, 12053455428, 12001977060, 11950094009, 11897631972, 11844671233, 11791208776, 11737241545,
  11682766443, 11627780328, 11572280015, 11516262275, 11459717929, 11402649561, 11345053800, 11286927226, 11228266367, 11169067700,
  11109321460, 11049030215, 10988190280, 10926797926, 10864849341, 10802334198, 10739255053, 10675607938, 10611388792, 10546593503,
  10481217891, 10415257709, 10348708636, 10281559352, 10213812327, 10145463016, 10076506797, 10006938964, 9936754730, 9866036996,
  9794854135, 9723024802, 9650558605, 9577435258, 9503649255, 9429210377, 9354097530, 9278304914, 9201921639, 9124846506,
  9047073327, 8968595819, 8889407537, 8809501918, 8728872276, 8647528902, 8565447624, 8482621313, 8399042644, 8314722163,
  8229634181, 8143770898, 8057143012, 7969723576, 7881561773, 7792610732, 7702842188, 7612247123, 7520816248, 7428540055,
  7335429641, 7241454081, 7146603081, 7050866087, 6954232203, 6856712726, 6758273626, 6658903031, 6558588736, 6457352465,
  6355165049, 6251961087, 6147781107, 6042598616, 5936376477, 5829140527, 5720830581, 5611482039, 5501020480, 5389467076,
  5276793008, 5162977421, 5048004374, 4931849559, 4814487463, 4695899150, 4576060945, 4454948305, 4332537460, 4208796049,
  4083719983, 3957253874, 3829365832, 3700022233, 3569187271, 3436822674, 3302888577, 3167341332, 3030135411, 2891221362,
  2750557613, 2608072161, 2463703048, 2317383068, 2169038493, 2018588399, 1865944084, 1711006661, 1553670179, 1393803067,
  1231263762, 1065889394, 897489355, 725839691, 550666594, 371634703, 188316390, 0]

private def c172_out : List Nat :=
[0, 130934109, 261279273, 391035603, 520203210, 648782202, 776772684, 904174764, 1030988550, 1157214149,
  1282851664, 1407901195, 1532362838, 1656236686, 1779522827, 1902221347, 2024332328, 2145855850, 2266791988, 2387140811,
  2506902383, 2626076764, 2744664009, 2862664166, 2980077279, 3096903386, 3213142519, 3328794704, 3443859960, 3558338301,
  3672229733, 3785534257, 3898251867, 4010382551, 4121926289, 4232883054, 4343252810, 4453035513, 4562231112, 4670839545,
  4778860743, 4886294627, 4993141109, 5099400091, 5205071465, 5310155113, 5414650907, 5518558708, 5621878366, 5724609720,
  5826752597, 5928306812, 6029272166, 6129648449, 6229435437, 6328632892, 6427240563, 6525258185, 6622685476, 6719522141,
  6815767867, 6911422327, 7006485175, 7100956049, 7194834568, 7288120332, 7380812923, 7472911903, 7564416813, 7655327173,
  7745642480, 7835362208, 7924485808, 8013012704, 8100942295, 8188273952, 8275007018, 8361140806, 8446674597, 8531607641,
  8615939151, 8699668306, 8782794244, 8865316064, 8947232822, 9028543526, 9109247136, 9189342559, 9268828645, 9347704181,
  9425967889, 9503618414, 9580654319, 9657074075, 9732876046, 9808058467, 9882622705, 9956570110, 10029902013, 10102619728,
  10174724909, 10246219359, 10317104321, 10387381021, 10457050641, 10526114373, 10594573388, 10662428842, 10729681872, 10796333571,
  10862385041, 10927837366, 10992691612, 11056948828, 11120610017, 11183676139, 11246148189, 11308027198, 11369314071, 11430009667,
  11490114938, 11549630789, 11608558134, 11666898010, 11724651237, 11781818592, 11838400859, 11894398863, 11949813351, 12004645053,
  12058894681, 12112562927, 12165650464, 12218157978, 12270086134, 12321435550, 12372206824, 12422400565, 12472017363, 12521057852,
  12569522583, 12617411994, 12664726567, 12711466764, 12757633571, 12803226956, 12848247353, 12892695177, 12936570821, 12979874660,
  13022607047, 13064768315, 13106358776, 13147378687, 13187828318, 13227707919, 13267017718, 13305757922, 13343928715, 13381530224,
  13418562590, 13455025933, 13490920349, 13526245911, 13561002633, 13595190543, 13628809646, 13661859923, 13694341332, 13726253806,
  13757597254, 13788371561, 13818576546, 13848212044, 13877277864, 13905773790, 13933699579, 13961054962, 13987840154, 14014055765,
  14039701349, 14064776517, 14089280764, 14113213558, 14136574425, 14159362771, 14181577973, 14203219930, 14224287951, 14244781316,
  14264699270, 14284041026, 14302805764, 14320992629, 14338600831, 14355629444, 14372077506, 14387944019, 14403228050, 14417928525,
  14432044328, 14445574413, 14458517583, 14470872935, 14482639298, 14493815343, 14504399696, 14514390939, 14523787605, 14532588301,
  14540791462, 14548395472, 14555398663, 14561799315, 14567595781, 14572786227, 14577368762, 14581341433, 14584702425, 14587449765,
  14589581110, 14591094367, 14591987301, 14592257475, 14591902614, 14590920109, 14589307570, 14587062189, 14584181297, 14580662074,
  14576501595, 14571696858, 14566244738, 14560141980, 14553385237, 14545971045, 14537895817, 14529155848, 14519747267, 14509666202,
  14498908481, 14487469771, 14475345569, 14462531189, 14449021751, 14434812171, 14419897141, 14404271119, 14387928307, 14370862700,
  14353067909, 14334537222, 14315263576, 14295239518, 14274457171, 14252908186, 14230583688, 14207474238, 14183569686, 14158859119,
  14133330741, 14106971715, 14079767977, 14051703954, 14022762212, 13992922933, 13962162276, 13931017255, 13899486164, 13867567272,
  13835258839, 13802620704, 13769680113, 13736342645, 13702606497, 13668465580, 13633922319, 13598974855, 13563621308, 13527859777,
  13491683955, 13455096293, 13418094830, 13380677585, 13342842556, 13304583197, 13265892879, 13226778644, 13187247619, 13147279193,
  13106866507, 13066026108, 13024751105, 12983044037, 12940926593, 12898362998, 12855346108, 12811878415, 12767967346, 12723600696,
  12678776035, 12633490895, 12587742798, 12541529224, 12494852728, 12447710760, 12400095567, 12352004493, 12303440126, 12254399778,
  12204891368, 12154901515, 12104411231, 12053428456, 12001950305, 11950067472, 11897605653, 11844645131, 11791182891, 11737215878,
  11682740993, 11627755095, 11572254999, 11516237476, 11459693348, 11402625198, 11345029655, 11286903298, 11228242657, 11169044208,
  11109298185, 11049007158, 10988167441, 10926775305, 10864826937, 10802312012, 10739233085, 10675586187, 10611367259, 10546572188,
  10481196794, 10415236829, 10348687973, 10281538907, 10213792099, 10145443006, 10076487004, 10006919388, 9936735371, 9866017854,
  9794835210, 9723006095, 9650540115, 9577416985, 9503631200, 9429192540, 9354079911, 9278287512, 9201904455, 9124829539,
  9047056577, 8968579286, 8889391221, 8809485819, 8728856395, 8647513238, 8565432178, 8482606085, 8399027634, 8314707370,
  8229619605, 8143756539, 8057128871, 7969709653, 7881548067, 7792597244, 7702828917, 7612234070, 7520803413, 7428527437,
  7335417240, 7241441898, 7146591116, 7050854339, 6954220673, 6856701414, 6758262532, 6658892155, 6558578077, 6457342023,
  6355154825, 6251951080, 6147771317, 6042589043, 5936367121, 5829131388, 5720821660, 5611473336, 5501011994, 5389458808,
  5276784957, 5162969588, 5047996759, 4931842162, 4814480283, 4695892188, 4576054201, 4454941779, 4332531151, 4208789958,
  4083714109, 3957248218, 3829360394, 3700017013, 3569182269, 3436817890, 3302884010, 3167336983, 3030131279, 2891217448,
  2750553917, 2608068682, 2463699787, 2317380024, 2169035667, 2018585790, 1865941692, 1711004487, 1553668223, 1393801328,
  1231262240, 1065888090, 897488268, 725838822, 550665942, 371634268, 188316172, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 437 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 307 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 82376175 83014750 1000000 tailC_130_1024 307 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 184663988490 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    184663988490 * 638575 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 437, (runPrimalTours 437 130 1024 60 (gsInitList180 437)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 437) (b := 130) (epsP := 1024) (s_sub_b := 307) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 82376175) (bp := 83014750) (p := 638575) (q := 1000000)
    (D := 1000000000) (A := 184663988490) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 437 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 265) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 437 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 265) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 437 172 44000 21 u130 = c172_out := by
  have ha0 : runPrimalTours 437 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 437 172 44000 21 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 437 172 44000 t u130) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 437 172 44000 14 7 u130).trans
        ((congrArg (runPrimalTours 437 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 437 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 437 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 130934107 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 437 W14_D_FIN W14_EPS_172 (runCone 437 w14OuterCone c172_out) = 130934107 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 130934107 D24 (495088 * 495088) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 437 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 437 437 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 437 437 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 437, (gsSchedUQ24_180 437 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 437 w14OuterStages = (runPrimalTours 437 172 W14_EPS_172 21 (runPrimalTours 437 130 W14_EPS_PRE 60 (gsInitList180 437))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 437 w14OuterStages = (runPrimalTours 437 172 44000 21 (runPrimalTours 437 130 1024 60 (gsInitList180 437))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 437 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 437) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 437) (le_refl 437)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 437) (le_refl 437)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 130934107 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 437 W14_D_FIN W14_EPS_172
            (runCone 437 w14OuterCone (gsSchedUQ24_180 437 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 437 W14_D_FIN W14_EPS_172 (runCone 437 w14OuterCone c172_out) := hmono_n
      _ = 130934107 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((130934107 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((495088 * 495088 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
