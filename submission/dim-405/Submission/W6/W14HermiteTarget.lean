import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 405` Hermite Multiplier (`gamma = 376605 / 10000 = 37.660500`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x19` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `121755995` (`gamma_exact = 37.660486 <= 37.660500`).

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
def W14_GAMMA_NUM : Nat := 376605
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 19 W14_EPS_172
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
[0, 1020458752, 2035865728, 3046220928, 4051524352, 5051776000, 6046975872, 7037123968, 8022220288, 9002264832,
  9977257600, 10947198592, 11912087808, 12871925248, 13826710912, 14776444800, 15721126912, 16660757248, 17595335808, 18524862592,
  19449337600, 20368760832, 21283132288, 22192451968, 23096719872, 23995936000, 24890100352, 25779212928, 26663273728, 27542282752,
  28416240000, 29285145472, 30148999168, 31007801088, 31861551232, 32710249600, 33553896192, 34392491008, 35226034048, 36054525312,
  36877964800, 37696352512, 38509688448, 39317972608, 40121204992, 40919385600, 41712514432, 42500591488, 43283616768, 44061590272,
  44834512000, 45602381952, 46365200128, 47122966528, 47875681152, 48623344000, 49365955072, 50103514368, 50836021888, 51563477632,
  52285881600, 53003233792, 53715534208, 54422782848, 55124979712, 55822124800, 56514218112, 57201259648, 57883249408, 58560187392,
  59232073600, 59898908032, 60560690688, 61217421568, 61869100672, 62515728000, 63157303552, 63793827328, 64425299328, 65051719552,
  65673088000, 66289404672, 66900669568, 67506882688, 68108044032, 68704153600, 69295211392, 69881217408, 70462171648, 71038074112,
  71608924800, 72174723712, 72735470848, 73291166208, 73841809792, 74387401600, 74927941632, 75463429888, 75993866368, 76519251072,
  77039584000, 77554865152, 78065094528, 78570272128, 79070397952, 79565472000, 80055494272, 80540464768, 81020383488, 81495250432,
  81965065600, 82429828992, 82889540608, 83344200448, 83793808512, 84238364800, 84677869312, 85112322048, 85541723008, 85966072192,
  86385369600, 86799615232, 87208809088, 87612951168, 88012041472, 88406080000, 88795066752, 89179001728, 89557884928, 89931716352,
  90300496000, 90664223872, 91022899968, 91376524288, 91725096832, 92068617600, 92407086592, 92740503808, 93068869248, 93392182912,
  93710444800, 94023654912, 94331813248, 94634919808, 94932974592, 95225977600, 95513928832, 95796828288, 96074675968, 96347471872,
  96615216000, 96877908352, 97135548928, 97388137728, 97635674752, 97878160000, 98115593472, 98347975168, 98575305088, 98797583232,
  99014809600, 99226984192, 99434107008, 99636178048, 99833197312, 100025164800, 100212080512, 100393944448, 100570756608, 100742516992,
  100909225600, 101070882432, 101227487488, 101379040768, 101525542272, 101666992000, 101803389952, 101934736128, 102061030528, 102182273152,
  102298464000, 102409603072, 102515690368, 102616725888, 102712709632, 102803641600, 102889521792, 102970350208, 103046126848, 103116851712,
  103182524800, 103243146112, 103298715648, 103349233408, 103394699392, 103435113600, 103470476032, 103500786688, 103526045568, 103546252672,
  103561408000, 103571511552, 103576563328, 103576563328, 103571511552, 103561408000, 103546252672, 103526045568, 103500786688, 103470476032,
  103435113600, 103394699392, 103349233408, 103298715648, 103243146112, 103182524800, 103116851712, 103046126848, 102970350208, 102889521792,
  102803641600, 102712709632, 102616725888, 102515690368, 102409603072, 102298464000, 102182273152, 102061030528, 101934736128, 101803389952,
  101666992000, 101525542272, 101379040768, 101227487488, 101070882432, 100909225600, 100742516992, 100570756608, 100393944448, 100212080512,
  100025164800, 99833197312, 99636178048, 99434107008, 99226984192, 99014809600, 98797583232, 98575305088, 98347975168, 98115593472,
  97878160000, 97635674752, 97388137728, 97135548928, 96877908352, 96615216000, 96347471872, 96074675968, 95796828288, 95513928832,
  95225977600, 94932974592, 94634919808, 94331813248, 94023654912, 93710444800, 93392182912, 93068869248, 92740503808, 92407086592,
  92068617600, 91725096832, 91376524288, 91022899968, 90664223872, 90300496000, 89931716352, 89557884928, 89179001728, 88795066752,
  88406080000, 88012041472, 87612951168, 87208809088, 86799615232, 86385369600, 85966072192, 85541723008, 85112322048, 84677869312,
  84238364800, 83793808512, 83344200448, 82889540608, 82429828992, 81965065600, 81495250432, 81020383488, 80540464768, 80055494272,
  79565472000, 79070397952, 78570272128, 78065094528, 77554865152, 77039584000, 76519251072, 75993866368, 75463429888, 74927941632,
  74387401600, 73841809792, 73291166208, 72735470848, 72174723712, 71608924800, 71038074112, 70462171648, 69881217408, 69295211392,
  68704153600, 68108044032, 67506882688, 66900669568, 66289404672, 65673088000, 65051719552, 64425299328, 63793827328, 63157303552,
  62515728000, 61869100672, 61217421568, 60560690688, 59898908032, 59232073600, 58560187392, 57883249408, 57201259648, 56514218112,
  55822124800, 55124979712, 54422782848, 53715534208, 53003233792, 52285881600, 51563477632, 50836021888, 50103514368, 49365955072,
  48623344000, 47875681152, 47122966528, 46365200128, 45602381952, 44834512000, 44061590272, 43283616768, 42500591488, 41712514432,
  40919385600, 40121204992, 39317972608, 38509688448, 37696352512, 36877964800, 36054525312, 35226034048, 34392491008, 33553896192,
  32710249600, 31861551232, 31007801088, 30148999168, 29285145472, 28416240000, 27542282752, 26663273728, 25779212928, 24890100352,
  23995936000, 23096719872, 22192451968, 21283132288, 20368760832, 19449337600, 18524862592, 17595335808, 16660757248, 15721126912,
  14776444800, 13826710912, 12871925248, 11912087808, 10947198592, 9977257600, 9002264832, 8022220288, 7037123968, 6046975872,
  5051776000, 4051524352, 3046220928, 2035865728, 1020458752, 0]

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
[0, 146775382, 292832094, 438170072, 582789244, 726689530, 869870842, 1012333082, 1154076145, 1295099914,
  1435404263, 1574989055, 1713854141, 1851999359, 1989424535, 2126129480, 2262113991, 2397377846, 2531920808, 2665742656,
  2798843189, 2931222221, 3062879585, 3193815128, 3324028713, 3453520224, 3582289556, 3710336618, 3837661334, 3964263641,
  4090143492, 4215300851, 4339735696, 4463448016, 4586437814, 4708705104, 4830249910, 4951072269, 5071172227, 5190549841,
  5309205178, 5427138313, 5544349331, 5660838326, 5776605400, 5891650663, 6005974233, 6119576234, 6232456798, 6344616063,
  6456054174, 6566771281, 6676767541, 6786043114, 6894598166, 7002432867, 7109547391, 7215941917, 7321616625, 7426571706,
  7530807361, 7634323794, 7737121210, 7839199814, 7940559812, 8041201410, 8141124814, 8240330230, 8338817867, 8436587933,
  8533640633, 8629976172, 8725594750, 8820496565, 8914681811, 9008150680, 9100903360, 9192940033, 9284260877, 9374866066,
  9464755768, 9553930145, 9642389353, 9730133542, 9817162858, 9903477440, 9989077420, 10073962919, 10158134052, 10241590922,
  10324333624, 10406362244, 10487676856, 10568277523, 10648164296, 10727337215, 10805796308, 10883541589, 10960573059, 11036890706,
  11112494504, 11187384411, 11261560368, 11335022302, 11407770121, 11479803716, 11551122960, 11621727707, 11691617792, 11760793028,
  11829253208, 11896998103, 11964027461, 12030341007, 12095938441, 12160819438, 12224983645, 12288430682, 12351160142, 12413171586,
  12474464546, 12535038523, 12594892982, 12654027354, 12712441033, 12770133374, 12827103693, 12883351263, 12938875312, 12993675024,
  13047749533, 13101097922, 13153719220, 13205612399, 13256776369, 13307209977, 13356912000, 13405881143, 13454116031, 13501615204,
  13548377112, 13594400103, 13639682416, 13684222170, 13728017347, 13771065779, 13813365121, 13854912818, 13895710994, 13935761816,
  13975067332, 14013629428, 14051450038, 14088531057, 14124875064, 14160483277, 14195357523, 14229499591, 14262911233, 14295594164,
  14327550061, 14358780565, 14389287278, 14419071719, 14448135417, 14476479862, 14504106506, 14531016764, 14557212013, 14582693544,
  14607462657, 14631520616, 14654868644, 14677507927, 14699439562, 14720664657, 14741184281, 14760999464, 14780111197, 14798520430,
  14816228073, 14833234997, 14849541978, 14865149806, 14880059230, 14894270957, 14907785653, 14920603942, 14932727080, 14944156841,
  14954893590, 14964937762, 14974289633, 14982949436, 14990917476, 14998193894, 15004778785, 15010672929, 15015876322, 15020388912,
  15024210600, 15027341236, 15029780623, 15031528514, 15032584742, 15032948955, 15032620751, 15031599673, 15029885350, 15027477215,
  15024374646, 15020577108, 15016083864, 15010894560, 15005008484, 14998424714, 14991142263, 14983160082, 14974477057, 14965092168,
  14955004164, 14944211726, 14932713463, 14920507911, 14907593705, 14893969229, 14879632787, 14864582604, 14848817084, 14832334421,
  14815132318, 14797208809, 14778561738, 14759188682, 14739087435, 14718255344, 14696690050, 14674388640, 14651348386, 14627566359,
  14603039494, 14577764625, 14551738426, 14524957398, 14497417926, 14469116240, 14440048410, 14410210354, 14379597774, 14348206373,
  14316031461, 14283068140, 14249311291, 14214755560, 14179395340, 14143224762, 14106237666, 14068427591, 14029787744, 13990311068,
  13949990007, 13908816587, 13866782379, 13823878455, 13780095334, 13735422929, 13689850470, 13643366460, 13595958481, 13547613127,
  13498315847, 13448050744, 13396800332, 13344545170, 13291263414, 13236930153, 13181515691, 13125625580, 13069267744, 13012428802,
  12955089771, 12897258592, 12838932385, 12780201844, 12720892670, 12661085148, 12600776267, 12539962973, 12478642172, 12416810725,
  12354465451, 12291603123, 12228214566, 12164302368, 12099863161, 12034893527, 11969390000, 11903349059, 11836760942, 11769628222,
  11701947218, 11633714204, 11564925372, 11495570400, 11425651847, 11355165749, 11284108050, 11212474642, 11140261350, 11067463930,
  10994078067, 10920092446, 10845509540, 10770324811, 10694533641, 10618131329, 10541113093, 10463561841, 10385545950, 10306884081,
  10227585847, 10147630969, 10067013947, 9985744568, 9903801744, 9821179681, 9737967496, 9654063997, 9569463003, 9484158238,
  9398143265, 9311411528, 9223956349, 9135788026, 9046882397, 8957232340, 8866830538, 8775687547, 8683777687, 8591093167,
  8497644696, 8403405336, 8308424280, 8212654669, 8116068247, 8018656009, 7920408678, 7821316757, 7721391356, 7620601563,
  7518937098, 7416387419, 7312941647, 7208611092, 7103361741, 6997181738, 6890058894, 6782014951, 6673020758, 6563010933,
  6452026025, 6340039560, 6227014424, 6112976477, 5997865557, 5881717090, 5764456679, 5646105526, 5526634839, 5406023795,
  5284256485, 5161308635, 5037154767, 4911775985, 4785148654, 4657248274, 4528051121, 4397524885, 4265665528, 4132417720,
  3997749632, 3861627706, 3724016208, 3584876943, 3444170131, 3301852218, 3157877778, 3012197472, 2864769853, 2715523059,
  2564395290, 2411319518, 2256222222, 2099022712, 1939632562, 1777953211, 1613879099, 1447279131, 1278012343, 1105916631,
  930802411, 752447161, 570579221, 384866812, 194889469, 0]

private def eVec130 : List Nat :=
[0, 12595925, 25122448, 37579103, 49965429, 62280973, 74525286, 86697926, 98798458, 110826451,
  122781482, 134663133, 146470992, 158204652, 169863713, 181447781, 192956468, 204389389, 215746169, 227026440,
  238229846, 249356039, 260404684, 271375453, 282268028, 293082102, 303817376, 314473561, 325050377, 335547551,
  345964823, 356301938, 366558652, 376734727, 386829936, 396844059, 406776885, 416628209, 426397836, 436085579,
  445691257, 455214698, 464655737, 474014216, 483289985, 492482901, 501592828, 510619637, 519563207, 528423420,
  537200171, 545893355, 554502878, 563028651, 571470591, 579828621, 588102671, 596292677, 604398580, 612420329,
  620357875, 628211179, 635980204, 643664922, 651265307, 658781340, 666213009, 673560303, 680823220, 688001761,
  695095934, 702105748, 709031221, 715872374, 722629232, 729301826, 735890190, 742394364, 748814391, 755150320,
  761402201, 767570093, 773654055, 779654151, 785570451, 791403027, 797151954, 802817313, 808399188, 813897666,
  819312838, 824644798, 829893644, 835059479, 840142406, 845142534, 850059974, 854894841, 859647252, 864317328,
  868905192, 873410971, 877834796, 882176798, 886437112, 890615878, 894713235, 898729326, 902664299, 906518301,
  910291484, 913984001, 917596008, 921127664, 924579129, 927950566, 931242140, 934454020, 937586373, 940639373,
  943613192, 946508007, 949323996, 952061337, 954720213, 957300806, 959803303, 962227890, 964574756, 966844091,
  969036088, 971150940, 973188843, 975149994, 977034591, 978842834, 980574925, 982231066, 983811461, 985316317,
  986745839, 988100237, 989379719, 990584497, 991714781, 992770786, 993752725, 994660813, 995495619, 996257706,
  996947633, 997565956, 998113226, 998589989, 998996787, 999334158, 999602637, 999802754, 999935035, 1000000000,
  999998169, 999930054, 999796166, 999597011, 999333091, 999004903, 998612943, 998157701, 997639663, 997059313,
  996417131, 995713590, 994949165, 994124322, 993239527, 992295241, 991291922, 990230023, 989109996, 987932286,
  986697339, 985405595, 984057489, 982653457, 981193927, 979679328, 978110082, 976486609, 974809328, 973078652,
  971294992, 969458755, 967570345, 965630165, 963638612, 961596081, 959502965, 957359652, 955166529, 952923980,
  950632383, 948292117, 945903556, 943467071, 940983031, 938451802, 935873746, 933249225, 930578595, 927862211,
  925100425, 922293587, 919442042, 916546135, 913606207, 910622597, 907595640, 904525670, 901413019, 898258013,
  895060980, 891822242, 888542120, 885220933, 881858996, 878456623, 875014125, 871531810, 868009985, 864448954,
  860849019, 857210477, 853533628, 849818765, 846066180, 842276164, 838449005, 834584988, 830684398, 826747515,
  822774618, 818765985, 814721890, 810642606, 806528405, 802379553, 798196319, 793978967, 789727758, 785442954,
  781124812, 776773590, 772389542, 767972919, 763523974, 759042954, 754530106, 749985676, 745409905, 740803035,
  736165305, 731496954, 726798215, 722069323, 717310510, 712522006, 707704040, 702856838, 697980624, 693075623,
  688142055, 683180141, 678190098, 673172142, 668126490, 663053352, 657952942, 652852532, 647752122, 642651712,
  637551302, 632450892, 627350482, 622250072, 617149662, 612049252, 606948842, 601848432, 596748022, 591647612,
  586547202, 581446792, 576346382, 571245972, 566145562, 561045152, 555944742, 550844332, 545743922, 540643512,
  535543102, 530442692, 525342282, 520241872, 515141462, 510041052, 504940642, 499840232, 494739822, 489639412,
  484539002, 479438592, 474338182, 469237772, 464137362, 459036952, 453936542, 448836132, 443735722, 438635312,
  433534902, 428434492, 423334082, 418233672, 413133262, 408032852, 402932442, 397832032, 392731622, 387631212,
  382530802, 377430392, 372329982, 367229572, 362129162, 357028752, 351928342, 346827932, 341727522, 336627112,
  331526702, 326426292, 321325882, 316225472, 311125062, 306024652, 300924242, 295823832, 290723422, 285623012,
  280522602, 275422192, 270321782, 265221372, 260120961, 255020550, 249920139, 244819728, 239719317, 234618906,
  229518495, 224418084, 219317673, 214217262, 209116851, 204016440, 198916029, 193815618, 188715207, 183614796,
  178514385, 173413974, 168313563, 163213152, 158112741, 153012330, 147911919, 142811508, 137711097, 132610686,
  127510275, 122409864, 117309453, 112209042, 107108631, 102008220, 96907809, 91807398, 86706987, 81606576,
  76506165, 71405754, 66305343, 61204932, 56104521, 51004110, 45903699, 40803288, 35702877, 30602466,
  25502055, 20401644, 15301233, 10200822, 5100411, 0]

private def u130 : List Nat :=
[0, 146775383, 292832095, 438170073, 582789245, 726689531, 869870843, 1012333083, 1154076146, 1295099915,
  1435404264, 1574989056, 1713854142, 1851999360, 1989424536, 2126129481, 2262113992, 2397377847, 2531920809, 2665742657,
  2798843190, 2931222222, 3062879586, 3193815129, 3324028714, 3453520225, 3582289557, 3710336619, 3837661335, 3964263642,
  4090143493, 4215300852, 4339735697, 4463448017, 4586437815, 4708705105, 4830249911, 4951072270, 5071172228, 5190549842,
  5309205179, 5427138314, 5544349332, 5660838327, 5776605401, 5891650664, 6005974234, 6119576235, 6232456799, 6344616064,
  6456054175, 6566771282, 6676767542, 6786043115, 6894598167, 7002432868, 7109547392, 7215941918, 7321616626, 7426571707,
  7530807362, 7634323795, 7737121211, 7839199815, 7940559813, 8041201411, 8141124815, 8240330231, 8338817868, 8436587934,
  8533640634, 8629976173, 8725594751, 8820496566, 8914681812, 9008150681, 9100903361, 9192940034, 9284260878, 9374866067,
  9464755769, 9553930146, 9642389354, 9730133543, 9817162859, 9903477441, 9989077421, 10073962920, 10158134053, 10241590923,
  10324333625, 10406362245, 10487676857, 10568277524, 10648164297, 10727337216, 10805796309, 10883541590, 10960573060, 11036890707,
  11112494505, 11187384412, 11261560369, 11335022303, 11407770122, 11479803717, 11551122961, 11621727708, 11691617793, 11760793029,
  11829253209, 11896998104, 11964027462, 12030341008, 12095938442, 12160819439, 12224983646, 12288430683, 12351160143, 12413171587,
  12474464547, 12535038524, 12594892983, 12654027355, 12712441034, 12770133375, 12827103694, 12883351264, 12938875313, 12993675025,
  13047749534, 13101097923, 13153719221, 13205612400, 13256776370, 13307209978, 13356912001, 13405881144, 13454116032, 13501615205,
  13548377113, 13594400104, 13639682417, 13684222171, 13728017348, 13771065780, 13813365122, 13854912819, 13895710995, 13935761817,
  13975067333, 14013629429, 14051450039, 14088531058, 14124875065, 14160483278, 14195357524, 14229499592, 14262911234, 14295594165,
  14327550062, 14358780566, 14389287279, 14419071720, 14448135418, 14476479863, 14504106507, 14531016765, 14557212014, 14582693545,
  14607462658, 14631520617, 14654868645, 14677507928, 14699439563, 14720664658, 14741184282, 14760999465, 14780111198, 14798520431,
  14816228074, 14833234998, 14849541979, 14865149807, 14880059231, 14894270958, 14907785654, 14920603943, 14932727081, 14944156842,
  14954893591, 14964937763, 14974289634, 14982949437, 14990917477, 14998193895, 15004778786, 15010672930, 15015876323, 15020388913,
  15024210601, 15027341237, 15029780624, 15031528515, 15032584743, 15032948956, 15032620752, 15031599674, 15029885351, 15027477216,
  15024374647, 15020577109, 15016083865, 15010894561, 15005008485, 14998424715, 14991142264, 14983160083, 14974477058, 14965092169,
  14955004165, 14944211727, 14932713464, 14920507912, 14907593706, 14893969230, 14879632788, 14864582605, 14848817085, 14832334422,
  14815132319, 14797208810, 14778561739, 14759188683, 14739087436, 14718255345, 14696690051, 14674388641, 14651348387, 14627566360,
  14603039495, 14577764626, 14551738427, 14524957399, 14497417927, 14469116241, 14440048411, 14410210355, 14379597775, 14348206374,
  14316031462, 14283068141, 14249311292, 14214755561, 14179395341, 14143224763, 14106237667, 14068427592, 14029787745, 13990311069,
  13949990008, 13908816588, 13866782380, 13823878456, 13780095335, 13735422930, 13689850471, 13643366461, 13595958482, 13547613128,
  13498315848, 13448050745, 13396800333, 13344545171, 13291263415, 13236930154, 13181515692, 13125625581, 13069267745, 13012428803,
  12955089772, 12897258593, 12838932386, 12780201845, 12720892671, 12661085149, 12600776268, 12539962974, 12478642173, 12416810726,
  12354465452, 12291603124, 12228214567, 12164302369, 12099863162, 12034893528, 11969390001, 11903349060, 11836760943, 11769628223,
  11701947219, 11633714205, 11564925373, 11495570401, 11425651848, 11355165750, 11284108051, 11212474643, 11140261351, 11067463931,
  10994078068, 10920092447, 10845509541, 10770324812, 10694533642, 10618131330, 10541113094, 10463561842, 10385545951, 10306884082,
  10227585848, 10147630970, 10067013948, 9985744569, 9903801745, 9821179682, 9737967497, 9654063998, 9569463004, 9484158239,
  9398143266, 9311411529, 9223956350, 9135788027, 9046882398, 8957232341, 8866830539, 8775687548, 8683777688, 8591093168,
  8497644697, 8403405337, 8308424281, 8212654670, 8116068248, 8018656010, 7920408679, 7821316758, 7721391357, 7620601564,
  7518937099, 7416387420, 7312941648, 7208611093, 7103361742, 6997181739, 6890058895, 6782014952, 6673020759, 6563010934,
  6452026026, 6340039561, 6227014425, 6112976478, 5997865558, 5881717091, 5764456680, 5646105527, 5526634840, 5406023796,
  5284256486, 5161308636, 5037154768, 4911775986, 4785148655, 4657248275, 4528051122, 4397524886, 4265665529, 4132417721,
  3997749633, 3861627707, 3724016209, 3584876944, 3444170132, 3301852219, 3157877779, 3012197473, 2864769854, 2715523060,
  2564395291, 2411319519, 2256222223, 2099022713, 1939632563, 1777953212, 1613879100, 1447279132, 1278012344, 1105916632,
  930802412, 752447162, 570579222, 384866813, 194889470, 0]

private def c172_m0 : List Nat :=
[0, 121756088, 242925229, 363507397, 483502555, 602910660, 721731659, 839965492, 957612090, 1074671373,
  1191143253, 1307027632, 1422324402, 1537033446, 1651154635, 1764687830, 1877632882, 1989989629, 2101757898, 2212937504,
  2323528249, 2433529922, 2542942299, 2651765143, 2759998203, 2867641212, 2974693890, 3081155941, 3187027053, 3292306897,
  3396995129, 3501091386, 3604595287, 3707506433, 3809824405, 3911548765, 4012679054, 4113214793, 4213155478, 4312500584,
  4411249561, 4509401833, 4606956799, 4703913831, 4800272271, 4896031432, 4991190596, 5085749012, 5179705893, 5273060418,
  5365811726, 5457958916, 5549501042, 5640437113, 5730766090, 5820486879, 5909598330, 5998099231, 6085988303, 6173264191,
  6259925459, 6345970577, 6431397909, 6516205691, 6600395289, 6683968053, 6766925315, 6849268388, 6930998926, 7012118732,
  7092629050, 7172531105, 7251826080, 7330515165, 7408599534, 7486080340, 7562958721, 7639235771, 7714912592, 7789990267,
  7864469863, 7938352427, 8011638964, 8084330434, 8156427831, 8227932186, 8298844404, 8369165345, 8438895960, 8508037154,
  8576589842, 8644555060, 8711933629, 8778726325, 8844933933, 8910557277, 8975597105, 9040054147, 9103929113, 9167222697,
  9229935572, 9292068423, 9353621916, 9414596668, 9474993277, 9534812352, 9594054485, 9652720308, 9710810372, 9768325116,
  9825265021, 9881630549, 9937422687, 9992641402, 10047287129, 10101360282, 10154861255, 10207790422, 10260148137, 10311934732,
  10363150520, 10413795757, 10463870714, 10513375641, 10562310765, 10610676293, 10658472410, 10705699242, 10752356931, 10798445596,
  10843965333, 10888916216, 10933298259, 10977111490, 11020355913, 11063031510, 11105138238, 11146676031, 11187644797, 11228044422,
  11267874724, 11307135539, 11345826675, 11383947917, 11421499021, 11458479719, 11494890225, 11530731150, 11566002047, 11600702528,
  11634832088, 11668390194, 11701376373, 11733790031, 11765630545, 11796897812, 11827591144, 11857709818, 11887253081, 11916220146,
  11944610192, 11972422365, 11999655875, 12026309795, 12052383164, 12077874984, 12102784322, 12127110103, 12150851211, 12174006601,
  12196575076, 12218555732, 12239947399, 12260748747, 12280958404, 12300574950, 12319596919, 12338022917, 12355851380, 12373080691,
  12389709184, 12405735136, 12421156902, 12435972649, 12450180484, 12463778454, 12476764745, 12489137384, 12500894028, 12512032583,
  12522550815, 12532446286, 12541716722, 12550359513, 12558372270, 12565752185, 12572496589, 12578602662, 12584067478, 12588888036,
  12593061210, 12596583746, 12599452297, 12601663399, 12603213464, 12604098788, 12604315500, 12603859728, 12602727299, 12600913881,
  12598414970, 12595225882, 12591341735, 12586757446, 12581467706, 12575466974, 12568749452, 12561309135, 12553139633, 12544234235,
  12534585877, 12524187108, 12513030049, 12501106351, 12488407140, 12474922977, 12460643712, 12445558432, 12429655340, 12412921600,
  12395343148, 12376904410, 12357587953, 12337373959, 12316238587, 12294718850, 12272813044, 12250519437, 12227836289, 12204823439,
  12181508133, 12157795949, 12133685085, 12109169453, 12084251477, 12058929298, 12033201035, 12007064789, 11980514252, 11953551875,
  11926175697, 11898383736, 11870173991, 11841539917, 11812474884, 11782985934, 11753080194, 11722737053, 11691949652, 11660734538,
  11629084820, 11597003037, 11564510878, 11531572568, 11498180963, 11464338555, 11430052771, 11395311406, 11360112030, 11324452175,
  11288329363, 11251741074, 11214689863, 11177173180, 11139183272, 11100717483, 11061778401, 11022363337, 10982480212, 10942115643,
  10901250644, 10859893153, 10818040287, 10775782738, 10732946203, 10689610966, 10645774011, 10601432283, 10556582683, 10511222070,
  10465347259, 10418955021, 10372036177, 10324593312, 10276623054, 10228121982, 10179086625, 10129513461, 10079392723, 10028726981,
  9977512549, 9925745697, 9873422614, 9820532974, 9767079331, 9713057718, 9658464074, 9603294287, 9547544178, 9491209498,
  9434285927, 9376762146, 9318640623, 9259916815, 9200586098, 9140643767, 9080085035, 9018992803, 8957435444, 8895231613,
  8832390918, 8768893073, 8704732572, 8639919196, 8574431851, 8508264737, 8441506964, 8374057333, 8305909656, 8237057650,
  8167494870, 8097214753, 8026210614, 7954492742, 7882036967, 7808836158, 7734882991, 7660188012, 7584725532, 7508487751,
  7431485368, 7353691434, 7275155133, 7195829595, 7115686553, 7034716990, 6952911617, 6870260926, 6786776014, 6702425957,
  6617200460, 6531088968, 6444080586, 6356186611, 6267373014, 6177627922, 6086939129, 5995328360, 5902766446, 5809187986,
  5714633508, 5619076519, 5522479882, 5424869434, 5326184991, 5226461951, 5125625894, 5023697993, 4920649427, 4816459342,
  4711111797, 4604582484, 4496845890, 4387883079, 4277670376, 4166183239, 4053397896, 3939281987, 3823831423, 3706990816,
  3588728277, 3469010180, 3347800721, 3225061626, 3100753031, 2974831288, 2847250869, 2717962323, 2586924077, 2454064127,
  2319320517, 2182626039, 2043906967, 1903082375, 1760063562, 1614751641, 1467040661, 1316799051, 1163885248, 1008136382,
  849361845, 687337683, 521790088, 352383699, 178690888, 0]

private def c172_out : List Nat :=
[0, 121755996, 242925046, 363507123, 483502191, 602910207, 721731118, 839964864, 957611375, 1074670572,
  1191142366, 1307026660, 1422323346, 1537032306, 1651153412, 1764686525, 1877631496, 1989988163, 2101756352, 2212935879,
  2323526545, 2433528140, 2542940440, 2651763208, 2759996192, 2867639126, 2974691729, 3081153706, 3187024745, 3292304517,
  3396992677, 3501088863, 3604592694, 3707503771, 3809821675, 3911545967, 4012676189, 4113211861, 4213152480, 4312497521,
  4411246433, 4509398642, 4606953545, 4703910515, 4800268893, 4896027993, 4991187097, 5085745453, 5179702276, 5273056743,
  5365807994, 5457955127, 5549497197, 5640433213, 5730762135, 5820482870, 5909594268, 5998095117, 6085984137, 6173259974,
  6259921192, 6345966261, 6431393545, 6516201279, 6600390830, 6683963547, 6766920763, 6849263791, 6930994285, 7012114047,
  7092624322, 7172526334, 7251821267, 7330510311, 7408594639, 7486075406, 7562953748, 7639230760, 7714907543, 7789985181,
  7864464740, 7938347268, 8011633770, 8084325205, 8156422568, 8227926890, 8298839076, 8369159985, 8438890569, 8508031732,
  8576584390, 8644549578, 8711928118, 8778720786, 8844928366, 8910551683, 8975591484, 9040048499, 9103923440, 9167216999,
  9229929849, 9292062676, 9353616145, 9414590874, 9474987461, 9534806515, 9594048626, 9652714428, 9710804472, 9768319196,
  9825259082, 9881624592, 9937416712, 9992635410, 10047281120, 10101354257, 10154855214, 10207784366, 10260142066, 10311928647,
  10363144421, 10413789645, 10463864590, 10513369505, 10562304617, 10610670134, 10658466240, 10705693062, 10752350742, 10798439398,
  10843959127, 10888910002, 10933292037, 10977105260, 11020349676, 11063025267, 11105131989, 11146669776, 11187638538, 11228038158,
  11267868456, 11307129267, 11345820400, 11383941639, 11421492741, 11458473437, 11494883942, 11530724867, 11565995764, 11600696245,
  11634825806, 11668383913, 11701370093, 11733783753, 11765624269, 11796891539, 11827584874, 11857703552, 11887246819, 11916213888,
  11944603939, 11972416117, 11999649632, 12026303558, 12052376934, 12077868760, 12102778105, 12127103893, 12150845009, 12174000407,
  12196568891, 12218549556, 12239941232, 12260742590, 12280952257, 12300568813, 12319590792, 12338016801, 12355845275, 12373074598,
  12389703103, 12405729068, 12421150847, 12435966607, 12450174455, 12463772439, 12476758745, 12489131398, 12500888057, 12512026628,
  12522544876, 12532440363, 12541710816, 12550353624, 12558366398, 12565746330, 12572490752, 12578596843, 12584061677, 12588882253,
  12593055446, 12596578001, 12599446572, 12601657694, 12603207779, 12604093124, 12604309857, 12603854106, 12602721699, 12600908303,
  12598409415, 12595220349, 12591336225, 12586751959, 12581462242, 12575461533, 12568744035, 12561303742, 12553134265, 12544228892,
  12534580559, 12524181815, 12513024781, 12501101109, 12488401924, 12474917787, 12460638549, 12445553296, 12429650232, 12412916520,
  12395338096, 12376899386, 12357582957, 12337368991, 12316233648, 12294713940, 12272808163, 12250514585, 12227831466, 12204818645,
  12181503368, 12157791213, 12133680378, 12109164775, 12084246828, 12058924678, 12033196444, 12007060227, 11980509718, 11953547369,
  11926171220, 11898379288, 11870169572, 11841535527, 11812470523, 11782981602, 11753075891, 11722732779, 11691945407, 11660730322,
  11629080633, 11596998878, 11564506748, 11531568467, 11498176891, 11464334512, 11430048757, 11395307421, 11360108074, 11324448248,
  11288325465, 11251737205, 11214686022, 11177169368, 11139179489, 11100713729, 11061774676, 11022359641, 10982476545, 10942112005,
  10901247035, 10859889573, 10818036736, 10775779216, 10732942710, 10689607502, 10645770576, 10601428877, 10556579306, 10511218722,
  10465343940, 10418951731, 10372032916, 10324590080, 10276619850, 10228118807, 10179083479, 10129510344, 10079389635, 10028723921,
  9977509517, 9925742694, 9873419640, 9820530028, 9767076414, 9713054830, 9658461215, 9603291457, 9547541377, 9491206726,
  9434283184, 9376759431, 9318637937, 9259914158, 9200583470, 9140641168, 9080082465, 9018990262, 8957432932, 8895229130,
  8832388464, 8768890648, 8704730176, 8639916829, 8574429513, 8508262428, 8441504684, 8374055082, 8305907434, 8237055457,
  8167492706, 8097212618, 8026208507, 7954490664, 7882034917, 7808834137, 7734880999, 7660186049, 7584723598, 7508485846,
  7431483491, 7353689586, 7275153314, 7195827804, 7115684791, 7034715257, 6952909913, 6870259251, 6786774368, 6702424340,
  6617198872, 6531087409, 6444079056, 6356185110, 6267371541, 6177626477, 6086937713, 5995326973, 5902765088, 5809186657,
  5714632208, 5619075248, 5522478640, 5424868221, 5326183806, 5226460795, 5125624767, 5023696894, 4920648357, 4816458301,
  4711110785, 4604581501, 4496844936, 4387882154, 4277669480, 4166182371, 4053397057, 3939281177, 3823830642, 3706990064,
  3588727554, 3469009486, 3347800056, 3225060990, 3100752424, 2974830710, 2847250320, 2717961802, 2586923585, 2454063664,
  2319320082, 2182625633, 2043906590, 1903082027, 1760063243, 1614751351, 1467040400, 1316798819, 1163885045, 1008136208,
  849361700, 687337567, 521790001, 352383641, 178690859, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 405 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 275 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 76344006 76935820 1000000 tailC_130_1024 275 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 161863285724 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    161863285724 * 591814 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 405, (runPrimalTours 405 130 1024 60 (gsInitList180 405)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 405) (b := 130) (epsP := 1024) (s_sub_b := 275) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 76344006) (bp := 76935820) (p := 591814) (q := 1000000)
    (D := 1000000000) (A := 161863285724) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 405 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 233) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 405 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 233) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 405 172 44000 19 u130 = c172_out := by
  have ha0 : runPrimalTours 405 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 405 172 44000 19 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 405 172 44000 t u130) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 405 172 44000 14 5 u130).trans
        ((congrArg (runPrimalTours 405 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 405 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 405 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 121755995 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 405 W14_D_FIN W14_EPS_172 (runCone 405 w14OuterCone c172_out) = 121755995 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 121755995 D24 (376605 * 376605) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 405 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 405 405 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 405 405 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 405, (gsSchedUQ24_180 405 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 405 w14OuterStages = (runPrimalTours 405 172 W14_EPS_172 19 (runPrimalTours 405 130 W14_EPS_PRE 60 (gsInitList180 405))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 405 w14OuterStages = (runPrimalTours 405 172 44000 19 (runPrimalTours 405 130 1024 60 (gsInitList180 405))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 405 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 405) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 405) (le_refl 405)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 405) (le_refl 405)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 121755995 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 405 W14_D_FIN W14_EPS_172
            (runCone 405 w14OuterCone (gsSchedUQ24_180 405 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 405 W14_D_FIN W14_EPS_172 (runCone 405 w14OuterCone c172_out) := hmono_n
      _ = 121755995 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((121755995 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((376605 * 376605 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
