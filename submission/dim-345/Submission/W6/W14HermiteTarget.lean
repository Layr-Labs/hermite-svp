import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 345` Hermite Multiplier (`gamma = 22311384 / 1000000 = 22.311384`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x13` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `104189767` (`gamma_exact = 22.311384 <= 22.311384`).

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
def W14_GAMMA_NUM : Nat := 22311384
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 13 W14_EPS_172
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
[0, 868905472, 1732759168, 2591561088, 3445311232, 4294009600, 5137656192, 5976251008, 6809794048, 7638285312,
  8461724800, 9280112512, 10093448448, 10901732608, 11704964992, 12503145600, 13296274432, 14084351488, 14867376768, 15645350272,
  16418272000, 17186141952, 17948960128, 18706726528, 19459441152, 20207104000, 20949715072, 21687274368, 22419781888, 23147237632,
  23869641600, 24586993792, 25299294208, 26006542848, 26708739712, 27405884800, 28097978112, 28785019648, 29467009408, 30143947392,
  30815833600, 31482668032, 32144450688, 32801181568, 33452860672, 34099488000, 34741063552, 35377587328, 36009059328, 36635479552,
  37256848000, 37873164672, 38484429568, 39090642688, 39691804032, 40287913600, 40878971392, 41464977408, 42045931648, 42621834112,
  43192684800, 43758483712, 44319230848, 44874926208, 45425569792, 45971161600, 46511701632, 47047189888, 47577626368, 48103011072,
  48623344000, 49138625152, 49648854528, 50154032128, 50654157952, 51149232000, 51639254272, 52124224768, 52604143488, 53079010432,
  53548825600, 54013588992, 54473300608, 54927960448, 55377568512, 55822124800, 56261629312, 56696082048, 57125483008, 57549832192,
  57969129600, 58383375232, 58792569088, 59196711168, 59595801472, 59989840000, 60378826752, 60762761728, 61141644928, 61515476352,
  61884256000, 62247983872, 62606659968, 62960284288, 63308856832, 63652377600, 63990846592, 64324263808, 64652629248, 64975942912,
  65294204800, 65607414912, 65915573248, 66218679808, 66516734592, 66809737600, 67097688832, 67380588288, 67658435968, 67931231872,
  68198976000, 68461668352, 68719308928, 68971897728, 69219434752, 69461920000, 69699353472, 69931735168, 70159065088, 70381343232,
  70598569600, 70810744192, 71017867008, 71219938048, 71416957312, 71608924800, 71795840512, 71977704448, 72154516608, 72326276992,
  72492985600, 72654642432, 72811247488, 72962800768, 73109302272, 73250752000, 73387149952, 73518496128, 73644790528, 73766033152,
  73882224000, 73993363072, 74099450368, 74200485888, 74296469632, 74387401600, 74473281792, 74554110208, 74629886848, 74700611712,
  74766284800, 74826906112, 74882475648, 74932993408, 74978459392, 75018873600, 75054236032, 75084546688, 75109805568, 75130012672,
  75145168000, 75155271552, 75160323328, 75160323328, 75155271552, 75145168000, 75130012672, 75109805568, 75084546688, 75054236032,
  75018873600, 74978459392, 74932993408, 74882475648, 74826906112, 74766284800, 74700611712, 74629886848, 74554110208, 74473281792,
  74387401600, 74296469632, 74200485888, 74099450368, 73993363072, 73882224000, 73766033152, 73644790528, 73518496128, 73387149952,
  73250752000, 73109302272, 72962800768, 72811247488, 72654642432, 72492985600, 72326276992, 72154516608, 71977704448, 71795840512,
  71608924800, 71416957312, 71219938048, 71017867008, 70810744192, 70598569600, 70381343232, 70159065088, 69931735168, 69699353472,
  69461920000, 69219434752, 68971897728, 68719308928, 68461668352, 68198976000, 67931231872, 67658435968, 67380588288, 67097688832,
  66809737600, 66516734592, 66218679808, 65915573248, 65607414912, 65294204800, 64975942912, 64652629248, 64324263808, 63990846592,
  63652377600, 63308856832, 62960284288, 62606659968, 62247983872, 61884256000, 61515476352, 61141644928, 60762761728, 60378826752,
  59989840000, 59595801472, 59196711168, 58792569088, 58383375232, 57969129600, 57549832192, 57125483008, 56696082048, 56261629312,
  55822124800, 55377568512, 54927960448, 54473300608, 54013588992, 53548825600, 53079010432, 52604143488, 52124224768, 51639254272,
  51149232000, 50654157952, 50154032128, 49648854528, 49138625152, 48623344000, 48103011072, 47577626368, 47047189888, 46511701632,
  45971161600, 45425569792, 44874926208, 44319230848, 43758483712, 43192684800, 42621834112, 42045931648, 41464977408, 40878971392,
  40287913600, 39691804032, 39090642688, 38484429568, 37873164672, 37256848000, 36635479552, 36009059328, 35377587328, 34741063552,
  34099488000, 33452860672, 32801181568, 32144450688, 31482668032, 30815833600, 30143947392, 29467009408, 28785019648, 28097978112,
  27405884800, 26708739712, 26006542848, 25299294208, 24586993792, 23869641600, 23147237632, 22419781888, 21687274368, 20949715072,
  20207104000, 19459441152, 18706726528, 17948960128, 17186141952, 16418272000, 15645350272, 14867376768, 14084351488, 13296274432,
  12503145600, 11704964992, 10901732608, 10093448448, 9280112512, 8461724800, 7638285312, 6809794048, 5976251008, 5137656192,
  4294009600, 3445311232, 2591561088, 1732759168, 868905472, 0]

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
[0, 125344860, 249970703, 373877734, 497066159, 619536184, 741288015, 862321858, 982637922, 1102236415,
  1221117543, 1339281509, 1456728514, 1573458756, 1689472429, 1804769725, 1919350832, 2033215932, 2146365203, 2258798819,
  2370516948, 2481519752, 2591807387, 2701380003, 2810237746, 2918380755, 3025809162, 3132523089, 3238522649, 3343807946,
  3448379076, 3552236123, 3655379162, 3757808256, 3859523456, 3960524802, 4060812322, 4160386030, 4259245927, 4357392001,
  4454824227, 4551542561, 4647546946, 4742837307, 4837413553, 4931275575, 5024423246, 5116856421, 5208574933, 5299578596,
  5389867203, 5479440525, 5568298311, 5656440285, 5743866146, 5830575570, 5916568204, 6001843668, 6086401555, 6170241426,
  6253362814, 6335765218, 6417448104, 6498410903, 6578653009, 6658173778, 6736972524, 6815048521, 6892400997, 6969029136,
  7044932072, 7120108888, 7194558613, 7268280219, 7341272616, 7413534651, 7485065101, 7555862671, 7625925986, 7695253586,
  7763843921, 7831695339, 7898806079, 7965174260, 8030797865, 8095674724, 8159802493, 8223178617, 8285805220, 8347684469,
  8408818412, 8469208935, 8528857972, 8587767418, 8645939852, 8703376492, 8760079165, 8816049660, 8871289729, 8925801087,
  8979585411, 9032644342, 9084979482, 9136592350, 9187484475, 9237657347, 9287112418, 9335851103, 9383874779, 9431184737,
  9477782278, 9523668664, 9568845119, 9613312829, 9657072891, 9700126413, 9742474465, 9784118076, 9825058236, 9865295896,
  9904831966, 9943667317, 9981802725, 10019238980, 10055976831, 10092016985, 10127360108, 10162006824, 10195958389, 10229216577,
  10261781753, 10293654352, 10324834651, 10355322881, 10385119348, 10414224193, 10442637511, 10470360083, 10497391904, 10523732922,
  10549383037, 10574342101, 10598609916, 10622186234, 10645070889, 10667263529, 10688763752, 10709571101, 10729685205, 10749105497,
  10767831355, 10785862245, 10803197428, 10819836551, 10835778903, 10851023560, 10865569536, 10879415782, 10892561184, 10905004722,
  10916745145, 10927781134, 10938111298, 10947734173, 10956648394, 10964852345, 10972344330, 10979122574, 10985185481, 10990531245,
  10995157569, 10999062487, 11002243844, 11004699215, 11006426395, 11007422731, 11007685864, 11007212881, 11006001054, 11004047454,
  11001349016, 10997902574, 10993704802, 10988752202, 10983041157, 10976567898, 10969328495, 10961318867, 10952534714, 10942971740,
  10932625255, 10921490361, 10909561939, 10896834635, 10883302843, 10868960692, 10853802023, 10837820375, 10821008956, 10803360708,
  10784868074, 10765523081, 10745317300, 10724241803, 10702287110, 10679443132, 10655699100, 10631043517, 10605463965, 10578947038,
  10551478185, 10523041509, 10493619525, 10463192790, 10431739461, 10399234628, 10365648593, 10331586909, 10297057500, 10262046986,
  10226536382, 10190533630, 10154035850, 10117133736, 10079652989, 10041673894, 10003193440, 9964208573, 9924716199, 9884713179,
  9844196332, 9803162431, 9761602302, 9719518531, 9676907751, 9633766544, 9590091444, 9545878930, 9501119241, 9455814949,
  9409962372, 9363557785, 9316597380, 9269070835, 9220980709, 9172323038, 9123093766, 9073288785, 9022903920, 8971934927,
  8920377491, 8868220297, 8815465818, 8762109516, 8708146773, 8653572888, 8598383080, 8542660255, 8486472791, 8429639349,
  8372169542, 8314043091, 8255254496, 8195813544, 8135699147, 8074905511, 8013521754, 7951446682, 7888674115, 7825197777,
  7761011231, 7696107921, 7630481169, 7564141273, 7497064071, 7429242441, 7360669067, 7291354503, 7221273070, 7150416977,
  7078796933, 7006386000, 6933233371, 6859292187, 6784534193, 6708950382, 6632531478, 6555267984, 6477171010, 6398209644,
  6318373606, 6237652354, 6156035009, 6073532882, 5990111958, 5905760382, 5820465965, 5734250449, 5647084683, 5558903286,
  5469746805, 5379588767, 5288392058, 5196182538, 5102900046, 5008580006, 4913148022, 4816625296, 4718983036, 4620200419,
  4520261536, 4419142113, 4316816672, 4213266317, 4108467413, 4002395461, 3895026735, 3786328926, 3676297996, 3564878615,
  3452038954, 3337745455, 3221962384, 3104651546, 2985773162, 2865283676, 2743137663, 2619285784, 2493686593, 2366268226,
  2236968884, 2105721539, 1972452670, 1837081587, 1699519864, 1559668941, 1417423256, 1272651715, 1125213354, 974946069,
  821660276, 665133453, 505093940, 341209958, 173061042, 0]

private def eVec130 : List Nat :=
[0, 15975854, 31828735, 47558145, 63163602, 78644635, 94000792, 109231632, 124336731, 139315676,
  154168069, 168893528, 183491680, 197962168, 212304647, 226518787, 240604267, 254560782, 268388036, 282085749,
  295653650, 309091481, 322398994, 335575956, 348622143, 361537341, 374321349, 386973977, 399495044, 411884381,
  424141830, 436267240, 448260473, 460121401, 471849904, 483445873, 494909209, 506239820, 517437626, 528502554,
  539434542, 550233534, 560899486, 571432361, 581832129, 592098771, 602232274, 612232634, 622099856, 631833951,
  641434938, 650902844, 660237705, 669439561, 678508462, 687444464, 696247630, 704918030, 713455741, 721860847,
  730133437, 738273608, 746281463, 754157111, 761900668, 769512254, 776991998, 784340031, 791556494, 798641530,
  805595290, 812417930, 819109609, 825670495, 832100759, 838400578, 844570133, 850609610, 856519200, 862299101,
  867949512, 873470640, 878862693, 884125885, 889260437, 894266570, 899144511, 903894492, 908517497, 913014502,
  917386477, 921634384, 925759177, 929761803, 933643201, 937404305, 941046040, 944569323, 947975066, 951264174,
  954437543, 957496063, 960440619, 963272086, 965991335, 968599229, 971096625, 973484372, 975763314, 977934287,
  979998123, 981955646, 983807673, 985555016, 987198480, 988738864, 990176961, 991513558, 992749435, 993885369,
  994922126, 995860471, 996701159, 997444943, 998092568, 998644773, 999102293, 999465856, 999736184, 999913995,
  1000000000, 999994906, 999899413, 999714217, 999440008, 999077470, 998627284, 998090122, 997466655, 996757545,
  995963453, 995085031, 994122929, 993077789, 991950251, 990740949, 989450511, 988079562, 986628721, 985098602,
  983489816, 981802967, 980038656, 978197479, 976280027, 974286887, 972218641, 970075867, 967859137, 965569022,
  963206085, 960770887, 958263983, 955685926, 953037262, 950318534, 947530282, 944673040, 941747339, 938753705,
  935692662, 932564728, 929370416, 926110239, 922784702, 919394308, 915939556, 912420942, 908838956, 905194086,
  901486816, 897717625, 893886990, 889995384, 886043275, 882031130, 877959409, 873828572, 869639072, 865391362,
  861085888, 856723095, 852303425, 847827315, 843295198, 838707506, 834064665, 829367102, 824615235, 819809484,
  814950262, 810037981, 805073049, 800055871, 794986849, 789866381, 784694864, 779472690, 774200248, 768877927,
  763506108, 758085173, 752615500, 747097463, 741531435, 735917785, 730256879, 724595973, 718935067, 713274161,
  707613255, 701952349, 696291443, 690630537, 684969631, 679308725, 673647819, 667986913, 662326007, 656665101,
  651004195, 645343289, 639682383, 634021477, 628360571, 622699665, 617038759, 611377853, 605716947, 600056041,
  594395135, 588734229, 583073323, 577412417, 571751511, 566090605, 560429699, 554768793, 549107887, 543446981,
  537786075, 532125169, 526464263, 520803357, 515142451, 509481545, 503820639, 498159733, 492498827, 486837921,
  481177015, 475516109, 469855203, 464194297, 458533391, 452872485, 447211579, 441550673, 435889767, 430228861,
  424567955, 418907049, 413246143, 407585237, 401924331, 396263425, 390602519, 384941613, 379280707, 373619801,
  367958895, 362297989, 356637083, 350976177, 345315271, 339654365, 333993459, 328332553, 322671647, 317010741,
  311349835, 305688929, 300028023, 294367117, 288706211, 283045305, 277384399, 271723493, 266062587, 260401681,
  254740775, 249079869, 243418963, 237758057, 232097151, 226436245, 220775339, 215114433, 209453527, 203792621,
  198131715, 192470809, 186809903, 181148997, 175488091, 169827185, 164166279, 158505373, 152844467, 147183561,
  141522655, 135861749, 130200843, 124539937, 118879031, 113218125, 107557219, 101896313, 96235407, 90574501,
  84913595, 79252689, 73591783, 67930877, 62269971, 56609065, 50948159, 45287253, 39626347, 33965441,
  28304535, 22643628, 16982721, 11321814, 5660907, 0]

private def u130 : List Nat :=
[0, 125344861, 249970704, 373877735, 497066160, 619536185, 741288016, 862321859, 982637923, 1102236416,
  1221117544, 1339281510, 1456728515, 1573458757, 1689472430, 1804769726, 1919350833, 2033215933, 2146365204, 2258798820,
  2370516949, 2481519753, 2591807388, 2701380004, 2810237747, 2918380756, 3025809163, 3132523090, 3238522650, 3343807947,
  3448379077, 3552236124, 3655379163, 3757808257, 3859523457, 3960524803, 4060812323, 4160386031, 4259245928, 4357392002,
  4454824228, 4551542562, 4647546947, 4742837308, 4837413554, 4931275576, 5024423247, 5116856422, 5208574934, 5299578597,
  5389867204, 5479440526, 5568298312, 5656440286, 5743866147, 5830575571, 5916568205, 6001843669, 6086401556, 6170241427,
  6253362815, 6335765219, 6417448105, 6498410904, 6578653010, 6658173779, 6736972525, 6815048522, 6892400998, 6969029137,
  7044932073, 7120108889, 7194558614, 7268280220, 7341272617, 7413534652, 7485065102, 7555862672, 7625925987, 7695253587,
  7763843922, 7831695340, 7898806080, 7965174261, 8030797866, 8095674725, 8159802494, 8223178618, 8285805221, 8347684470,
  8408818413, 8469208936, 8528857973, 8587767419, 8645939853, 8703376493, 8760079166, 8816049661, 8871289730, 8925801088,
  8979585412, 9032644343, 9084979483, 9136592351, 9187484476, 9237657348, 9287112419, 9335851104, 9383874780, 9431184738,
  9477782279, 9523668665, 9568845120, 9613312830, 9657072892, 9700126414, 9742474466, 9784118077, 9825058237, 9865295897,
  9904831967, 9943667318, 9981802726, 10019238981, 10055976832, 10092016986, 10127360109, 10162006825, 10195958390, 10229216578,
  10261781754, 10293654353, 10324834652, 10355322882, 10385119349, 10414224194, 10442637512, 10470360084, 10497391905, 10523732923,
  10549383038, 10574342102, 10598609917, 10622186235, 10645070890, 10667263530, 10688763753, 10709571102, 10729685206, 10749105498,
  10767831356, 10785862246, 10803197429, 10819836552, 10835778904, 10851023561, 10865569537, 10879415783, 10892561185, 10905004723,
  10916745146, 10927781135, 10938111299, 10947734174, 10956648395, 10964852346, 10972344331, 10979122575, 10985185482, 10990531246,
  10995157570, 10999062488, 11002243845, 11004699216, 11006426396, 11007422732, 11007685865, 11007212882, 11006001055, 11004047455,
  11001349017, 10997902575, 10993704803, 10988752203, 10983041158, 10976567899, 10969328496, 10961318868, 10952534715, 10942971741,
  10932625256, 10921490362, 10909561940, 10896834636, 10883302844, 10868960693, 10853802024, 10837820376, 10821008957, 10803360709,
  10784868075, 10765523082, 10745317301, 10724241804, 10702287111, 10679443133, 10655699101, 10631043518, 10605463966, 10578947039,
  10551478186, 10523041510, 10493619526, 10463192791, 10431739462, 10399234629, 10365648594, 10331586910, 10297057501, 10262046987,
  10226536383, 10190533631, 10154035851, 10117133737, 10079652990, 10041673895, 10003193441, 9964208574, 9924716200, 9884713180,
  9844196333, 9803162432, 9761602303, 9719518532, 9676907752, 9633766545, 9590091445, 9545878931, 9501119242, 9455814950,
  9409962373, 9363557786, 9316597381, 9269070836, 9220980710, 9172323039, 9123093767, 9073288786, 9022903921, 8971934928,
  8920377492, 8868220298, 8815465819, 8762109517, 8708146774, 8653572889, 8598383081, 8542660256, 8486472792, 8429639350,
  8372169543, 8314043092, 8255254497, 8195813545, 8135699148, 8074905512, 8013521755, 7951446683, 7888674116, 7825197778,
  7761011232, 7696107922, 7630481170, 7564141274, 7497064072, 7429242442, 7360669068, 7291354504, 7221273071, 7150416978,
  7078796934, 7006386001, 6933233372, 6859292188, 6784534194, 6708950383, 6632531479, 6555267985, 6477171011, 6398209645,
  6318373607, 6237652355, 6156035010, 6073532883, 5990111959, 5905760383, 5820465966, 5734250450, 5647084684, 5558903287,
  5469746806, 5379588768, 5288392059, 5196182539, 5102900047, 5008580007, 4913148023, 4816625297, 4718983037, 4620200420,
  4520261537, 4419142114, 4316816673, 4213266318, 4108467414, 4002395462, 3895026736, 3786328927, 3676297997, 3564878616,
  3452038955, 3337745456, 3221962385, 3104651547, 2985773163, 2865283677, 2743137664, 2619285785, 2493686594, 2366268227,
  2236968885, 2105721540, 1972452671, 1837081588, 1699519865, 1559668942, 1417423257, 1272651716, 1125213355, 974946070,
  821660277, 665133454, 505093941, 341209959, 173061043, 0]

private def c172_out : List Nat :=
[0, 104189769, 207761753, 310714187, 413048438, 514765856, 615867772, 716355500, 816230694, 915495157,
  1014150132, 1112196845, 1209636478, 1306470222, 1402699250, 1498324717, 1593347759, 1687769471, 1781590954, 1874813292,
  1967437551, 2059464779, 2150895981, 2241732116, 2331974179, 2421623201, 2510680087, 2599145696, 2687020980, 2774306843,
  2861004201, 2947114089, 3032637329, 3117574696, 3201926976, 3285694992, 3368879493, 3451481208, 3533500849, 3614939107,
  3695796657, 3776074184, 3855772353, 3934891782, 4013433068, 4091396822, 4168783633, 4245594135, 4321828879, 4397488303,
  4472572889, 4547083099, 4621019919, 4694383317, 4767173727, 4839391563, 4911037220, 4982111072, 5052613472, 5122544753,
  5191905227, 5260695151, 5328914795, 5396564409, 5463644221, 5530154437, 5596095243, 5661466765, 5726269144, 5790502499,
  5854166927, 5917262502, 5979789237, 6041747160, 6103136276, 6163956566, 6224207988, 6283890475, 6343003936, 6401548256,
  6459523254, 6516928765, 6573764598, 6630030536, 6685726337, 6740851733, 6795406937, 6849392561, 6902808157, 6955653337,
  7007927597, 7059630403, 7110761282, 7161319641, 7211304856, 7260716825, 7309554859, 7357818236, 7405506202, 7452617971,
  7499152721, 7545109598, 7590487812, 7635286437, 7679504512, 7723141037, 7766195081, 7808665568, 7850551383, 7891851480,
  7932564663, 7972690028, 8012226403, 8051172460, 8089526826, 8127288081, 8164454760, 8201025468, 8236998641, 8272372663,
  8307145867, 8341316531, 8374883009, 8407843468, 8440196015, 8471938698, 8503069703, 8533587055, 8563488413, 8592771683,
  8621434630, 8649474816, 8676889968, 8703677475, 8729834948, 8755359579, 8780248700, 8804499490, 8828109023, 8851074298,
  8873392190, 8895059444, 8916072714, 8936428535, 8956123319, 8975153363, 8993514795, 9011203743, 9028216035, 9044547338,
  9060193148, 9075148781, 9089409356, 9102969789, 9115824771, 9127968761, 9139395961, 9150100367, 9160075589, 9169314915,
  9177811281, 9185557236, 9192544901, 9198765928, 9204211442, 9208872004, 9212737465, 9215796911, 9218038545, 9219449531,
  9220015806, 9219721795, 9218550065, 9216480798, 9213490154, 9210115145, 9206354067, 9202205188, 9197666768, 9192798646,
  9187628067, 9182060611, 9176094475, 9169723570, 9162950322, 9155772871, 9148189336, 9140197818, 9131792008, 9122974358,
  9113742908, 9104095675, 9094030658, 9083541312, 9072621006, 9061276784, 9049515772, 9037317358, 9024674684, 9011604298,
  8998099307, 8984162251, 8969814820, 8955021238, 8939774361, 8924076680, 8907935624, 8891338987, 8874284339, 8856769211,
  8838791126, 8820347565, 8801441081, 8782069126, 8762223946, 8741902885, 8721108531, 8699838195, 8678099798, 8655879957,
  8633159686, 8609946923, 8586238785, 8562125964, 8537434157, 8512243647, 8486551420, 8460354419, 8433649547, 8406433662,
  8378703579, 8350456069, 8321681953, 8292383815, 8262558284, 8232201939, 8201311310, 8169882873, 8137906863, 8105385848,
  8072316143, 8038694019, 8004515664, 7969770751, 7934461836, 7898584950, 7862136034, 7825110975, 7787505593, 7749315641,
  7710536798, 7671157744, 7631180948, 7590601867, 7549415877, 7507618273, 7465204269, 7422256765, 7378844134, 7334785031,
  7290089063, 7244735946, 7198720173, 7152051525, 7104708908, 7056686522, 7008073477, 6958768574, 6908765625, 6858058347,
  6806640295, 6754504906, 6701645494, 6648072350, 6593761302, 6538705221, 6482896782, 6426346531, 6369028778, 6310935724,
  6252078068, 6192428862, 6132037289, 6070856478, 6008858164, 5946033329, 5882372684, 5817866721, 5752526537, 5686321207,
  5619240437, 5551273673, 5482410019, 5412660772, 5341991902, 5270391537, 5197847472, 5124381431, 5049964245, 4974530513,
  4898120763, 4820708501, 4742256592, 4662790871, 4582251155, 4500672843, 4417981513, 4334198339, 4249294500, 4163249143,
  4076046326, 3987661741, 3898069875, 3807251792, 3715183817, 3621841407, 3527200792, 3431229611, 3333923775, 3235227896,
  3135110084, 3033536715, 2930471983, 2825877616, 2719713749, 2611936734, 2502501043, 2391357224, 2278463705, 2163748483,
  2047149600, 1928599849, 1808025504, 1685345640, 1560471554, 1433304361, 1303738109, 1171641227, 1036872152, 899268014,
  758638205, 614758771, 467355904, 316094243, 160546160, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 345 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 215 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 62116209 62597730 1000000 tailC_130_1024 215 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 122921014248 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    122921014248 * 481521 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 345, (runPrimalTours 345 130 1024 40 (gsInitList180 345)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 345) (b := 130) (epsP := 1024) (s_sub_b := 215) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 62116209) (bp := 62597730) (p := 481521) (q := 1000000)
    (D := 1000000000) (A := 122921014248) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 345 172 44000 13 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 173) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 345 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 345 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 104189767 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 345 W14_D_FIN W14_EPS_172 (runCone 345 w14OuterCone c172_out) = 104189767 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 104189767 D24 (22311384 * 22311384) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 345 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 345 345 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 345 345 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 345, (gsSchedUQ24_180 345 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 345 w14OuterStages = (runPrimalTours 345 172 W14_EPS_172 13 (runPrimalTours 345 130 W14_EPS_PRE 40 (gsInitList180 345))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 345 w14OuterStages = (runPrimalTours 345 172 44000 13 (runPrimalTours 345 130 1024 40 (gsInitList180 345))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 13 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 345 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 345) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 345) (le_refl 345)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 345) (le_refl 345)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 104189767 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 345 W14_D_FIN W14_EPS_172
            (runCone 345 w14OuterCone (gsSchedUQ24_180 345 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 345 W14_D_FIN W14_EPS_172 (runCone 345 w14OuterCone c172_out) := hmono_n
      _ = 104189767 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((104189767 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((22311384 * 22311384 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
