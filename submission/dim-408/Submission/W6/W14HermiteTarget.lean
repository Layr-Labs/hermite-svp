import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 408` Hermite Multiplier (`gamma = 386346 / 10000 = 38.634600`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x20` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `122612847` (`gamma_exact = 38.634575 <= 38.634600`).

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
def W14_GAMMA_NUM : Nat := 386346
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
[0, 1028036416, 2051021056, 3068953920, 4081835008, 5089664320, 6092441856, 7090167616, 8082841600, 9070463808,
  10053034240, 11030552896, 12003019776, 12970434880, 13932798208, 14890109760, 15842369536, 16789577536, 17731733760, 18668838208,
  19600890880, 20527891776, 21449840896, 22366738240, 23278583808, 24185377600, 25087119616, 25983809856, 26875448320, 27762035008,
  28643569920, 29520053056, 30391484416, 31257864000, 32119191808, 32975467840, 33826692096, 34672864576, 35513985280, 36350054208,
  37181071360, 38007036736, 38827950336, 39643812160, 40454622208, 41260380480, 42061086976, 42856741696, 43647344640, 44432895808,
  45213395200, 45988842816, 46759238656, 47524582720, 48284875008, 49040115520, 49790304256, 50535441216, 51275526400, 52010559808,
  52740541440, 53465471296, 54185349376, 54900175680, 55609950208, 56314672960, 57014343936, 57708963136, 58398530560, 59083046208,
  59762510080, 60436922176, 61106282496, 61770591040, 62429847808, 63084052800, 63733206016, 64377307456, 65016357120, 65650355008,
  66279301120, 66903195456, 67522038016, 68135828800, 68744567808, 69348255040, 69946890496, 70540474176, 71129006080, 71712486208,
  72290914560, 72864291136, 73432615936, 73995888960, 74554110208, 75107279680, 75655397376, 76198463296, 76736477440, 77269439808,
  77797350400, 78320209216, 78838016256, 79350771520, 79858475008, 80361126720, 80858726656, 81351274816, 81838771200, 82321215808,
  82798608640, 83270949696, 83738238976, 84200476480, 84657662208, 85109796160, 85556878336, 85998908736, 86435887360, 86867814208,
  87294689280, 87716512576, 88133284096, 88545003840, 88951671808, 89353288000, 89749852416, 90141365056, 90527825920, 90909235008,
  91285592320, 91656897856, 92023151616, 92384353600, 92740503808, 93091602240, 93437648896, 93778643776, 94114586880, 94445478208,
  94771317760, 95092105536, 95407841536, 95718525760, 96024158208, 96324738880, 96620267776, 96910744896, 97196170240, 97476543808,
  97751865600, 98022135616, 98287353856, 98547520320, 98802635008, 99052697920, 99297709056, 99537668416, 99772576000, 100002431808,
  100227235840, 100446988096, 100661688576, 100871337280, 101075934208, 101275479360, 101469972736, 101659414336, 101843804160, 102023142208,
  102197428480, 102366662976, 102530845696, 102689976640, 102844055808, 102993083200, 103137058816, 103275982656, 103409854720, 103538675008,
  103662443520, 103781160256, 103894825216, 104003438400, 104106999808, 104205509440, 104298967296, 104387373376, 104470727680, 104549030208,
  104622280960, 104690479936, 104753627136, 104811722560, 104864766208, 104912758080, 104955698176, 104993586496, 105026423040, 105054207808,
  105076940800, 105094622016, 105107251456, 105114829120, 105117355008, 105114829120, 105107251456, 105094622016, 105076940800, 105054207808,
  105026423040, 104993586496, 104955698176, 104912758080, 104864766208, 104811722560, 104753627136, 104690479936, 104622280960, 104549030208,
  104470727680, 104387373376, 104298967296, 104205509440, 104106999808, 104003438400, 103894825216, 103781160256, 103662443520, 103538675008,
  103409854720, 103275982656, 103137058816, 102993083200, 102844055808, 102689976640, 102530845696, 102366662976, 102197428480, 102023142208,
  101843804160, 101659414336, 101469972736, 101275479360, 101075934208, 100871337280, 100661688576, 100446988096, 100227235840, 100002431808,
  99772576000, 99537668416, 99297709056, 99052697920, 98802635008, 98547520320, 98287353856, 98022135616, 97751865600, 97476543808,
  97196170240, 96910744896, 96620267776, 96324738880, 96024158208, 95718525760, 95407841536, 95092105536, 94771317760, 94445478208,
  94114586880, 93778643776, 93437648896, 93091602240, 92740503808, 92384353600, 92023151616, 91656897856, 91285592320, 90909235008,
  90527825920, 90141365056, 89749852416, 89353288000, 88951671808, 88545003840, 88133284096, 87716512576, 87294689280, 86867814208,
  86435887360, 85998908736, 85556878336, 85109796160, 84657662208, 84200476480, 83738238976, 83270949696, 82798608640, 82321215808,
  81838771200, 81351274816, 80858726656, 80361126720, 79858475008, 79350771520, 78838016256, 78320209216, 77797350400, 77269439808,
  76736477440, 76198463296, 75655397376, 75107279680, 74554110208, 73995888960, 73432615936, 72864291136, 72290914560, 71712486208,
  71129006080, 70540474176, 69946890496, 69348255040, 68744567808, 68135828800, 67522038016, 66903195456, 66279301120, 65650355008,
  65016357120, 64377307456, 63733206016, 63084052800, 62429847808, 61770591040, 61106282496, 60436922176, 59762510080, 59083046208,
  58398530560, 57708963136, 57014343936, 56314672960, 55609950208, 54900175680, 54185349376, 53465471296, 52740541440, 52010559808,
  51275526400, 50535441216, 49790304256, 49040115520, 48284875008, 47524582720, 46759238656, 45988842816, 45213395200, 44432895808,
  43647344640, 42856741696, 42061086976, 41260380480, 40454622208, 39643812160, 38827950336, 38007036736, 37181071360, 36350054208,
  35513985280, 34672864576, 33826692096, 32975467840, 32119191808, 31257864000, 30391484416, 29520053056, 28643569920, 27762035008,
  26875448320, 25983809856, 25087119616, 24185377600, 23278583808, 22366738240, 21449840896, 20527891776, 19600890880, 18668838208,
  17731733760, 16789577536, 15842369536, 14890109760, 13932798208, 12970434880, 12003019776, 11030552896, 10053034240, 9070463808,
  8082841600, 7090167616, 6092441856, 5089664320, 4081835008, 3068953920, 2051021056, 1028036416, 0]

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
[0, 147841271, 294964026, 441368221, 587053804, 732020718, 876268898, 1019798272, 1162608760, 1304700274,
  1446072716, 1586725980, 1726659951, 1865874502, 2004369496, 2142144783, 2279200203, 2415535581, 2551150728, 2686045440,
  2820219497, 2953672661, 3086404711, 3218415446, 3349704680, 3480272246, 3610117990, 3739241777, 3867643490, 3995323024,
  4122280288, 4248515206, 4374027715, 4498817768, 4622885329, 4746230375, 4868852897, 4990752897, 5111930389, 5232385397,
  5352117958, 5471128118, 5589415934, 5706981473, 5823824810, 5939946030, 6055345227, 6170022503, 6283977968, 6397211740,
  6509723943, 6621514709, 6732584176, 6842932489, 6952559798, 7061466260, 7169652035, 7277117289, 7383862192, 7489886918,
  7595191646, 7699776556, 7803641839, 7906787696, 8009214331, 8110921949, 8211910755, 8312180955, 8411732755, 8510566361,
  8608681979, 8706079818, 8802760086, 8898722988, 8993968729, 9088497509, 9182309526, 9275404974, 9367784045, 9459446927,
  9550393802, 9640624848, 9730140239, 9818940143, 9907024721, 9994394131, 10081048522, 10166988040, 10252212824, 10336723005,
  10420518706, 10503600040, 10585967112, 10667620016, 10748558838, 10828783652, 10908294521, 10987091496, 11065174617, 11142543912,
  11219199395, 11295141067, 11370368916, 11444882916, 11518683025, 11591769184, 11664141320, 11735799341, 11806743138, 11876972584,
  11946487533, 12015287820, 12083373258, 12150743640, 12217398737, 12283338297, 12348562045, 12413069681, 12476860880, 12539935289,
  12602292528, 12663932189, 12724853835, 12785056997, 12844541176, 12903305837, 12961350411, 13018674292, 13075276835, 13131157356,
  13186315127, 13240749378, 13294459291, 13347444002, 13399702593, 13451234093, 13502037474, 13552111646, 13601455456, 13650067681,
  13697947026, 13745092116, 13791501491, 13837173601, 13882106794, 13926299309, 13969749265, 14012454644, 14054413278, 14095622822,
  14136080721, 14175789099, 14214750123, 14252965841, 14290438139, 14327168950, 14363160171, 14398414380, 14432932795, 14466717243,
  14499769513, 14532091357, 14563684490, 14594550589, 14624691294, 14654108208, 14682802851, 14710776751, 14738031398, 14764568244,
  14790388704, 14815494155, 14839885888, 14863565203, 14886533364, 14908791594, 14930341079, 14951182916, 14971318213, 14990748039,
  15009473424, 15027495359, 15044814793, 15061432638, 15077349764, 15092566947, 15107084977, 15120904603, 15134026532, 15146451430,
  15158179920, 15169213260, 15179553223, 15189200173, 15198154547, 15206416620, 15213986625, 15220864867, 15227051487, 15232546580,
  15237350926, 15241464521, 15244887313, 15247619203, 15249660041, 15251009630, 15251667723, 15251634153, 15250908568, 15249490566,
  15247379690, 15244575568, 15241077635, 15236885268, 15231997932, 15226414890, 15220135788, 15213159914, 15205486345, 15197114096,
  15188042117, 15178269294, 15167794606, 15156616804, 15144734568, 15132146507, 15118851157, 15104847153, 15090132879, 15074706639,
  15058566658, 15041711340, 15024138878, 15005846977, 14986833670, 14967096801, 14946633947, 14925442902, 14903521013, 14880865921,
  14857474713, 14833344661, 14808472836, 14782856173, 14756491506, 14729375509, 14701504683, 14672875413, 14643483929, 14613326301,
  14582398447, 14550696069, 14518214870, 14484950160, 14450897041, 14416050394, 14380404865, 14343954847, 14306694471, 14268617577,
  14229717703, 14189988058, 14149421584, 14108010725, 14065747507, 14022623501, 13978629779, 13933756860, 13887994657, 13841332400,
  13793758592, 13745260815, 13695825663, 13645438585, 13594083684, 13541743474, 13488398514, 13434026960, 13378603901, 13322099641,
  13265119732, 13207672098, 13149743358, 13091314529, 13032393552, 12972977546, 12913157207, 12852758235, 12791860915, 12730462236,
  12668559144, 12606148545, 12543227300, 12479792228, 12415840102, 12351361747, 12286359751, 12220830746, 12154771314, 12088177988,
  12021047249, 11953369334, 11885146816, 11816376014, 11747053202, 11677174572, 11606729802, 11535721451, 11464145555, 11391998058,
  11319274852, 11245971762, 11172084544, 11097608883, 11022533464, 10946860760, 10870586233, 10793705264, 10716213154, 10638105120,
  10559464069, 10480358380, 10400606713, 10320218681, 10239174005, 10157467185, 10075108008, 9992075386, 9908363525, 9824061542,
  9739068245, 9653377453, 9566982890, 9479878119, 9392056584, 9303511607, 9214253486, 9124258059, 9033518204, 8942026604,
  8849793815, 8756794157, 8663019839, 8568481570, 8473152412, 8377081558, 8280222149, 8182545929, 8084043893, 7984706764,
  7884525045, 7783509845, 7681630254, 7578875991, 7475236514, 7370700944, 7265280591, 7158941442, 7051671641, 6943458999,
  6834325258, 6724241267, 6613141644, 6501066938, 6387990675, 6273875741, 6158747995, 6042547277, 5925309012, 5806958803,
  5687517852, 5566957367, 5445256525, 5322399417, 5198361769, 5073118103, 4946649523, 4818932394, 4689942216, 4559655265,
  4428039231, 4295090076, 4160752470, 4024994584, 3887782860, 3749081564, 3608852501, 3467055891, 3323648180, 3178583941,
  3031813837, 2883296420, 2732959828, 2580742261, 2426576691, 2270389597, 2112100289, 1951620341, 1788851192, 1623687282,
  1455997516, 1285640930, 1112455420, 936251402, 756806354, 573848616, 387046409, 195979267, 0]

private def eVec130 : List Nat :=
[0, 12460485, 24853395, 37178272, 49434666, 61622132, 73740232, 85788533, 97766608, 109674036,
  121510401, 133275294, 144968312, 156589055, 168137133, 179612158, 191013750, 202341532, 213595136, 224774196,
  235878355, 246907260, 257860566, 268737940, 279539059, 290263608, 300911281, 311481784, 321974828, 332390136,
  342727440, 352986478, 363167000, 373268763, 383291530, 393235077, 403099184, 412883642, 422588248, 432212808,
  441757135, 451221049, 460604379, 469906962, 479128639, 488269261, 497328685, 506306777, 515203406, 524018451,
  532751796, 541403334, 549972961, 558460582, 566866107, 575189454, 583430545, 591589308, 599665680, 607659600,
  615571016, 623399879, 631146148, 638809785, 646390761, 653889048, 661304627, 668637482, 675887603, 683054985,
  690139628, 697141536, 704060720, 710897194, 717650976, 724322090, 730910565, 737416433, 743839731, 750180500,
  756438787, 762614640, 768708113, 774719265, 780648158, 786494857, 792259432, 797941956, 803542506, 809061164,
  814498014, 819853144, 825126646, 830318613, 835429146, 840458344, 845406314, 850273163, 855059003, 859763947,
  864388113, 868931622, 873394596, 877777162, 882079449, 886301588, 890443714, 894505964, 898488478, 902391398,
  906214869, 909959038, 913624055, 917210072, 920717243, 924145727, 927495680, 930767266, 933960647, 937075988,
  940113458, 943073225, 945955463, 948760343, 951488043, 954138739, 956712610, 959209838, 961630605, 963975096,
  966243497, 968435996, 970552783, 972594048, 974559984, 976450785, 978266647, 980007767, 981674343, 983266575,
  984784665, 986228813, 987599225, 988896105, 990119659, 991270095, 992347621, 993352447, 994284783, 995144841,
  995932835, 996649317, 997294839, 997869946, 998375180, 998811078, 999178174, 999476996, 999708071, 999871919,
  999969058, 1000000000, 999965255, 999865328, 999700720, 999471929, 999179449, 998823769, 998405376, 997924753,
  997382377, 996778724, 996114265, 995389469, 994604798, 993760714, 992857674, 991896131, 990876535, 989799333,
  988664968, 987473880, 986226504, 984923275, 983564621, 982150969, 980682742, 979160359, 977584238, 975954792,
  974272431, 972537562, 970750589, 968911912, 967021930, 965081037, 963089625, 961048082, 958956793, 956816143,
  954626510, 952388270, 950101799, 947767467, 945385642, 942956689, 940480972, 937958849, 935390678, 932776812,
  930117605, 927413403, 924664553, 921871400, 919034283, 916153540, 913229508, 910262520, 907252905, 904200991,
  901107105, 897971568, 894794702, 891576824, 888318250, 885019292, 881680262, 878301467, 874883213, 871425805,
  867929543, 864394726, 860821651, 857210611, 853561900, 849875806, 846152618, 842392620, 838596096, 834763327,
  830894592, 826990166, 823050326, 819075342, 815065487, 811021027, 806942229, 802829357, 798682673, 794502438,
  790288909, 786042343, 781762993, 777451112, 773106950, 768730756, 764322775, 759883253, 755412431, 750910551,
  746377852, 741814570, 737220942, 732597200, 727943575, 723260299, 718547598, 713805700, 709034829, 704235207,
  699407057, 694550596, 689666044, 684753616, 679813527, 674845989, 669851214, 664829411, 659780788, 654705552,
  649630316, 644555080, 639479844, 634404608, 629329372, 624254136, 619178900, 614103664, 609028428, 603953192,
  598877956, 593802720, 588727484, 583652248, 578577012, 573501776, 568426540, 563351304, 558276068, 553200832,
  548125596, 543050359, 537975122, 532899885, 527824648, 522749411, 517674174, 512598937, 507523700, 502448463,
  497373226, 492297989, 487222752, 482147515, 477072278, 471997041, 466921804, 461846567, 456771330, 451696093,
  446620856, 441545619, 436470382, 431395145, 426319908, 421244671, 416169434, 411094197, 406018960, 400943723,
  395868486, 390793249, 385718012, 380642775, 375567538, 370492301, 365417064, 360341827, 355266590, 350191353,
  345116116, 340040879, 334965642, 329890405, 324815168, 319739931, 314664694, 309589457, 304514220, 299438983,
  294363746, 289288509, 284213272, 279138035, 274062798, 268987561, 263912324, 258837087, 253761850, 248686613,
  243611376, 238536139, 233460902, 228385665, 223310428, 218235191, 213159954, 208084717, 203009480, 197934243,
  192859006, 187783769, 182708532, 177633295, 172558058, 167482821, 162407584, 157332347, 152257110, 147181873,
  142106636, 137031399, 131956162, 126880925, 121805688, 116730451, 111655214, 106579977, 101504740, 96429503,
  91354266, 86279029, 81203792, 76128555, 71053318, 65978081, 60902844, 55827607, 50752370, 45677133,
  40601896, 35526659, 30451422, 25376185, 20300948, 15225711, 10150474, 5075237, 0]

private def u130 : List Nat :=
[0, 147841272, 294964027, 441368222, 587053805, 732020719, 876268899, 1019798273, 1162608761, 1304700275,
  1446072717, 1586725981, 1726659952, 1865874503, 2004369497, 2142144784, 2279200204, 2415535582, 2551150729, 2686045441,
  2820219498, 2953672662, 3086404712, 3218415447, 3349704681, 3480272247, 3610117991, 3739241778, 3867643491, 3995323025,
  4122280289, 4248515207, 4374027716, 4498817769, 4622885330, 4746230376, 4868852898, 4990752898, 5111930390, 5232385398,
  5352117959, 5471128119, 5589415935, 5706981474, 5823824811, 5939946031, 6055345228, 6170022504, 6283977969, 6397211741,
  6509723944, 6621514710, 6732584177, 6842932490, 6952559799, 7061466261, 7169652036, 7277117290, 7383862193, 7489886919,
  7595191647, 7699776557, 7803641840, 7906787697, 8009214332, 8110921950, 8211910756, 8312180956, 8411732756, 8510566362,
  8608681980, 8706079819, 8802760087, 8898722989, 8993968730, 9088497510, 9182309527, 9275404975, 9367784046, 9459446928,
  9550393803, 9640624849, 9730140240, 9818940144, 9907024722, 9994394132, 10081048523, 10166988041, 10252212825, 10336723006,
  10420518707, 10503600041, 10585967113, 10667620017, 10748558839, 10828783653, 10908294522, 10987091497, 11065174618, 11142543913,
  11219199396, 11295141068, 11370368917, 11444882917, 11518683026, 11591769185, 11664141321, 11735799342, 11806743139, 11876972585,
  11946487534, 12015287821, 12083373259, 12150743641, 12217398738, 12283338298, 12348562046, 12413069682, 12476860881, 12539935290,
  12602292529, 12663932190, 12724853836, 12785056998, 12844541177, 12903305838, 12961350412, 13018674293, 13075276836, 13131157357,
  13186315128, 13240749379, 13294459292, 13347444003, 13399702594, 13451234094, 13502037475, 13552111647, 13601455457, 13650067682,
  13697947027, 13745092117, 13791501492, 13837173602, 13882106795, 13926299310, 13969749266, 14012454645, 14054413279, 14095622823,
  14136080722, 14175789100, 14214750124, 14252965842, 14290438140, 14327168951, 14363160172, 14398414381, 14432932796, 14466717244,
  14499769514, 14532091358, 14563684491, 14594550590, 14624691295, 14654108209, 14682802852, 14710776752, 14738031399, 14764568245,
  14790388705, 14815494156, 14839885889, 14863565204, 14886533365, 14908791595, 14930341080, 14951182917, 14971318214, 14990748040,
  15009473425, 15027495360, 15044814794, 15061432639, 15077349765, 15092566948, 15107084978, 15120904604, 15134026533, 15146451431,
  15158179921, 15169213261, 15179553224, 15189200174, 15198154548, 15206416621, 15213986626, 15220864868, 15227051488, 15232546581,
  15237350927, 15241464522, 15244887314, 15247619204, 15249660042, 15251009631, 15251667724, 15251634154, 15250908569, 15249490567,
  15247379691, 15244575569, 15241077636, 15236885269, 15231997933, 15226414891, 15220135789, 15213159915, 15205486346, 15197114097,
  15188042118, 15178269295, 15167794607, 15156616805, 15144734569, 15132146508, 15118851158, 15104847154, 15090132880, 15074706640,
  15058566659, 15041711341, 15024138879, 15005846978, 14986833671, 14967096802, 14946633948, 14925442903, 14903521014, 14880865922,
  14857474714, 14833344662, 14808472837, 14782856174, 14756491507, 14729375510, 14701504684, 14672875414, 14643483930, 14613326302,
  14582398448, 14550696070, 14518214871, 14484950161, 14450897042, 14416050395, 14380404866, 14343954848, 14306694472, 14268617578,
  14229717704, 14189988059, 14149421585, 14108010726, 14065747508, 14022623502, 13978629780, 13933756861, 13887994658, 13841332401,
  13793758593, 13745260816, 13695825664, 13645438586, 13594083685, 13541743475, 13488398515, 13434026961, 13378603902, 13322099642,
  13265119733, 13207672099, 13149743359, 13091314530, 13032393553, 12972977547, 12913157208, 12852758236, 12791860916, 12730462237,
  12668559145, 12606148546, 12543227301, 12479792229, 12415840103, 12351361748, 12286359752, 12220830747, 12154771315, 12088177989,
  12021047250, 11953369335, 11885146817, 11816376015, 11747053203, 11677174573, 11606729803, 11535721452, 11464145556, 11391998059,
  11319274853, 11245971763, 11172084545, 11097608884, 11022533465, 10946860761, 10870586234, 10793705265, 10716213155, 10638105121,
  10559464070, 10480358381, 10400606714, 10320218682, 10239174006, 10157467186, 10075108009, 9992075387, 9908363526, 9824061543,
  9739068246, 9653377454, 9566982891, 9479878120, 9392056585, 9303511608, 9214253487, 9124258060, 9033518205, 8942026605,
  8849793816, 8756794158, 8663019840, 8568481571, 8473152413, 8377081559, 8280222150, 8182545930, 8084043894, 7984706765,
  7884525046, 7783509846, 7681630255, 7578875992, 7475236515, 7370700945, 7265280592, 7158941443, 7051671642, 6943459000,
  6834325259, 6724241268, 6613141645, 6501066939, 6387990676, 6273875742, 6158747996, 6042547278, 5925309013, 5806958804,
  5687517853, 5566957368, 5445256526, 5322399418, 5198361770, 5073118104, 4946649524, 4818932395, 4689942217, 4559655266,
  4428039232, 4295090077, 4160752471, 4024994585, 3887782861, 3749081565, 3608852502, 3467055892, 3323648181, 3178583942,
  3031813838, 2883296421, 2732959829, 2580742262, 2426576692, 2270389598, 2112100290, 1951620342, 1788851193, 1623687283,
  1455997517, 1285640931, 1112455421, 936251403, 756806355, 573848617, 387046410, 195979268, 0]

private def c172_m0 : List Nat :=
[0, 122612961, 244639012, 366078149, 486930359, 607195623, 726873913, 845965193, 964469419, 1082386540,
  1199716495, 1316459214, 1432614618, 1548182619, 1663163119, 1777556010, 1891361175, 2004578484, 2117207799, 2229248971,
  2340701838, 2451566227, 2561841953, 2671528817, 2780626609, 2889135105, 2997054068, 3104383247, 3211122375, 3317271172,
  3422829341, 3527796571, 3632172534, 3735956884, 3839149259, 3941749278, 4043756542, 4145170632, 4245991110, 4346217517,
  4445849373, 4544886175, 4643327398, 4741172491, 4838420880, 4935071963, 5031125111, 5126579667, 5221434944, 5315690224,
  5409344755, 5502397752, 5594848392, 5686695815, 5777939119, 5868577360, 5958609546, 6048034637, 6136851541, 6225059107,
  6312656122, 6399641308, 6486013310, 6571770692, 6656911924, 6741435370, 6825339265, 6908624976, 6991293853, 7073347227,
  7154786413, 7235613064, 7315828983, 7395435413, 7474433580, 7552824667, 7630609864, 7707790344, 7784367262, 7860341755,
  7935714917, 8010487849, 8084661635, 8158237341, 8231216016, 8303598664, 8375386244, 8446579751, 8517180217, 8587188546,
  8656605597, 8725432322, 8793669626, 8861318424, 8928379752, 8994854431, 9060743236, 9126046953, 9190766406, 9254902343,
  9318455493, 9381426568, 9443816260, 9505625243, 9566854202, 9627503803, 9687574663, 9747067380, 9805982563, 9864320803,
  9922082733, 9979268905, 10035879756, 10091915768, 10147377403, 10202265648, 10256580470, 10310322304, 10363491563, 10416088643,
  10468113916, 10519567737, 10570450438, 10620762332, 10670503675, 10719674738, 10768275770, 10816307000, 10863768634, 10910660856,
  10956983794, 11002737589, 11047922359, 11092538201, 11136585189, 11180063337, 11222972672, 11265313200, 11307084901, 11348287734,
  11388921631, 11428986502, 11468482231, 11507408637, 11545765556, 11583552796, 11620770141, 11657417349, 11693494151, 11729000761,
  11763937790, 11798304791, 11832101375, 11865327038, 11897981247, 11930063529, 11961573290, 11992509906, 12022873276, 12052662710,
  12081877487, 12110516853, 12138580021, 12166066170, 12192974445, 12219304057, 12245054080, 12270223551, 12294811472, 12318816912,
  12342238794, 12365076004, 12387327496, 12408992073, 12430068831, 12450556599, 12470454049, 12489759807, 12508472454, 12526590524,
  12544112623, 12561037187, 12577362599, 12593087192, 12608209245, 12622727112, 12636638959, 12649942894, 12662636965, 12674719357,
  12686188096, 12697040840, 12707275495, 12716889827, 12725881398, 12734247934, 12741986825, 12749095682, 12755571697, 12761412201,
  12766614373, 12771175288, 12775091945, 12778361219, 12780979854, 12782944504, 12784251705, 12784897869, 12784879292, 12784192103,
  12782832430, 12780796100, 12778078781, 12774675969, 12770582979, 12765794931, 12760306740, 12754113099, 12747208465, 12739587041,
  12731242822, 12722169419, 12712360119, 12701807859, 12690505188, 12678444227, 12665616627, 12652013514, 12637625449, 12622442282,
  12606453100, 12589646106, 12572008464, 12553526110, 12534183470, 12513963110, 12492845213, 12470805938, 12448382299, 12425572590,
  12402375080, 12378788029, 12354871276, 12330652067, 12306035981, 12281021215, 12255601680, 12229779801, 12203553719, 12176921554,
  12149881405, 12122426965, 12094560685, 12066280604, 12037584741, 12008471094, 11978933117, 11948964181, 11918571328, 11887761685,
  11856514641, 11824823337, 11792704320, 11760150699, 11727165013, 11693768952, 11659926739, 11625631231, 11590884920, 11555695233,
  11520049965, 11483946687, 11447382929, 11410356214, 11372864022, 11334908908, 11296488322, 11257594512, 11218224821, 11178381836,
  11138062870, 11097275842, 11056007371, 11014238469, 10971977076, 10929220307, 10886058856, 10842318419, 10798079279, 10753338422,
  10708092791, 10662339288, 10616074772, 10569296059, 10521999918, 10474177172, 10425830404, 10376956243, 10327551268, 10277612009,
  10227134942, 10176110302, 10124540657, 10072422322, 10019751568, 9966524582, 9912731039, 9858373494, 9803447978, 9747950432,
  9691876743, 9635222731, 9577984148, 9520156674, 9461728990, 9402703564, 9343075853, 9282841233, 9221994999, 9160532364,
  9098536230, 9036074968, 8972967235, 8909222637, 8844820890, 8779756487, 8714039209, 8647647962, 8580576946, 8512915271,
  8444561737, 8375510157, 8305754248, 8235287565, 8164103545, 8092195503, 8019573728, 7946214050, 7872109339, 7797252270,
  7721653388, 7645287005, 7568145321, 7490239035, 7411541199, 7332100995, 7251871554, 7170824609, 7088951144, 7006241869,
  6922687275, 6838298460, 6753044500, 6666915100, 6579899705, 6491987421, 6403189544, 6313472044, 6222823049, 6131230354,
  6038715682, 5945249866, 5850767503, 5755309123, 5658848231, 5561347691, 5462833340, 5363244994, 5262618052, 5160878092,
  5058046288, 4954093819, 4848999832, 4742748385, 4635315170, 4526674673, 4416807960, 4305691355, 4193300315, 4079611069,
  3964591258, 3848236792, 3730492283, 3611325841, 3490703842, 3368590480, 3244947483, 3119734986, 2992909341, 2864425019,
  2734232570, 2602290421, 2468526568, 2332879055, 2195280674, 2055657699, 1913929204, 1770006488, 1623790665, 1475175783,
  1324030270, 1170212565, 1013559797, 853881358, 690953294, 524501796, 354191504, 179594790, 0]

private def c172_out : List Nat :=
[0, 122612848, 244638787, 366077813, 486929913, 607195067, 726873248, 845964420, 964468539, 1082385554,
  1199715403, 1316458017, 1432613317, 1548181215, 1663161613, 1777554403, 1891359467, 2004576677, 2117205894, 2229246968,
  2340699738, 2451564031, 2561839662, 2671526432, 2780624131, 2889132535, 2997051406, 3104380494, 3211119532, 3317268239,
  3422826320, 3527793462, 3632169338, 3735953602, 3839145892, 3941745827, 4043753007, 4145167015, 4245987411, 4346213737,
  4445845513, 4544882236, 4643323381, 4741168397, 4838416709, 4935067716, 5031120789, 5126575271, 5221430475, 5315685683,
  5409340143, 5502393070, 5594843641, 5686690996, 5777934233, 5868572407, 5958604527, 6048029553, 6136846392, 6225053894,
  6312650847, 6399635971, 6486007912, 6571765234, 6656906407, 6741429795, 6825333632, 6908619287, 6991288108, 7073341428,
  7154780560, 7235607158, 7315823024, 7395429403, 7474427519, 7552818556, 7630603704, 7707784136, 7784361007, 7860335453,
  7935708569, 8010481456, 8084655198, 8158230861, 8231209493, 8303592099, 8375379638, 8446573105, 8517173531, 8587181821,
  8656598834, 8725425522, 8793662790, 8861311552, 8928372844, 8994847488, 9060736260, 9126039944, 9190759365, 9254895270,
  9318448389, 9381419434, 9443809097, 9505618051, 9566846982, 9627496555, 9687567388, 9747060079, 9805975237, 9864313453,
  9922075359, 9979261507, 10035872336, 10091908326, 10147369940, 10202258164, 10256572966, 10310314780, 10363484021, 10416081082,
  10468106338, 10519560142, 10570442827, 10620754705, 10670496033, 10719667082, 10768268101, 10816299318, 10863760939, 10910653149,
  10956976075, 11002729859, 11047914619, 11092530452, 11136577431, 11180055570, 11222964897, 11265305417, 11307077112, 11348279938,
  11388913829, 11428978695, 11468474419, 11507400821, 11545757736, 11583544973, 11620762316, 11657409522, 11693486322, 11728992931,
  11763929960, 11798296961, 11832093546, 11865319211, 11897973422, 11930055706, 11961565470, 11992502090, 12022865464, 12052654903,
  12081869685, 12110509056, 12138572229, 12166058384, 12192966666, 12219296285, 12245046315, 12270215795, 12294803725, 12318809174,
  12342231066, 12365068286, 12387319789, 12408984377, 12430061147, 12450548927, 12470446389, 12489752160, 12508464821, 12526582905,
  12544105019, 12561029597, 12577355025, 12593079634, 12608201703, 12622719587, 12636631451, 12649935403, 12662629491, 12674711901,
  12686180659, 12697033422, 12707268097, 12716882449, 12725874040, 12734240597, 12741979509, 12749088388, 12755564425, 12761404951,
  12766607146, 12771168084, 12775084765, 12778354063, 12780972723, 12782937398, 12784244624, 12784890814, 12784872263, 12784185100,
  12782825453, 12780789150, 12778071858, 12774669074, 12770576112, 12765788092, 12760299930, 12754106318, 12747201713, 12739580319,
  12731236130, 12722162757, 12712353488, 12701801259, 12690498619, 12678437690, 12665610123, 12652007043, 12637619011, 12622435877,
  12606446728, 12589639768, 12572002160, 12553519840, 12534177234, 12513956910, 12492839049, 12470799810, 12448376207, 12425566534,
  12402369060, 12378782045, 12354865328, 12330646155, 12306030105, 12281015375, 12255595876, 12229774033, 12203547987, 12176915858,
  12149875745, 12122421341, 12094555097, 12066275052, 12037579225, 12008465614, 11978927673, 11948958773, 11918565956, 11887756349,
  11856509341, 11824818073, 11792699092, 11760145507, 11727159857, 11693763831, 11659921654, 11625626182, 11590879907, 11555690256,
  11520045024, 11483941781, 11447378059, 11410351380, 11372859224, 11334904146, 11296483596, 11257589821, 11218220165, 11178377216,
  11138058286, 11097271294, 11056002859, 11014233993, 10971972636, 10929215903, 10886054488, 10842314087, 10798074983, 10753334161,
  10708088566, 10662335099, 10616070619, 10569291941, 10521995836, 10474173125, 10425826393, 10376952268, 10327547329, 10277608106,
  10227131075, 10176106470, 10124536861, 10072418562, 10019747844, 9966520894, 9912727387, 9858369878, 9803444398, 9747946888,
  9691873235, 9635219259, 9577980712, 9520153274, 9461725626, 9402700236, 9343072561, 9282837977, 9221991779, 9160529180,
  9098533081, 9036071855, 8972964158, 8909219596, 8844817884, 8779753516, 8714036274, 8647645062, 8580574081, 8512912441,
  8444558943, 8375507399, 8305751526, 8235284879, 8164100895, 8092192889, 8019571150, 7946211508, 7872106833, 7797249799,
  7721650953, 7645284606, 7568142958, 7490236708, 7411538908, 7332098740, 7251869335, 7170822426, 7088948996, 7006239757,
  6922685199, 6838296420, 6753042496, 6666913132, 6579897773, 6491985525, 6403187684, 6313470220, 6222821261, 6131228601,
  6038713965, 5945248185, 5850765858, 5755307513, 5658846657, 5561346153, 5462831838, 5363243528, 5262616622, 5160876698,
  5058044930, 4954092497, 4848998546, 4742747134, 4635313955, 4526673494, 4416806816, 4305690246, 4193299242, 4079610032,
  3964590256, 3848235825, 3730491352, 3611324946, 3490702983, 3368589657, 3244946696, 3119734234, 2992908624, 2864424338,
  2734231925, 2602289812, 2468525995, 2332878518, 2195280173, 2055657234, 1913928775, 1770006095, 1623790307, 1475175461,
  1324029984, 1170212314, 1013559582, 853881178, 690953150, 524501688, 354191432, 179594754, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 408 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 278 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 76951467 77547990 1000000 tailC_130_1024 278 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 163944491460 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    163944491460 * 596523 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 408, (runPrimalTours 408 130 1024 60 (gsInitList180 408)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 408) (b := 130) (epsP := 1024) (s_sub_b := 278) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 76951467) (bp := 77547990) (p := 596523) (q := 1000000)
    (D := 1000000000) (A := 163944491460) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 408 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 236) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 408 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 236) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 408 172 44000 20 u130 = c172_out := by
  have ha0 : runPrimalTours 408 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 408 172 44000 20 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 408 172 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 408 172 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 408 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 408 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 408 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 122612847 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 408 W14_D_FIN W14_EPS_172 (runCone 408 w14OuterCone c172_out) = 122612847 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 122612847 D24 (386346 * 386346) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 408 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 408 408 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 408 408 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 408, (gsSchedUQ24_180 408 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 408 w14OuterStages = (runPrimalTours 408 172 W14_EPS_172 20 (runPrimalTours 408 130 W14_EPS_PRE 60 (gsInitList180 408))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 408 w14OuterStages = (runPrimalTours 408 172 44000 20 (runPrimalTours 408 130 1024 60 (gsInitList180 408))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 408 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 408) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 408) (le_refl 408)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 408) (le_refl 408)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 122612847 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 408 W14_D_FIN W14_EPS_172
            (runCone 408 w14OuterCone (gsSchedUQ24_180 408 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 408 W14_D_FIN W14_EPS_172 (runCone 408 w14OuterCone c172_out) := hmono_n
      _ = 122612847 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((122612847 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((386346 * 386346 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
