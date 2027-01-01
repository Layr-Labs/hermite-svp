import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 357` Hermite Multiplier (`gamma = 24892862 / 1000000 = 24.892862`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x13` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `107863437` (`gamma_exact = 24.892858 <= 24.892862`).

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
def W14_GAMMA_NUM : Nat := 24892862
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
[0, 899216128, 1793380480, 2682493056, 3566553856, 4445562880, 5319520128, 6188425600, 7052279296, 7911081216,
  8764831360, 9613529728, 10457176320, 11295771136, 12129314176, 12957805440, 13781244928, 14599632640, 15412968576, 16221252736,
  17024485120, 17822665728, 18615794560, 19403871616, 20186896896, 20964870400, 21737792128, 22505662080, 23268480256, 24026246656,
  24778961280, 25526624128, 26269235200, 27006794496, 27739302016, 28466757760, 29189161728, 29906513920, 30618814336, 31326062976,
  32028259840, 32725404928, 33417498240, 34104539776, 34786529536, 35463467520, 36135353728, 36802188160, 37463970816, 38120701696,
  38772380800, 39419008128, 40060583680, 40697107456, 41328579456, 41954999680, 42576368128, 43192684800, 43803949696, 44410162816,
  45011324160, 45607433728, 46198491520, 46784497536, 47365451776, 47941354240, 48512204928, 49078003840, 49638750976, 50194446336,
  50745089920, 51290681728, 51831221760, 52366710016, 52897146496, 53422531200, 53942864128, 54458145280, 54968374656, 55473552256,
  55973678080, 56468752128, 56958774400, 57443744896, 57923663616, 58398530560, 58868345728, 59333109120, 59792820736, 60247480576,
  60697088640, 61141644928, 61581149440, 62015602176, 62445003136, 62869352320, 63288649728, 63702895360, 64112089216, 64516231296,
  64915321600, 65309360128, 65698346880, 66082281856, 66461165056, 66834996480, 67203776128, 67567504000, 67926180096, 68279804416,
  68628376960, 68971897728, 69310366720, 69643783936, 69972149376, 70295463040, 70613724928, 70926935040, 71235093376, 71538199936,
  71836254720, 72129257728, 72417208960, 72700108416, 72977956096, 73250752000, 73518496128, 73781188480, 74038829056, 74291417856,
  74538954880, 74781440128, 75018873600, 75251255296, 75478585216, 75700863360, 75918089728, 76130264320, 76337387136, 76539458176,
  76736477440, 76928444928, 77115360640, 77297224576, 77474036736, 77645797120, 77812505728, 77974162560, 78130767616, 78282320896,
  78428822400, 78570272128, 78706670080, 78838016256, 78964310656, 79085553280, 79201744128, 79312883200, 79418970496, 79520006016,
  79615989760, 79706921728, 79792801920, 79873630336, 79949406976, 80020131840, 80085804928, 80146426240, 80201995776, 80252513536,
  80297979520, 80338393728, 80373756160, 80404066816, 80429325696, 80449532800, 80464688128, 80474791680, 80479843456, 80479843456,
  80474791680, 80464688128, 80449532800, 80429325696, 80404066816, 80373756160, 80338393728, 80297979520, 80252513536, 80201995776,
  80146426240, 80085804928, 80020131840, 79949406976, 79873630336, 79792801920, 79706921728, 79615989760, 79520006016, 79418970496,
  79312883200, 79201744128, 79085553280, 78964310656, 78838016256, 78706670080, 78570272128, 78428822400, 78282320896, 78130767616,
  77974162560, 77812505728, 77645797120, 77474036736, 77297224576, 77115360640, 76928444928, 76736477440, 76539458176, 76337387136,
  76130264320, 75918089728, 75700863360, 75478585216, 75251255296, 75018873600, 74781440128, 74538954880, 74291417856, 74038829056,
  73781188480, 73518496128, 73250752000, 72977956096, 72700108416, 72417208960, 72129257728, 71836254720, 71538199936, 71235093376,
  70926935040, 70613724928, 70295463040, 69972149376, 69643783936, 69310366720, 68971897728, 68628376960, 68279804416, 67926180096,
  67567504000, 67203776128, 66834996480, 66461165056, 66082281856, 65698346880, 65309360128, 64915321600, 64516231296, 64112089216,
  63702895360, 63288649728, 62869352320, 62445003136, 62015602176, 61581149440, 61141644928, 60697088640, 60247480576, 59792820736,
  59333109120, 58868345728, 58398530560, 57923663616, 57443744896, 56958774400, 56468752128, 55973678080, 55473552256, 54968374656,
  54458145280, 53942864128, 53422531200, 52897146496, 52366710016, 51831221760, 51290681728, 50745089920, 50194446336, 49638750976,
  49078003840, 48512204928, 47941354240, 47365451776, 46784497536, 46198491520, 45607433728, 45011324160, 44410162816, 43803949696,
  43192684800, 42576368128, 41954999680, 41328579456, 40697107456, 40060583680, 39419008128, 38772380800, 38120701696, 37463970816,
  36802188160, 36135353728, 35463467520, 34786529536, 34104539776, 33417498240, 32725404928, 32028259840, 31326062976, 30618814336,
  29906513920, 29189161728, 28466757760, 27739302016, 27006794496, 26269235200, 25526624128, 24778961280, 24026246656, 23268480256,
  22505662080, 21737792128, 20964870400, 20186896896, 19403871616, 18615794560, 17822665728, 17024485120, 16221252736, 15412968576,
  14599632640, 13781244928, 12957805440, 12129314176, 11295771136, 10457176320, 9613529728, 8764831360, 7911081216, 7052279296,
  6188425600, 5319520128, 4445562880, 3566553856, 2682493056, 1793380480, 899216128, 0]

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
[0, 129617127, 258513100, 386688070, 514142192, 640875627, 766888541, 892181104, 1016753490, 1140605878,
  1263738449, 1386151392, 1507844910, 1628819205, 1749074483, 1868610949, 1987428809, 2105528269, 2222909535, 2339572813,
  2455518312, 2570746240, 2685256803, 2799050204, 2912126644, 3024486321, 3136129429, 3247056160, 3357266702, 3466761237,
  3575539943, 3683602994, 3790950558, 3897582797, 4003499867, 4108701918, 4213189096, 4316961540, 4420019382, 4522362744,
  4623991739, 4724906471, 4825107036, 4924593518, 5023365992, 5121424521, 5218769156, 5315399937, 5411316892, 5506520035,
  5601009367, 5694784876, 5787846537, 5880194306, 5971828126, 6062747922, 6152953603, 6242445060, 6331222166, 6419284776,
  6506632723, 6593265821, 6679183863, 6764386620, 6848873841, 6932645250, 7015700546, 7098039405, 7179661474, 7260566373,
  7340753695, 7420223001, 7498973824, 7577005663, 7654317984, 7730910218, 7806781759, 7881931963, 7956360144, 8030065576,
  8103047487, 8175305061, 8246837432, 8317643683, 8387722843, 8457073884, 8525695716, 8593587186, 8660747071, 8727174076,
  8792866826, 8857823861, 8922043631, 8985524484, 9048264659, 9110262275, 9171515315, 9232021609, 9291778813, 9350784372,
  9409040410, 9466549094, 9523312472, 9579332430, 9634610902, 9689149783, 9742951652, 9796017727, 9848349835, 9899949765,
  9950819269, 10000960062, 10050373821, 10099062187, 10147026762, 10194269065, 10240790625, 10286592932, 10331677438, 10376045558,
  10419698669, 10462638062, 10504865038, 10546380859, 10587186749, 10627283894, 10666673391, 10705356348, 10743333835, 10780606881,
  10817176476, 10853043571, 10888209076, 10922673862, 10956438705, 10989504395, 11021871681, 11053541270, 11084513828, 11114789979,
  11144370979, 11173258602, 11201453213, 11228955247, 11255764981, 11281882646, 11307308548, 11332042828, 11356085581, 11379437588,
  11402098844, 11424069297, 11445348847, 11465937346, 11485834596, 11505040349, 11523554439, 11541376514, 11558506172, 11574942956,
  11590686495, 11605736222, 11620091515, 11633751840, 11646716458, 11658985016, 11670556803, 11681430895, 11691606306, 11701081987,
  11709856824, 11717929797, 11725299655, 11731965079, 11737924678, 11743176988, 11747720644, 11751554030, 11754675451, 11757083130,
  11758775472, 11759750671, 11760006430, 11759540783, 11758351575, 11756436382, 11753792997, 11750418768, 11746311337, 11741467789,
  11735885397, 11729561232, 11722492229, 11714675222, 11706106885, 11696783720, 11686702110, 11675858286, 11664248318, 11651868125,
  11638713407, 11624779868, 11610062818, 11594557359, 11578258372, 11561160503, 11543258146, 11524545430, 11505016196, 11484663983,
  11463481999, 11441463186, 11418599987, 11394884429, 11370308084, 11344862022, 11318536764, 11291322221, 11263207624, 11234181476,
  11204231359, 11173343867, 11141504449, 11108697208, 11074904659, 11040107359, 11004283465, 10967408067, 10929451467, 10891019219,
  10852119245, 10812738166, 10772856997, 10732483681, 10691615336, 10650342658, 10608491346, 10566141686, 10523290667, 10479935235,
  10436072296, 10391698711, 10346811299, 10301406833, 10255476139, 10209021803, 10162040458, 10114528686, 10066483021, 10017899942,
  9968769688, 9919094831, 9868871689, 9818096537, 9766765567, 9714868457, 9662407766, 9609379530, 9555779693, 9501604147,
  9446848717, 9391509160, 9335581159, 9279053400, 9221928356, 9164201490, 9105868182, 9046923732, 8987363359, 8927269969,
  8866711940, 8805507933, 8743667561, 8681170545, 8618011385, 8554199868, 8489714906, 8424550705, 8358796383, 8292350746,
  8225207614, 8157360711, 8088803600, 8019529725, 7949532408, 7878821947, 7807374180, 7735181985, 7662238046, 7588552917,
  7514100919, 7438874261, 7362883652, 7286102154, 7208578960, 7130267211, 7051138652, 6971184277, 6890394808, 6808760749,
  6726293210, 6642961279, 6558754676, 6473662859, 6387674949, 6300802257, 6213010768, 6124288627, 6034623645, 5944037564,
  5852501234, 5759949272, 5666422226, 5571893624, 5476326350, 5379746265, 5282093208, 5183402603, 5083600054, 4982706763,
  4880693938, 4777540756, 4673231308, 4567741320, 4461045315, 4353124395, 4243954926, 4133512409, 4021773118, 3908704744,
  3794303249, 3678513303, 3561303078, 3442639014, 3322485378, 3200803975, 3077555026, 2952694975, 2826178397, 2697955953,
  2567986197, 2436197265, 2302527358, 2166909449, 2029270015, 1889528367, 1747596079, 1603374591, 1456758341, 1307616235,
  1155807309, 1001169459, 843513101, 682615713, 518205635, 349951088, 177431607, 0]

private def eVec130 : List Nat :=
[0, 15172793, 30236266, 45189923, 60033283, 74765877, 89387254, 103896972, 118294605, 132579739,
  146751973, 160810920, 174756204, 188587463, 202304347, 215906516, 229393646, 242765421, 256021538, 269161707,
  282185647, 295093089, 307883776, 320557461, 333113906, 345552888, 357874189, 370077606, 382162944, 394130016,
  405978649, 417708677, 429319944, 440812304, 452185619, 463439762, 474574612, 485590062, 496486008, 507262358,
  517919028, 528455942, 538873033, 549170240, 559347513, 569404808, 579342089, 589159327, 598856503, 608433602,
  617890619, 627227556, 636444420, 645541227, 654518000, 663374766, 672111562, 680728430, 689225418, 697602582,
  705859983, 713997688, 722015770, 729914309, 737693390, 745353104, 752893548, 760314824, 767617039, 774800307,
  781864747, 788810481, 795637639, 802346355, 808936766, 815409018, 821763257, 827999639, 834118319, 840119461,
  846003231, 851769800, 857419344, 862952043, 868368081, 873667645, 878850927, 883918124, 888869434, 893705063,
  898425216, 903030106, 907519945, 911894954, 916155352, 920301366, 924333222, 928251153, 932055394, 935746181,
  939324389, 942790882, 946146520, 949392157, 952528637, 955556801, 958477482, 961291507, 963999696, 966602863,
  969101817, 971497358, 973790283, 975981380, 978071433, 980061219, 981951510, 983743070, 985436660, 987033032,
  988532936, 989937112, 991246297, 992461222, 993582612, 994611187, 995547660, 996392739, 997147129, 997811526,
  998386623, 998873107, 999271659, 999582955, 999807668, 999946463, 1000000000, 999968936, 999853922, 999655602,
  999374619, 999011608, 998567200, 998042020, 997436691, 996751829, 995988046, 995145948, 994226139, 993229215,
  992155771, 991006394, 989781669, 988482176, 987108490, 985661180, 984140815, 982547955, 980883158, 979146978,
  977339963, 975462660, 973515607, 971499342, 969414398, 967261302, 965040579, 962752749, 960398328, 957977829,
  955491759, 952940624, 950324923, 947645153, 944901807, 942095375, 939226341, 936295187, 933302391, 930248427,
  927133766, 923958874, 920724214, 917430247, 914077429, 910666213, 907197047, 903670377, 900086646, 896446293,
  892749753, 888997458, 885189838, 881327318, 877410319, 873439262, 869414563, 865336633, 861205882, 857022716,
  852787540, 848500752, 844162750, 839773927, 835334676, 830845383, 826306433, 821718209, 817081090, 812395451,
  807661666, 802880105, 798051136, 793175124, 788252430, 783283413, 778268430, 773207834, 768101976, 762951205,
  757755865, 752516301, 747232851, 741905853, 736535643, 731122553, 725666912, 720169048, 714629287, 709089526,
  703549765, 698010004, 692470243, 686930482, 681390721, 675850960, 670311199, 664771438, 659231677, 653691916,
  648152154, 642612392, 637072630, 631532868, 625993106, 620453344, 614913582, 609373820, 603834058, 598294296,
  592754534, 587214772, 581675010, 576135248, 570595486, 565055724, 559515962, 553976200, 548436438, 542896676,
  537356914, 531817152, 526277390, 520737628, 515197866, 509658104, 504118342, 498578580, 493038818, 487499056,
  481959294, 476419532, 470879770, 465340008, 459800246, 454260484, 448720722, 443180960, 437641198, 432101436,
  426561674, 421021912, 415482150, 409942388, 404402626, 398862864, 393323102, 387783340, 382243578, 376703816,
  371164054, 365624292, 360084530, 354544768, 349005006, 343465244, 337925482, 332385720, 326845958, 321306196,
  315766434, 310226672, 304686910, 299147148, 293607386, 288067624, 282527862, 276988100, 271448338, 265908576,
  260368814, 254829052, 249289290, 243749528, 238209766, 232670004, 227130242, 221590480, 216050718, 210510956,
  204971194, 199431432, 193891670, 188351908, 182812146, 177272384, 171732622, 166192860, 160653098, 155113336,
  149573574, 144033812, 138494050, 132954288, 127414526, 121874764, 116335002, 110795240, 105255478, 99715716,
  94175954, 88636192, 83096430, 77556668, 72016906, 66477144, 60937382, 55397620, 49857858, 44318096,
  38778334, 33238572, 27698810, 22159048, 16619286, 11079524, 5539762, 0]

private def u130 : List Nat :=
[0, 129617128, 258513101, 386688071, 514142193, 640875628, 766888542, 892181105, 1016753491, 1140605879,
  1263738450, 1386151393, 1507844911, 1628819206, 1749074484, 1868610950, 1987428810, 2105528270, 2222909536, 2339572814,
  2455518313, 2570746241, 2685256804, 2799050205, 2912126645, 3024486322, 3136129430, 3247056161, 3357266703, 3466761238,
  3575539944, 3683602995, 3790950559, 3897582798, 4003499868, 4108701919, 4213189097, 4316961541, 4420019383, 4522362745,
  4623991740, 4724906472, 4825107037, 4924593519, 5023365993, 5121424522, 5218769157, 5315399938, 5411316893, 5506520036,
  5601009368, 5694784877, 5787846538, 5880194307, 5971828127, 6062747923, 6152953604, 6242445061, 6331222167, 6419284777,
  6506632724, 6593265822, 6679183864, 6764386621, 6848873842, 6932645251, 7015700547, 7098039406, 7179661475, 7260566374,
  7340753696, 7420223002, 7498973825, 7577005664, 7654317985, 7730910219, 7806781760, 7881931964, 7956360145, 8030065577,
  8103047488, 8175305062, 8246837433, 8317643684, 8387722844, 8457073885, 8525695717, 8593587187, 8660747072, 8727174077,
  8792866827, 8857823862, 8922043632, 8985524485, 9048264660, 9110262276, 9171515316, 9232021610, 9291778814, 9350784373,
  9409040411, 9466549095, 9523312473, 9579332431, 9634610903, 9689149784, 9742951653, 9796017728, 9848349836, 9899949766,
  9950819270, 10000960063, 10050373822, 10099062188, 10147026763, 10194269066, 10240790626, 10286592933, 10331677439, 10376045559,
  10419698670, 10462638063, 10504865039, 10546380860, 10587186750, 10627283895, 10666673392, 10705356349, 10743333836, 10780606882,
  10817176477, 10853043572, 10888209077, 10922673863, 10956438706, 10989504396, 11021871682, 11053541271, 11084513829, 11114789980,
  11144370980, 11173258603, 11201453214, 11228955248, 11255764982, 11281882647, 11307308549, 11332042829, 11356085582, 11379437589,
  11402098845, 11424069298, 11445348848, 11465937347, 11485834597, 11505040350, 11523554440, 11541376515, 11558506173, 11574942957,
  11590686496, 11605736223, 11620091516, 11633751841, 11646716459, 11658985017, 11670556804, 11681430896, 11691606307, 11701081988,
  11709856825, 11717929798, 11725299656, 11731965080, 11737924679, 11743176989, 11747720645, 11751554031, 11754675452, 11757083131,
  11758775473, 11759750672, 11760006431, 11759540784, 11758351576, 11756436383, 11753792998, 11750418769, 11746311338, 11741467790,
  11735885398, 11729561233, 11722492230, 11714675223, 11706106886, 11696783721, 11686702111, 11675858287, 11664248319, 11651868126,
  11638713408, 11624779869, 11610062819, 11594557360, 11578258373, 11561160504, 11543258147, 11524545431, 11505016197, 11484663984,
  11463482000, 11441463187, 11418599988, 11394884430, 11370308085, 11344862023, 11318536765, 11291322222, 11263207625, 11234181477,
  11204231360, 11173343868, 11141504450, 11108697209, 11074904660, 11040107360, 11004283466, 10967408068, 10929451468, 10891019220,
  10852119246, 10812738167, 10772856998, 10732483682, 10691615337, 10650342659, 10608491347, 10566141687, 10523290668, 10479935236,
  10436072297, 10391698712, 10346811300, 10301406834, 10255476140, 10209021804, 10162040459, 10114528687, 10066483022, 10017899943,
  9968769689, 9919094832, 9868871690, 9818096538, 9766765568, 9714868458, 9662407767, 9609379531, 9555779694, 9501604148,
  9446848718, 9391509161, 9335581160, 9279053401, 9221928357, 9164201491, 9105868183, 9046923733, 8987363360, 8927269970,
  8866711941, 8805507934, 8743667562, 8681170546, 8618011386, 8554199869, 8489714907, 8424550706, 8358796384, 8292350747,
  8225207615, 8157360712, 8088803601, 8019529726, 7949532409, 7878821948, 7807374181, 7735181986, 7662238047, 7588552918,
  7514100920, 7438874262, 7362883653, 7286102155, 7208578961, 7130267212, 7051138653, 6971184278, 6890394809, 6808760750,
  6726293211, 6642961280, 6558754677, 6473662860, 6387674950, 6300802258, 6213010769, 6124288628, 6034623646, 5944037565,
  5852501235, 5759949273, 5666422227, 5571893625, 5476326351, 5379746266, 5282093209, 5183402604, 5083600055, 4982706764,
  4880693939, 4777540757, 4673231309, 4567741321, 4461045316, 4353124396, 4243954927, 4133512410, 4021773119, 3908704745,
  3794303250, 3678513304, 3561303079, 3442639015, 3322485379, 3200803976, 3077555027, 2952694976, 2826178398, 2697955954,
  2567986198, 2436197266, 2302527359, 2166909450, 2029270016, 1889528368, 1747596080, 1603374592, 1456758342, 1307616236,
  1155807310, 1001169460, 843513102, 682615714, 518205636, 349951089, 177431608, 0]

private def c172_out : List Nat :=
[0, 107863442, 215123668, 321779776, 427830821, 533275812, 638113709, 742343419, 845963792, 948973616,
  1051371611, 1153156423, 1254326615, 1354880658, 1454816916, 1554133624, 1652832149, 1750913841, 1848380031, 1945232033,
  2041471501, 2137100238, 2232119487, 2326530473, 2420334380, 2513532398, 2606125700, 2698115440, 2789502756, 2880288741,
  2970474498, 3060061110, 3149049643, 3237441145, 3325236620, 3412437028, 3499043364, 3585056659, 3670477818, 3755307700,
  3839547257, 3923197394, 4006259025, 4088733186, 4170620699, 4251922340, 4332638893, 4412771182, 4492319956, 4571285944,
  4649669857, 4727472388, 4804694211, 4881336010, 4957398452, 5032882154, 5107787713, 5182115739, 5255866823, 5329041597,
  5401640614, 5473664311, 5545113169, 5615987651, 5686288743, 5756016413, 5825171095, 5893753204, 5961763133, 6029201257,
  6096067929, 6162363482, 6228088228, 6293242424, 6357826340, 6421840226, 6485284310, 6548158798, 6610463876, 6672199670,
  6733366321, 6793963948, 6853992648, 6913452495, 6972343502, 7030665697, 7088419085, 7145603647, 7202219340, 7258266098,
  7313743831, 7368652422, 7422991691, 7476761473, 7529961577, 7582591787, 7634651860, 7686141527, 7737061003, 7787410898,
  7837190766, 7886400218, 7935038749, 7983105827, 8030600978, 8077523608, 8123873094, 8169649335, 8214851640, 8259479288,
  8303531525, 8347007565, 8389906586, 8432227734, 8473970219, 8515133116, 8555715462, 8595716258, 8635134573, 8673969331,
  8712219417, 8749883785, 8786961239, 8823450874, 8859351520, 8894661848, 8929380485, 8963506011, 8997036960, 9029971939,
  9062309383, 9094047676, 9125185151, 9155720086, 9185650835, 9214975565, 9243692383, 9271799337, 9299294612, 9326176235,
  9352441863, 9378089403, 9403116620, 9427521077, 9451300499, 9474452277, 9496974021, 9518862923, 9540116314, 9560731374,
  9580705177, 9600034723, 9618716886, 9636748410, 9654125950, 9670846041, 9686905096, 9702299410, 9717025112, 9731078330,
  9744454892, 9757150465, 9769160546, 9780480449, 9791105294, 9801029997, 9810249249, 9818757509, 9826548980, 9833617656,
  9839957148, 9845560744, 9850421380, 9854531605, 9857883540, 9860468837, 9862278621, 9863303453, 9863533183, 9862956899,
  9861562803, 9859338059, 9856268603, 9852338862, 9847531402, 9841826405, 9835200031, 9828189292, 9820792483, 9813007873,
  9804833722, 9796329869, 9787523560, 9778320374, 9768718508, 9758711873, 9748302894, 9737489712, 9726270447, 9714643198,
  9702601658, 9690148278, 9677281097, 9663998134, 9650297387, 9636172310, 9621616274, 9606636321, 9591239578, 9575405434,
  9559127030, 9542420913, 9525280192, 9507707406, 9489724245, 9471294932, 9452412324, 9433078913, 9413302126, 9393069758,
  9372379380, 9351228522, 9329614707, 9307535415, 9284993201, 9261985516, 9238504606, 9214547815, 9190117730, 9165211664,
  9139837536, 9113981965, 9087625963, 9060777470, 9033433601, 9005685050, 8977357513, 8948531273, 8919203316, 8889370585,
  8859029982, 8828178367, 8796812554, 8764929313, 8732519467, 8699585599, 8666124338, 8632132263, 8597605904, 8562541737,
  8526929997, 8490773252, 8454067817, 8416809963, 8378995877, 8340615234, 8301670589, 8262157973, 8222073327, 8181412538,
  8140171426, 8098345743, 8055931169, 8012916385, 7969303859, 7925089048, 7880267328, 7834833994, 7788784259, 7742201025,
  7695152663, 7647457830, 7599126132, 7550137285, 7500485782, 7450181404, 7399203057, 7347544941, 7295296166, 7242355532,
  7188716853, 7134373844, 7079320061, 7023548941, 6967053799, 6909844924, 6851898146, 6793206335, 6733762166, 6673576184,
  6612622701, 6550893917, 6488400531, 6425115595, 6361088291, 6296271750, 6230637705, 6164177140, 6096880765, 6028739071,
  5959763156, 5889922096, 5819205596, 5747603101, 5675103717, 5601718740, 5527414140, 5452178045, 5375998250, 5298896478,
  5220843562, 5141774100, 5061728620, 4980680628, 4898592988, 4815491537, 4731316091, 4646102049, 4559774989, 4472356085,
  4383816516, 4294135429, 4203296882, 4111276567, 4018048970, 3923595157, 3827891452, 3730913312, 3632636966, 3533030055,
  3432088489, 3329756880, 3226003338, 3120794239, 3014093777, 2905863680, 2796064083, 2684651338, 2571579917, 2456800368,
  2340271119, 2221920166, 2101685553, 1979500072, 1855289997, 1728974402, 1600464586, 1469661663, 1336459681, 1200727068,
  1062322263, 921082395, 776816856, 629301692, 478263094, 323365703, 164181890, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 357 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 227 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 65298252 65804440 1000000 tailC_130_1024 227 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 130291611987 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    130291611987 * 506188 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 357, (runPrimalTours 357 130 1024 40 (gsInitList180 357)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 357) (b := 130) (epsP := 1024) (s_sub_b := 227) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 65298252) (bp := 65804440) (p := 506188) (q := 1000000)
    (D := 1000000000) (A := 130291611987) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 357 172 44000 13 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 185) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 357 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 357 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 107863437 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 357 W14_D_FIN W14_EPS_172 (runCone 357 w14OuterCone c172_out) = 107863437 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 107863437 D24 (24892862 * 24892862) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 357 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 357 357 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 357 357 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 357, (gsSchedUQ24_180 357 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 357 w14OuterStages = (runPrimalTours 357 172 W14_EPS_172 13 (runPrimalTours 357 130 W14_EPS_PRE 40 (gsInitList180 357))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 357 w14OuterStages = (runPrimalTours 357 172 44000 13 (runPrimalTours 357 130 1024 40 (gsInitList180 357))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 13 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 357 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 357) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 357) (le_refl 357)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 357) (le_refl 357)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 107863437 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 357 W14_D_FIN W14_EPS_172
            (runCone 357 w14OuterCone (gsSchedUQ24_180 357 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 357 W14_D_FIN W14_EPS_172 (runCone 357 w14OuterCone c172_out) := hmono_n
      _ = 107863437 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((107863437 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((24892862 * 24892862 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
