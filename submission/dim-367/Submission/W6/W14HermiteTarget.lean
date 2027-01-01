import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 367` Hermite Multiplier (`gamma = 27189870 / 1000000 = 27.189870`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x14` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `110825020` (`gamma_exact = 27.189829 <= 27.189870`).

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
def W14_GAMMA_NUM : Nat := 27189870
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 14 W14_EPS_172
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
[0, 924475008, 1843898240, 2758269696, 3667589376, 4571857280, 5471073408, 6365237760, 7254350336, 8138411136,
  9017420160, 9891377408, 10760282880, 11624136576, 12482938496, 13336688640, 14185387008, 15029033600, 15867628416, 16701171456,
  17529662720, 18353102208, 19171489920, 19984825856, 20793110016, 21596342400, 22394523008, 23187651840, 23975728896, 24758754176,
  25536727680, 26309649408, 27077519360, 27840337536, 28598103936, 29350818560, 30098481408, 30841092480, 31578651776, 32311159296,
  33038615040, 33761019008, 34478371200, 35190671616, 35897920256, 36600117120, 37297262208, 37989355520, 38676397056, 39358386816,
  40035324800, 40707211008, 41374045440, 42035828096, 42692558976, 43344238080, 43990865408, 44632440960, 45268964736, 45900436736,
  46526856960, 47148225408, 47764542080, 48375806976, 48982020096, 49583181440, 50179291008, 50770348800, 51356354816, 51937309056,
  52513211520, 53084062208, 53649861120, 54210608256, 54766303616, 55316947200, 55862539008, 56403079040, 56938567296, 57469003776,
  57994388480, 58514721408, 59030002560, 59540231936, 60045409536, 60545535360, 61040609408, 61530631680, 62015602176, 62495520896,
  62970387840, 63440203008, 63904966400, 64364678016, 64819337856, 65268945920, 65713502208, 66153006720, 66587459456, 67016860416,
  67441209600, 67860507008, 68274752640, 68683946496, 69088088576, 69487178880, 69881217408, 70270204160, 70654139136, 71033022336,
  71406853760, 71775633408, 72139361280, 72498037376, 72851661696, 73200234240, 73543755008, 73882224000, 74215641216, 74544006656,
  74867320320, 75185582208, 75498792320, 75806950656, 76110057216, 76408112000, 76701115008, 76989066240, 77271965696, 77549813376,
  77822609280, 78090353408, 78353045760, 78610686336, 78863275136, 79110812160, 79353297408, 79590730880, 79823112576, 80050442496,
  80272720640, 80489947008, 80702121600, 80909244416, 81111315456, 81308334720, 81500302208, 81687217920, 81869081856, 82045894016,
  82217654400, 82384363008, 82546019840, 82702624896, 82854178176, 83000679680, 83142129408, 83278527360, 83409873536, 83536167936,
  83657410560, 83773601408, 83884740480, 83990827776, 84091863296, 84187847040, 84278779008, 84364659200, 84445487616, 84521264256,
  84591989120, 84657662208, 84718283520, 84773853056, 84824370816, 84869836800, 84910251008, 84945613440, 84975924096, 85001182976,
  85021390080, 85036545408, 85046648960, 85051700736, 85051700736, 85046648960, 85036545408, 85021390080, 85001182976, 84975924096,
  84945613440, 84910251008, 84869836800, 84824370816, 84773853056, 84718283520, 84657662208, 84591989120, 84521264256, 84445487616,
  84364659200, 84278779008, 84187847040, 84091863296, 83990827776, 83884740480, 83773601408, 83657410560, 83536167936, 83409873536,
  83278527360, 83142129408, 83000679680, 82854178176, 82702624896, 82546019840, 82384363008, 82217654400, 82045894016, 81869081856,
  81687217920, 81500302208, 81308334720, 81111315456, 80909244416, 80702121600, 80489947008, 80272720640, 80050442496, 79823112576,
  79590730880, 79353297408, 79110812160, 78863275136, 78610686336, 78353045760, 78090353408, 77822609280, 77549813376, 77271965696,
  76989066240, 76701115008, 76408112000, 76110057216, 75806950656, 75498792320, 75185582208, 74867320320, 74544006656, 74215641216,
  73882224000, 73543755008, 73200234240, 72851661696, 72498037376, 72139361280, 71775633408, 71406853760, 71033022336, 70654139136,
  70270204160, 69881217408, 69487178880, 69088088576, 68683946496, 68274752640, 67860507008, 67441209600, 67016860416, 66587459456,
  66153006720, 65713502208, 65268945920, 64819337856, 64364678016, 63904966400, 63440203008, 62970387840, 62495520896, 62015602176,
  61530631680, 61040609408, 60545535360, 60045409536, 59540231936, 59030002560, 58514721408, 57994388480, 57469003776, 56938567296,
  56403079040, 55862539008, 55316947200, 54766303616, 54210608256, 53649861120, 53084062208, 52513211520, 51937309056, 51356354816,
  50770348800, 50179291008, 49583181440, 48982020096, 48375806976, 47764542080, 47148225408, 46526856960, 45900436736, 45268964736,
  44632440960, 43990865408, 43344238080, 42692558976, 42035828096, 41374045440, 40707211008, 40035324800, 39358386816, 38676397056,
  37989355520, 37297262208, 36600117120, 35897920256, 35190671616, 34478371200, 33761019008, 33038615040, 32311159296, 31578651776,
  30841092480, 30098481408, 29350818560, 28598103936, 27840337536, 27077519360, 26309649408, 25536727680, 24758754176, 23975728896,
  23187651840, 22394523008, 21596342400, 20793110016, 19984825856, 19171489920, 18353102208, 17529662720, 16701171456, 15867628416,
  15029033600, 14185387008, 13336688640, 12482938496, 11624136576, 10760282880, 9891377408, 9017420160, 8138411136, 7254350336,
  6365237760, 5471073408, 4571857280, 3667589376, 2758269696, 1843898240, 924475008, 0]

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
[0, 133195522, 265668767, 397419810, 528448736, 658755639, 788340621, 917203792, 1045345270, 1172765179,
  1299463651, 1425440824, 1550696843, 1675231858, 1799046026, 1922139507, 2044512467, 2166165076, 2287097508, 2407309942,
  2526802558, 2645575547, 2763629110, 2880963451, 2997578775, 3113475287, 3228653193, 3343112699, 3456854011, 3569877335,
  3682182880, 3793770854, 3904641462, 4014794909, 4124231395, 4232951118, 4340954272, 4448241049, 4554811637, 4660666218,
  4765804970, 4870228067, 4973935677, 5076927962, 5179205078, 5280767175, 5381614399, 5481746889, 5581164777, 5679868184,
  5777857225, 5875132003, 5971692613, 6067539141, 6162671661, 6257090236, 6350794917, 6443785744, 6536062745, 6627625934,
  6718475312, 6808610867, 6898032573, 6986740388, 7074734253, 7162014095, 7248579822, 7334431325, 7419568477, 7503991132,
  7587699125, 7670692269, 7752970357, 7834533160, 7915380426, 7995511880, 8074927222, 8153626127, 8231608242, 8308873187,
  8385420555, 8461249907, 8536360775, 8610752660, 8684425027, 8757377307, 8829608894, 8901119143, 8971907370, 9041972848,
  9111314805, 9179932425, 9247824842, 9314991139, 9381430345, 9447141432, 9512123310, 9576374826, 9639894757, 9702681808,
  9764734604, 9826051685, 9886631501, 9946472400, 10005572621, 10063930283, 10121543368, 10178409708, 10234526958, 10289892563,
  10344508647, 10398377377, 10451500801, 10503880805, 10555519322, 10606418249, 10656580164, 10706006285, 10754698439, 10802658415,
  10849887965, 10896388804, 10942162609, 10987211021, 11031535642, 11075137991, 11118019597, 11160181950, 11201626502, 11242354668,
  11282367825, 11321667264, 11360254285, 11398130152, 11435296088, 11471753279, 11507502822, 11542545825, 11576883357, 11610516448,
  11643446089, 11675673229, 11707198780, 11738023612, 11768148501, 11797574237, 11826301569, 11854331204, 11881663808, 11908300005,
  11934241051, 11959488720, 11984043377, 12007905457, 12031075236, 12053552947, 12075338895, 12096433221, 12116836020, 12136548072,
  12155569373, 12173899871, 12191539467, 12208488011, 12224745306, 12240311105, 12255185241, 12269367362, 12282857066, 12295653896,
  12307757480, 12319167253, 12329882592, 12339902962, 12349227626, 12357856230, 12365788062, 12373022199, 12379557656, 12385393383,
  12390528266, 12394961285, 12398691189, 12401716659, 12404036304, 12405648660, 12406552362, 12406745794, 12406227260, 12404994985,
  12403047373, 12400382617, 12396998422, 12392892821, 12388063658, 12382508510, 12376225171, 12369210988, 12361463602, 12352980100,
  12343757754, 12333793635, 12323084678, 12311627717, 12299419426, 12286456306, 12272734742, 12258250964, 12243001042, 12226980894,
  12210186222, 12192612729, 12174255725, 12155110312, 12135171371, 12114433548, 12092891236, 12070538566, 12047369378, 12023377210,
  11998555271, 11972896503, 11946393350, 11919037838, 11890821538, 11861735522, 11831770309, 11800915812, 11769161261, 11736495159,
  11702905088, 11668377642, 11632898270, 11596451075, 11559018571, 11520581317, 11481117469, 11440602116, 11399005562, 11356933359,
  11314393431, 11271372397, 11227851274, 11183838003, 11139329704, 11094417071, 11048925805, 11002936191, 10956445218, 10909449832,
  10861946939, 10813933400, 10765406034, 10716361614, 10666790965, 10616696675, 10566075376, 10514923650, 10463238030, 10411014997,
  10358244788, 10304929976, 10251066880, 10196651774, 10141680850, 10086143786, 10030043141, 9973374951, 9916135160, 9858319660,
  9799924276, 9740944764, 9681376809, 9621209096, 9560444098, 9499077277, 9437104015, 9374519611, 9311319283, 9247585939,
  9183387956, 9118543995, 9053063669, 8986926699, 8920127585, 8852676114, 8784551198, 8715747043, 8646352766, 8576267175,
  8505484089, 8433997232, 8361800167, 8288886338, 8215249067, 8140898652, 8065810931, 7989978782, 7913394888, 7836069805,
  7757977853, 7679111241, 7599480678, 7519059226, 7437896078, 7355944375, 7273175861, 7189581531, 7105152108, 7019878095,
  6933770602, 6846798717, 6758952160, 6670220389, 6580592525, 6490079878, 6398648435, 6306286340, 6212981404, 6118755369,
  6023579084, 5927387167, 5830220167, 5732051610, 5632844382, 5532624342, 5431331330, 5329000771, 5225558268, 5121025023,
  5015372244, 4908579108, 4800629706, 4691499764, 4581163804, 4469602930, 4356793507, 4242711035, 4127331790, 4010623462,
  3892582013, 3773152113, 3652301933, 3529997915, 3406204325, 3280882968, 3153994064, 3025494059, 2895337526, 2763475128,
  2629865417, 2494436531, 2357126670, 2217868806, 2076589418, 1933207816, 1787635574, 1639774131, 1489517927, 1336735867,
  1181286987, 1023009183, 861712871, 697175529, 529125497, 357230996, 181071561, 0]

private def eVec130 : List Nat :=
[0, 14561444, 29023558, 43385842, 57647812, 71808996, 85868935, 99827183, 113683308, 127436889,
  141087519, 154634803, 168078357, 181417809, 194652802, 207782987, 220808029, 233727602, 246541393, 259249100,
  271850432, 284345106, 296732855, 309013416, 321186543, 333251994, 345209542, 357058967, 368800059, 380432619,
  391956456, 403371390, 414677248, 425873867, 436961095, 447938786, 458806804, 469565021, 480213318, 490751585,
  501179718, 511497623, 521705214, 531802411, 541789144, 551665350, 561430972, 571085963, 580630280, 590063890,
  599386766, 608598889, 617700244, 626690826, 635570635, 644339678, 652997969, 661545526, 669982375, 678308550,
  686524088, 694629032, 702623434, 710507348, 718280837, 725943967, 733496810, 740939445, 748271955, 755494429,
  762606959, 769609645, 776502591, 783285905, 789959700, 796524095, 802979212, 809325179, 815562128, 821690196,
  827709522, 833620252, 839422535, 845116525, 850702379, 856180257, 861550326, 866812755, 871967716, 877015387,
  881955946, 886789579, 891516472, 896136817, 900650807, 905058641, 909360517, 913556642, 917647221, 921632465,
  925512587, 929287804, 932958333, 936524397, 939986221, 943344032, 946598060, 949748537, 952795699, 955739783,
  958581583, 961321885, 963961470, 966501112, 968941581, 971283639, 973528044, 975675546, 977726891, 979682818,
  981544063, 983311352, 984985408, 986566950, 988056687, 989455328, 990763572, 991982114, 993111646, 994152851,
  995106408, 995972993, 996753274, 997447915, 998057575, 998582907, 999024560, 999383178, 999659400, 999853859,
  999967184, 1000000000, 999952925, 999826575, 999621559, 999338482, 998977945, 998540543, 998026868, 997437507,
  996773041, 996034048, 995221103, 994334773, 993375623, 992344213, 991241099, 990066833, 988821962, 987507029,
  986122573, 984669129, 983147227, 981557395, 979900154, 978176023, 976385517, 974529146, 972607418, 970620833,
  968569893, 966455091, 964276919, 962035864, 959732410, 957367037, 954940222, 952452437, 949904150, 947295828,
  944627932, 941900921, 939115248, 936271366, 933369723, 930410761, 927394923, 924322646, 921194364, 918010508,
  914771506, 911477781, 908129754, 904727843, 901272464, 897764026, 894202938, 890589606, 886924430, 883207811,
  879440143, 875621819, 871753229, 867834759, 863866794, 859849714, 855783896, 851669717, 847507546, 843297755,
  839040709, 834736771, 830386303, 825989663, 821547204, 817059281, 812526242, 807948435, 803326204, 798659891,
  793949834, 789196371, 784399835, 779560558, 774678868, 769755092, 764789553, 759782573, 754734470, 749645561,
  744516159, 739346577, 734137123, 728888103, 723599823, 718272584, 712906686, 707502426, 702060100, 696617774,
  691175448, 685733122, 680290796, 674848470, 669406144, 663963818, 658521492, 653079166, 647636840, 642194514,
  636752188, 631309862, 625867536, 620425210, 614982884, 609540558, 604098232, 598655906, 593213580, 587771254,
  582328928, 576886602, 571444276, 566001950, 560559624, 555117298, 549674972, 544232646, 538790320, 533347994,
  527905668, 522463342, 517021016, 511578690, 506136364, 500694038, 495251712, 489809386, 484367060, 478924734,
  473482408, 468040082, 462597756, 457155430, 451713104, 446270778, 440828452, 435386126, 429943800, 424501474,
  419059148, 413616822, 408174496, 402732170, 397289844, 391847518, 386405192, 380962866, 375520540, 370078214,
  364635888, 359193562, 353751236, 348308910, 342866584, 337424258, 331981932, 326539606, 321097280, 315654954,
  310212628, 304770302, 299327976, 293885650, 288443324, 283000998, 277558672, 272116346, 266674020, 261231694,
  255789368, 250347042, 244904715, 239462388, 234020061, 228577734, 223135407, 217693080, 212250753, 206808426,
  201366099, 195923772, 190481445, 185039118, 179596791, 174154464, 168712137, 163269810, 157827483, 152385156,
  146942829, 141500502, 136058175, 130615848, 125173521, 119731194, 114288867, 108846540, 103404213, 97961886,
  92519559, 87077232, 81634905, 76192578, 70750251, 65307924, 59865597, 54423270, 48980943, 43538616,
  38096289, 32653962, 27211635, 21769308, 16326981, 10884654, 5442327, 0]

private def u130 : List Nat :=
[0, 133195523, 265668768, 397419811, 528448737, 658755640, 788340622, 917203793, 1045345271, 1172765180,
  1299463652, 1425440825, 1550696844, 1675231859, 1799046027, 1922139508, 2044512468, 2166165077, 2287097509, 2407309943,
  2526802559, 2645575548, 2763629111, 2880963452, 2997578776, 3113475288, 3228653194, 3343112700, 3456854012, 3569877336,
  3682182881, 3793770855, 3904641463, 4014794910, 4124231396, 4232951119, 4340954273, 4448241050, 4554811638, 4660666219,
  4765804971, 4870228068, 4973935678, 5076927963, 5179205079, 5280767176, 5381614400, 5481746890, 5581164778, 5679868185,
  5777857226, 5875132004, 5971692614, 6067539142, 6162671662, 6257090237, 6350794918, 6443785745, 6536062746, 6627625935,
  6718475313, 6808610868, 6898032574, 6986740389, 7074734254, 7162014096, 7248579823, 7334431326, 7419568478, 7503991133,
  7587699126, 7670692270, 7752970358, 7834533161, 7915380427, 7995511881, 8074927223, 8153626128, 8231608243, 8308873188,
  8385420556, 8461249908, 8536360776, 8610752661, 8684425028, 8757377308, 8829608895, 8901119144, 8971907371, 9041972849,
  9111314806, 9179932426, 9247824843, 9314991140, 9381430346, 9447141433, 9512123311, 9576374827, 9639894758, 9702681809,
  9764734605, 9826051686, 9886631502, 9946472401, 10005572622, 10063930284, 10121543369, 10178409709, 10234526959, 10289892564,
  10344508648, 10398377378, 10451500802, 10503880806, 10555519323, 10606418250, 10656580165, 10706006286, 10754698440, 10802658416,
  10849887966, 10896388805, 10942162610, 10987211022, 11031535643, 11075137992, 11118019598, 11160181951, 11201626503, 11242354669,
  11282367826, 11321667265, 11360254286, 11398130153, 11435296089, 11471753280, 11507502823, 11542545826, 11576883358, 11610516449,
  11643446090, 11675673230, 11707198781, 11738023613, 11768148502, 11797574238, 11826301570, 11854331205, 11881663809, 11908300006,
  11934241052, 11959488721, 11984043378, 12007905458, 12031075237, 12053552948, 12075338896, 12096433222, 12116836021, 12136548073,
  12155569374, 12173899872, 12191539468, 12208488012, 12224745307, 12240311106, 12255185242, 12269367363, 12282857067, 12295653897,
  12307757481, 12319167254, 12329882593, 12339902963, 12349227627, 12357856231, 12365788063, 12373022200, 12379557657, 12385393384,
  12390528267, 12394961286, 12398691190, 12401716660, 12404036305, 12405648661, 12406552363, 12406745795, 12406227261, 12404994986,
  12403047374, 12400382618, 12396998423, 12392892822, 12388063659, 12382508511, 12376225172, 12369210989, 12361463603, 12352980101,
  12343757755, 12333793636, 12323084679, 12311627718, 12299419427, 12286456307, 12272734743, 12258250965, 12243001043, 12226980895,
  12210186223, 12192612730, 12174255726, 12155110313, 12135171372, 12114433549, 12092891237, 12070538567, 12047369379, 12023377211,
  11998555272, 11972896504, 11946393351, 11919037839, 11890821539, 11861735523, 11831770310, 11800915813, 11769161262, 11736495160,
  11702905089, 11668377643, 11632898271, 11596451076, 11559018572, 11520581318, 11481117470, 11440602117, 11399005563, 11356933360,
  11314393432, 11271372398, 11227851275, 11183838004, 11139329705, 11094417072, 11048925806, 11002936192, 10956445219, 10909449833,
  10861946940, 10813933401, 10765406035, 10716361615, 10666790966, 10616696676, 10566075377, 10514923651, 10463238031, 10411014998,
  10358244789, 10304929977, 10251066881, 10196651775, 10141680851, 10086143787, 10030043142, 9973374952, 9916135161, 9858319661,
  9799924277, 9740944765, 9681376810, 9621209097, 9560444099, 9499077278, 9437104016, 9374519612, 9311319284, 9247585940,
  9183387957, 9118543996, 9053063670, 8986926700, 8920127586, 8852676115, 8784551199, 8715747044, 8646352767, 8576267176,
  8505484090, 8433997233, 8361800168, 8288886339, 8215249068, 8140898653, 8065810932, 7989978783, 7913394889, 7836069806,
  7757977854, 7679111242, 7599480679, 7519059227, 7437896079, 7355944376, 7273175862, 7189581532, 7105152109, 7019878096,
  6933770603, 6846798718, 6758952161, 6670220390, 6580592526, 6490079879, 6398648436, 6306286341, 6212981405, 6118755370,
  6023579085, 5927387168, 5830220168, 5732051611, 5632844383, 5532624343, 5431331331, 5329000772, 5225558269, 5121025024,
  5015372245, 4908579109, 4800629707, 4691499765, 4581163805, 4469602931, 4356793508, 4242711036, 4127331791, 4010623463,
  3892582014, 3773152114, 3652301934, 3529997916, 3406204326, 3280882969, 3153994065, 3025494060, 2895337527, 2763475129,
  2629865418, 2494436532, 2357126671, 2217868807, 2076589419, 1933207817, 1787635575, 1639774132, 1489517928, 1336735868,
  1181286988, 1023009184, 861712872, 697175530, 529125498, 357230997, 181071562, 0]

private def c172_out : List Nat :=
[0, 110825024, 221053920, 330686112, 439720999, 548157952, 655996314, 763235397, 869874484, 975912823,
  1081349629, 1186184079, 1290415313, 1394042429, 1497064482, 1599480481, 1701289386, 1802490104, 1903081485, 2003062317,
  2102431320, 2201187140, 2299328340, 2396853391, 2493760657, 2590048373, 2685717906, 2780770606, 2875207804, 2969030814,
  3062241290, 3154841035, 3246831292, 3338213286, 3428988201, 3519157227, 3608721537, 3697682286, 3786040610, 3873797604,
  3960954369, 4047511989, 4133471530, 4218834040, 4303600524, 4387771941, 4471349286, 4554333590, 4636725757, 4718526648,
  4799737213, 4880358358, 4960390998, 5039836168, 5118694690, 5196967339, 5274654900, 5351758198, 5428277980, 5504214977,
  5579569899, 5654343439, 5728536271, 5802149079, 5875182530, 5947637240, 6019513808, 6090812843, 6161534936, 6231680719,
  6301250744, 6370245449, 6438665316, 6506510807, 6573782908, 6640481587, 6706607278, 6772160395, 6837141333, 6901550466,
  6965388147, 7028654709, 7091350464, 7153475669, 7215030594, 7276015489, 7336430582, 7396276079, 7455552166, 7514258969,
  7572396629, 7629965265, 7686964974, 7743395830, 7799257846, 7854551050, 7909275447, 7963431018, 8017017720, 8070035488,
  8122484230, 8174363830, 8225674108, 8276414899, 8326586012, 8376187231, 8425218313, 8473678989, 8521569474, 8568890378,
  8615641255, 8661821716, 8707431257, 8752469344, 8796935504, 8840829143, 8884149639, 8926896889, 8969070203, 9010668861,
  9051692108, 9092139157, 9132009188, 9171301346, 9210014841, 9248148747, 9285702102, 9322673908, 9359063232, 9394868999,
  9430090095, 9464725473, 9498773936, 9532234581, 9565106236, 9597387573, 9629077219, 9660173755, 9690675714, 9720581703,
  9749890156, 9778599459, 9806707943, 9834213887, 9861115646, 9887411385, 9913099212, 9938177175, 9962643460, 9986496092,
  10009732730, 10032351280, 10054349507, 10075724973, 10096475405, 10116598192, 10136090945, 10154950856, 10173175257, 10190761327,
  10207706140, 10224006695, 10239659867, 10254662401, 10269010951, 10282702051, 10295732115, 10308097439, 10319794151, 10330818379,
  10341165951, 10350832534, 10359813624, 10368104537, 10375700392, 10382596104, 10388786366, 10394265636, 10399028116, 10403067801,
  10406378302, 10408952907, 10410784553, 10411865788, 10412188733, 10411745040, 10410525834, 10408521676, 10405722416, 10402117142,
  10397694056, 10392440322, 10386341876, 10379383145, 10371546695, 10362812708, 10353157343, 10343117614, 10332691815, 10321878215,
  10310675074, 10299142231, 10287306932, 10275074756, 10262443900, 10249408275, 10235970306, 10222128134, 10207879879, 10193223640,
  10178153110, 10162670740, 10146774569, 10130462616, 10113732879, 10096578812, 10078993786, 10060984843, 10042559110, 10023695976,
  10004388582, 9984653475, 9964483764, 9943881988, 9922869836, 9901411533, 9879499935, 9857137534, 9834331757, 9811070399,
  9787351030, 9763171182, 9738528377, 9713420095, 9687848891, 9661812215, 9635302314, 9608316532, 9580857457, 9552922401,
  9524519283, 9495634722, 9466249730, 9436372247, 9405999388, 9375221847, 9343865320, 9312010090, 9279653142, 9246791421,
  9213421828, 9179541222, 9145146418, 9110234187, 9074795351, 9038832493, 9002342242, 8965321177, 8927765828, 8889672671,
  8851031941, 8811846206, 8772111781, 8731824937, 8690981861, 8649572228, 8607598593, 8565056987, 8521943351, 8478253572,
  8433983470, 8389128797, 8343685233, 8297641459, 8250999943, 8203756142, 8155905432, 8107443108, 8058364383, 8008752158,
  7958674806, 7907950983, 7856590295, 7804572457, 7751891964, 7698558596, 7644551259, 7589864152, 7534586387, 7478616763,
  7421949093, 7364577094, 7306494321, 7247694211, 7188170079, 7127932214, 7066956446, 7005235645, 6942762486, 6879547514,
  6815565041, 6750807267, 6685284891, 6618970965, 6551914671, 6484069140, 6415406105, 6345916550, 6275591185, 6204420501,
  6132415596, 6059545546, 5985800056, 5911168571, 5835640197, 5759226230, 5681892640, 5603627555, 5524418769, 5444288007,
  5363206101, 5281107648, 5198033177, 5113956195, 5028839565, 4942709124, 4855504688, 4767261656, 4677905606, 4587457712,
  4495889153, 4403179076, 4309311539, 4214262234, 4118005647, 4020522844, 3921790149, 3821783019, 3720477683, 3617841782,
  3513871225, 3408510626, 3301728094, 3193490005, 3083760553, 2972501466, 2859672878, 2745231143, 2629130731, 2511322192,
  2391763953, 2270384010, 2147120407, 2021905936, 1894666871, 1765322286, 1633783480, 1499951567, 1363720595, 1224958992,
  1083525196, 939256338, 791961808, 641417654, 487350066, 329423684, 167210880, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 367 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 237 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 67816074 68341780 1000000 tailC_130_1024 237 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 136596615198 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    136596615198 * 525706 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 367, (runPrimalTours 367 130 1024 40 (gsInitList180 367)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 367) (b := 130) (epsP := 1024) (s_sub_b := 237) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 67816074) (bp := 68341780) (p := 525706) (q := 1000000)
    (D := 1000000000) (A := 136596615198) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 367 172 44000 14 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 195) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 367 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 367 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 110825020 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 367 W14_D_FIN W14_EPS_172 (runCone 367 w14OuterCone c172_out) = 110825020 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 110825020 D24 (27189870 * 27189870) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 367 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 367 367 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 367 367 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 367, (gsSchedUQ24_180 367 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 367 w14OuterStages = (runPrimalTours 367 172 W14_EPS_172 14 (runPrimalTours 367 130 W14_EPS_PRE 40 (gsInitList180 367))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 367 w14OuterStages = (runPrimalTours 367 172 44000 14 (runPrimalTours 367 130 1024 40 (gsInitList180 367))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 367 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 367) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 367) (le_refl 367)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 367) (le_refl 367)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 110825020 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 367 W14_D_FIN W14_EPS_172
            (runCone 367 w14OuterCone (gsSchedUQ24_180 367 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 367 W14_D_FIN W14_EPS_172 (runCone 367 w14OuterCone c172_out) := hmono_n
      _ = 110825020 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((110825020 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((27189870 * 27189870 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
