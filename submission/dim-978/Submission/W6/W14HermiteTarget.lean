import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 978` Hermite Multiplier (`gamma = 58920716 / 10000 = 5892.071600`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x21 -> 171x6` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `291298200` (`gamma_exact = 5892.071233 <= 5892.071600`).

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
def W14_GAMMA_NUM : Nat := 58920716
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 21 W14_EPS_172
  , .primal 171 6 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨685, 172, W14_EPS_172⟩
  , ⟨514, 172, W14_EPS_172⟩
  , ⟨343, 172, W14_EPS_172⟩
  , ⟨172, 172, W14_EPS_172⟩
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
[0, 2467792576, 4930533376, 7388222400, 9840859648, 12288445120, 14730978816, 17168460736, 19600890880, 22028269248,
  24450595840, 26867870656, 29280093696, 31687264960, 34089384448, 36486452160, 38878468096, 41265432256, 43647344640, 46024205248,
  48396014080, 50762771136, 53124476416, 55481129920, 57832731648, 60179281600, 62520779776, 64857226176, 67188620800, 69514963648,
  71836254720, 74152494016, 76463681536, 78769817280, 81070901248, 83366933440, 85657913856, 87943842496, 90224719360, 92500544448,
  94771317760, 97037039296, 99297709056, 101553327040, 103803893248, 106049407680, 108289870336, 110525281216, 112755640320, 114980947648,
  117201203200, 119416406976, 121626558976, 123831659200, 126031707648, 128226704320, 130416649216, 132601542336, 134781383680, 136956173248,
  139125911040, 141290597056, 143450231296, 145604813760, 147754344448, 149898823360, 152038250496, 154172625856, 156301949440, 158426221248,
  160545441280, 162659609536, 164768726016, 166872790720, 168971803648, 171065764800, 173154674176, 175238531776, 177317337600, 179391091648,
  181459793920, 183523444416, 185582043136, 187635590080, 189684085248, 191727528640, 193765920256, 195799260096, 197827548160, 199850784448,
  201868968960, 203882101696, 205890182656, 207893211840, 209891189248, 211884114880, 213871988736, 215854810816, 217832581120, 219805299648,
  221772966400, 223735581376, 225693144576, 227645656000, 229593115648, 231535523520, 233472879616, 235405183936, 237332436480, 239254637248,
  241171786240, 243083883456, 244990928896, 246892922560, 248789864448, 250681754560, 252568592896, 254450379456, 256327114240, 258198797248,
  260065428480, 261927007936, 263783535616, 265635011520, 267481435648, 269322808000, 271159128576, 272990397376, 274816614400, 276637779648,
  278453893120, 280264954816, 282070964736, 283871922880, 285667829248, 287458683840, 289244486656, 291025237696, 292800936960, 294571584448,
  296337180160, 298097724096, 299853216256, 301603656640, 303349045248, 305089382080, 306824667136, 308554900416, 310280081920, 312000211648,
  313715289600, 315425315776, 317130290176, 318830212800, 320525083648, 322214902720, 323899670016, 325579385536, 327254049280, 328923661248,
  330588221440, 332247729856, 333902186496, 335551591360, 337195944448, 338835245760, 340469495296, 342098693056, 343722839040, 345341933248,
  346955975680, 348564966336, 350168905216, 351767792320, 353361627648, 354950411200, 356534142976, 358112822976, 359686451200, 361255027648,
  362818552320, 364377025216, 365930446336, 367478815680, 369022133248, 370560399040, 372093613056, 373621775296, 375144885760, 376662944448,
  378175951360, 379683906496, 381186809856, 382684661440, 384177461248, 385665209280, 387147905536, 388625550016, 390098142720, 391565683648,
  393028172800, 394485610176, 395937995776, 397385329600, 398827611648, 400264841920, 401697020416, 403124147136, 404546222080, 405963245248,
  407375216640, 408782136256, 410184004096, 411580820160, 412972584448, 414359296960, 415740957696, 417117566656, 418489123840, 419855629248,
  421217082880, 422573484736, 423924834816, 425271133120, 426612379648, 427948574400, 429279717376, 430605808576, 431926848000, 433242835648,
  434553771520, 435859655616, 437160487936, 438456268480, 439746997248, 441032674240, 442313299456, 443588872896, 444859394560, 446124864448,
  447385282560, 448640648896, 449890963456, 451136226240, 452376437248, 453611596480, 454841703936, 456066759616, 457286763520, 458501715648,
  459711616000, 460916464576, 462116261376, 463311006400, 464500699648, 465685341120, 466864930816, 468039468736, 469208954880, 470373389248,
  471532771840, 472687102656, 473836381696, 474980608960, 476119784448, 477253908160, 478382980096, 479507000256, 480625968640, 481739885248,
  482848750080, 483952563136, 485051324416, 486145033920, 487233691648, 488317297600, 489395851776, 490469354176, 491537804800, 492601203648,
  493659550720, 494712846016, 495761089536, 496804281280, 497842421248, 498875509440, 499903545856, 500926530496, 501944463360, 502957344448,
  503965173760, 504967951296, 505965677056, 506958351040, 507945973248, 508928543680, 509906062336, 510878529216, 511845944320, 512808307648,
  513765619200, 514717878976, 515665086976, 516607243200, 517544347648, 518476400320, 519403401216, 520325350336, 521242247680, 522154093248,
  523060887040, 523962629056, 524859319296, 525750957760, 526637544448, 527519079360, 528395562496, 529266993856, 530133373440, 530994701248,
  531850977280, 532702201536, 533548374016, 534389494720, 535225563648, 536056580800, 536882546176, 537703459776, 538519321600, 539330131648,
  540135889920, 540936596416, 541732251136, 542522854080, 543308405248, 544088904640, 544864352256, 545634748096, 546400092160, 547160384448,
  547915624960, 548665813696, 549410950656, 550151035840, 550886069248, 551616050880, 552340980736, 553060858816, 553775685120, 554485459648,
  555190182400, 555889853376, 556584472576, 557274040000, 557958555648, 558638019520, 559312431616, 559981791936, 560646100480, 561305357248,
  561959562240, 562608715456, 563252816896, 563891866560, 564525864448, 565154810560, 565778704896, 566397547456, 567011338240, 567620077248,
  568223764480, 568822399936, 569415983616, 570004515520, 570587995648, 571166424000, 571739800576, 572308125376, 572871398400, 573429619648,
  573982789120, 574530906816, 575073972736, 575611986880, 576144949248, 576672859840, 577195718656, 577713525696, 578226280960, 578733984448,
  579236636160, 579734236096, 580226784256, 580714280640, 581196725248, 581674118080, 582146459136, 582613748416, 583075985920, 583533171648,
  583985305600, 584432387776, 584874418176, 585311396800, 585743323648, 586170198720, 586592022016, 587008793536, 587420513280, 587827181248,
  588228797440, 588625361856, 589016874496, 589403335360, 589784744448, 590161101760, 590532407296, 590898661056, 591259863040, 591616013248,
  591967111680, 592313158336, 592654153216, 592990096320, 593320987648, 593646827200, 593967614976, 594283350976, 594594035200, 594899667648,
  595200248320, 595495777216, 595786254336, 596071679680, 596352053248, 596627375040, 596897645056, 597162863296, 597423029760, 597678144448,
  597928207360, 598173218496, 598413177856, 598648085440, 598877941248, 599102745280, 599322497536, 599537198016, 599746846720, 599951443648,
  600150988800, 600345482176, 600534923776, 600719313600, 600898651648, 601072937920, 601242172416, 601406355136, 601565486080, 601719565248,
  601868592640, 602012568256, 602151492096, 602285364160, 602414184448, 602537952960, 602656669696, 602770334656, 602878947840, 602982509248,
  603081018880, 603174476736, 603262882816, 603346237120, 603424539648, 603497790400, 603565989376, 603629136576, 603687232000, 603740275648,
  603788267520, 603831207616, 603869095936, 603901932480, 603929717248, 603952450240, 603970131456, 603982760896, 603990338560, 603992864448,
  603990338560, 603982760896, 603970131456, 603952450240, 603929717248, 603901932480, 603869095936, 603831207616, 603788267520, 603740275648,
  603687232000, 603629136576, 603565989376, 603497790400, 603424539648, 603346237120, 603262882816, 603174476736, 603081018880, 602982509248,
  602878947840, 602770334656, 602656669696, 602537952960, 602414184448, 602285364160, 602151492096, 602012568256, 601868592640, 601719565248,
  601565486080, 601406355136, 601242172416, 601072937920, 600898651648, 600719313600, 600534923776, 600345482176, 600150988800, 599951443648,
  599746846720, 599537198016, 599322497536, 599102745280, 598877941248, 598648085440, 598413177856, 598173218496, 597928207360, 597678144448,
  597423029760, 597162863296, 596897645056, 596627375040, 596352053248, 596071679680, 595786254336, 595495777216, 595200248320, 594899667648,
  594594035200, 594283350976, 593967614976, 593646827200, 593320987648, 592990096320, 592654153216, 592313158336, 591967111680, 591616013248,
  591259863040, 590898661056, 590532407296, 590161101760, 589784744448, 589403335360, 589016874496, 588625361856, 588228797440, 587827181248,
  587420513280, 587008793536, 586592022016, 586170198720, 585743323648, 585311396800, 584874418176, 584432387776, 583985305600, 583533171648,
  583075985920, 582613748416, 582146459136, 581674118080, 581196725248, 580714280640, 580226784256, 579734236096, 579236636160, 578733984448,
  578226280960, 577713525696, 577195718656, 576672859840, 576144949248, 575611986880, 575073972736, 574530906816, 573982789120, 573429619648,
  572871398400, 572308125376, 571739800576, 571166424000, 570587995648, 570004515520, 569415983616, 568822399936, 568223764480, 567620077248,
  567011338240, 566397547456, 565778704896, 565154810560, 564525864448, 563891866560, 563252816896, 562608715456, 561959562240, 561305357248,
  560646100480, 559981791936, 559312431616, 558638019520, 557958555648, 557274040000, 556584472576, 555889853376, 555190182400, 554485459648,
  553775685120, 553060858816, 552340980736, 551616050880, 550886069248, 550151035840, 549410950656, 548665813696, 547915624960, 547160384448,
  546400092160, 545634748096, 544864352256, 544088904640, 543308405248, 542522854080, 541732251136, 540936596416, 540135889920, 539330131648,
  538519321600, 537703459776, 536882546176, 536056580800, 535225563648, 534389494720, 533548374016, 532702201536, 531850977280, 530994701248,
  530133373440, 529266993856, 528395562496, 527519079360, 526637544448, 525750957760, 524859319296, 523962629056, 523060887040, 522154093248,
  521242247680, 520325350336, 519403401216, 518476400320, 517544347648, 516607243200, 515665086976, 514717878976, 513765619200, 512808307648,
  511845944320, 510878529216, 509906062336, 508928543680, 507945973248, 506958351040, 505965677056, 504967951296, 503965173760, 502957344448,
  501944463360, 500926530496, 499903545856, 498875509440, 497842421248, 496804281280, 495761089536, 494712846016, 493659550720, 492601203648,
  491537804800, 490469354176, 489395851776, 488317297600, 487233691648, 486145033920, 485051324416, 483952563136, 482848750080, 481739885248,
  480625968640, 479507000256, 478382980096, 477253908160, 476119784448, 474980608960, 473836381696, 472687102656, 471532771840, 470373389248,
  469208954880, 468039468736, 466864930816, 465685341120, 464500699648, 463311006400, 462116261376, 460916464576, 459711616000, 458501715648,
  457286763520, 456066759616, 454841703936, 453611596480, 452376437248, 451136226240, 449890963456, 448640648896, 447385282560, 446124864448,
  444859394560, 443588872896, 442313299456, 441032674240, 439746997248, 438456268480, 437160487936, 435859655616, 434553771520, 433242835648,
  431926848000, 430605808576, 429279717376, 427948574400, 426612379648, 425271133120, 423924834816, 422573484736, 421217082880, 419855629248,
  418489123840, 417117566656, 415740957696, 414359296960, 412972584448, 411580820160, 410184004096, 408782136256, 407375216640, 405963245248,
  404546222080, 403124147136, 401697020416, 400264841920, 398827611648, 397385329600, 395937995776, 394485610176, 393028172800, 391565683648,
  390098142720, 388625550016, 387147905536, 385665209280, 384177461248, 382684661440, 381186809856, 379683906496, 378175951360, 376662944448,
  375144885760, 373621775296, 372093613056, 370560399040, 369022133248, 367478815680, 365930446336, 364377025216, 362818552320, 361255027648,
  359686451200, 358112822976, 356534142976, 354950411200, 353361627648, 351767792320, 350168905216, 348564966336, 346955975680, 345341933248,
  343722839040, 342098693056, 340469495296, 338835245760, 337195944448, 335551591360, 333902186496, 332247729856, 330588221440, 328923661248,
  327254049280, 325579385536, 323899670016, 322214902720, 320525083648, 318830212800, 317130290176, 315425315776, 313715289600, 312000211648,
  310280081920, 308554900416, 306824667136, 305089382080, 303349045248, 301603656640, 299853216256, 298097724096, 296337180160, 294571584448,
  292800936960, 291025237696, 289244486656, 287458683840, 285667829248, 283871922880, 282070964736, 280264954816, 278453893120, 276637779648,
  274816614400, 272990397376, 271159128576, 269322808000, 267481435648, 265635011520, 263783535616, 261927007936, 260065428480, 258198797248,
  256327114240, 254450379456, 252568592896, 250681754560, 248789864448, 246892922560, 244990928896, 243083883456, 241171786240, 239254637248,
  237332436480, 235405183936, 233472879616, 231535523520, 229593115648, 227645656000, 225693144576, 223735581376, 221772966400, 219805299648,
  217832581120, 215854810816, 213871988736, 211884114880, 209891189248, 207893211840, 205890182656, 203882101696, 201868968960, 199850784448,
  197827548160, 195799260096, 193765920256, 191727528640, 189684085248, 187635590080, 185582043136, 183523444416, 181459793920, 179391091648,
  177317337600, 175238531776, 173154674176, 171065764800, 168971803648, 166872790720, 164768726016, 162659609536, 160545441280, 158426221248,
  156301949440, 154172625856, 152038250496, 149898823360, 147754344448, 145604813760, 143450231296, 141290597056, 139125911040, 136956173248,
  134781383680, 132601542336, 130416649216, 128226704320, 126031707648, 123831659200, 121626558976, 119416406976, 117201203200, 114980947648,
  112755640320, 110525281216, 108289870336, 106049407680, 103803893248, 101553327040, 99297709056, 97037039296, 94771317760, 92500544448,
  90224719360, 87943842496, 85657913856, 83366933440, 81070901248, 78769817280, 76463681536, 74152494016, 71836254720, 69514963648,
  67188620800, 64857226176, 62520779776, 60179281600, 57832731648, 55481129920, 53124476416, 50762771136, 48396014080, 46024205248,
  43647344640, 41265432256, 38878468096, 36486452160, 34089384448, 31687264960, 29280093696, 26867870656, 24450595840, 22028269248,
  19600890880, 17168460736, 14730978816, 12288445120, 9840859648, 7388222400, 4930533376, 2467792576, 0]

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

private def tailC_170_44000 : List Nat :=
[50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283,
  49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360,
  48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974,
  47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144,
  46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797,
  45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117,
  43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142,
  42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010,
  41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069,
  39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796,
  37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036,
  35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574,
  32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911,
  29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229,
  26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163,
  21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857,
  13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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

private def sStar130 : List Nat :=
[0, 352061625, 703403745, 1054026360, 1403929470, 1753113075, 2101577176, 2449321772, 2796346863, 3142652449,
  3488238530, 3833105106, 4177252177, 4520679743, 4863387804, 5205376360, 5546645411, 5887194958, 6227025000, 6566135537,
  6904526569, 7242198096, 7579150118, 7915382635, 8250895647, 8585689154, 8919763156, 9253117653, 9585752645, 9917668132,
  10248864114, 10579340591, 10909097563, 11238135030, 11566452992, 11894051449, 12220930401, 12547089848, 12872529790, 13197250227,
  13521251158, 13844532584, 14167094505, 14488936921, 14810059832, 15130463237, 15450147137, 15769111532, 16087356422, 16404881806,
  16721687685, 17037774059, 17353140927, 17667788290, 17981716148, 18294924500, 18607413347, 18919182688, 19230232524, 19540562854,
  19850173679, 20159064999, 20467236813, 20774689122, 21081421925, 21387435223, 21692729015, 21997303302, 22301158083, 22604293359,
  22906709129, 23208405394, 23509382153, 23809639407, 24109177155, 24407995398, 24706094135, 25003473367, 25300133093, 25596073314,
  25891294030, 26185795240, 26479576945, 26772639145, 27064981839, 27356605028, 27647508712, 27937692891, 28227157564, 28515902732,
  28803928395, 29091234553, 29377821206, 29663688354, 29948835997, 30233264135, 30516972769, 30799961898, 31082231522, 31363781641,
  31644612256, 31924723366, 32204114971, 32482787072, 32760739668, 33037972760, 33314486348, 33590280431, 33865355010, 34139710085,
  34413345655, 34686261721, 34958458283, 35229935341, 35500692895, 35770730944, 36040049489, 36308648530, 36576528067, 36843688100,
  37110128629, 37375849654, 37640851175, 37905133192, 38168695705, 38431538714, 38693662218, 38955066218, 39215750714, 39475715706,
  39734961194, 39993487178, 40251293657, 40508380632, 40764748103, 41020396069, 41275324531, 41529533488, 41783022941, 42035792889,
  42287843332, 42539174270, 42789785703, 43039677632, 43288850056, 43537302974, 43785036387, 44032050295, 44278344698, 44523919595,
  44768774986, 45012910872, 45256327252, 45499024126, 45741001494, 45982259356, 46222797712, 46462616562, 46701715905, 46940095742,
  47177756072, 47414696896, 47650918213, 47886420023, 48121202326, 48355265122, 48588608411, 48821232193, 49053136468, 49284321236,
  49514786496, 49744532249, 49973558495, 50201865233, 50429452464, 50656320187, 50882468403, 51107897111, 51332606312, 51556596005,
  51779866191, 52002416869, 52224248040, 52445359703, 52665751859, 52885424508, 53104377650, 53322611284, 53540125411, 53756920032,
  53972995146, 54188350753, 54402986854, 54616903448, 54830100536, 55042578118, 55254336194, 55465374765, 55675693830, 55885293390,
  56094173445, 56302333995, 56509775041, 56716496583, 56922498621, 57127781155, 57332344185, 57536187712, 57739311736, 57941716257,
  58143401276, 58344366793, 58544612808, 58744139321, 58942946333, 59141033843, 59338401853, 59535050362, 59730979370, 59926188878,
  60120678886, 60314449394, 60507500402, 60699831911, 60891443920, 61082336430, 61272509441, 61461962952, 61650696964, 61838711477,
  62026006491, 62212582006, 62398438022, 62583574539, 62767991557, 62951689075, 63134667094, 63316925613, 63498464632, 63679284151,
  63859384170, 64038764689, 64217425707, 64395367224, 64572589240, 64749091754, 64924874766, 65099938276, 65274282283, 65447906787,
  65620811787, 65792997283, 65964463274, 66135209760, 66305236741, 66474544216, 66643132184, 66811000645, 66978149599, 67144579044,
  67310288981, 67475279408, 67639550326, 67803101733, 67965933629, 68128046014, 68289438887, 68450112247, 68610066094, 68769300427,
  68927815246, 69085610551, 69242686341, 69399042615, 69554679373, 69709596615, 69863794340, 70017272548, 70170031238, 70322070411,
  70473390066, 70623990202, 70773870820, 70923031919, 71071473500, 71219195562, 71366198105, 71512481129, 71658044634, 71802888621,
  71947013089, 72090418039, 72233103471, 72375069385, 72516315782, 72656842662, 72796650025, 72935737873, 73074106205, 73211755022,
  73348684325, 73484894115, 73620384393, 73755155159, 73889206415, 74022538161, 74155150398, 74287043128, 74418216351, 74548670069,
  74678404283, 74807418994, 74935714204, 75063289914, 75190146125, 75316282839, 75441700057, 75566397781, 75690376012, 75813634752,
  75936174003, 76057993766, 76179094042, 76299474833, 76419136140, 76538077965, 76656300310, 76773803176, 76890586564, 77006650476,
  77121994913, 77236619876, 77350525367, 77463711386, 77576177934, 77687925012, 77798952621, 77909260761, 78018849432, 78127718635,
  78235868370, 78343298637, 78450009435, 78556000764, 78661272623, 78765825012, 78869657930, 78972771375, 79075165347, 79176839843,
  79277794863, 79378030404, 79477546465, 79576343043, 79674420137, 79771777744, 79868415862, 79964334488, 80059533619, 80154013253,
  80247773387, 80340814018, 80433135143, 80524736758, 80615618861, 80705781449, 80795224518, 80883948065, 80971952086, 81059236579,
  81145801540, 81231646966, 81316772853, 81401179199, 81484866000, 81567833253, 81650080955, 81731609103, 81812417694, 81892506725,
  81971876194, 82050526098, 82128456435, 82205667202, 82282158398, 82357930020, 82432982066, 82507314535, 82580927426, 82653820737,
  82725994468, 82797448617, 82868183184, 82938198169, 83007493571, 83076069391, 83143925629, 83211062286, 83277479362, 83343176859,
  83408154778, 83472413121, 83535951890, 83598771087, 83660870715, 83722250777, 83782911275, 83842852214, 83902073596, 83960575426,
  84018357708, 84075420446, 84131763646, 84187387312, 84242291449, 84296476063, 84349941160, 84402686746, 84454712827, 84506019410,
  84556606502, 84606474109, 84655622238, 84704050897, 84751760093, 84798749834, 84845020127, 84890570980, 84935402402, 84979514400,
  85022906982, 85065580156, 85107533931, 85148768314, 85189283314, 85229078938, 85268155194, 85306512091, 85344149635, 85381067834,
  85417266695, 85452746225, 85487506431, 85521547319, 85554868895, 85587471164, 85619354131, 85650517800, 85680962175, 85710687259,
  85739693055, 85767979564, 85795546787, 85822394725, 85848523376, 85873932738, 85898622807, 85922593580, 85945845051, 85968377212,
  85990190055, 86011283569, 86031657743, 86051312563, 86070248014, 86088464079, 86105960741, 86122737981, 86138795780, 86154134117,
  86168752972, 86182652323, 86195832148, 86208292425, 86220033132, 86231054246, 86241355745, 86250937607, 86259799809, 86267942329,
  86275365146, 86282068239, 86288051587, 86293315170, 86297858968, 86301682964, 86304787139, 86307171476, 86308835960, 86309780575,
  86310005307, 86309510144, 86308295073, 86306360084, 86303705167, 86300330314, 86296235518, 86291420773, 86285886075, 86279631421,
  86272656809, 86264962239, 86256547711, 86247413229, 86237558796, 86226984418, 86215690102, 86203675857, 86190941693, 86177487622,
  86163313657, 86148419813, 86132806105, 86116472552, 86099419172, 86081645986, 86063153016, 86043940285, 86024007817, 86003355639,
  85981983777, 85959892260, 85937081117, 85913550379, 85889300078, 85864330246, 85838640916, 85812232123, 85785103902, 85757256290,
  85728689323, 85699403039, 85669397476, 85638672672, 85607228667, 85575065499, 85542183209, 85508581836, 85474261420, 85439222001,
  85403463619, 85366986314, 85329790125, 85291875091, 85253241250, 85213888640, 85173817298, 85133027261, 85091518563, 85049291239,
  85006345321, 84962680842, 84918297831, 84873196316, 84827376324, 84780837880, 84733581006, 84685605722, 84636912045, 84587499991,
  84537369572, 84486520798, 84434953674, 84382668202, 84329664382, 84275942209, 84221501674, 84166342763, 84110465459, 84053869739,
  83996555576, 83938522936, 83879771780, 83820302064, 83760113737, 83699206741, 83637581011, 83575236474, 83512173051, 83448390654,
  83383889185, 83318668539, 83252728599, 83186069239, 83118690322, 83050591699, 82981773208, 82912234675, 82841975911, 82770996713,
  82699296860, 82626876113, 82553734252, 82479871076, 82405286400, 82329980055, 82253951889, 82177201765, 82099729567, 82021535190,
  81942618543, 81862979550, 81782618149, 81701534291, 81619727941, 81537199077, 81453947689, 81369973778, 81285277359, 81199858457,
  81113717107, 81026853356, 80939267261, 80850958889, 80761928315, 80672175624, 80581700910, 80490504276, 80398585830, 80305945691,
  80212583983, 80118500838, 80023696394, 79928170796, 79831924195, 79734956746, 79637268610, 79538859953, 79439730945, 79339881760,
  79239312577, 79138023577, 79036014949, 78933286896, 78829839620, 78725673327, 78620788222, 78515184511, 78408862400, 78301822095,
  78194063802, 78085587730, 77976394087, 77866483079, 77755854909, 77644509778, 77532447884, 77419669422, 77306174582, 77191963553,
  77077036517, 76961393652, 76845035132, 76727961125, 76610171793, 76491667292, 76372447772, 76252513379, 76131864252, 76010500523,
  75888422314, 75765629738, 75642122899, 75517901893, 75392966804, 75267317707, 75140954665, 75013877729, 74886086939, 74757582323,
  74628363895, 74498431656, 74367785594, 74236425684, 74104351882, 73971564131, 73838062356, 73703846466, 73568916352, 73433271887,
  73296912926, 73159839302, 73022050829, 72883547300, 72744328486, 72604394136, 72463743974, 72322377700, 72180294988, 72037495486,
  71893978814, 71749744565, 71604792300, 71459121552, 71312731820, 71165622570, 71017793233, 70869243203, 70719971836, 70569978446,
  70419262307, 70267822647, 70115658650, 69962769450, 69809154130, 69654811719, 69499741189, 69343941450, 69187411349, 69030149663,
  68872155097, 68713426276, 68553961740, 68393759939, 68232819221, 68071137825, 67908713870, 67745545339, 67581630062, 67416965695,
  67251549683, 67085384150, 66918471263, 66750813070, 66582411457, 66413268358, 66243385668, 66072765966, 65901410470, 65729321007,
  65556499366, 65382947299, 65208666521, 65033658709, 64857925504, 64681468508, 64504289241, 64326389230, 64147769966, 63968432901,
  63788379450, 63607610990, 63426128812, 63243934217, 63061028467, 62877412786, 62693088360, 62508056286, 62322317672, 62135873588,
  61948725063, 61760873087, 61572318611, 61383062545, 61193105760, 61002449032, 60811093151, 60619038866, 60426286884, 60232837871,
  60038692451, 59843851881, 59648317933, 59452090973, 59255171436, 59057559599, 58859255693, 58660260024, 58460572733, 58260193915,
  58059124351, 57857364036, 57654912918, 57451770897, 57247937825, 57043413504, 56838197686, 56632290205, 56425690710, 56218398797,
  56010414010, 55801735978, 55592364134, 55382297856, 55171536610, 54960079657, 54747926644, 54535076860, 54321529381, 54107283221,
  53892337331, 53676690597, 53460341999, 53243290286, 53025534139, 52807072167, 52587902906, 52368024992, 52147436807, 51926136657,
  51704122765, 51481393536, 51257947164, 51033781352, 50808894134, 50583283355, 50356946591, 50129881635, 49902085835, 49673556833,
  49444291714, 49214287751, 48983542016, 48752051442, 48519812864, 48286822956, 48053078220, 47818575039, 47583309644, 47347278105,
  47110476341, 46872900052, 46634544942, 46395406321, 46155479291, 45914758733, 45673239293, 45430915365, 45187781078, 44943830273,
  44699056489, 44453452934, 44207012550, 43959727780, 43711590651, 43462592735, 43212725103, 42961978274, 42710342160, 42457805992,
  42204358273, 41949986585, 41694677522, 41438416533, 41181187721, 40922973601, 40663754730, 40403509265, 40142212296, 39879834125,
  39616980306, 39353658761, 39089856111, 38825553371, 38560758484, 38295468568, 38029774319, 37763501436, 37496730205, 37229457615,
  36961680612, 36693396102, 36424600946, 36155291963, 35885465926, 35615113661, 35344237754, 35072834838, 34800901495, 34528434259,
  34255429609, 33981877784, 33707781356, 33433136643, 33157939920, 32882187379, 32605868698, 32328986436, 32051536629, 31773515221,
  31494918104, 31215741103, 30935979975, 30655630403, 30374681073, 30093134458, 29810986021, 29528231142, 29244865121, 28960883177,
  28676368216, 28391388616, 28105763038, 27819501095, 27532582508, 27245001777, 26956768689, 26667862156, 26378276384, 26088100491,
  25797233283, 25505668580, 25213400106, 24920421424, 24626725978, 24332307090, 24037175058, 23741305720, 23444691954, 23147326444,
  22849219744, 22550346175, 22250697947, 21950285767, 21649082698, 21347137933, 21044404613, 20740854483, 20436478537, 20131267497,
  19825211867, 19518322757, 19210569255, 18901941081, 18592427693, 18282018212, 17970723949, 17658510889, 17345367177, 17031280624,
  16716272972, 16400315071, 16083341538, 15765392921, 15446442748, 15126453903, 14805452247, 14483377619, 14160265443, 13836041323,
  13510726461, 13184292065, 12856717312, 12527986293, 12198074734, 11866957158, 11534614667, 11201023627, 10866159539, 10529998677,
  10192508732, 9853685666, 9513474149, 9171842353, 8828756718, 8484181511, 8138078537, 7790408017, 7441126395, 7090188246,
  6737544231, 6383152904, 6026942401, 5668850923, 5308811443, 4946750438, 4582587219, 4216233360, 3847590301, 3476552480,
  3102988803, 2726758306, 2347698885, 1965620956, 1580301997, 1191470348, 798794230, 401853178, 0]

private def eVec130 : List Nat :=
[0, 3960053, 7916502, 11869308, 15818434, 19763841, 23705490, 27643345, 31577367, 35507517,
  39433760, 43356055, 47274367, 51188658, 55098889, 59005024, 62907024, 66804854, 70698476, 74587852,
  78472946, 82353721, 86230139, 90102164, 93969760, 97832889, 101691515, 105545602, 109395114, 113240013,
  117080264, 120915830, 124746676, 128572765, 132394062, 136210531, 140022135, 143828840, 147630610, 151427409,
  155219202, 159005954, 162787629, 166564192, 170335608, 174101843, 177862861, 181618627, 185369107, 189114266,
  192854069, 196588483, 200317472, 204041003, 207759041, 211471553, 215178503, 218879859, 222575586, 226265650,
  229950019, 233628658, 237301533, 240968613, 244629862, 248285249, 251934739, 255578300, 259215900, 262847504,
  266473080, 270092597, 273706020, 277313318, 280914459, 284509409, 288098138, 291680612, 295256799, 298826669,
  302390188, 305947326, 309498051, 313042331, 316580134, 320111430, 323636187, 327154375, 330665961, 334170915,
  337669206, 341160804, 344645678, 348123797, 351595131, 355059650, 358517322, 361968119, 365412010, 368848965,
  372278954, 375701947, 379117915, 382526829, 385928658, 389323374, 392710947, 396091348, 399464548, 402830518,
  406189229, 409540652, 412884760, 416221522, 419550912, 422872900, 426187458, 429494558, 432794173, 436086273,
  439370832, 442647822, 445917215, 449178983, 452433099, 455679537, 458918268, 462149265, 465372503, 468587953,
  471795589, 474995384, 478187312, 481371346, 484547461, 487715629, 490875825, 494028022, 497172195, 500308318,
  503436366, 506556312, 509668131, 512771798, 515867287, 518954574, 522033633, 525104439, 528166968, 531221195,
  534267095, 537304644, 540333817, 543354590, 546366939, 549370840, 552366269, 555353201, 558331615, 561301485,
  564262788, 567215500, 570159600, 573095063, 576021866, 578939986, 581849401, 584750088, 587642024, 590525186,
  593399553, 596265102, 599121811, 601969657, 604808620, 607638676, 610459805, 613271984, 616075193, 618869410,
  621654613, 624430782, 627197895, 629955932, 632704871, 635444693, 638175376, 640896900, 643609245, 646312390,
  649006316, 651691002, 654366428, 657032576, 659689424, 662336954, 664975145, 667603980, 670223438, 672833501,
  675434150, 678025365, 680607128, 683179420, 685742224, 688295520, 690839290, 693373516, 695898181, 698413265,
  700918752, 703414624, 705900863, 708377451, 710844372, 713301608, 715749143, 718186958, 720615037, 723033364,
  725441922, 727840694, 730229665, 732608817, 734978134, 737337601, 739687202, 742026920, 744356741, 746676648,
  748986626, 751286660, 753576734, 755856834, 758126945, 760387051, 762637138, 764877191, 767107196, 769327139,
  771537005, 773736779, 775926449, 778106000, 780275418, 782434689, 784583801, 786722739, 788851490, 790970042,
  793078381, 795176493, 797264367, 799341990, 801409348, 803466430, 805513223, 807549715, 809575893, 811591746,
  813597262, 815592429, 817577236, 819551670, 821515721, 823469377, 825412627, 827345460, 829267865, 831179831,
  833081347, 834972404, 836852990, 838723096, 840582710, 842431823, 844270426, 846098507, 847916057, 849723068,
  851519528, 853305429, 855080762, 856845518, 858599686, 860343260, 862076229, 863798585, 865510319, 867211424,
  868901891, 870581711, 872250877, 873909380, 875557214, 877194369, 878820839, 880436616, 882041693, 883636062,
  885219717, 886792650, 888354855, 889906324, 891447052, 892977031, 894496256, 896004719, 897502415, 898989339,
  900465483, 901930842, 903385410, 904829183, 906262153, 907684317, 909095669, 910496203, 911885916, 913264801,
  914632854, 915990071, 917336448, 918671978, 919996660, 921310487, 922613457, 923905566, 925186808, 926457182,
  927716683, 928965308, 930203054, 931429917, 932645894, 933850982, 935045179, 936228481, 937400887, 938562393,
  939712997, 940852697, 941981491, 943099376, 944206351, 945302414, 946387563, 947461797, 948525114, 949577512,
  950618991, 951649550, 952669187, 953677901, 954675692, 955662559, 956638501, 957603519, 958557611, 959500778,
  960433019, 961354335, 962264725, 963164190, 964052730, 964930346, 965797038, 966652807, 967497654, 968331580,
  969154586, 969966672, 970767841, 971558093, 972337431, 973105855, 973863368, 974609971, 975345667, 976070456,
  976784343, 977487329, 978179415, 978860606, 979530903, 980190310, 980838828, 981476462, 982103214, 982719087,
  983324085, 983918212, 984501470, 985073863, 985635396, 986186072, 986725895, 987254869, 987772998, 988280287,
  988776740, 989262362, 989737158, 990201131, 990654287, 991096632, 991528170, 991948906, 992358845, 992757994,
  993146358, 993523941, 993890751, 994246793, 994592073, 994926596, 995250370, 995563400, 995865694, 996157256,
  996438095, 996708217, 996967628, 997216335, 997454347, 997681669, 997898309, 998104274, 998299573, 998484211,
  998658198, 998821541, 998974248, 999116326, 999247784, 999368631, 999478874, 999578521, 999667582, 999746064,
  999813978, 999871330, 999918131, 999954390, 999980114, 999995315, 1000000000, 999994180, 999977863, 999951060,
  999913780, 999866033, 999807829, 999739177, 999660089, 999570573, 999470641, 999360303, 999239569, 999108449,
  998966955, 998815097, 998652886, 998480333, 998297449, 998104245, 997900733, 997686922, 997462826, 997228456,
  996983822, 996728937, 996463813, 996188461, 995902894, 995607124, 995301162, 994985021, 994658714, 994322252,
  993975649, 993618918, 993252070, 992875119, 992488078, 992090961, 991683779, 991266547, 990839277, 990401984,
  989954681, 989497382, 989030099, 988552849, 988065643, 987568497, 987061424, 986544440, 986017557, 985480791,
  984934157, 984377668, 983811340, 983235188, 982649226, 982053470, 981447935, 980832635, 980207587, 979572806,
  978928307, 978274107, 977610219, 976936662, 976253449, 975560598, 974858125, 974146045, 973424375, 972693132,
  971952331, 971201989, 970442123, 969672750, 968893886, 968105549, 967307754, 966500520, 965683863, 964857801,
  964022350, 963177529, 962323355, 961459845, 960587016, 959704888, 958813476, 957912800, 957002877, 956083724,
  955155362, 954217806, 953271076, 952315190, 951350166, 950376023, 949392779, 948400453, 947399063, 946388629,
  945369168, 944340700, 943303244, 942256819, 941201444, 940137137, 939063919, 937981808, 936890823, 935790985,
  934682312, 933564824, 932438540, 931303481, 930159665, 929007113, 927845844, 926675878, 925497235, 924309935,
  923113998, 921909444, 920696293, 919474565, 918244280, 917005459, 915758121, 914502288, 913237980, 911965216,
  910684018, 909394406, 908096400, 906790021, 905475291, 904152228, 902820855, 901481191, 900133258, 898777077,
  897412668, 896040052, 894659251, 893270285, 891873176, 890467946, 889054616, 887633207, 886203743, 884766245,
  883320735, 881867236, 880405770, 878936361, 877459029, 875973800, 874480695, 872979737, 871470951, 869954359,
  868429984, 866897851, 865357983, 863810403, 862255136, 860692205, 859121634, 857543448, 855957671, 854364326,
  852763439, 851155033, 849539133, 847915764, 846284950, 844646716, 843001086, 841348086, 839687740, 838020073,
  836345110, 834662877, 832973397, 831276697, 829572801, 827861734, 826143522, 824418190, 822685764, 820946268,
  819199728, 817446169, 815685617, 813918097, 812143634, 810362255, 808573984, 806778847, 804976869, 803168077,
  801352495, 799530150, 797701066, 795865269, 794022786, 792173641, 790317860, 788455468, 786586492, 784710956,
  782828887, 780940310, 779045250, 777143733, 775235785, 773321431, 771400697, 769473608, 767540189, 765600467,
  763654466, 761702213, 759743731, 757779048, 755808188, 753831176, 751848038, 749858800, 747863486, 745862122,
  743854733, 741841344, 739821980, 737796667, 735765429, 733728292, 731685280, 729636419, 727581734, 725521249,
  723454990, 721382981, 719305246, 717221812, 715132702, 713037941, 710937554, 708831565, 706719999, 704602881,
  702480234, 700352084, 698218454, 696079369, 693934853, 691784930, 689629625, 687468961, 685302963, 683131655,
  680955060, 678773202, 676586106, 674393795, 672196293, 669993623, 667785809, 665572874, 663354843, 661131738,
  658903582, 656670416, 654432277, 652189203, 649941233, 647688404, 645430753, 643168318, 640901135, 638629242,
  636352673, 634071466, 631785655, 629495277, 627200365, 624900956, 622597084, 620288783, 617976087, 615659031,
  613337646, 611011968, 608682028, 606347861, 604009497, 601666970, 599320311, 596969552, 594614726, 592255862,
  589892993, 587526148, 585155359, 582780656, 580402069, 578019628, 575633362, 573243301, 570849475, 568451911,
  566050639, 563645688, 561237085, 558824859, 556409038, 553989649, 551566720, 549140278, 546710349, 544276962,
  541840141, 539399915, 536956309, 534509348, 532059060, 529605469, 527148601, 524688480, 522225133, 519758584,
  517288857, 514815977, 512339968, 509860855, 507378661, 504893409, 502405124, 499913829, 497419546, 494922300,
  492422112, 489919005, 487413002, 484904124, 482392395, 479877836, 477360469, 474840316, 472317397, 469791734,
  467263348, 464732261, 462198492, 459662063, 457122994, 454581306, 452037018, 449490150, 446940723, 444388756,
  441834268, 439277279, 436717809, 434155875, 431591498, 429024696, 426455488, 423883892, 421309926, 418733609,
  416154959, 413573994, 410990732, 408405190, 405817385, 403227336, 400635059, 398040572, 395443892, 392845035,
  390244018, 387640858, 385035572, 382428175, 379818684, 377207115, 374593485, 371977808, 369360101, 366740379,
  364118658, 361494952, 358869279, 356241652, 353612086, 350980597, 348347199, 345711907, 343074736, 340435700,
  337796664, 335157628, 332518592, 329879556, 327240520, 324601484, 321962448, 319323412, 316684376, 314045340,
  311406304, 308767268, 306128232, 303489196, 300850160, 298211124, 295572088, 292933052, 290294016, 287654980,
  285015944, 282376908, 279737872, 277098836, 274459800, 271820764, 269181728, 266542692, 263903656, 261264620,
  258625584, 255986548, 253347512, 250708476, 248069440, 245430404, 242791368, 240152332, 237513296, 234874260,
  232235224, 229596188, 226957152, 224318116, 221679080, 219040044, 216401008, 213761972, 211122936, 208483900,
  205844864, 203205828, 200566792, 197927756, 195288720, 192649684, 190010648, 187371612, 184732576, 182093540,
  179454504, 176815468, 174176432, 171537396, 168898360, 166259324, 163620288, 160981252, 158342216, 155703180,
  153064144, 150425108, 147786072, 145147035, 142507998, 139868961, 137229924, 134590887, 131951850, 129312813,
  126673776, 124034739, 121395702, 118756665, 116117628, 113478591, 110839554, 108200517, 105561480, 102922443,
  100283406, 97644369, 95005332, 92366295, 89727258, 87088221, 84449184, 81810147, 79171110, 76532073,
  73893036, 71253999, 68614962, 65975925, 63336888, 60697851, 58058814, 55419777, 52780740, 50141703,
  47502666, 44863629, 42224592, 39585555, 36946518, 34307481, 31668444, 29029407, 26390370, 23751333,
  21112296, 18473259, 15834222, 13195185, 10556148, 7917111, 5278074, 2639037, 0]

private def u130 : List Nat :=
[0, 352061626, 703403746, 1054026361, 1403929471, 1753113076, 2101577177, 2449321773, 2796346864, 3142652450,
  3488238531, 3833105107, 4177252178, 4520679744, 4863387805, 5205376361, 5546645412, 5887194959, 6227025001, 6566135538,
  6904526570, 7242198097, 7579150119, 7915382636, 8250895648, 8585689155, 8919763157, 9253117654, 9585752646, 9917668133,
  10248864115, 10579340592, 10909097564, 11238135031, 11566452993, 11894051450, 12220930402, 12547089849, 12872529791, 13197250228,
  13521251159, 13844532585, 14167094506, 14488936922, 14810059833, 15130463238, 15450147138, 15769111533, 16087356423, 16404881807,
  16721687686, 17037774060, 17353140928, 17667788291, 17981716149, 18294924501, 18607413348, 18919182689, 19230232525, 19540562855,
  19850173680, 20159065000, 20467236814, 20774689123, 21081421926, 21387435224, 21692729017, 21997303304, 22301158085, 22604293361,
  22906709131, 23208405396, 23509382155, 23809639409, 24109177157, 24407995400, 24706094137, 25003473369, 25300133095, 25596073316,
  25891294032, 26185795242, 26479576947, 26772639147, 27064981841, 27356605030, 27647508714, 27937692893, 28227157566, 28515902734,
  28803928397, 29091234555, 29377821208, 29663688356, 29948835999, 30233264137, 30516972771, 30799961900, 31082231524, 31363781643,
  31644612258, 31924723368, 32204114973, 32482787074, 32760739670, 33037972762, 33314486350, 33590280433, 33865355012, 34139710087,
  34413345657, 34686261723, 34958458285, 35229935343, 35500692897, 35770730946, 36040049491, 36308648532, 36576528069, 36843688102,
  37110128631, 37375849656, 37640851177, 37905133194, 38168695707, 38431538716, 38693662220, 38955066220, 39215750716, 39475715708,
  39734961196, 39993487180, 40251293659, 40508380634, 40764748105, 41020396071, 41275324533, 41529533490, 41783022943, 42035792892,
  42287843335, 42539174273, 42789785706, 43039677635, 43288850059, 43537302977, 43785036390, 44032050298, 44278344701, 44523919598,
  44768774989, 45012910875, 45256327255, 45499024129, 45741001497, 45982259359, 46222797715, 46462616565, 46701715908, 46940095745,
  47177756075, 47414696899, 47650918216, 47886420026, 48121202329, 48355265125, 48588608414, 48821232196, 49053136471, 49284321239,
  49514786499, 49744532252, 49973558498, 50201865236, 50429452467, 50656320190, 50882468406, 51107897114, 51332606315, 51556596008,
  51779866194, 52002416872, 52224248043, 52445359706, 52665751862, 52885424511, 53104377653, 53322611287, 53540125414, 53756920035,
  53972995149, 54188350756, 54402986857, 54616903451, 54830100539, 55042578121, 55254336197, 55465374768, 55675693833, 55885293393,
  56094173448, 56302333998, 56509775044, 56716496586, 56922498624, 57127781158, 57332344188, 57536187715, 57739311739, 57941716260,
  58143401279, 58344366796, 58544612811, 58744139324, 58942946336, 59141033846, 59338401856, 59535050365, 59730979373, 59926188881,
  60120678889, 60314449397, 60507500405, 60699831914, 60891443923, 61082336433, 61272509444, 61461962955, 61650696967, 61838711480,
  62026006494, 62212582010, 62398438026, 62583574543, 62767991561, 62951689079, 63134667098, 63316925617, 63498464636, 63679284155,
  63859384174, 64038764693, 64217425711, 64395367228, 64572589244, 64749091758, 64924874770, 65099938280, 65274282287, 65447906791,
  65620811791, 65792997287, 65964463278, 66135209764, 66305236745, 66474544220, 66643132188, 66811000649, 66978149603, 67144579048,
  67310288985, 67475279412, 67639550330, 67803101737, 67965933633, 68128046018, 68289438891, 68450112251, 68610066098, 68769300431,
  68927815250, 69085610555, 69242686345, 69399042619, 69554679377, 69709596619, 69863794344, 70017272552, 70170031242, 70322070415,
  70473390070, 70623990206, 70773870824, 70923031923, 71071473504, 71219195566, 71366198109, 71512481133, 71658044638, 71802888625,
  71947013093, 72090418043, 72233103475, 72375069389, 72516315786, 72656842666, 72796650029, 72935737877, 73074106209, 73211755026,
  73348684329, 73484894119, 73620384397, 73755155163, 73889206419, 74022538165, 74155150402, 74287043132, 74418216355, 74548670073,
  74678404287, 74807418998, 74935714208, 75063289918, 75190146129, 75316282843, 75441700061, 75566397785, 75690376016, 75813634756,
  75936174007, 76057993770, 76179094046, 76299474837, 76419136144, 76538077969, 76656300314, 76773803180, 76890586568, 77006650480,
  77121994917, 77236619880, 77350525371, 77463711390, 77576177938, 77687925016, 77798952625, 77909260765, 78018849436, 78127718639,
  78235868374, 78343298641, 78450009439, 78556000768, 78661272627, 78765825016, 78869657934, 78972771379, 79075165351, 79176839847,
  79277794867, 79378030408, 79477546469, 79576343047, 79674420141, 79771777748, 79868415866, 79964334492, 80059533623, 80154013257,
  80247773391, 80340814022, 80433135147, 80524736762, 80615618865, 80705781453, 80795224522, 80883948069, 80971952090, 81059236583,
  81145801544, 81231646970, 81316772857, 81401179203, 81484866004, 81567833257, 81650080959, 81731609107, 81812417698, 81892506729,
  81971876198, 82050526102, 82128456439, 82205667206, 82282158402, 82357930024, 82432982070, 82507314539, 82580927430, 82653820741,
  82725994472, 82797448621, 82868183188, 82938198173, 83007493575, 83076069395, 83143925633, 83211062290, 83277479366, 83343176863,
  83408154782, 83472413125, 83535951894, 83598771091, 83660870719, 83722250781, 83782911279, 83842852218, 83902073600, 83960575430,
  84018357712, 84075420450, 84131763650, 84187387316, 84242291453, 84296476067, 84349941164, 84402686750, 84454712831, 84506019414,
  84556606506, 84606474113, 84655622242, 84704050901, 84751760097, 84798749838, 84845020131, 84890570984, 84935402406, 84979514404,
  85022906986, 85065580160, 85107533935, 85148768318, 85189283318, 85229078942, 85268155198, 85306512095, 85344149639, 85381067838,
  85417266699, 85452746229, 85487506435, 85521547323, 85554868899, 85587471168, 85619354135, 85650517804, 85680962179, 85710687263,
  85739693059, 85767979568, 85795546791, 85822394729, 85848523380, 85873932742, 85898622811, 85922593584, 85945845055, 85968377216,
  85990190059, 86011283573, 86031657747, 86051312567, 86070248018, 86088464083, 86105960745, 86122737985, 86138795784, 86154134121,
  86168752976, 86182652327, 86195832152, 86208292429, 86220033136, 86231054250, 86241355749, 86250937611, 86259799813, 86267942333,
  86275365150, 86282068243, 86288051591, 86293315174, 86297858972, 86301682968, 86304787143, 86307171480, 86308835964, 86309780579,
  86310005311, 86309510148, 86308295077, 86306360088, 86303705171, 86300330318, 86296235522, 86291420777, 86285886079, 86279631425,
  86272656813, 86264962243, 86256547715, 86247413233, 86237558800, 86226984422, 86215690106, 86203675861, 86190941697, 86177487626,
  86163313661, 86148419817, 86132806109, 86116472556, 86099419176, 86081645990, 86063153020, 86043940289, 86024007821, 86003355643,
  85981983781, 85959892264, 85937081121, 85913550383, 85889300082, 85864330250, 85838640920, 85812232127, 85785103906, 85757256294,
  85728689327, 85699403043, 85669397480, 85638672676, 85607228671, 85575065503, 85542183213, 85508581840, 85474261424, 85439222005,
  85403463623, 85366986318, 85329790129, 85291875095, 85253241254, 85213888644, 85173817302, 85133027265, 85091518567, 85049291243,
  85006345325, 84962680846, 84918297835, 84873196320, 84827376328, 84780837884, 84733581010, 84685605726, 84636912049, 84587499995,
  84537369576, 84486520802, 84434953678, 84382668206, 84329664386, 84275942213, 84221501678, 84166342767, 84110465463, 84053869743,
  83996555580, 83938522940, 83879771784, 83820302068, 83760113741, 83699206745, 83637581015, 83575236478, 83512173055, 83448390658,
  83383889189, 83318668543, 83252728603, 83186069243, 83118690326, 83050591703, 82981773212, 82912234679, 82841975915, 82770996717,
  82699296864, 82626876117, 82553734256, 82479871080, 82405286404, 82329980059, 82253951893, 82177201769, 82099729571, 82021535194,
  81942618547, 81862979554, 81782618153, 81701534295, 81619727945, 81537199081, 81453947693, 81369973782, 81285277363, 81199858461,
  81113717111, 81026853360, 80939267265, 80850958893, 80761928319, 80672175628, 80581700914, 80490504280, 80398585834, 80305945695,
  80212583987, 80118500842, 80023696398, 79928170800, 79831924199, 79734956750, 79637268614, 79538859957, 79439730949, 79339881764,
  79239312581, 79138023581, 79036014953, 78933286900, 78829839624, 78725673331, 78620788226, 78515184515, 78408862404, 78301822099,
  78194063806, 78085587734, 77976394091, 77866483083, 77755854913, 77644509782, 77532447888, 77419669426, 77306174586, 77191963557,
  77077036521, 76961393656, 76845035136, 76727961129, 76610171797, 76491667296, 76372447776, 76252513383, 76131864256, 76010500527,
  75888422318, 75765629742, 75642122903, 75517901897, 75392966808, 75267317711, 75140954669, 75013877733, 74886086943, 74757582327,
  74628363899, 74498431660, 74367785598, 74236425688, 74104351886, 73971564135, 73838062360, 73703846469, 73568916355, 73433271890,
  73296912929, 73159839305, 73022050832, 72883547303, 72744328489, 72604394139, 72463743977, 72322377703, 72180294991, 72037495489,
  71893978817, 71749744568, 71604792303, 71459121555, 71312731823, 71165622573, 71017793236, 70869243206, 70719971839, 70569978449,
  70419262310, 70267822650, 70115658653, 69962769453, 69809154133, 69654811722, 69499741192, 69343941453, 69187411352, 69030149666,
  68872155100, 68713426279, 68553961743, 68393759942, 68232819224, 68071137828, 67908713873, 67745545342, 67581630065, 67416965698,
  67251549686, 67085384153, 66918471266, 66750813073, 66582411460, 66413268361, 66243385671, 66072765969, 65901410473, 65729321010,
  65556499369, 65382947302, 65208666524, 65033658712, 64857925507, 64681468511, 64504289244, 64326389233, 64147769969, 63968432904,
  63788379453, 63607610993, 63426128815, 63243934220, 63061028470, 62877412789, 62693088363, 62508056289, 62322317675, 62135873591,
  61948725066, 61760873090, 61572318614, 61383062548, 61193105763, 61002449035, 60811093154, 60619038869, 60426286887, 60232837874,
  60038692454, 59843851884, 59648317936, 59452090976, 59255171439, 59057559602, 58859255696, 58660260027, 58460572736, 58260193918,
  58059124354, 57857364039, 57654912921, 57451770900, 57247937828, 57043413507, 56838197689, 56632290208, 56425690713, 56218398800,
  56010414013, 55801735981, 55592364137, 55382297859, 55171536613, 54960079660, 54747926647, 54535076862, 54321529383, 54107283223,
  53892337333, 53676690599, 53460342001, 53243290288, 53025534141, 52807072169, 52587902908, 52368024994, 52147436809, 51926136659,
  51704122767, 51481393538, 51257947166, 51033781354, 50808894136, 50583283357, 50356946593, 50129881637, 49902085837, 49673556835,
  49444291716, 49214287753, 48983542018, 48752051444, 48519812866, 48286822958, 48053078222, 47818575041, 47583309646, 47347278107,
  47110476343, 46872900054, 46634544944, 46395406323, 46155479293, 45914758735, 45673239295, 45430915367, 45187781080, 44943830275,
  44699056491, 44453452936, 44207012552, 43959727782, 43711590653, 43462592737, 43212725105, 42961978276, 42710342162, 42457805994,
  42204358275, 41949986587, 41694677524, 41438416535, 41181187723, 40922973603, 40663754732, 40403509267, 40142212298, 39879834127,
  39616980308, 39353658763, 39089856113, 38825553373, 38560758486, 38295468570, 38029774321, 37763501438, 37496730207, 37229457617,
  36961680614, 36693396104, 36424600948, 36155291965, 35885465928, 35615113663, 35344237756, 35072834840, 34800901497, 34528434261,
  34255429611, 33981877786, 33707781358, 33433136645, 33157939922, 32882187381, 32605868700, 32328986438, 32051536631, 31773515223,
  31494918106, 31215741105, 30935979977, 30655630405, 30374681074, 30093134459, 29810986022, 29528231143, 29244865122, 28960883178,
  28676368217, 28391388617, 28105763039, 27819501096, 27532582509, 27245001778, 26956768690, 26667862157, 26378276385, 26088100492,
  25797233284, 25505668581, 25213400107, 24920421425, 24626725979, 24332307091, 24037175059, 23741305721, 23444691955, 23147326445,
  22849219745, 22550346176, 22250697948, 21950285768, 21649082699, 21347137934, 21044404614, 20740854484, 20436478538, 20131267498,
  19825211868, 19518322758, 19210569256, 18901941082, 18592427694, 18282018213, 17970723950, 17658510890, 17345367178, 17031280625,
  16716272973, 16400315072, 16083341539, 15765392922, 15446442749, 15126453904, 14805452248, 14483377620, 14160265444, 13836041324,
  13510726462, 13184292066, 12856717313, 12527986294, 12198074735, 11866957159, 11534614668, 11201023628, 10866159540, 10529998678,
  10192508733, 9853685667, 9513474150, 9171842354, 8828756719, 8484181512, 8138078538, 7790408018, 7441126396, 7090188247,
  6737544232, 6383152905, 6026942402, 5668850924, 5308811444, 4946750439, 4582587220, 4216233361, 3847590302, 3476552481,
  3102988804, 2726758307, 2347698886, 1965620957, 1580301998, 1191470349, 798794231, 401853179, 0]

private def c170_m0 : List Nat :=
[0, 300441443, 600276581, 899505340, 1198127644, 1496143420, 1793552594, 2090355091, 2386550838, 2682139762,
  2977121789, 3271496846, 3565264860, 3858425758, 4150979468, 4442925917, 4734265033, 5024996743, 5315120976, 5604637661,
  5893546725, 6181848098, 6469541708, 6756627485, 7043105357, 7328975255, 7614237107, 7898890844, 8182936396, 8466373693,
  8749202665, 9031423243, 9313035358, 9594038941, 9874433923, 10154220236, 10433397811, 10711966580, 10989926475, 11267277428,
  11544019372, 11820152239, 12095675963, 12370590476, 12644895712, 12918591604, 13191678086, 13464155092, 13736022556, 14007280412,
  14277928595, 14547967040, 14817395682, 15086214456, 15354423298, 15622022143, 15889010927, 16155389587, 16421158059, 16686316279,
  16950864185, 17214801713, 17478128801, 17740845386, 18002951406, 18264446799, 18525331504, 18785605458, 19045268601, 19304320872,
  19562762209, 19820592553, 20077811843, 20334420019, 20590417021, 20845802790, 21100577266, 21354740390, 21608292104, 21861232349,
  22113561066, 22365278198, 22616383687, 22866877475, 23116759505, 23366029720, 23614688063, 23862734477, 24110168907, 24356991296,
  24603201589, 24848799730, 25093785664, 25338159336, 25581920691, 25825069675, 26067606233, 26309530312, 26550841858, 26791540818,
  27031627138, 27271100765, 27509961647, 27748209732, 27985844967, 28222867300, 28459276680, 28695073056, 28930256376, 29164826590,
  29398783646, 29632127495, 29864858086, 30096975370, 30328479297, 30559369818, 30789646883, 31019310444, 31248360452, 31476796858,
  31704619614, 31931828673, 32158423987, 32384405508, 32609773189, 32834526983, 33058666843, 33282192723, 33505104576, 33727402356,
  33949086017, 34170155513, 34390610799, 34610451829, 34829678558, 35048290941, 35266288934, 35483672491, 35700441568, 35916596121,
  36132136106, 36347061478, 36561372194, 36775068210, 36988149483, 37200615969, 37412467625, 37623704408, 37834326275, 38044333183,
  38253725090, 38462501954, 38670663732, 38878210382, 39085141862, 39291458131, 39497159147, 39702244868, 39906715254, 40110570263,
  40313809854, 40516433987, 40718442621, 40919835716, 41120613232, 41320775128, 41520321365, 41719251904, 41917566705, 42115265728,
  42312348935, 42508816287, 42704667746, 42899903273, 43094522830, 43288526379, 43481913882, 43674685302, 43866840602, 44058379745,
  44249302694, 44439609413, 44629299866, 44818374016, 45006831828, 45194673266, 45381898296, 45568506882, 45754498990, 45939874585,
  46124633634, 46308776102, 46492301956, 46675211163, 46857503690, 47039179505, 47220238575, 47400680869, 47580506354, 47759715000,
  47938306775, 48116281649, 48293639592, 48470380573, 48646504563, 48822011533, 48996901454, 49171174297, 49344830033, 49517868635,
  49690290076, 49862094328, 50033281364, 50203851158, 50373803684, 50543138916, 50711856829, 50879957398, 51047440598, 51214306405,
  51380554795, 51546185745, 51711199231, 51875595231, 52039373723, 52202534685, 52365078095, 52527003932, 52688312175, 52849002804,
  53009075799, 53168531141, 53327368810, 53485588788, 53643191056, 53800175596, 53956542390, 54112291422, 54267422674, 54421936130,
  54575831773, 54729109588, 54881769560, 55033811674, 55185235915, 55336042269, 55486230722, 55635801260, 55784753870, 55933088540,
  56080805256, 56227904007, 56374384781, 56520247567, 56665492353, 56810119128, 56954127882, 57097518605, 57240291286, 57382445916,
  57523982486, 57664900986, 57805201408, 57944883743, 58083947983, 58222394119, 58360222144, 58497432050, 58634023829, 58769997474,
  58905352978, 59040090334, 59174209535, 59307710574, 59440593445, 59572858141, 59704504656, 59835532983, 59965943117, 60095735051,
  60224908778, 60353464293, 60481401589, 60608720660, 60735421500, 60861504102, 60986968460, 61111814567, 61236042417, 61359652002,
  61482643315, 61605016349, 61726771096, 61847907548, 61968425696, 62088325532, 62207607047, 62326270231, 62444315074, 62561741566,
  62678549696, 62794739451, 62910310820, 63025263789, 63139598345, 63253314474, 63366412162, 63478891394, 63590752154, 63701994428,
  63812618199, 63922623453, 64032010173, 64140778343, 64248927948, 64356458972, 64463371399, 64569665214, 64675340401, 64780396945,
  64884834830, 64988654043, 65091854568, 65194436392, 65296399500, 65397743880, 65498469518, 65598576402, 65698064520, 65796933861,
  65895184414, 65992816169, 66089829115, 66186223244, 66281998548, 66377155019, 66471692650, 66565611434, 66658911367, 66751592443,
  66843654658, 66935098009, 67025922494, 67116128111, 67205714859, 67294682739, 67383031751, 67470761897, 67557873180, 67644365603,
  67730239171, 67815493890, 67900129765, 67984146804, 68067545015, 68150324408, 68232484992, 68314026778, 68394949778, 68475254005,
  68554939473, 68634006197, 68712454192, 68790283475, 68867494063, 68944085975, 69020059230, 69095413849, 69170149853, 69244267264,
  69317766105, 69390646400, 69462908174, 69534551453, 69605576263, 69675982632, 69745770588, 69814940160, 69883491379, 69951424274,
  70018738878, 70085435223, 70151513341, 70216973267, 70281815035, 70346038681, 70409644241, 70472631751, 70535001249, 70596752773,
  70657886361, 70718402053, 70778299889, 70837579910, 70896242156, 70954286669, 71011713491, 71068522664, 71124714231, 71180288236,
  71235244721, 71289583731, 71343305310, 71396409502, 71448896351, 71500765902, 71552018200, 71602653290, 71652671216, 71702072024,
  71750855758, 71799022463, 71846572183, 71893504963, 71939820847, 71985519879, 72030602102, 72075067560, 72118916295, 72162148349,
  72204763764, 72246762581, 72288144840, 72328910581, 72369059843, 72408592664, 72447509080, 72485809128, 72523492842, 72560560257,
  72597011405, 72632846318, 72668065025, 72702667555, 72736653935, 72770024191, 72802778347, 72834916424, 72866438443, 72897344422,
  72927634377, 72957308322, 72986366269, 73014808227, 73042634204, 73069844203, 73096438227, 73122416274, 73147778340, 73172524418,
  73196654497, 73220168564, 73243066601, 73265348588, 73287014499, 73308064306, 73328497976, 73348315471, 73367516750, 73386101765,
  73404070465, 73421422792, 73438158683, 73454278070, 73469780878, 73484667026, 73498936426, 73512588982, 73525624591, 73538043142,
  73549844514, 73561028578, 73571595213, 73581544309, 73590875765, 73599589494, 73607685417, 73615163464, 73622023572, 73628265687,
  73633889763, 73638895762, 73643283654, 73647053415, 73650205030, 73652738490, 73654653794, 73655950948, 73656629964, 73656690861,
  73656133663, 73654958403, 73653165118, 73650753852, 73647724654, 73644077578, 73639812686, 73634930045, 73629429728, 73623311812,
  73616576379, 73609223516, 73601253315, 73592665873, 73583461290, 73573639671, 73563201124, 73552145762, 73540473702, 73528185064,
  73515279972, 73501758553, 73487620938, 73472867261, 73457497660, 73441512274, 73424911245, 73407694718, 73389862843, 73371415771,
  73352353653, 73332676644, 73312384900, 73291478579, 73269957842, 73247822849, 73225073764, 73201710751, 73177733974, 73153143601,
  73127939798, 73102122733, 73075692575, 73048649493, 73020993656, 72992725234, 72963844396, 72934351312, 72904246151, 72873529082,
  72842200273, 72810259892, 72777708106, 72744545081, 72710770983, 72676385975, 72641390219, 72605783877, 72569567108, 72532740069,
  72495302916, 72457255803, 72418598885, 72379332319, 72339456259, 72298970858, 72257876263, 72216172620, 72173860070, 72130938751,
  72087408796, 72043270338, 71998523505, 71953168421, 71907205205, 71860633970, 71813454825, 71765667874, 71717273215, 71668270942,
  71618661141, 71568443893, 71517619274, 71466187353, 71414148192, 71361501847, 71308248368, 71254387798, 71199920175, 71144845528,
  71089163878, 71032875239, 70975979615, 70918477004, 70860367393, 70801650762, 70742327080, 70682396307, 70621858393, 70560713279,
  70498960895, 70436601160, 70373633983, 70310059262, 70245876883, 70181086720, 70115688635, 70049682476, 69983068079, 69915845266,
  69848013846, 69779573614, 69710524349, 69640865816, 69570597763, 69499719924, 69428232015, 69356133735, 69283424764, 69210104766,
  69136173384, 69061630243, 68986474946, 68910707077, 68834326197, 68757331844, 68679723534, 68601500756, 68522662975, 68443209628,
  68363140125, 68282453847, 68201150144, 68119228335, 68036687704, 67953527501, 67869746938, 67785345188, 67700321383, 67614674609,
  67528403906, 67441508264, 67353986619, 67265837848, 67177060766, 67087654117, 66997616571, 66906946712, 66815643030, 66723703906,
  66631127589, 66537915546, 66444069226, 66349590419, 66254481067, 66158742545, 66062376209, 65965383370, 65867765347, 65769523440,
  65670658930, 65571173080, 65471067108, 65370342238, 65268999678, 65167040614, 65064466216, 64961277608, 64857475867, 64753062106,
  64648037474, 64542402991, 64436159632, 64329308462, 64221850499, 64113786772, 64005118430, 63895846405, 63785971582, 63675494855,
  63564417156, 63452739341, 63340462245, 63227586685, 63114113458, 63000043342, 62885377124, 62770115574, 62654259409, 62537809328,
  62420766040, 62303130235, 62184902645, 62066083919, 61946674591, 61826675238, 61706086416, 61584909213, 61463143684, 61340790355,
  61217849734, 61094322306, 60970208535, 60845508864, 60720223715, 60594353488, 60467898527, 60340859190, 60213235811, 60085028704,
  59956238159, 59826864445, 59696907772, 59566368362, 59435246416, 59303542111, 59171255601, 59038386977, 58904936347, 58770903792,
  58636289372, 58501093119, 58365315043, 58228955127, 58092013330, 57954489544, 57816383677, 57677695609, 57538425196, 57398572265,
  57258136616, 57117118540, 56975518726, 56833336794, 56690572421, 56547225168, 56403294566, 56258780206, 56113681557, 55967998057,
  55821729673, 55674875775, 55527435701, 55379408756, 55230794211, 55081591303, 54931799234, 54781417271, 54630444544, 54478880145,
  54326723129, 54173972619, 54020627590, 53866686980, 53712149794, 53557014885, 53401281402, 53244948224, 53088014070, 52930477613,
  52772337479, 52613592247, 52454240569, 52294280923, 52133711736, 51972531382, 51810738180, 51648330526, 51485306624, 51321664620,
  51157402599, 50992518785, 50827011240, 50660877654, 50494115968, 50326723979, 50158699280, 49990039628, 49820742442, 49650805362,
  49480225605, 49309000528, 49137127336, 48964603126, 48791424919, 48617589611, 48443093965, 48267934653, 48092108226, 47915611112,
  47738439619, 47560589888, 47382058057, 47202839962, 47022931275, 46842327497, 46661023944, 46479015734, 46296297780, 46112864767,
  45928711145, 45743831105, 45558218628, 45371867306, 45184770405, 44996920836, 44808311116, 44618933331, 44428779092, 44237839478,
  44046104996, 43853565436, 43660209815, 43466026257, 43271001834, 43075122376, 42878372187, 42680733690, 42482186897, 42282707749,
  42082840801, 41882584311, 41681998119, 41481109471, 41279823946, 41078139741, 40876050767, 40673559449, 40470663928, 40267362324,
  40063652736, 39859528857, 39654993138, 39450043619, 39244678317, 39038895231, 38832687816, 38626049441, 38418987150, 38211508068,
  38003591585, 37795230842, 37586442387, 37377219327, 37167564202, 36957498702, 36746987051, 36536022105, 36324606355, 36112747230,
  35900432524, 35687659807, 35474426610, 35260730456, 35046568826, 34831944273, 34616854249, 34401291000, 34185251870, 33968739447,
  33751751042, 33534294575, 33316356665, 33097918324, 32878987492, 32659561285, 32439730395, 32219320519, 31998411940, 31777001644,
  31555086574, 31332663633, 31109729679, 30886281527, 30662315947, 30437823762, 30212807555, 29987263955, 29761189541, 29534580843,
  29307434337, 29079740258, 28851501174, 28622713400, 28393373207, 28163476783, 27933013801, 27701986817, 27470391862, 27238224877,
  27005481749, 26772158298, 26538250277, 26303753364, 26068656241, 25832961376, 25596664226, 25359760167, 25122244494, 24884112421,
  24645446848, 24406316147, 24166538975, 23926124938, 23685053752, 23443319910, 23200933193, 22957872507, 22714132052, 22469800938,
  22224777966, 21979056948, 21732631600, 21485495479, 21237642020, 20989064539, 20739773325, 20489744208, 20238970058, 19987443550,
  19735175230, 19482139408, 19228328285, 18973752560, 18718385285, 18462275642, 18205376762, 17947660378, 17689117474, 17429738760,
  17169514727, 16908456474, 16646533075, 16383734236, 16120049402, 15855467679, 15590000363, 15323613424, 15056294990, 14788032856,
  14518848746, 14248713491, 13977561690, 13705433871, 13432303540, 13158133562, 12882949772, 12606691987, 12329395606, 12050986207,
  11771484964, 11490863056, 11209099630, 10926178744, 10642076090, 10356766155, 10070230003, 9782443959, 9493383480, 9203024795,
  8911335545, 8618311640, 8323897692, 8028061811, 7730770373, 7431987572, 7131675136, 6829793200, 6526298116, 6221144356,
  5914282468, 5605670880, 5295237589, 4982920637, 4668652817, 4352360403, 4033962469, 3713370314, 3390485052, 3065200731,
  2737385779, 2406898635, 2073576428, 1737228550, 1397631047, 1054510111, 707530381, 356264229, 0]

private def c170_out : List Nat :=
[0, 295164821, 589729615, 883694356, 1177059018, 1469823574, 1761987999, 2053552267, 2344516352, 2634880228,
  2924643869, 3213807250, 3502370345, 3790333129, 4077695575, 4364457659, 4650619355, 4936180638, 5221141482, 5505501862,
  5789261753, 6072421130, 6354979968, 6636938242, 6918295927, 7199052998, 7479209430, 7758765199, 8037720280, 8316074648,
  8593828279, 8870981148, 9147533231, 9423484503, 9698834941, 9973584520, 10247733216, 10521281004, 10794227861, 11066573763,
  11338318686, 11609462607, 11880005501, 12149947345, 12419288116, 12688027790, 12956166343, 13223703752, 13490639994, 13756975046,
  14022708885, 14287841488, 14552372831, 14816302892, 15079631649, 15342359078, 15604485157, 15866009864, 16126933176, 16387255071,
  16646975526, 16906094520, 17164612030, 17422528035, 17679842512, 17936555440, 18192666798, 18448176563, 18703084714, 18957391230,
  19211096090, 19464199272, 19716700756, 19968600520, 20219898543, 20470594805, 20720689285, 20970181963, 21219072818, 21467361829,
  21715048977, 21962134241, 22208617601, 22454499038, 22699778531, 22944456061, 23188531608, 23432005153, 23674876676, 23917146158,
  24158813580, 24399878923, 24640342167, 24880203294, 25119462286, 25358119123, 25596173787, 25833626260, 26070476523, 26306724559,
  26542370349, 26777413875, 27011855119, 27245694064, 27478930691, 27711564984, 27943596924, 28175026495, 28405853679, 28636078459,
  28865700818, 29094720740, 29323138207, 29550953202, 29778165709, 30004775712, 30230783193, 30456188137, 30680990527, 30905190347,
  31128787581, 31351782212, 31574174225, 31795963604, 32017150333, 32237734396, 32457715778, 32677094463, 32895870435, 33114043679,
  33331614179, 33548581920, 33764946886, 33980709062, 34195868433, 34410424983, 34624378698, 34837729561, 35050477558, 35262622673,
  35474164891, 35685104197, 35895440576, 36105174012, 36314304491, 36522831997, 36730756515, 36938078029, 37144796525, 37350911987,
  37556424400, 37761333749, 37965640019, 38169343194, 38372443260, 38574940201, 38776834002, 38978124648, 39178812124, 39378896414,
  39578377504, 39777255378, 39975530021, 40173201419, 40370269556, 40566734417, 40762595988, 40957854253, 41152509198, 41346560808,
  41540009068, 41732853963, 41925095478, 42116733599, 42307768311, 42498199600, 42688027452, 42877251852, 43065872785, 43253890238,
  43441304196, 43628114645, 43814321572, 43999924962, 44184924802, 44369321078, 44553113776, 44736302883, 44918888386, 45100870271,
  45282248526, 45463023137, 45643194091, 45822761376, 46001724980, 46180084889, 46357841092, 46534993577, 46711542331, 46887487343,
  47062828601, 47237566093, 47411699809, 47585229737, 47758155866, 47930478185, 48102196684, 48273311352, 48443822179, 48613729155,
  48783032271, 48951731516, 49119826881, 49287318357, 49454205935, 49620489606, 49786169361, 49951245192, 50115717091, 50279585049,
  50442849059, 50605509114, 50767565206, 50929017328, 51089865473, 51250109634, 51409749805, 51568785979, 51727218151, 51885046315,
  52042270466, 52198890598, 52354906706, 52510318785, 52665126830, 52819330837, 52972930802, 53125926721, 53278318590, 53430106406,
  53581290166, 53731869866, 53881845503, 54031217075, 54179984579, 54328148013, 54475707375, 54622662664, 54769013877, 54914761013,
  55059904071, 55204443049, 55348377947, 55491708764, 55634435499, 55776558151, 55918076721, 56058991208, 56199301612, 56339007933,
  56478110172, 56616608329, 56754502404, 56891792397, 57028478309, 57164560141, 57300037894, 57434911568, 57569181164, 57702846684,
  57835908127, 57968365495, 58100218789, 58231468009, 58362113156, 58492154231, 58621591235, 58750424168, 58878653031, 59006277824,
  59133298547, 59259715200, 59385527783, 59510736296, 59635340739, 59759341110, 59882737409, 60005529634, 60127717784, 60249301857,
  60370281851, 60490657763, 60610429589, 60729597327, 60848160972, 60966120520, 61083475965, 61200227302, 61316374525, 61431917626,
  61546856598, 61661191433, 61774922121, 61888048652, 62000571016, 62112489201, 62223803195, 62334512986, 62444618561, 62554119907,
  62663017010, 62771309856, 62878998431, 62986082721, 63092562711, 63198438387, 63303709734, 63408376736, 63512439380, 63615897650,
  63718751532, 63821001011, 63922646073, 64023686704, 64124122889, 64223954615, 64323181869, 64421804637, 64519822907, 64617236666,
  64714045902, 64810250603, 64905850758, 65000846357, 65095237389, 65189023845, 65282205715, 65374782991, 65466755665, 65558123730,
  65648887179, 65739046006, 65828600205, 65917549771, 66005894701, 66093634990, 66180770637, 66267301639, 66353227994, 66438549703,
  66523266765, 66607379181, 66690886953, 66773790084, 66856088576, 66937782434, 67018871663, 67099356268, 67179236255, 67258511632,
  67337182406, 67415248587, 67492710184, 67569567207, 67645819667, 67721467577, 67796510948, 67870949795, 67944784131, 68018013972,
  68090639333, 68162660231, 68234076683, 68304888707, 68375096322, 68444699547, 68513698402, 68582092908, 68649883086, 68717068959,
  68783650549, 68849627880, 68915000975, 68979769860, 69043934559, 69107495099, 69170451505, 69232803805, 69294552027, 69355696198,
  69416236347, 69476172503, 69535504696, 69594232955, 69652357311, 69709877794, 69766794435, 69823107266, 69878816318, 69933921623,
  69988423214, 70042321122, 70095615380, 70148306020, 70200393074, 70251876575, 70302756556, 70353033049, 70402706086, 70451775699,
  70500241921, 70548104783, 70595364317, 70642020554, 70688073525, 70733523261, 70778369792, 70822613147, 70866253355, 70909290444,
  70951724442, 70993555376, 71034783272, 71075408156, 71115430052, 71154848983, 71193664972, 71231878040, 71269488207, 71306495492,
  71342899912, 71378701484, 71413900222, 71448496140, 71482489249, 71515879559, 71548667078, 71580851813, 71612433768, 71643412944,
  71673789342, 71703562960, 71732733793, 71761301835, 71789267075, 71816629502, 71843389100, 71869545851, 71895099735, 71920050727,
  71944398800, 71968143923, 71991286061, 72013825176, 72035761225, 72057094162, 72077823937, 72097950494, 72117473774, 72136393712,
  72154710237, 72172423275, 72189532744, 72206038558, 72221940624, 72237238842, 72251933105, 72266023299, 72279509303, 72292390986,
  72304668209, 72316340824, 72327408691, 72337871680, 72347729672, 72356982559, 72365630242, 72373672631, 72381109643, 72387941204,
  72394167246, 72399787711, 72404802547, 72409211709, 72413015161, 72416212872, 72418804819, 72420790986, 72422171363, 72422945947,
  72423114739, 72422677750, 72421634993, 72419986490, 72417732266, 72414872353, 72411406789, 72407335617, 72402658886, 72397376650,
  72391488966, 72384995898, 72377897514, 72370193885, 72361885087, 72352971201, 72343452310, 72333328502, 72322599869, 72311266506,
  72299328511, 72286785986, 72273639037, 72259887772, 72245532302, 72230572742, 72215009208, 72198841819, 72182070699, 72164695971,
  72146717762, 72128136199, 72108951413, 72089163534, 72068772697, 72047779035, 72026182685, 72003983785, 71981182472, 71957778886,
  71933773166, 71909165454, 71883955891, 71858144618, 71831731778, 71804717512, 71777101963, 71748885272, 71720067581, 71690649031,
  71660629763, 71630009916, 71598789630, 71566969043, 71534548292, 71501527513, 71467906840, 71433686407, 71398866344, 71363446780,
  71327427844, 71290809660, 71253592355, 71215776058, 71177360895, 71138346989, 71098734461, 71058523426, 71017713998, 70976306286,
  70934300394, 70891696427, 70848494485, 70804694662, 70760297048, 70715301729, 70669708784, 70623518288, 70576730312, 70529344919,
  70481362167, 70432782109, 70383604791, 70333830254, 70283458531, 70232489649, 70180923629, 70128760486, 70076000227, 70022642854,
  69968688359, 69914136726, 69858987932, 69803241944, 69746898722, 69689958215, 69632420365, 69574285102, 69515552348, 69456222014,
  69396294002, 69335768201, 69274644492, 69212922745, 69150602816, 69087684550, 69024167780, 68960052326, 68895337995, 68830024581,
  68764111864, 68697599609, 68630487567, 68562775474, 68494463050, 68425550000, 68356036011, 68285920753, 68215203879, 68143885023,
  68071963800, 67999439805, 67926312614, 67852581782, 67778246842, 67703307304, 67627762654, 67551612353, 67474855838, 67397492518,
  67319521775, 67240942961, 67161755398, 67081958376, 67001551152, 66920532947, 66838902945, 66756660291, 66673804088, 66590333396,
  66506247226, 66421544540, 66336224246, 66250285194, 66163726169, 66076545889, 65988742996, 65900316046, 65811263502, 65721583717,
  65631274912, 65540338506, 65448775899, 65356588836, 65263779211, 65170348351, 65076297565, 64981628119, 64886341286, 64790438319,
  64693920454, 64596788909, 64499044856, 64400689475, 64301723929, 64202149360, 64101966894, 64001177611, 63899782545, 63797782766,
  63695179379, 63591973362, 63488165647, 63383757257, 63278749169, 63173142369, 63066937964, 62960136846, 62852739859, 62744747855,
  62636161727, 62526982290, 62417210339, 62306846651, 62195891984, 62084347076, 61972212676, 61859489513, 61746178268, 61632279600,
  61517794180, 61402722660, 61287065735, 61170824015, 61053997998, 60936588223, 60818595210, 60700020009, 60580862640, 60461123593,
  60340803339, 60219902327, 60098420986, 59976359723, 59853718926, 59730498959, 59606700132, 59482322768, 59357367167, 59231833608,
  59105722348, 58979033622, 58851767606, 58723924489, 58595504439, 58466507600, 58336934093, 58206783977, 58076057326, 57944754191,
  57812874598, 57680418549, 57547386021, 57413776967, 57279591314, 57144828922, 57009489669, 56873573405, 56737079954, 56600009113,
  56462360653, 56324134833, 56185332314, 56045952685, 55905995595, 55765460575, 55624347127, 55482654812, 55340383072, 55197531315,
  55054099480, 54910086909, 54765492912, 54620316765, 54474557713, 54328214964, 54181287693, 54033775140, 53885676407, 53736990560,
  53587716627, 53437853703, 53287400738, 53136356643, 52984720397, 52832490827, 52679667057, 52526247939, 52372232167, 52217618388,
  52062405203, 51906591166, 51750174905, 51593154872, 51435529470, 51277297047, 51118455899, 50959004397, 50798940722, 50638262995,
  50476969278, 50315057770, 50152526511, 49989373166, 49825595653, 49661191747, 49496159017, 49330495199, 49164197687, 48997264099,
  48829691630, 48661477615, 48492619236, 48323113568, 48152957611, 47982148238, 47810682191, 47638556120, 47465766555, 47292309902,
  47118182449, 46943380314, 46767899616, 46591736169, 46414885626, 46237343466, 46059104984, 45880165279, 45700519243, 45520161542,
  45339086605, 45157288604, 44974761499, 44791498864, 44607493945, 44422739632, 44237228424, 44050952388, 43863903116, 43676071668,
  43487448532, 43298023480, 43107785510, 42916722726, 42724822183, 42532069693, 42338449542, 42143944134, 41948533463, 41752193453,
  41555465642, 41358348290, 41160901236, 40963151726, 40765005339, 40566460272, 40367510436, 40168158256, 39968401873, 39768239407,
  39567668957, 39366684216, 39165287635, 38963477253, 38761251089, 38558607141, 38355538863, 38152039626, 37948116472, 37743776528,
  37538999183, 37333777578, 37128128260, 36922044338, 36715528351, 36508601989, 36301229475, 36093403666, 35885127054, 35676407066,
  35467231497, 35257597918, 35047503859, 34836946843, 34625924350, 34414438935, 34202488049, 33990063938, 33777163946, 33563790660,
  33349941393, 33135624064, 32920825292, 32705526089, 32489734395, 32273447325, 32056755573, 31839484835, 31621715394, 31403444236,
  31184668304, 30965384500, 30745589684, 30525280670, 30304454228, 30083101181, 29861224112, 29638819650, 29415884374, 29192414814,
  28968407446, 28743852505, 28518752559, 28293103923, 28066902868, 27840145581, 27612821737, 27384933891, 27156478074, 26927450227,
  26697846237, 26467661924, 26236893040, 26005535265, 25773577280, 25541021553, 25307863541, 25074098620, 24839722085, 24604729149,
  24369202714, 24133211151, 23896573117, 23659298218, 23421366170, 23182771466, 22943523887, 22703602339, 22463001022, 22221809046,
  21979925211, 21737343331, 21494057121, 21250060137, 21005345816, 20759907473, 20513755397, 20266865418, 20019230406, 19770843036,
  19521713853, 19271817169, 19021145184, 18769708597, 18517480460, 18264509955, 18010750213, 17756172967, 17500769201, 17244529625,
  16987444730, 16729525614, 16470741353, 16211081652, 15950535956, 15689093371, 15426765193, 15163517392, 14899338096, 14634215100,
  14368170127, 14101174010, 13833161347, 13564172666, 13294181473, 13023150632, 12751105980, 12477987333, 12203830090, 11928559829,
  11652197724, 11374714954, 11096090666, 10816308918, 10535345402, 10253174604, 9969777590, 9685130684, 9399209343, 9111989796,
  8823439684, 8533554917, 8242280107, 7949583364, 7655431064, 7359787401, 7062614103, 6763871305, 6463515359, 6161500737,
  5857777987, 5552305537, 5245011383, 4935833569, 4624704887, 4311551611, 3996292815, 3678839798, 3359093674, 3036948491,
  2712272677, 2384924671, 2054741602, 1721532862, 1385074497, 1045092698, 701252106, 353125091, 0]

private def c171_out : List Nat :=
[0, 292785192, 584974303, 876567317, 1167564220, 1457964996, 1747769631, 2036978110, 2325590418, 2613606541,
  2901026463, 3187850170, 3474077647, 3759708879, 4044743851, 4329182549, 4613024959, 4896271065, 5178920853, 5460974308,
  5742431416, 6023292163, 6303556533, 6583224513, 6862296088, 7140771243, 7418649964, 7695932237, 7972618047, 8248707380,
  8524200222, 8799096559, 9073396377, 9347099661, 9620206397, 9892716571, 10164630169, 10435947177, 10706667581, 10976791367,
  11246318522, 11515249031, 11783582881, 12051320058, 12318460548, 12585004337, 12850951412, 13116301759, 13381055364, 13645212215,
  13908772297, 14171735597, 14434102102, 14695871799, 14957044674, 15217620714, 15477599906, 15736982237, 15995767694, 16253956264,
  16511547933, 16768542689, 17024940520, 17280741412, 17535945353, 17790552330, 18044562330, 18297975341, 18550791351, 18803010347,
  19054632316, 19305657247, 19556085127, 19805915944, 20055149686, 20303786341, 20551825897, 20799268343, 21046113666, 21292361855,
  21538012898, 21783066783, 22027523499, 22271383034, 22514645377, 22757310517, 22999378442, 23240849141, 23481722603, 23721998817,
  23961677772, 24200759457, 24439243861, 24677130974, 24914420785, 25151113283, 25387208457, 25622706297, 25857606793, 26091909934,
  26325615710, 26558724111, 26791235126, 27023148745, 27254464959, 27485183757, 27715305129, 27944829065, 28173755556, 28402084592,
  28629816163, 28856950259, 29083486871, 29309425989, 29534767604, 29759511706, 29983658286, 30207207334, 30430158841, 30652512798,
  30874269195, 31095428023, 31315989272, 31535952934, 31755318999, 31974087458, 32192258302, 32409831521, 32626807106, 32843185048,
  33058965338, 33274147966, 33488732923, 33702720200, 33916109788, 34128901677, 34341095857, 34552692319, 34763691054, 34974092053,
  35183895305, 35393100801, 35601708532, 35809718488, 36017130659, 36223945036, 36430161608, 36635780366, 36840801301, 37045224402,
  37249049659, 37452277063, 37654906603, 37856938270, 38058372054, 38259207944, 38459445931, 38659086005, 38858128155, 39056572371,
  39254418644, 39451666963, 39648317318, 39844369699, 40039824096, 40234680499, 40428938898, 40622599282, 40815661642, 41008125967,
  41199992248, 41391260475, 41581930637, 41772002725, 41961476729, 42150352639, 42338630445, 42526310138, 42713391708, 42899875145,
  43085760440, 43271047583, 43455736564, 43639827375, 43823320006, 44006214448, 44188510692, 44370208728, 44551308548, 44731810143,
  44911713505, 45091018624, 45269725493, 45447834102, 45625344444, 45802256510, 45978570293, 46154285784, 46329402976, 46503921861,
  46677842431, 46851164679, 47023888598, 47196014181, 47367541421, 47538470311, 47708800845, 47878533016, 48047666818, 48216202245,
  48384139290, 48551477948, 48718218213, 48884360080, 49049903544, 49214848599, 49379195241, 49542943465, 49706093266, 49868644640,
  50030597582, 50191952089, 50352708157, 50512865782, 50672424961, 50831385690, 50989747966, 51147511787, 51304677150, 51461244052,
  51617212491, 51772582464, 51927353970, 52081527007, 52235101574, 52388077669, 52540455290, 52692234437, 52843415109, 52993997305,
  53143981025, 53293366268, 53442153034, 53590341322, 53737931133, 53884922467, 54031315325, 54177109707, 54322305614, 54466903046,
  54610902004, 54754302490, 54897104504, 55039308048, 55180913123, 55321919730, 55462327871, 55602137547, 55741348760, 55879961512,
  56017975804, 56155391639, 56292209017, 56428427941, 56564048413, 56699070434, 56833494006, 56967319131, 57100545811, 57233174047,
  57365203841, 57496635194, 57627468108, 57757702584, 57887338623, 58016376226, 58144815393, 58272656126, 58399898425, 58526542290,
  58652587721, 58778034717, 58902883278, 59027133404, 59150785092, 59273838342, 59396293151, 59518149517, 59639407437, 59760066907,
  59880127924, 59999590483, 60118454580, 60236720209, 60354387363, 60471456036, 60587926220, 60703797906, 60819071086, 60933745749,
  61047821884, 61161299481, 61274178527, 61386459009, 61498140915, 61609224231, 61719708943, 61829595037, 61938882498, 62047571312,
  62155661464, 62263152939, 62370045722, 62476339798, 62582035151, 62687131766, 62791629628, 62895528722, 62998829032, 63101530544,
  63203633243, 63305137115, 63406042146, 63506348321, 63606055627, 63705164050, 63803673578, 63901584198, 63998895897, 64095608664,
  64191722488, 64287237358, 64382153264, 64476470195, 64570188143, 64663307098, 64755827053, 64847748000, 64939069932, 65029792843,
  65119916727, 65209441579, 65298367395, 65386694171, 65474421904, 65561550592, 65648080233, 65734010826, 65819342371, 65904074868,
  65988208319, 66071742725, 66154678090, 66237014417, 66318751710, 66399889974, 66480429215, 66560369439, 66639710653, 66718452866,
  66796596086, 66874140322, 66951085585, 67027431886, 67103179236, 67178327648, 67252877135, 67326827711, 67400179390, 67472932188,
  67545086120, 67616641203, 67687597454, 67757954892, 67827713534, 67896873400, 67965434510, 68033396884, 68100760543, 68167525508,
  68233691802, 68299259448, 68364228468, 68428598887, 68492370729, 68555544018, 68618118780, 68680095041, 68741472827, 68802252164,
  68862433080, 68922015601, 68980999756, 69039385572, 69097173077, 69154362300, 69210953270, 69266946015, 69322340564, 69377136946,
  69431335190, 69484935326, 69537937382, 69590341388, 69642147372, 69693355363, 69743965390, 69793977481, 69843391664, 69892207967,
  69940426418, 69988047044, 70035069872, 70081494928, 70127322237, 70172551825, 70217183716, 70261217933, 70304654500, 70347493439,
  70389734771, 70431378517, 70472424696, 70512873326, 70552724425, 70591978008, 70630634090, 70668692685, 70706153805, 70743017460,
  70779283659, 70814952410, 70850023718, 70884497587, 70918374019, 70951653015, 70984334572, 71016418686, 71047905350, 71078794556,
  71109086292, 71138780545, 71167877298, 71196376532, 71224278225, 71251582351, 71278288883, 71304397788, 71329909031, 71354822574,
  71379138374, 71402856385, 71425976556, 71448498833, 71470423156, 71491749462, 71512477682, 71532607742, 71552139563, 71571073060,
  71589408143, 71607144715, 71624282672, 71640821905, 71656762296, 71672103720, 71686846043, 71700989123, 71714532809, 71727476958,
  71739821436, 71751566119, 71762710892, 71773255652, 71783200305, 71792544764, 71801288950, 71809432791, 71816976224, 71823919193,
  71830261649, 71836003549, 71841144859, 71845685550, 71849625600, 71852964994, 71855703723, 71857841784, 71859379179, 71860315918,
  71860652016, 71860387492, 71859522373, 71858056689, 71855990476, 71853323777, 71850056638, 71846189112, 71841721255, 71836653127,
  71830984794, 71824716325, 71817847793, 71810379276, 71802310854, 71793642611, 71784374636, 71774507020, 71764039857, 71752973246,
  71741307287, 71729042084, 71716177745, 71702714378, 71688652095, 71673991010, 71658731241, 71642872907, 71626416129, 71609361028,
  71591707729, 71573456357, 71554607040, 71535159906, 71515115085, 71494472708, 71473232906, 71451395812, 71428961559, 71405930282,
  71382302114, 71358077190, 71333255645, 71307837614, 71281823231, 71255212631, 71228005947, 71200203313, 71171804863, 71142810728,
  71113221039, 71083035927, 71052255521, 71020879948, 70988909335, 70956343807, 70923183486, 70889428493, 70855078948, 70820134967,
  70784596668, 70748464172, 70711737596, 70674417055, 70636502660, 70597994518, 70558892734, 70519197408, 70478908636, 70438026513,
  70396551130, 70354482573, 70311820923, 70268566257, 70224718645, 70180278153, 70135244843, 70089618769, 70043399981, 69996588522,
  69949184429, 69901187734, 69852598462, 69803416631, 69753642253, 69703275334, 69652315874, 69600763864, 69548619288, 69495882121,
  69442552332, 69388629879, 69334114713, 69279006776, 69223306000, 69167012307, 69110125611, 69052645816, 68994572814, 68935906487,
  68876646707, 68816793337, 68756346224, 68695305206, 68633670109, 68571440744, 68508616912, 68445198398, 68381184975, 68316576402,
  68251372422, 68185572765, 68119177144, 68052185256, 67984596783, 67916411388, 67847628718, 67778248401, 67708270047, 67637693245,
  67566517565, 67494742556, 67422367747, 67349392642, 67275816723, 67201639447, 67126860247, 67051478527, 66975493666, 66898905012,
  66821711884, 66743913569, 66665509322, 66586498362, 66506879871, 66426652993, 66345816830, 66264370440, 66182312835, 66099642978,
  66016359777, 65932462084, 65847948687, 65762818306, 65677069587, 65590701091, 65503711285, 65416098530, 65327861056, 65239000258,
  65149517514, 65059414182, 64968691964, 64877352710, 64785397707, 64692828225, 64599645491, 64505850738, 64411445181, 64316430017,
  64220806425, 64124575541, 64027738508, 63930296450, 63832250474, 63733601669, 63634351078, 63534499701, 63434048572, 63332998761,
  63231351211, 63129106819, 63026266575, 62922831421, 62818802310, 62714180315, 62608966295, 62503161061, 62396765434, 62289780273,
  62182206362, 62074044466, 61965295330, 61855959681, 61746038227, 61635531686, 61524440758, 61412766093, 61300508322, 61187668087,
  61074246010, 60960242757, 60845658912, 60730494943, 60614751362, 60498428662, 60381527863, 60264048960, 60145992418, 60027358680,
  59908148170, 59788361291, 59667998425, 59547059933, 59425546156, 59303457378, 59180793897, 59057555991, 58933743914, 58809357899,
  58684398158, 58558864844, 58432758123, 58306078140, 58178825018, 58050998855, 57922599689, 57793627572, 57664082534, 57533964580,
  57403273691, 57272009824, 57140172911, 57007762859, 56874779510, 56741222721, 56607092324, 56472388123, 56337109898, 56201257401,
  56064830870, 55927830942, 55790257190, 55652109245, 55513386622, 55374088806, 55234215343, 55093765658, 54952739146, 54811135726,
  54668954725, 54526195440, 54382857132, 54238939032, 54094440335, 53949360202, 53803697860, 53657452398, 53510622870, 53363208291,
  53215207744, 53066620168, 52917444462, 52767679594, 52617324380, 52466377932, 52314839091, 52162706541, 52009978921, 51856654822,
  51702732790, 51548211442, 51393089224, 51237364531, 51081035704, 50924101032, 50766558878, 50608407417, 50449644765, 50290268977,
  50130278248, 49969670611, 49808443729, 49646595516, 49484123742, 49321025975, 49157299946, 48992943049, 48827952899, 48662326691,
  48496061760, 48329155287, 48161604348, 47993405943, 47824556948, 47655054107, 47484894073, 47314073379, 47142588437, 46970435539,
  46797610810, 46624110374, 46449930054, 46275065510, 46099512232, 45923265526, 45746320501, 45568672063, 45390314892, 45211243433,
  45031451874, 44850934194, 44669683985, 44487694516, 44304958702, 44121469068, 43937217708, 43752196246, 43566395775, 43379806821,
  43192419197, 43004221946, 42815203223, 42625350138, 42434648567, 42243082867, 42050635525, 41857286631, 41663012228, 41468351755,
  41273303481, 41077865666, 40882098149, 40686028176, 40489561326, 40292695795, 40095425496, 39897752853, 39699676007, 39501193077,
  39302302164, 39102996960, 38903279916, 38703149071, 38502602444, 38301638033, 38100249292, 37898429592, 37696185975, 37493525568,
  37290427760, 37086885692, 36882915911, 36678511526, 36473675076, 36268428250, 36062735273, 35856589001, 35649991926, 35442951475,
  35235455443, 35027501400, 34819086878, 34610209399, 34400866443, 34191060565, 33980789215, 33770044640, 33558824184, 33347130435,
  33134960704, 32922322912, 32709203676, 32495584010, 32281471852, 32066864319, 31851852104, 31636260903, 31420170999, 31203579377,
  30986482982, 30768878715, 30550763435, 30332133957, 30112987052, 29893313541, 29673116009, 29452391084, 29231135345, 29009345321,
  28787017490, 28564142085, 28340721676, 28116752577, 27892231059, 27667153309, 27441509002, 27215300693, 26988524413, 26761176102,
  26533251648, 26304746872, 26075657525, 25845979287, 25615700839, 25384824649, 25153346174, 24921260790, 24688563792, 24455250393,
  24221403494, 23987091468, 23752132970, 23516537608, 23280285096, 23043369928, 22805801886, 22567559874, 22328638093, 22089125653,
  21848921355, 21608019011, 21366412338, 21124094891, 20881060107, 20637301301, 20392828762, 20147618320, 19901662844, 19654955010,
  19407505364, 19159288217, 18910295769, 18660538719, 18409990118, 18158699150, 17906618945, 17653721236, 17399997006, 17145436966,
  16890031608, 16633792029, 16376687305, 16118707141, 15859840982, 15600077934, 15339429292, 15077861028, 14815361269, 14551917809,
  14287552373, 14022235792, 13755902665, 13488593520, 13220281864, 12950930560, 12680565445, 12409126335, 12136648629, 11863057905,
  11588375337, 11312572104, 11035627352, 10757525140, 10478241160, 10197749899, 9916032421, 9633065051, 9348823247, 9063283237,
  8776412661, 8488207430, 8198612157, 7907594951, 7615122187, 7321158061, 7025664299, 6728601037, 6429924627, 6129589541,
  5827546328, 5523753415, 5218138798, 4910640521, 4601191376, 4289717637, 3976138378, 3660364898, 3342298310, 3021832663,
  2698836386, 2373167916, 2044664383, 1713135179, 1378356351, 1040054089, 697893033, 351445555, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 978 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 848 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118225533 119142010 1000000 tailC_130_1024 848 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 782838360357 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    782838360357 * 916477 ^ 300 ≤ 4 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 978, (runPrimalTours 978 130 1024 300 (gsInitList180 978)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 978) (b := 130) (epsP := 1024) (s_sub_b := 848) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118225533) (bp := 119142010) (p := 916477) (q := 1000000)
    (D := 1000000000) (A := 782838360357) (B := 4) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 978 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 808) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 978 170 44000 7 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 808) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 978 170 44000 21 u130 = c170_out := by
  have ha0 : runPrimalTours 978 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 978 170 44000 21 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 978 170 44000 t u130) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 978 170 44000 14 7 u130).trans
        ((congrArg (runPrimalTours 978 170 44000 7) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 978 171 44000 6 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 807) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 978 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 978 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 291298200 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 978 W14_D_FIN W14_EPS_172 (runCone 978 w14OuterCone c171_out) = 291298200 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 291298200 D24 (58920716 * 58920716) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 978 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 978 978 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 978 978 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 978, (gsSchedUQ24_180 978 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 978 w14OuterStages = (runPrimalTours 978 171 W14_EPS_172 6 (runPrimalTours 978 170 W14_EPS_172 21 (runPrimalTours 978 130 W14_EPS_PRE 300 (gsInitList180 978)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 978 w14OuterStages = (runPrimalTours 978 171 44000 6 (runPrimalTours 978 170 44000 21 (runPrimalTours 978 130 1024 300 (gsInitList180 978)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 978, (runPrimalTours 978 170 44000 21 (runPrimalTours 978 130 1024 300 (gsInitList180 978))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 978 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 978) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 978) (le_refl 978)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 978) (le_refl 978)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 291298200 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 978 W14_D_FIN W14_EPS_172
            (runCone 978 w14OuterCone (gsSchedUQ24_180 978 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 978 W14_D_FIN W14_EPS_172 (runCone 978 w14OuterCone c171_out) := hmono_n
      _ = 291298200 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((291298200 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((58920716 * 58920716 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
