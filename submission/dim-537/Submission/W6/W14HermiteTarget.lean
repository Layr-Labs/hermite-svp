import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 537` Hermite Multiplier (`gamma = 1185166 / 10000 = 118.516600`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x7 -> 171x2 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `160224160` (`gamma_exact = 118.516486 <= 118.516600`).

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
def W14_GAMMA_NUM : Nat := 1185166
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 7 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 23 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨343, 172, W14_EPS_172⟩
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
[0, 1353875968, 2702700160, 4046472576, 5385193216, 6718862080, 8047479168, 9371044480, 10689558016, 12003019776,
  13311429760, 14614787968, 15913094400, 17206349056, 18494551936, 19777703040, 21055802368, 22328849920, 23596845696, 24859789696,
  26117681920, 27370522368, 28618311040, 29861047936, 31098733056, 32331366400, 33558947968, 34781477760, 35998955776, 37211382016,
  38418756480, 39621079168, 40818350080, 42010569216, 43197736576, 44379852160, 45556915968, 46728928000, 47895888256, 49057796736,
  50214653440, 51366458368, 52513211520, 53654912896, 54791562496, 55923160320, 57049706368, 58171200640, 59287643136, 60399033856,
  61505372800, 62606659968, 63702895360, 64794078976, 65880210816, 66961290880, 68037319168, 69108295680, 70174220416, 71235093376,
  72290914560, 73341683968, 74387401600, 75428067456, 76463681536, 77494243840, 78519754368, 79540213120, 80555620096, 81565975296,
  82571278720, 83571530368, 84566730240, 85556878336, 86541974656, 87522019200, 88497011968, 89466952960, 90431842176, 91391679616,
  92346465280, 93296199168, 94240881280, 95180511616, 96115090176, 97044616960, 97969091968, 98888515200, 99802886656, 100712206336,
  101616474240, 102515690368, 103409854720, 104298967296, 105183028096, 106062037120, 106935994368, 107804899840, 108668753536, 109527555456,
  110381305600, 111230003968, 112073650560, 112912245376, 113745788416, 114574279680, 115397719168, 116216106880, 117029442816, 117837726976,
  118640959360, 119439139968, 120232268800, 121020345856, 121803371136, 122581344640, 123354266368, 124122136320, 124884954496, 125642720896,
  126395435520, 127143098368, 127885709440, 128623268736, 129355776256, 130083232000, 130805635968, 131522988160, 132235288576, 132942537216,
  133644734080, 134341879168, 135033972480, 135721014016, 136403003776, 137079941760, 137751827968, 138418662400, 139080445056, 139737175936,
  140388855040, 141035482368, 141677057920, 142313581696, 142945053696, 143571473920, 144192842368, 144809159040, 145420423936, 146026637056,
  146627798400, 147223907968, 147814965760, 148400971776, 148981926016, 149557828480, 150128679168, 150694478080, 151255225216, 151810920576,
  152361564160, 152907155968, 153447696000, 153983184256, 154513620736, 155039005440, 155559338368, 156074619520, 156584848896, 157090026496,
  157590152320, 158085226368, 158575248640, 159060219136, 159540137856, 160015004800, 160484819968, 160949583360, 161409294976, 161863954816,
  162313562880, 162758119168, 163197623680, 163632076416, 164061477376, 164485826560, 164905123968, 165319369600, 165728563456, 166132705536,
  166531795840, 166925834368, 167314821120, 167698756096, 168077639296, 168451470720, 168820250368, 169183978240, 169542654336, 169896278656,
  170244851200, 170588371968, 170926840960, 171260258176, 171588623616, 171911937280, 172230199168, 172543409280, 172851567616, 173154674176,
  173452728960, 173745731968, 174033683200, 174316582656, 174594430336, 174867226240, 175134970368, 175397662720, 175655303296, 175907892096,
  176155429120, 176397914368, 176635347840, 176867729536, 177095059456, 177317337600, 177534563968, 177746738560, 177953861376, 178155932416,
  178352951680, 178544919168, 178731834880, 178913698816, 179090510976, 179262271360, 179428979968, 179590636800, 179747241856, 179898795136,
  180045296640, 180186746368, 180323144320, 180454490496, 180580784896, 180702027520, 180818218368, 180929357440, 181035444736, 181136480256,
  181232464000, 181323395968, 181409276160, 181490104576, 181565881216, 181636606080, 181702279168, 181762900480, 181818470016, 181868987776,
  181914453760, 181954867968, 181990230400, 182020541056, 182045799936, 182066007040, 182081162368, 182091265920, 182096317696, 182096317696,
  182091265920, 182081162368, 182066007040, 182045799936, 182020541056, 181990230400, 181954867968, 181914453760, 181868987776, 181818470016,
  181762900480, 181702279168, 181636606080, 181565881216, 181490104576, 181409276160, 181323395968, 181232464000, 181136480256, 181035444736,
  180929357440, 180818218368, 180702027520, 180580784896, 180454490496, 180323144320, 180186746368, 180045296640, 179898795136, 179747241856,
  179590636800, 179428979968, 179262271360, 179090510976, 178913698816, 178731834880, 178544919168, 178352951680, 178155932416, 177953861376,
  177746738560, 177534563968, 177317337600, 177095059456, 176867729536, 176635347840, 176397914368, 176155429120, 175907892096, 175655303296,
  175397662720, 175134970368, 174867226240, 174594430336, 174316582656, 174033683200, 173745731968, 173452728960, 173154674176, 172851567616,
  172543409280, 172230199168, 171911937280, 171588623616, 171260258176, 170926840960, 170588371968, 170244851200, 169896278656, 169542654336,
  169183978240, 168820250368, 168451470720, 168077639296, 167698756096, 167314821120, 166925834368, 166531795840, 166132705536, 165728563456,
  165319369600, 164905123968, 164485826560, 164061477376, 163632076416, 163197623680, 162758119168, 162313562880, 161863954816, 161409294976,
  160949583360, 160484819968, 160015004800, 159540137856, 159060219136, 158575248640, 158085226368, 157590152320, 157090026496, 156584848896,
  156074619520, 155559338368, 155039005440, 154513620736, 153983184256, 153447696000, 152907155968, 152361564160, 151810920576, 151255225216,
  150694478080, 150128679168, 149557828480, 148981926016, 148400971776, 147814965760, 147223907968, 146627798400, 146026637056, 145420423936,
  144809159040, 144192842368, 143571473920, 142945053696, 142313581696, 141677057920, 141035482368, 140388855040, 139737175936, 139080445056,
  138418662400, 137751827968, 137079941760, 136403003776, 135721014016, 135033972480, 134341879168, 133644734080, 132942537216, 132235288576,
  131522988160, 130805635968, 130083232000, 129355776256, 128623268736, 127885709440, 127143098368, 126395435520, 125642720896, 124884954496,
  124122136320, 123354266368, 122581344640, 121803371136, 121020345856, 120232268800, 119439139968, 118640959360, 117837726976, 117029442816,
  116216106880, 115397719168, 114574279680, 113745788416, 112912245376, 112073650560, 111230003968, 110381305600, 109527555456, 108668753536,
  107804899840, 106935994368, 106062037120, 105183028096, 104298967296, 103409854720, 102515690368, 101616474240, 100712206336, 99802886656,
  98888515200, 97969091968, 97044616960, 96115090176, 95180511616, 94240881280, 93296199168, 92346465280, 91391679616, 90431842176,
  89466952960, 88497011968, 87522019200, 86541974656, 85556878336, 84566730240, 83571530368, 82571278720, 81565975296, 80555620096,
  79540213120, 78519754368, 77494243840, 76463681536, 75428067456, 74387401600, 73341683968, 72290914560, 71235093376, 70174220416,
  69108295680, 68037319168, 66961290880, 65880210816, 64794078976, 63702895360, 62606659968, 61505372800, 60399033856, 59287643136,
  58171200640, 57049706368, 55923160320, 54791562496, 53654912896, 52513211520, 51366458368, 50214653440, 49057796736, 47895888256,
  46728928000, 45556915968, 44379852160, 43197736576, 42010569216, 40818350080, 39621079168, 38418756480, 37211382016, 35998955776,
  34781477760, 33558947968, 32331366400, 31098733056, 29861047936, 28618311040, 27370522368, 26117681920, 24859789696, 23596845696,
  22328849920, 21055802368, 19777703040, 18494551936, 17206349056, 15913094400, 14614787968, 13311429760, 12003019776, 10689558016,
  9371044480, 8047479168, 6718862080, 5385193216, 4046472576, 2702700160, 1353875968, 0]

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
[0, 193890087, 387060856, 579512313, 771244463, 962257311, 1152550861, 1342125117, 1530980082, 1719115759,
  1906532150, 2093229255, 2279207074, 2464465606, 2649004849, 2832824800, 3015925454, 3198306806, 3379968848, 3560911572,
  3741134968, 3920639023, 4099423724, 4277489056, 4454835002, 4631461545, 4807368666, 4982556346, 5157024565, 5330773301,
  5503802533, 5676112240, 5847702399, 6018572987, 6188723983, 6358155363, 6526867106, 6694859189, 6862131590, 7028684288,
  7194517262, 7359630491, 7524023955, 7687697635, 7850651512, 8012885568, 8174399787, 8335194152, 8495268648, 8654623261,
  8813257979, 8971172789, 9128367681, 9284842645, 9440597673, 9595632758, 9749947894, 9903543077, 10056418304, 10208573573,
  10360008884, 10510724238, 10660719637, 10809995085, 10958550589, 11106386155, 11253501792, 11399897510, 11545573320, 11690529236,
  11834765273, 11978281446, 12121077774, 12263154275, 12404510970, 12545147881, 12685065031, 12824262445, 12962740148, 13100498168,
  13237536532, 13373855271, 13509454414, 13644333994, 13778494043, 13911934594, 14044655682, 14176657343, 14307939612, 14438502526,
  14568346123, 14697470441, 14825875518, 14953561394, 15080528108, 15206775699, 15332304207, 15457113673, 15581204136, 15704575636,
  15827228212, 15949161904, 16070376751, 16190872791, 16310650062, 16429708601, 16548048445, 16665669628, 16782572185, 16898756149,
  17014221551, 17128968421, 17242996787, 17356306676, 17468898113, 17580771120, 17691925717, 17802361922, 17912079750, 18021079213,
  18129360320, 18236923077, 18343767487, 18449893548, 18555301256, 18659990602, 18763961573, 18867214150, 18969748312, 19071564030,
  19172661271, 19273039997, 19372700162, 19471641716, 19569864601, 19667368752, 19764154097, 19860220556, 19955568040, 20050196453,
  20144105688, 20237295629, 20329766150, 20421517114, 20512548372, 20602859762, 20692451110, 20781322228, 20869472911, 20956902939,
  21043612073, 21129600094, 21214866799, 21299412004, 21383235540, 21466337255, 21548717012, 21630374695, 21711310199, 21791523433,
  21871014321, 21949782801, 22027828824, 22105152355, 22181753372, 22257631865, 22332787836, 22407221298, 22480932277, 22553920808,
  22626186939, 22697730726, 22768552235, 22838651542, 22908028733, 22976683901, 23044617148, 23111828584, 23178318326, 23244086499,
  23309133235, 23373458673, 23437062956, 23499946236, 23562108668, 23623550414, 23684271638, 23744272511, 23803553208, 23862113906,
  23919954787, 23977076040, 24033477868, 24089160473, 24144124061, 24198368837, 24251895007, 24304702777, 24356792354, 24408163942,
  24458817751, 24508753989, 24557972862, 24606474573, 24654259323, 24701327310, 24747678729, 24793313771, 24838232623, 24882435468,
  24925922484, 24968693845, 25010749719, 25052090268, 25092715648, 25132626010, 25171821499, 25210302254, 25248068406, 25285120078,
  25321457383, 25357080425, 25391989300, 25426184093, 25459664877, 25492431716, 25524484661, 25555823753, 25586449018, 25616360472,
  25645558114, 25674041933, 25701811904, 25728867983, 25755210113, 25780838220, 25805752211, 25829951979, 25853437395, 25876208315,
  25898264572, 25919605980, 25940232332, 25960143400, 25979338931, 25997818650, 26015582257, 26032629426, 26048959805, 26064573015,
  26079468647, 26093646263, 26107105396, 26119845545, 26131866177, 26143166722, 26153746574, 26163605088, 26172741579, 26181155321,
  26188845543, 26195811427, 26202052108, 26207566669, 26212354139, 26216413490, 26219743633, 26222343413, 26224211609, 26225346924,
  26225747984, 26225413330, 26224341410, 26222530573, 26219979059, 26216684985, 26212646335, 26207860939, 26202326453, 26196040323,
  26189004671, 26181221665, 26172693353, 26163421622, 26153408404, 26142655595, 26131165774, 26118940159, 26105980577, 26092288817,
  26077866631, 26062715734, 26046837804, 26030234480, 26012907365, 25994857979, 25976087849, 25956598466, 25936391283, 25915467714,
  25893829136, 25871476839, 25848412125, 25824636256, 25800150457, 25774955913, 25749053720, 25722444988, 25695130785, 25667112141,
  25638390046, 25608965451, 25578839266, 25548012362, 25516485515, 25484259515, 25451335111, 25417713010, 25383393878, 25348378339,
  25312667650, 25276263584, 25239166505, 25201376849, 25162894893, 25123720869, 25083855082, 25043297673, 25002048737, 24960109054,
  24917478620, 24874157383, 24830145243, 24785442052, 24740047612, 24693961675, 24647184075, 24599714461, 24551552429, 24502697524,
  24453149373, 24402907410, 24351971013, 24300339648, 24248012577, 24194989446, 24141269543, 24086851945, 24031735666, 23975919658,
  23919402805, 23862184088, 23804262256, 23745635990, 23686303899, 23626264520, 23565516487, 23504058183, 23441887914, 23379003903,
  23315404556, 23251088065, 23186052134, 23120294797, 23053813899, 22986607016, 22918671941, 22850006023, 22780606902, 22710471665,
  22639597583, 22567981729, 22495621036, 22422512340, 22348652313, 22274037458, 22198664159, 22122528645, 22045626988, 21967955105,
  21889508698, 21810283469, 21730274729, 21649477580, 21567886904, 21485497346, 21402303299, 21318298894, 21233477971, 21147834068,
  21061360394, 20974049891, 20885895002, 20796887754, 20707019719, 20616281968, 20524665020, 20432158787, 20338752501, 20244434663,
  20149192857, 20053013675, 19955882567, 19857783637, 19758699398, 19658610409, 19557494825, 19455327737, 19352079447, 19248355509,
  19144163845, 19039491076, 18934318217, 18828653211, 18722493176, 18615928808, 18508785806, 18401144457, 18293001748, 18184354627,
  18075199998, 17965534724, 17855355622, 17744659467, 17633437083, 17521691058, 17409418023, 17296614562, 17183277207, 17069402438,
  16954980494, 16840013947, 16724499115, 16608432274, 16491809614, 16374620814, 16256868433, 16138548507, 16019656980, 15900189745,
  15780142625, 15659511378, 15538291687, 15416472238, 15294055505, 15171036949, 15047411951, 14923175811, 14798323748, 14672938668,
  14547088949, 14420593253, 14293461192, 14165672487, 14037221637, 13908118430, 13778341778, 13647885888, 13516839876, 13385102550,
  13252667729, 13119529137, 12985680336, 12851114771, 12715825764, 12579823613, 12443084156, 12305600271, 12167364642, 12028387823,
  11888644135, 11748125788, 11606843490, 11464770303, 11321955419, 11178351980, 11033931731, 10888685666, 10742604507, 10595678758,
  10447919529, 10299295909, 10149797616, 9999414110, 9848134510, 9695970128, 9542886949, 9388873118, 9233916446, 9078038675,
  8921210655, 8763367003, 8604548267, 8444727975, 8283869012, 8121997237, 7959052490, 7795070195, 7629975957, 7463790976,
  7296486461, 7128041590, 6958440452, 6787658774, 6615671079, 6442458469, 6267997310, 6092263103, 5915232123, 5736872059,
  5557178875, 5376097240, 5193595325, 5009639571, 4824194245, 4637221153, 4448680514, 4258528773, 4066720505, 3873206371,
  3677944925, 3480864303, 3281902706, 3080993107, 2878061983, 2673028645, 2465804667, 2256291489, 2044383549, 1829949754,
  1612849138, 1392919599, 1169971551, 943782473, 714080705, 480534468, 242723297, 0]

private def eVec130 : List Nat :=
[0, 8481370, 16936634, 25365563, 33767935, 42143524, 50492109, 58813471, 67107390, 75373650,
  83612035, 91822332, 100004329, 108157814, 116282580, 124378419, 132445126, 140482496, 148490327, 156468418,
  164416571, 172334587, 180222271, 188079428, 195905867, 203701395, 211465823, 219198965, 226900633, 234570645,
  242208816, 249814967, 257388919, 264930493, 272439515, 279915810, 287359206, 294769533, 302146622, 309490306,
  316800421, 324076802, 331319288, 338527719, 345701938, 352841788, 359947114, 367017764, 374053587, 381054434,
  388020157, 394950611, 401845652, 408705138, 415528930, 422316887, 429068875, 435784759, 442464404, 449107681,
  455714459, 462284611, 468818011, 475314535, 481774062, 488196469, 494581639, 500929454, 507239800, 513512563,
  519747632, 525944895, 532104246, 538225578, 544308786, 550353768, 556360422, 562328649, 568258350, 574149431,
  580001797, 585815356, 591590016, 597325688, 603022286, 608679723, 614297916, 619876781, 625416239, 630916210,
  636376618, 641797385, 647178439, 652519707, 657821119, 663082604, 668304096, 673485529, 678626838, 683727962,
  688788838, 693809407, 698789612, 703729396, 708628704, 713487483, 718305682, 723083250, 727820139, 732516301,
  737171692, 741786267, 746359984, 750892801, 755384679, 759835580, 764245468, 768614307, 772942063, 777228705,
  781474201, 785678522, 789841640, 793963528, 798044162, 802083517, 806081571, 810038304, 813953695, 817827725,
  821660379, 825451641, 829201495, 832909930, 836576933, 840202494, 843786604, 847329256, 850830442, 854290157,
  857708398, 861085161, 864420445, 867714251, 870966577, 874177428, 877346805, 880474714, 883561160, 886606151,
  889609693, 892571799, 895492479, 898371749, 901209626, 904006130, 906761282, 909475105, 912147626, 914778871,
  917368871, 919917658, 922425264, 924891726, 927317081, 929701369, 932044630, 934346907, 936608246, 938828693,
  941008296, 943147104, 945245170, 947302546, 949319287, 951295450, 953231092, 955126272, 956981052, 958795494,
  960569660, 962303618, 963997432, 965651171, 967264904, 968838702, 970372636, 971866779, 973321206, 974735992,
  976111214, 977446949, 978743276, 980000277, 981218031, 982396621, 983536131, 984636645, 985698248, 986721026,
  987705067, 988650460, 989557293, 990425657, 991255642, 992047341, 992800847, 993516252, 994193652, 994833141,
  995434816, 995998774, 996525112, 997013928, 997465321, 997879391, 998256239, 998595965, 998898671, 999164459,
  999393432, 999585694, 999741349, 999860502, 999943257, 999989721, 1000000000, 999974200, 999912430, 999814796,
  999681407, 999512373, 999307800, 999067801, 998792484, 998481960, 998136340, 997755735, 997340256, 996890016,
  996405126, 995885700, 995331849, 994743688, 994121330, 993464889, 992774478, 992050212, 991292206, 990500574,
  989675431, 988816893, 987925075, 987000093, 986042063, 985051101, 984027322, 982970843, 981881782, 980760254,
  979606376, 978420265, 977202038, 975951813, 974669706, 973355836, 972010318, 970633272, 969224814, 967785061,
  966314133, 964812146, 963279217, 961715466, 960121009, 958495965, 956840451, 955154584, 953438484, 951692267,
  949916165, 948110408, 946275225, 944410841, 942517481, 940595368, 938644724, 936665767, 934658716, 932623786,
  930561192, 928471148, 926353863, 924209548, 922038410, 919840656, 917616491, 915366117, 913089737, 910787550,
  908459755, 906106548, 903728126, 901324683, 898896410, 896443499, 893966139, 891464519, 888938824, 886389241,
  883815953, 881219142, 878598989, 875955674, 873289375, 870600269, 867888530, 865154335, 862397854, 859619259,
  856818721, 853996409, 851152489, 848287129, 845400492, 842492743, 839564044, 836614556, 833644440, 830653853,
  827642953, 824611897, 821560840, 818489935, 815399335, 812289192, 809159655, 806010875, 802842999, 799656174,
  796450545, 793226258, 789983456, 786722282, 783442876, 780145379, 776829930, 773496668, 770145728, 766777248,
  763391362, 759988204, 756567907, 753130603, 749676422, 746205494, 742717949, 739213914, 735693515, 732156880,
  728604132, 725035395, 721450793, 717850448, 714234481, 710603011, 706956158, 703294041, 699616777, 695924482,
  692217273, 688495263, 684758566, 681007296, 677241565, 673461484, 669667163, 665858712, 662036239, 658199853,
  654349660, 650485767, 646608279, 642717300, 638812935, 634895286, 630964456, 627020545, 623063655, 619093886,
  615111336, 611116103, 607108286, 603087981, 599055284, 595010291, 590953096, 586883792, 582802474, 578709233,
  574604162, 570487351, 566358890, 562218869, 558067378, 553904504, 549730334, 545544957, 541348458, 537151959,
  532955460, 528758961, 524562462, 520365963, 516169464, 511972965, 507776466, 503579967, 499383468, 495186969,
  490990470, 486793971, 482597472, 478400973, 474204474, 470007975, 465811476, 461614977, 457418478, 453221979,
  449025480, 444828981, 440632482, 436435983, 432239484, 428042985, 423846486, 419649987, 415453488, 411256989,
  407060490, 402863991, 398667492, 394470993, 390274494, 386077995, 381881496, 377684997, 373488498, 369291999,
  365095500, 360899000, 356702500, 352506000, 348309500, 344113000, 339916500, 335720000, 331523500, 327327000,
  323130500, 318934000, 314737500, 310541000, 306344500, 302148000, 297951500, 293755000, 289558500, 285362000,
  281165500, 276969000, 272772500, 268576000, 264379500, 260183000, 255986500, 251790000, 247593500, 243397000,
  239200500, 235004000, 230807500, 226611000, 222414500, 218218000, 214021500, 209825000, 205628500, 201432000,
  197235500, 193039000, 188842500, 184646000, 180449500, 176253000, 172056500, 167860000, 163663500, 159467000,
  155270500, 151074000, 146877500, 142681000, 138484500, 134288000, 130091500, 125895000, 121698500, 117502000,
  113305500, 109109000, 104912500, 100716000, 96519500, 92323000, 88126500, 83930000, 79733500, 75537000,
  71340500, 67144000, 62947500, 58751000, 54554500, 50358000, 46161500, 41965000, 37768500, 33572000,
  29375500, 25179000, 20982500, 16786000, 12589500, 8393000, 4196500, 0]

private def u130 : List Nat :=
[0, 193890088, 387060857, 579512314, 771244464, 962257312, 1152550862, 1342125118, 1530980084, 1719115761,
  1906532152, 2093229257, 2279207076, 2464465608, 2649004851, 2832824803, 3015925457, 3198306809, 3379968851, 3560911575,
  3741134971, 3920639026, 4099423728, 4277489060, 4454835006, 4631461549, 4807368670, 4982556350, 5157024569, 5330773305,
  5503802538, 5676112245, 5847702404, 6018572992, 6188723988, 6358155368, 6526867111, 6694859195, 6862131596, 7028684294,
  7194517268, 7359630497, 7524023961, 7687697641, 7850651518, 8012885574, 8174399794, 8335194159, 8495268655, 8654623268,
  8813257986, 8971172796, 9128367688, 9284842652, 9440597681, 9595632766, 9749947902, 9903543085, 10056418312, 10208573581,
  10360008892, 10510724246, 10660719645, 10809995094, 10958550598, 11106386164, 11253501801, 11399897519, 11545573329, 11690529245,
  11834765282, 11978281455, 12121077784, 12263154285, 12404510980, 12545147891, 12685065041, 12824262455, 12962740158, 13100498178,
  13237536542, 13373855281, 13509454425, 13644334005, 13778494054, 13911934605, 14044655693, 14176657354, 14307939623, 14438502537,
  14568346134, 14697470452, 14825875530, 14953561406, 15080528120, 15206775711, 15332304219, 15457113685, 15581204148, 15704575648,
  15827228224, 15949161916, 16070376763, 16190872803, 16310650075, 16429708614, 16548048458, 16665669641, 16782572198, 16898756162,
  17014221564, 17128968434, 17242996800, 17356306689, 17468898126, 17580771133, 17691925730, 17802361936, 17912079764, 18021079227,
  18129360334, 18236923091, 18343767501, 18449893562, 18555301270, 18659990616, 18763961587, 18867214164, 18969748326, 19071564044,
  19172661285, 19273040012, 19372700177, 19471641731, 19569864616, 19667368767, 19764154112, 19860220571, 19955568055, 20050196468,
  20144105703, 20237295644, 20329766165, 20421517129, 20512548387, 20602859777, 20692451125, 20781322243, 20869472927, 20956902955,
  21043612089, 21129600110, 21214866815, 21299412020, 21383235556, 21466337271, 21548717028, 21630374711, 21711310215, 21791523449,
  21871014337, 21949782817, 22027828840, 22105152371, 22181753388, 22257631881, 22332787852, 22407221314, 22480932293, 22553920824,
  22626186955, 22697730743, 22768552252, 22838651559, 22908028750, 22976683918, 23044617165, 23111828601, 23178318343, 23244086516,
  23309133252, 23373458690, 23437062973, 23499946253, 23562108685, 23623550431, 23684271655, 23744272528, 23803553225, 23862113923,
  23919954804, 23977076057, 24033477885, 24089160490, 24144124078, 24198368854, 24251895024, 24304702794, 24356792371, 24408163959,
  24458817768, 24508754006, 24557972879, 24606474590, 24654259340, 24701327327, 24747678746, 24793313788, 24838232640, 24882435485,
  24925922501, 24968693862, 25010749736, 25052090285, 25092715665, 25132626027, 25171821516, 25210302271, 25248068423, 25285120095,
  25321457400, 25357080442, 25391989317, 25426184110, 25459664894, 25492431733, 25524484678, 25555823770, 25586449035, 25616360489,
  25645558131, 25674041950, 25701811921, 25728868000, 25755210130, 25780838237, 25805752228, 25829951996, 25853437412, 25876208332,
  25898264589, 25919605997, 25940232349, 25960143417, 25979338948, 25997818667, 26015582274, 26032629443, 26048959822, 26064573032,
  26079468664, 26093646280, 26107105413, 26119845562, 26131866194, 26143166739, 26153746591, 26163605105, 26172741596, 26181155338,
  26188845560, 26195811444, 26202052125, 26207566686, 26212354156, 26216413507, 26219743650, 26222343430, 26224211626, 26225346941,
  26225748001, 26225413347, 26224341427, 26222530590, 26219979076, 26216685002, 26212646352, 26207860956, 26202326470, 26196040340,
  26189004688, 26181221682, 26172693370, 26163421639, 26153408421, 26142655611, 26131165790, 26118940175, 26105980593, 26092288833,
  26077866647, 26062715750, 26046837820, 26030234496, 26012907381, 25994857995, 25976087865, 25956598482, 25936391299, 25915467730,
  25893829152, 25871476855, 25848412141, 25824636272, 25800150473, 25774955929, 25749053736, 25722445004, 25695130801, 25667112157,
  25638390062, 25608965466, 25578839281, 25548012377, 25516485530, 25484259530, 25451335126, 25417713025, 25383393893, 25348378354,
  25312667665, 25276263599, 25239166520, 25201376864, 25162894908, 25123720884, 25083855097, 25043297688, 25002048752, 24960109069,
  24917478635, 24874157398, 24830145257, 24785442066, 24740047626, 24693961689, 24647184089, 24599714475, 24551552443, 24502697538,
  24453149387, 24402907424, 24351971027, 24300339662, 24248012591, 24194989460, 24141269557, 24086851959, 24031735680, 23975919672,
  23919402818, 23862184101, 23804262269, 23745636003, 23686303912, 23626264533, 23565516500, 23504058196, 23441887927, 23379003916,
  23315404569, 23251088078, 23186052147, 23120294810, 23053813912, 22986607029, 22918671954, 22850006035, 22780606914, 22710471677,
  22639597595, 22567981741, 22495621048, 22422512352, 22348652325, 22274037470, 22198664171, 22122528657, 22045627000, 21967955117,
  21889508710, 21810283481, 21730274740, 21649477591, 21567886915, 21485497357, 21402303310, 21318298905, 21233477982, 21147834079,
  21061360405, 20974049902, 20885895013, 20796887765, 20707019730, 20616281979, 20524665031, 20432158797, 20338752511, 20244434673,
  20149192867, 20053013685, 19955882577, 19857783647, 19758699408, 19658610419, 19557494835, 19455327747, 19352079457, 19248355519,
  19144163855, 19039491085, 18934318226, 18828653220, 18722493185, 18615928817, 18508785815, 18401144466, 18293001757, 18184354636,
  18075200007, 17965534733, 17855355631, 17744659476, 17633437092, 17521691066, 17409418031, 17296614570, 17183277215, 17069402446,
  16954980502, 16840013955, 16724499123, 16608432282, 16491809622, 16374620822, 16256868441, 16138548515, 16019656988, 15900189752,
  15780142632, 15659511385, 15538291694, 15416472245, 15294055512, 15171036956, 15047411958, 14923175818, 14798323755, 14672938675,
  14547088956, 14420593260, 14293461199, 14165672493, 14037221643, 13908118436, 13778341784, 13647885894, 13516839882, 13385102556,
  13252667735, 13119529143, 12985680342, 12851114777, 12715825770, 12579823619, 12443084162, 12305600276, 12167364647, 12028387828,
  11888644140, 11748125793, 11606843495, 11464770308, 11321955424, 11178351985, 11033931736, 10888685671, 10742604512, 10595678763,
  10447919534, 10299295913, 10149797620, 9999414114, 9848134514, 9695970132, 9542886953, 9388873122, 9233916450, 9078038679,
  8921210659, 8763367007, 8604548271, 8444727979, 8283869016, 8121997240, 7959052493, 7795070198, 7629975960, 7463790979,
  7296486464, 7128041593, 6958440455, 6787658777, 6615671082, 6442458472, 6267997313, 6092263106, 5915232126, 5736872061,
  5557178877, 5376097242, 5193595327, 5009639573, 4824194247, 4637221155, 4448680516, 4258528775, 4066720507, 3873206373,
  3677944927, 3480864305, 3281902708, 3080993108, 2878061984, 2673028646, 2465804668, 2256291490, 2044383550, 1829949755,
  1612849139, 1392919600, 1169971552, 943782474, 714080706, 480534469, 242723298, 0]

private def c170_out : List Nat :=
[0, 162868734, 325136188, 486802314, 647867063, 808330382, 968192215, 1127452505, 1286111190, 1444168207,
  1601623488, 1758476963, 1914728557, 2070378193, 2225425789, 2379871259, 2533714512, 2686955454, 2839593986, 2991630004,
  3143063399, 3293894055, 3444121853, 3593746665, 3742768359, 3891186796, 4039001828, 4186213302, 4332821055, 4478824916,
  4624224705, 4769020251, 4913211392, 5056797978, 5199779872, 5342156944, 5483929075, 5625096152, 5765658071, 5905614737,
  6044966063, 6183711969, 6321852382, 6459387238, 6596316481, 6732640060, 6868357932, 7003470061, 7137976418, 7271876979,
  7405171729, 7537860657, 7669943759, 7801421037, 7932292499, 8062558158, 8192218034, 8321272153, 8449720546, 8577563248,
  8704800299, 8831431745, 8957457636, 9082878027, 9207692976, 9331902546, 9455506804, 9578505821, 9700899672, 9822688436,
  9943872194, 10064451032, 10184425040, 10303794310, 10422558937, 10540719019, 10658274656, 10775225954, 10891573020, 11007315961,
  11122454888, 11236989914, 11350921153, 11464248722, 11576972740, 11689093325, 11800610600, 11911524686, 12021835707, 12131543788,
  12240649054, 12349151632, 12457051648, 12564349229, 12671044504, 12777137600, 12882628645, 12987517767, 13091805093, 13195490750,
  13298574865, 13401057565, 13502938974, 13604219217, 13704898418, 13804976698, 13904454178, 14003330977, 14101607213, 14199283002,
  14296358458, 14392833695, 14488708832, 14583983984, 14678659264, 14772734781, 14866210641, 14959086946, 15051363796, 15143041285,
  15234119508, 15324598555, 15414478511, 15503759457, 15592441469, 15680524618, 15768008970, 15854894586, 15941181521, 16026869826,
  16111959544, 16196450713, 16280343366, 16363637529, 16446333221, 16528430455, 16609929238, 16690829572, 16771131449, 16850834855,
  16929939768, 17008446157, 17086353983, 17163663199, 17240373748, 17316485564, 17391998573, 17466912690, 17541227821, 17614943860,
  17688060693, 17760578194, 17832496227, 17903814643, 17974533282, 18044651972, 18114170528, 18183088752, 18251406433, 18319123346,
  18386239252, 18452753897, 18518667013, 18583978316, 18648687505, 18712794265, 18776298261, 18839199142, 18901496539, 18963190063,
  19024279306, 19084763840, 19144643216, 19203916964, 19262584590, 19320645578, 19378099387, 19434945449, 19491183171, 19546811932,
  19601831081, 19656239938, 19710037790, 19763223892, 19815797462, 19867757682, 19919103696, 19969834604, 20019949463, 20069447283,
  20118327024, 20166587592, 20214227835, 20261246537, 20307642414, 20353414106, 20398560169, 20443079063, 20486969140, 20530228621,
  20572858933, 20614861486, 20656238034, 20696990480, 20737120160, 20776628392, 20815516451, 20853785619, 20891437158, 20928472313,
  20964892309, 21000698328, 21035891559, 21070473173, 21104444322, 21137806139, 21170559712, 21202706084, 21234246334, 21265181575,
  21295512793, 21325240927, 21354367010, 21382892026, 21410816969, 21438142956, 21464870885, 21491001607, 21516535984, 21541474916,
  21565819225, 21589569715, 21612727171, 21635292357, 21657266020, 21678648916, 21699441782, 21719645305, 21739260152, 21758287002,
  21776726514, 21794579390, 21811846248, 21828527592, 21844623969, 21860135906, 21875064461, 21889409659, 21903171999, 21916351957,
  21928949990, 21940966534, 21952402003, 21963256791, 21973531270, 21983225756, 21992340578, 22000876043, 22008832437, 22016210023,
  22023009043, 22029229679, 22034872127, 22039936561, 22044423131, 22048331965, 22051663128, 22054416701, 22056592740, 22058191278,
  22059212323, 22059655858, 22059521841, 22058810206, 22057520820, 22055653565, 22053208298, 22050184849, 22046583021, 22042402590,
  22037643822, 22032307382, 22026392866, 22019899929, 22012828107, 22005176907, 21996945897, 21988134523, 21978742200, 21968768871,
  21958213884, 21947076555, 21935356166, 21923051965, 21910163168, 21896688954, 21882628568, 21867981118, 21852745674, 21836921270,
  21820507006, 21803501838, 21785904681, 21767714519, 21748930185, 21729550807, 21709575242, 21689002189, 21667830300, 21646058182,
  21623684392, 21600707563, 21577126153, 21552938569, 21528143165, 21502738240, 21476722170, 21450093141, 21422849279, 21394988650,
  21366509458, 21337409747, 21307687187, 21277339701, 21246365068, 21214760861, 21182524820, 21149654344, 21116147056, 21082000154,
  21047210978, 21011776714, 20975694442, 20938961166, 20901573763, 20863528979, 20824823468, 20785453765, 20745416279, 20704707303,
  20663322959, 20621259370, 20578512354, 20535077567, 20490950493, 20446126431, 20400600483, 20354367546, 20307422289, 20259759146,
  20211372291, 20162255690, 20112402919, 20061807228, 20010461511, 19958358271, 19905489579, 19851847030, 19797421688, 19742204045,
  19686183875, 19629350181, 19571691071, 19513193602, 19453843591, 19393625326, 19332521216, 19270511257, 19207571378, 19144243698,
  19080526477, 19016479554, 18952130175, 18887383918, 18822238981, 18756689276, 18690737227, 18624380975, 18557618639, 18490448320,
  18422863710, 18354867260, 18286457009, 18217630976, 18148387158, 18078719011, 18008619905, 17938096882, 17867157069, 17795779855,
  17723958381, 17651709194, 17579025403, 17505909547, 17432383315, 17358410932, 17283985254, 17209108773, 17133788916, 17058013478,
  16981780029, 16905086101, 16827929216, 16750306854, 16672221570, 16593670814, 16514646833, 16435146971, 16355173816, 16274724679,
  16193807481, 16112408839, 16030509767, 15948118203, 15865231264, 15781939642, 15698069034, 15613699724, 15528828696, 15443452895,
  15357569222, 15271174536, 15184265652, 15096839341, 15008886424, 14920409486, 14831405155, 14741870010, 14651800580, 14561193343,
  14470038532, 14378338717, 14286090212, 14193289287, 14099932131, 14006008418, 13911520702, 13816465016, 13720837299, 13624633439,
  13527849257, 13430480504, 13332522860, 13233965006, 13134809410, 13035051529, 12934686739, 12833710335, 12732117530, 12629991225,
  12527399793, 12424161889, 12320287121, 12215755203, 12110560629, 12004713180, 11898191762, 11790990575, 11683198729, 11574715025,
  11465533275, 11355647196, 11245050343, 11133736153, 11021697941, 10908945996, 10795456148, 10681221266, 10566234026, 10450504974,
  10334008421, 10216736567, 10098700111, 9979872104, 9860301730, 9739942119, 9618765004, 9496761368, 9373921922, 9250237158,
  9125718173, 9000334043, 8874074473, 8746928908, 8618886454, 8489958406, 8360110736, 8229331571, 8097608705, 7964963863,
  7831367876, 7696755343, 7561166792, 7424575730, 7286945020, 7148300499, 7008581983, 6867824871, 6725954741, 6582992767,
  6438910128, 6293685970, 6147304352, 5999740966, 5850970299, 5700973415, 5549726639, 5397205429, 5243386013, 5088236031,
  4931751394, 4773876714, 4614580102, 4453827932, 4291584400, 4127811232, 3962468564, 3795512748, 3626898256, 3456575637,
  3284503318, 3110609295, 2934831612, 2757103061, 2577349916, 2395491251, 2211438365, 2025092371, 1836347318, 1645071635,
  1451123759, 1254340820, 1054532210, 851473975, 644892307, 434451845, 219724961, 0]

private def c171_out : List Nat :=
[0, 161651892, 322707577, 483167013, 643030158, 802296965, 960967385, 1119041366, 1276518852, 1433399783,
  1589684096, 1745371725, 1900462598, 2054956641, 2208853774, 2362153914, 2514856971, 2666962852, 2818471458, 2969382685,
  3119696422, 3269412553, 3418530955, 3567051498, 3714974046, 3862298454, 4009024569, 4155152230, 4300681266, 4445611516,
  4589942827, 4733675058, 4876808078, 5019341767, 5161276011, 5302610705, 5443345752, 5583481063, 5723016556, 5861952157,
  6000287799, 6138023422, 6275158974, 6411694409, 6547629688, 6682964778, 6817699653, 6951834293, 7085368685, 7218302821,
  7350636698, 7482370321, 7613503698, 7744036844, 7873969781, 8003302534, 8132035135, 8260167619, 8387700027, 8514632403,
  8640964798, 8766697265, 8891829861, 9016362648, 9140295692, 9263629062, 9386362831, 9508497075, 9630031874, 9750967311,
  9871303473, 9991040449, 10110178330, 10228717212, 10346657191, 10463998369, 10580740849, 10696884734, 10812430131, 10927377148,
  11041725895, 11155476484, 11268629028, 11381183642, 11493140441, 11604499543, 11715261065, 11825425127, 11934991848, 12043961348,
  12152333749, 12260109171, 12367287735, 12473869563, 12579854776, 12685243496, 12790035842, 12894231935, 12997831895, 13100835841,
  13203243890, 13305056160, 13406272767, 13506893825, 13606919447, 13706349745, 13805184828, 13903424805, 14001069781, 14098119863,
  14194575162, 14290435784, 14385701833, 14480373411, 14574450615, 14667933539, 14760822274, 14853116906, 14944817520, 15035924198,
  15126437017, 15216356049, 15305681361, 15394413015, 15482551068, 15570095572, 15657046575, 15743404117, 15829168233, 15914338953,
  15998916300, 16082900290, 16166290935, 16249088238, 16331292199, 16412902809, 16493920052, 16574343905, 16654174337, 16733411308,
  16812054771, 16890104670, 16967560939, 17044423505, 17120692283, 17196367180, 17271448094, 17345934911, 17419827508, 17493125751,
  17565829495, 17637938583, 17709452848, 17780372109, 17850696172, 17920424832, 17989557870, 18058095054, 18126036137, 18193380858,
  18260128941, 18326280094, 18391834011, 18456790368, 18521148824, 18584909022, 18648070585, 18710633118, 18772596207, 18833959417,
  18894722294, 18954884362, 19014445122, 19073404053, 19131760607, 19189514213, 19246664273, 19303210161, 19359151222, 19414486772,
  19469216095, 19523338442, 19576853030, 19629759037, 19682055605, 19733741832, 19784816774, 19835279441, 19885128792, 19934363733,
  19982983112, 20030985716, 20078370263, 20125135395, 20171279672, 20216801559, 20261699415, 20305971467, 20349619116, 20392643747,
  20435046724, 20476829755, 20517994697, 20558542844, 20598475470, 20637793809, 20676499100, 20714592564, 20752075404, 20788948805,
  20825213909, 20860871864, 20895923801, 20930370833, 20964214054, 20997454513, 21030093215, 21062131201, 21093569545, 21124409197,
  21154651060, 21184296128, 21213345349, 21241799682, 21269660206, 21296927784, 21323603232, 21349687377, 21375181085, 21400085144,
  21424400323, 21448127374, 21471267028, 21493819999, 21515787010, 21537168766, 21557965922, 21578179114, 21597808989, 21616856175,
  21635321342, 21653205078, 21670507857, 21687230196, 21703372593, 21718936072, 21733920634, 21748326747, 21762154860, 21775405401,
  21788078778, 21800175378, 21811695566, 21822639688, 21833008033, 21842800903, 21852018580, 21860661323, 21868729370, 21876222937,
  21883142181, 21889487273, 21895258363, 21900455576, 21905079016, 21909128725, 21912604760, 21915507154, 21917835917, 21919591034,
  21920772465, 21921380148, 21921413993, 21920873847, 21919759570, 21918070998, 21915807941, 21912970181, 21909557474, 21905570062,
  21901008587, 21895872625, 21890161811, 21883875664, 21877013673, 21869575388, 21861560237, 21852967619, 21843797457, 21834049082,
  21823721793, 21812814857, 21801327508, 21789258944, 21776608330, 21763374896, 21749557736, 21735155906, 21720168425, 21704594380,
  21688432713, 21671682327, 21654342192, 21636411129, 21617888252, 21598772407, 21579062281, 21558756515, 21537853705, 21516352399,
  21494251219, 21471548613, 21448242979, 21424332662, 21399815953, 21374691219, 21348956639, 21322610331, 21295650354, 21268074905,
  21239882021, 21211069368, 21181634862, 21151576278, 21120891185, 21089577319, 21057632075, 21025053073, 20991837510, 20957982723,
  20923485897, 20888344110, 20852554366, 20816113543, 20779018389, 20741265559, 20702851589, 20663772894, 20624025769, 20583606341,
  20542510737, 20500734783, 20458274142, 20415124305, 20371280582, 20326738085, 20281491723, 20235536178, 20188865897, 20141475071,
  20093357682, 20044507325, 19994917271, 19944580437, 19893489351, 19841636110, 19789012340, 19735609137, 19681417029, 19626425831,
  19570624589, 19514001460, 19456543557, 19398236759, 19339065424, 19279012043, 19218056706, 19156175460, 19093908144, 19031253028,
  18968208370, 18904834010, 18841157194, 18777083501, 18712611128, 18647733986, 18582454500, 18516770811, 18450681039, 18384183283,
  18317271236, 18249947349, 18182209662, 18114056192, 18045484938, 17976489354, 17907062811, 17837212352, 17766945102, 17696240451,
  17625091540, 17553514917, 17481503689, 17409060396, 17336206728, 17262906909, 17189153795, 17114949877, 17040302584, 16965199710,
  16889638825, 16813617460, 16737133138, 16660183340, 16582770619, 16504892427, 16426541010, 16347713712, 16268413121, 16188636548,
  16108391913, 16027665835, 15946439326, 15864720326, 15782505951, 15699886893, 15616688849, 15532992102, 15448793638, 15364090400,
  15278879291, 15193157169, 15106920849, 15020167101, 14932886748, 14845082373, 14756750605, 14667888023, 14578491157, 14488556483,
  14398074236, 14307046984, 14215471042, 14123342681, 14030658089, 13937406939, 13843591787, 13749208664, 13654253511, 13558722215,
  13462610596, 13365914407, 13268629326, 13170744035, 13072261002, 12973175684, 12873483457, 12773179616, 12672259375, 12570805634,
  12468886765, 12366321425, 12263119220, 12159259866, 12054737856, 11949562971, 11843714117, 11737185494, 11630066212, 11522255071,
  11413745885, 11304532369, 11194608080, 11083966453, 10972600804, 10860521422, 10747704137, 10634141819, 10519827143, 10404770655,
  10288946665, 10172347374, 10054983481, 9936828038, 9817930227, 9698243179, 9577738627, 9456407555, 9334240673, 9211228472,
  9087382050, 8962670483, 8837083476, 8710610474, 8583240583, 8454985099, 8325809992, 8195703390, 8064653088, 7932680810,
  7799757387, 7665817418, 7530901431, 7394982932, 7258024786, 7120052828, 6981006875, 6840922326, 6699724759, 6557435348,
  6414025272, 6269473678, 6123764624, 5976873802, 5828775699, 5679451379, 5528877167, 5377028520, 5223881667, 5069404249,
  4913592176, 4756390060, 4597766011, 4437686405, 4276115436, 4113014832, 3948344728, 3782061476, 3614119548, 3444469492,
  3273069736, 3099848277, 2924743157, 2747687169, 2568606587, 2387420485, 2204040162, 2018366732, 1830294243, 1639691123,
  1446415811, 1250305436, 1051169390, 848783719, 642874615, 433106717, 219052397, 0]

private def c172_m0 : List Nat :=
[0, 160225336, 319859691, 478903028, 637355307, 795216484, 952486512, 1109165339, 1265252909, 1420749163,
  1575654036, 1729967460, 1883689360, 2036819658, 2189358270, 2341305107, 2492660073, 2643423066, 2793593978, 2943172695,
  3092159094, 3240553045, 3388354411, 3535563045, 3682178792, 3828201504, 3973631042, 4118467277, 4262710087, 4406359362,
  4549415001, 4691876912, 4833745010, 4975019218, 5115699467, 5255785694, 5395277843, 5534175866, 5672479720, 5810189371,
  5947304790, 6083825954, 6219752847, 6355085459, 6489823785, 6623967827, 6757517592, 6890473092, 7022834344, 7154601371,
  7285774201, 7416352867, 7546337408, 7675727868, 7804524294, 7932726738, 8060335256, 8187349909, 8313770762, 8439597882,
  8564831342, 8689471216, 8813517583, 8936970526, 9059830130, 9182096483, 9303769677, 9424849805, 9545336966, 9665231259,
  9784532786, 9903241651, 10021357961, 10138881827, 10255813360, 10372152672, 10487899877, 10603055091, 10717618431, 10831590016,
  10944969966, 11057758402, 11169955446, 11281561221, 11392575850, 11502999457, 11612832166, 11722074103, 11830725392, 11938786159,
  12046256528, 12153136624, 12259426572, 12365126496, 12470236518, 12574756762, 12678687349, 12782028400, 12884780035, 12986942372,
  13088515529, 13189499621, 13289894761, 13389701062, 13488918634, 13587547585, 13685588020, 13783040047, 13879903774, 13976179308,
  14071866752, 14166966206, 14261477766, 14355401525, 14448737572, 14541485991, 14633646866, 14725220276, 14816206296, 14906604995,
  14996416438, 15085640684, 15174277788, 15262327798, 15349790759, 15436666708, 15522955676, 15608657690, 15693772770, 15778300929,
  15862242174, 15945596504, 16028363915, 16110544394, 16192137922, 16273144471, 16353564005, 16433396481, 16512641846, 16591300040,
  16669370993, 16746854627, 16823750852, 16900059572, 16975780678, 17050914053, 17125459567, 17199417083, 17272786451, 17345567509,
  17417760084, 17489363991, 17560379032, 17630804996, 17700641659, 17769888784, 17838546120, 17906613400, 17974090344, 18040976656,
  18107272024, 18172976120, 18238088599, 18302609098, 18366537237, 18429872616, 18492614816, 18554763399, 18616317907, 18677277859,
  18737642753, 18797412063, 18856585239, 18915161706, 18973140862, 19030522079, 19087304700, 19143488037, 19199071372, 19254053954,
  19308434997, 19362213680, 19415389141, 19467960479, 19519926748, 19571286958, 19622040069, 19672184988, 19721720564, 19770645586,
  19818958774, 19866658774, 19913744149, 19960213370, 20006064801, 20051296676, 20095910363, 20139907212, 20183288554, 20226055703,
  20268210313, 20309754187, 20350688568, 20391014681, 20430733710, 20469846846, 20508355261, 20546260109, 20583562528, 20620263612,
  20656364462, 20691866163, 20726769780, 20761076362, 20794786912, 20827902391, 20860423793, 20892352150, 20923688366, 20954433301,
  20984587906, 21014153086, 21043129756, 21071518952, 21099321496, 21126538163, 21153169738, 21179217045, 21204680832, 21229561829,
  21253860747, 21277578279, 21300715099, 21323271891, 21345249321, 21366648007, 21387468546, 21407711549, 21427377605, 21446467348,
  21464981329, 21482919986, 21500283801, 21517073236, 21533289277, 21548931892, 21564001515, 21578498561, 21592423424, 21605776478,
  21618558076, 21630768551, 21642408216, 21653477327, 21663976155, 21673904949, 21683263937, 21692053326, 21700273301, 21707923988,
  21715005529, 21721518043, 21727461626, 21732836352, 21737642235, 21741879302, 21745547559, 21748646987, 21751177543, 21753139161,
  21754531750, 21755355194, 21755609313, 21755293941, 21754408888, 21752953938, 21750928847, 21748333347, 21745167653, 21741432375,
  21737127067, 21732251339, 21726804688, 21720786580, 21714196542, 21707033981, 21699298273, 21690989316, 21682106421, 21672648866,
  21662615897, 21652006727, 21640820536, 21629056469, 21616713736, 21603791412, 21590288534, 21576204104, 21561537190, 21546286716,
  21530451567, 21514030698, 21497022911, 21479427303, 21461242703, 21442467782, 21423101167, 21403141439, 21382587132, 21361436852,
  21339689034, 21317342062, 21294394269, 21270843934, 21246689411, 21221928866, 21196560406, 21170582080, 21143992073, 21116788411,
  21088968752, 21060531002, 21031472927, 21001792089, 20971486214, 20940552692, 20908989134, 20876792731, 20843960816, 20810490567,
  20776379059, 20741623291, 20706220137, 20670166343, 20633458562, 20596093330, 20558067059, 20519376045, 20480016417, 20439984303,
  20399275531, 20357885768, 20315810510, 20273045072, 20229584574, 20185423932, 20140557837, 20094980748, 20048686867, 20001670189,
  19953924325, 19905442563, 19856217839, 19806242702, 19755509273, 19704009204, 19651733620, 19598673082, 19544817441, 19490155783,
  19434676312, 19378366191, 19321211356, 19263196233, 19204303389, 19144513007, 19083801245, 19022705119, 18961222923, 18899352926,
  18837093388, 18774504148, 18711612452, 18648323879, 18584636626, 18520544604, 18456050238, 18391151669, 18325847017, 18260134381,
  18194007454, 18127468687, 18060516119, 17993147769, 17925361635, 17857151171, 17788509748, 17719444408, 17649962278, 17580042747,
  17509678956, 17438887452, 17367661344, 17296003171, 17223934622, 17151419922, 17078451927, 17005033129, 16931170955, 16856853200,
  16782077434, 16706841189, 16631141987, 16554977308, 16478349707, 16401256634, 16323690336, 16245648157, 16167132685, 16088141232,
  16008681717, 15928740759, 15848299370, 15767365490, 15685936234, 15604102296, 15521689372, 15438777745, 15355364400, 15271446282,
  15187020292, 15102083289, 15016632088, 14930663460, 14844168226, 14757148971, 14669602323, 14581524861, 14492913115, 14403763561,
  14314066433, 14223824301, 14133033479, 14041690238, 13949790765, 13857324735, 13764294703, 13670696700, 13576526666, 13481780490,
  13386453991, 13290542921, 13194042960, 13096942789, 12999244876, 12900944678, 12802037571, 12702518850, 12602383728, 12501715106,
  12400581357, 12298801137, 12196384052, 12093309817, 11989572926, 11885183161, 11780119426, 11674375922, 11568041759, 11461015738,
  11353291671, 11244863275, 11135724105, 11025867598, 10915287069, 10803992807, 10691960642, 10579183444, 10465653887, 10351382518,
  10236343648, 10120529477, 10003950704, 9886580381, 9768467690, 9649565762, 9529846330, 9409300377, 9287918615, 9165691534,
  9042630232, 8918703785, 8793901898, 8668214016, 8541629245, 8414158881, 8285768894, 8156447412, 8026182229, 7894995070,
  7762856767, 7629701917, 7495571049, 7360437670, 7224264643, 7087077805, 6948816972, 6809517543, 6669105096, 6527600805,
  6384975849, 6241209375, 6096285440, 5950179737, 5802866753, 5654327552, 5504538459, 5353474932, 5201113199, 5047420900,
  4892393946, 4735976950, 4578138021, 4418843535, 4258057686, 4095742202, 3931857217, 3766359084, 3599202275, 3430337339,
  3259722703, 3087286363, 2912966363, 2736695495, 2558400033, 2377999051, 2195403848, 2010515537, 1823228168, 1633410168,
  1440919975, 1245594720, 1047243793, 845643242, 640519257, 431536478, 218267277, 0]

private def c172_out : List Nat :=
[0, 160224169, 319857362, 478899542, 637350668, 795210697, 952479582, 1109157271, 1265243708, 1420738834,
  1575642584, 1729954890, 1883675678, 2036804869, 2189342379, 2341288119, 2492641993, 2643403899, 2793573729, 2943151369,
  3092136697, 3240529582, 3388329887, 3535537466, 3682152162, 3828173829, 3973602328, 4118437529, 4262679311, 4406327562,
  4549382183, 4691843081, 4833710172, 4974983379, 5115662632, 5255747868, 5395239032, 5534136075, 5672438956, 5810147639,
  5947262095, 6083782302, 6219708244, 6355039910, 6489777296, 6623920403, 6757469239, 6890423815, 7022784150, 7154550265,
  7285722189, 7416299955, 7546283602, 7675673173, 7804468716, 7932670282, 8060277929, 8187291716, 8313711709, 8439537975,
  8564770586, 8689409617, 8813455147, 8936907259, 9059766037, 9182031570, 9303703950, 9424783270, 9545269628, 9665163125,
  9784463862, 9903171943, 10021287474, 10138810567, 10255741333, 10372079883, 10487826333, 10602980797, 10717543394, 10831514242,
  10944893460, 11057681170, 11169877494, 11281482555, 11392496476, 11502919381, 11612751394, 11721992641, 11830643246, 11938703334,
  12046173030, 12153052459, 12259341746, 12365041014, 12470150387, 12574669987, 12678599937, 12781940357, 12884691366, 12986853083,
  13088425626, 13189409109, 13289803647, 13389609352, 13488826333, 13587454699, 13685494556, 13782946010, 13879809170, 13976084143,
  14071771032, 14166869937, 14261380954, 14355304176, 14448639691, 14541387584, 14633547939, 14725120835, 14816106346, 14906504542,
  14996315488, 15085539243, 15174175861, 15262225392, 15349687879, 15436563360, 15522851866, 15608553424, 15693668053, 15778195767,
  15862136572, 15945490469, 16028257452, 16110437509, 16192030620, 16273036758, 16353455887, 16433287963, 16512532935, 16591190741,
  16669261312, 16746744569, 16823640424, 16899948779, 16975669526, 17050802547, 17125347713, 17199304886, 17272673917, 17345454644,
  17417646894, 17489250481, 17560265207, 17630690862, 17700527222, 17769774050, 17838431094, 17906498088, 17973974751, 18040860788,
  18107155886, 18172859718, 18237971938, 18302492184, 18366420075, 18429755211, 18492497174, 18554645526, 18616199808, 18677159539,
  18737524218, 18797293318, 18856466290, 18915042558, 18973021521, 19030402550, 19087184988, 19143368147, 19198951310, 19253933725,
  19308314607, 19362093133, 19415268443, 19467839635, 19519805764, 19571165839, 19621918820, 19672063614, 19721599071, 19770523979,
  19818837058, 19866536954, 19913622230, 19960091357, 20005942699, 20051174491, 20095788100, 20139784876, 20183166150, 20225933236,
  20268087788, 20309631609, 20350565942, 20390892012, 20430611003, 20469724105, 20508232491, 20546137316, 20583439716, 20620140786,
  20656241627, 20691743323, 20726646940, 20760953526, 20794664085, 20827779578, 20860300999, 20892229379, 20923565622, 20954310589,
  20984465230, 21014030451, 21043007167, 21071396413, 21099199011, 21126415736, 21153047373, 21179094747, 21204558605, 21229439677,
  21253738675, 21277456291, 21300593198, 21323150082, 21345127608, 21366526394, 21387347038, 21407590149, 21427256317, 21446346176,
  21464860277, 21482799058, 21500163001, 21516952568, 21533168745, 21548811500, 21563881267, 21578378460, 21592303474, 21605656682,
  21618438438, 21630649075, 21642288905, 21653358185, 21663857186, 21673786157, 21683145326, 21691934899, 21700155061, 21707805940,
  21714887676, 21721400388, 21727344173, 21732719104, 21737525195, 21741762474, 21745430946, 21748530593, 21751061371, 21753023214,
  21754416031, 21755239707, 21755494061, 21755178928, 21754294117, 21752839412, 21750814570, 21748219322, 21745053883, 21741318863,
  21737013816, 21732138353, 21726691969, 21720674132, 21714084367, 21706922082, 21699186653, 21690877979, 21681995369, 21672538102,
  21662505424, 21651896549, 21640710655, 21628946888, 21616604458, 21603682440, 21590179871, 21576095752, 21561429152, 21546178995,
  21530344166, 21513923619, 21496916158, 21479320879, 21461136610, 21442362023, 21422995745, 21403036356, 21382482390, 21361332454,
  21339584983, 21317238361, 21294290921, 21270740941, 21246586775, 21221826590, 21196458493, 21170480532, 21143890892, 21116687600,
  21088868313, 21060430939, 21031373242, 21001692784, 20971387291, 20940454154, 20908890983, 20876694970, 20843863447, 20810393592,
  20776282481, 20741527112, 20706124360, 20670070970, 20633363595, 20595998771, 20557972911, 20519282310, 20479923097, 20439891400,
  20399183047, 20357793705, 20315718871, 20272953859, 20229493789, 20185333577, 20140467915, 20094891261, 20048597817, 20001581578,
  19953836155, 19905354836, 19856130557, 19806155867, 19755422888, 19703923271, 19651648141, 19598588058, 19544732874, 19490071675,
  19434592665, 19378283007, 19321128637, 19263113981, 19204221606, 19144431694, 19083720405, 19022624751, 18961143028, 18899273504,
  18837014439, 18774425672, 18711534449, 18648246348, 18584559567, 18520468018, 18455974125, 18391076029, 18325771849, 18260059686,
  18193933231, 18127394936, 18060442841, 17993074963, 17925289301, 17857079310, 17788438360, 17719373493, 17649891836, 17579972778,
  17509609460, 17438818429, 17367592794, 17295935093, 17223867017, 17151352790, 17078385268, 17004966943, 16931105242, 16856787960,
  16782012667, 16706776895, 16631078166, 16554913960, 16478286831, 16401194231, 16323628406, 16245586700, 16167071701, 16088080720,
  16008621678, 15928681192, 15848240276, 15767306868, 15685878085, 15604044619, 15521632167, 15438721013, 15355308141, 15271390496,
  15186964979, 15102028449, 15016577721, 14930609566, 14844114805, 14757096023, 14669549848, 14581472859, 14492861585, 14403712504,
  14314015849, 14223774189, 14132983840, 14041641071, 13949742071, 13857276513, 13764246953, 13670649423, 13576479862, 13481734158,
  13386408132, 13290497535, 13193998047, 13096898349, 12999200909, 12900901184, 12801994550, 12702476302, 12602341653, 12501673504,
  12400540228, 12298760480, 12196343868, 12093270106, 11989533688, 11885144395, 11780081133, 11674338102, 11568004412, 11460978864,
  11353255270, 11244827347, 11135688650, 11025832616, 10915252559, 10803958770, 10691927078, 10579150352, 10465621268, 10351350372,
  10236311975, 10120498277, 10003919977, 9886550126, 9768437908, 9649536453, 9529817494, 9409272014, 9287890724, 9165664116,
  9042603287, 8918677313, 8793875899, 8668188490, 8541604191, 8414134299, 8285744785, 8156423775, 8026159065, 7894972379,
  7762834548, 7629680171, 7495549776, 7360416870, 7224244316, 7087057951, 6948797590, 6809498633, 6669086659, 6527582840,
  6384958357, 6241192355, 6096268893, 5950163663, 5802851152, 5654312424, 5504523804, 5353460749, 5201099489, 5047407663,
  4892381182, 4735964658, 4578126202, 4418832188, 4258046812, 4095731800, 3931847288, 3766349628, 3599193292, 3430328829,
  3259714666, 3087278799, 2912959272, 2736688877, 2558393888, 2377993379, 2195398649, 2010510811, 1823223914, 1633406387,
  1440916667, 1245591884, 1047241430, 845641351, 640517839, 431535533, 218266805, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 537 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 407 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 96136347 96881590 1000000 tailC_130_1024 407 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 264780810438 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    264780810438 * 745243 ^ 80 ≤ 17 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 17 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 537, (runPrimalTours 537 130 1024 80 (gsInitList180 537)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 537) (b := 130) (epsP := 1024) (s_sub_b := 407) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 96136347) (bp := 96881590) (p := 745243) (q := 1000000)
    (D := 1000000000) (A := 264780810438) (B := 17) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 537 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 367) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 537 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 366) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 537 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 365) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 537 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 365) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 537 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 537 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 537 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 537 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 537 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 537 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 537 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 537 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 160224160 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 537 W14_D_FIN W14_EPS_172 (runCone 537 w14OuterCone c172_out) = 160224160 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 160224160 D24 (1185166 * 1185166) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 537 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 537 537 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 537 537 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 537, (gsSchedUQ24_180 537 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 537 w14OuterStages = (runPrimalTours 537 172 W14_EPS_172 23 (runPrimalTours 537 171 W14_EPS_172 2 (runPrimalTours 537 170 W14_EPS_172 7 (runPrimalTours 537 130 W14_EPS_PRE 80 (gsInitList180 537))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 537 w14OuterStages = (runPrimalTours 537 172 44000 23 (runPrimalTours 537 171 44000 2 (runPrimalTours 537 170 44000 7 (runPrimalTours 537 130 1024 80 (gsInitList180 537))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 537, (runPrimalTours 537 170 44000 7 (runPrimalTours 537 130 1024 80 (gsInitList180 537))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  have h2 : ∀ r ≤ 537, (runPrimalTours 537 171 44000 2 (runPrimalTours 537 170 44000 7 (runPrimalTours 537 130 1024 80 (gsInitList180 537)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 537 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 537) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 537) (le_refl 537)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 537) (le_refl 537)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 160224160 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 537 W14_D_FIN W14_EPS_172
            (runCone 537 w14OuterCone (gsSchedUQ24_180 537 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 537 W14_D_FIN W14_EPS_172 (runCone 537 w14OuterCone c172_out) := hmono_n
      _ = 160224160 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((160224160 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1185166 * 1185166 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
