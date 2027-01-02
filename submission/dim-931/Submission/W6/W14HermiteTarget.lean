import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 931` Hermite Multiplier (`gamma = 38484530 / 10000 = 3848.453000`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 169x3 -> 170x16 -> 171x5 -> 172x2` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `277006131` (`gamma_exact = 3848.451041 <= 3848.453000`).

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
def W14_GAMMA_NUM : Nat := 38484530
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 16 W14_EPS_172
  , .primal 171 5 W14_EPS_172
  , .primal 172 2 W14_EPS_172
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
[0, 2349075840, 4693099904, 7032072192, 9365992704, 11694861440, 14018678400, 16337443584, 18651156992, 20959818624,
  23263428480, 25561986560, 27855492864, 30143947392, 32427350144, 34705701120, 36979000320, 39247247744, 41510443392, 43768587264,
  46021679360, 48269719680, 50512708224, 52750644992, 54983529984, 57211363200, 59434144640, 61651874304, 63864552192, 66072178304,
  68274752640, 70472275200, 72664745984, 74852164992, 77034532224, 79211847680, 81384111360, 83551323264, 85713483392, 87870591744,
  90022648320, 92169653120, 94311606144, 96448507392, 98580356864, 100707154560, 102828900480, 104945594624, 107057236992, 109163827584,
  111265366400, 113361853440, 115453288704, 117539672192, 119621003904, 121697283840, 123768512000, 125834688384, 127895812992, 129951885824,
  132002906880, 134048876160, 136089793664, 138125659392, 140156473344, 142182235520, 144202945920, 146218604544, 148229211392, 150234766464,
  152235269760, 154230721280, 156221121024, 158206468992, 160186765184, 162162009600, 164132202240, 166097343104, 168057432192, 170012469504,
  171962455040, 173907388800, 175847270784, 177782100992, 179711879424, 181636606080, 183556280960, 185470904064, 187380475392, 189284994944,
  191184462720, 193078878720, 194968242944, 196852555392, 198731816064, 200606024960, 202475182080, 204339287424, 206198340992, 208052342784,
  209901292800, 211745191040, 213584037504, 215417832192, 217246575104, 219070266240, 220888905600, 222702493184, 224511028992, 226314513024,
  228112945280, 229906325760, 231694654464, 233477931392, 235256156544, 237029329920, 238797451520, 240560521344, 242318539392, 244071505664,
  245819420160, 247562282880, 249300093824, 251032852992, 252760560384, 254483216000, 256200819840, 257913371904, 259620872192, 261323320704,
  263020717440, 264713062400, 266400355584, 268082596992, 269759786624, 271431924480, 273099010560, 274761044864, 276418027392, 278069958144,
  279716837120, 281358664320, 282995439744, 284627163392, 286253835264, 287875455360, 289492023680, 291103540224, 292710004992, 294311417984,
  295907779200, 297499088640, 299085346304, 300666552192, 302242706304, 303813808640, 305379859200, 306940857984, 308496804992, 310047700224,
  311593543680, 313134335360, 314670075264, 316200763392, 317726399744, 319246984320, 320762517120, 322272998144, 323778427392, 325278804864,
  326774130560, 328264404480, 329749626624, 331229796992, 332704915584, 334174982400, 335639997440, 337099960704, 338554872192, 340004731904,
  341449539840, 342889296000, 344324000384, 345753652992, 347178253824, 348597802880, 350012300160, 351421745664, 352826139392, 354225481344,
  355619771520, 357009009920, 358393196544, 359772331392, 361146414464, 362515445760, 363879425280, 365238353024, 366592228992, 367941053184,
  369284825600, 370623546240, 371957215104, 373285832192, 374609397504, 375927911040, 377241372800, 378549782784, 379853140992, 381151447424,
  382444702080, 383732904960, 385016056064, 386294155392, 387567202944, 388835198720, 390098142720, 391356034944, 392608875392, 393856664064,
  395099400960, 396337086080, 397569719424, 398797300992, 400019830784, 401237308800, 402449735040, 403657109504, 404859432192, 406056703104,
  407248922240, 408436089600, 409618205184, 410795268992, 411967281024, 413134241280, 414296149760, 415453006464, 416604811392, 417751564544,
  418893265920, 420029915520, 421161513344, 422288059392, 423409553664, 424525996160, 425637386880, 426743725824, 427845012992, 428941248384,
  430032432000, 431118563840, 432199643904, 433275672192, 434346648704, 435412573440, 436473446400, 437529267584, 438580036992, 439625754624,
  440666420480, 441702034560, 442732596864, 443758107392, 444778566144, 445793973120, 446804328320, 447809631744, 448809883392, 449805083264,
  450795231360, 451780327680, 452760372224, 453735364992, 454705305984, 455670195200, 456630032640, 457584818304, 458534552192, 459479234304,
  460418864640, 461353443200, 462282969984, 463207444992, 464126868224, 465041239680, 465950559360, 466854827264, 467754043392, 468648207744,
  469537320320, 470421381120, 471300390144, 472174347392, 473043252864, 473907106560, 474765908480, 475619658624, 476468356992, 477312003584,
  478150598400, 478984141440, 479812632704, 480636072192, 481454459904, 482267795840, 483076080000, 483879312384, 484677492992, 485470621824,
  486258698880, 487041724160, 487819697664, 488592619392, 489360489344, 490123307520, 490881073920, 491633788544, 492381451392, 493124062464,
  493861621760, 494594129280, 495321585024, 496043988992, 496761341184, 497473641600, 498180890240, 498883087104, 499580232192, 500272325504,
  500959367040, 501641356800, 502318294784, 502990180992, 503657015424, 504318798080, 504975528960, 505627208064, 506273835392, 506915410944,
  507551934720, 508183406720, 508809826944, 509431195392, 510047512064, 510658776960, 511264990080, 511866151424, 512462260992, 513053318784,
  513639324800, 514220279040, 514796181504, 515367032192, 515932831104, 516493578240, 517049273600, 517599917184, 518145508992, 518686049024,
  519221537280, 519751973760, 520277358464, 520797691392, 521312972544, 521823201920, 522328379520, 522828505344, 523323579392, 523813601664,
  524298572160, 524778490880, 525253357824, 525723172992, 526187936384, 526647648000, 527102307840, 527551915904, 527996472192, 528435976704,
  528870429440, 529299830400, 529724179584, 530143476992, 530557722624, 530966916480, 531371058560, 531770148864, 532164187392, 532553174144,
  532937109120, 533315992320, 533689823744, 534058603392, 534422331264, 534781007360, 535134631680, 535483204224, 535826724992, 536165193984,
  536498611200, 536826976640, 537150290304, 537468552192, 537781762304, 538089920640, 538393027200, 538691081984, 538984084992, 539272036224,
  539554935680, 539832783360, 540105579264, 540373323392, 540636015744, 540893656320, 541146245120, 541393782144, 541636267392, 541873700864,
  542106082560, 542333412480, 542555690624, 542772916992, 542985091584, 543192214400, 543394285440, 543591304704, 543783272192, 543970187904,
  544152051840, 544328864000, 544500624384, 544667332992, 544828989824, 544985594880, 545137148160, 545283649664, 545425099392, 545561497344,
  545692843520, 545819137920, 545940380544, 546056571392, 546167710464, 546273797760, 546374833280, 546470817024, 546561748992, 546647629184,
  546728457600, 546804234240, 546874959104, 546940632192, 547001253504, 547056823040, 547107340800, 547152806784, 547193220992, 547228583424,
  547258894080, 547284152960, 547304360064, 547319515392, 547329618944, 547334670720, 547334670720, 547329618944, 547319515392, 547304360064,
  547284152960, 547258894080, 547228583424, 547193220992, 547152806784, 547107340800, 547056823040, 547001253504, 546940632192, 546874959104,
  546804234240, 546728457600, 546647629184, 546561748992, 546470817024, 546374833280, 546273797760, 546167710464, 546056571392, 545940380544,
  545819137920, 545692843520, 545561497344, 545425099392, 545283649664, 545137148160, 544985594880, 544828989824, 544667332992, 544500624384,
  544328864000, 544152051840, 543970187904, 543783272192, 543591304704, 543394285440, 543192214400, 542985091584, 542772916992, 542555690624,
  542333412480, 542106082560, 541873700864, 541636267392, 541393782144, 541146245120, 540893656320, 540636015744, 540373323392, 540105579264,
  539832783360, 539554935680, 539272036224, 538984084992, 538691081984, 538393027200, 538089920640, 537781762304, 537468552192, 537150290304,
  536826976640, 536498611200, 536165193984, 535826724992, 535483204224, 535134631680, 534781007360, 534422331264, 534058603392, 533689823744,
  533315992320, 532937109120, 532553174144, 532164187392, 531770148864, 531371058560, 530966916480, 530557722624, 530143476992, 529724179584,
  529299830400, 528870429440, 528435976704, 527996472192, 527551915904, 527102307840, 526647648000, 526187936384, 525723172992, 525253357824,
  524778490880, 524298572160, 523813601664, 523323579392, 522828505344, 522328379520, 521823201920, 521312972544, 520797691392, 520277358464,
  519751973760, 519221537280, 518686049024, 518145508992, 517599917184, 517049273600, 516493578240, 515932831104, 515367032192, 514796181504,
  514220279040, 513639324800, 513053318784, 512462260992, 511866151424, 511264990080, 510658776960, 510047512064, 509431195392, 508809826944,
  508183406720, 507551934720, 506915410944, 506273835392, 505627208064, 504975528960, 504318798080, 503657015424, 502990180992, 502318294784,
  501641356800, 500959367040, 500272325504, 499580232192, 498883087104, 498180890240, 497473641600, 496761341184, 496043988992, 495321585024,
  494594129280, 493861621760, 493124062464, 492381451392, 491633788544, 490881073920, 490123307520, 489360489344, 488592619392, 487819697664,
  487041724160, 486258698880, 485470621824, 484677492992, 483879312384, 483076080000, 482267795840, 481454459904, 480636072192, 479812632704,
  478984141440, 478150598400, 477312003584, 476468356992, 475619658624, 474765908480, 473907106560, 473043252864, 472174347392, 471300390144,
  470421381120, 469537320320, 468648207744, 467754043392, 466854827264, 465950559360, 465041239680, 464126868224, 463207444992, 462282969984,
  461353443200, 460418864640, 459479234304, 458534552192, 457584818304, 456630032640, 455670195200, 454705305984, 453735364992, 452760372224,
  451780327680, 450795231360, 449805083264, 448809883392, 447809631744, 446804328320, 445793973120, 444778566144, 443758107392, 442732596864,
  441702034560, 440666420480, 439625754624, 438580036992, 437529267584, 436473446400, 435412573440, 434346648704, 433275672192, 432199643904,
  431118563840, 430032432000, 428941248384, 427845012992, 426743725824, 425637386880, 424525996160, 423409553664, 422288059392, 421161513344,
  420029915520, 418893265920, 417751564544, 416604811392, 415453006464, 414296149760, 413134241280, 411967281024, 410795268992, 409618205184,
  408436089600, 407248922240, 406056703104, 404859432192, 403657109504, 402449735040, 401237308800, 400019830784, 398797300992, 397569719424,
  396337086080, 395099400960, 393856664064, 392608875392, 391356034944, 390098142720, 388835198720, 387567202944, 386294155392, 385016056064,
  383732904960, 382444702080, 381151447424, 379853140992, 378549782784, 377241372800, 375927911040, 374609397504, 373285832192, 371957215104,
  370623546240, 369284825600, 367941053184, 366592228992, 365238353024, 363879425280, 362515445760, 361146414464, 359772331392, 358393196544,
  357009009920, 355619771520, 354225481344, 352826139392, 351421745664, 350012300160, 348597802880, 347178253824, 345753652992, 344324000384,
  342889296000, 341449539840, 340004731904, 338554872192, 337099960704, 335639997440, 334174982400, 332704915584, 331229796992, 329749626624,
  328264404480, 326774130560, 325278804864, 323778427392, 322272998144, 320762517120, 319246984320, 317726399744, 316200763392, 314670075264,
  313134335360, 311593543680, 310047700224, 308496804992, 306940857984, 305379859200, 303813808640, 302242706304, 300666552192, 299085346304,
  297499088640, 295907779200, 294311417984, 292710004992, 291103540224, 289492023680, 287875455360, 286253835264, 284627163392, 282995439744,
  281358664320, 279716837120, 278069958144, 276418027392, 274761044864, 273099010560, 271431924480, 269759786624, 268082596992, 266400355584,
  264713062400, 263020717440, 261323320704, 259620872192, 257913371904, 256200819840, 254483216000, 252760560384, 251032852992, 249300093824,
  247562282880, 245819420160, 244071505664, 242318539392, 240560521344, 238797451520, 237029329920, 235256156544, 233477931392, 231694654464,
  229906325760, 228112945280, 226314513024, 224511028992, 222702493184, 220888905600, 219070266240, 217246575104, 215417832192, 213584037504,
  211745191040, 209901292800, 208052342784, 206198340992, 204339287424, 202475182080, 200606024960, 198731816064, 196852555392, 194968242944,
  193078878720, 191184462720, 189284994944, 187380475392, 185470904064, 183556280960, 181636606080, 179711879424, 177782100992, 175847270784,
  173907388800, 171962455040, 170012469504, 168057432192, 166097343104, 164132202240, 162162009600, 160186765184, 158206468992, 156221121024,
  154230721280, 152235269760, 150234766464, 148229211392, 146218604544, 144202945920, 142182235520, 140156473344, 138125659392, 136089793664,
  134048876160, 132002906880, 129951885824, 127895812992, 125834688384, 123768512000, 121697283840, 119621003904, 117539672192, 115453288704,
  113361853440, 111265366400, 109163827584, 107057236992, 104945594624, 102828900480, 100707154560, 98580356864, 96448507392, 94311606144,
  92169653120, 90022648320, 87870591744, 85713483392, 83551323264, 81384111360, 79211847680, 77034532224, 74852164992, 72664745984,
  70472275200, 68274752640, 66072178304, 63864552192, 61651874304, 59434144640, 57211363200, 54983529984, 52750644992, 50512708224,
  48269719680, 46021679360, 43768587264, 41510443392, 39247247744, 36979000320, 34705701120, 32427350144, 30143947392, 27855492864,
  25561986560, 23263428480, 20959818624, 18651156992, 16337443584, 14018678400, 11694861440, 9365992704, 7032072192, 4693099904,
  2349075840, 0]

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

private def tailC_169_44000 : List Nat :=
[50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283, 49640045,
  49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360, 48647499,
  48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974, 47602348,
  47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144, 46451052,
  46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797, 45243136,
  45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117, 43947570,
  43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142, 42536933,
  42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010, 41003976,
  40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069, 39595536,
  39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796, 37601635,
  37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036, 35439910,
  35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574, 32863765,
  32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911, 29825491,
  29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229, 26087431,
  25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163, 21161145,
  20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857, 13764184,
  12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 335182711, 669645916, 1003389616, 1336413811, 1668718500, 2000303684, 2331169363, 2661315536, 2990742204,
  3319449366, 3647437023, 3974705175, 4301253821, 4627082962, 4952192597, 5276582727, 5600253351, 5923204470, 6245436083,
  6566948191, 6887740793, 7207813890, 7527167481, 7845801567, 8163716147, 8480911222, 8797386791, 9113142855, 9428179413,
  9742496466, 10056094013, 10368972055, 10681130592, 10992569623, 11303289149, 11613289170, 11922569685, 12231130695, 12538972200,
  12846094200, 13152496695, 13458179684, 13763143168, 14067387147, 14370911621, 14673716590, 14975802054, 15277168014, 15577814469,
  15877741419, 16176948864, 16475436805, 16773205241, 17070254172, 17366583599, 17662193521, 17957083939, 18251254852, 18544706261,
  18837438165, 19129450565, 19420743461, 19711316852, 20001170739, 20290305122, 20578720001, 20866415376, 21153391247, 21439647613,
  21725184475, 22010001833, 22294099687, 22577478037, 22860136883, 23142076225, 23423296063, 23703796397, 23983577227, 24262638553,
  24540980374, 24818602691, 25095505504, 25371688813, 25647152618, 25921896918, 26195921714, 26469227006, 26741812793, 27013679076,
  27284825854, 27555253128, 27824960897, 28093949161, 28362217921, 28629767176, 28896596926, 29162707171, 29428097911, 29692769145,
  29956720874, 30219953098, 30482465816, 30744259029, 31005332736, 31265686937, 31525321632, 31784236821, 32042432504, 32299908681,
  32556665352, 32812702517, 33068020175, 33322618327, 33576496972, 33829656110, 34082095741, 34333815866, 34584816484, 34835097594,
  35084659197, 35333501293, 35581623882, 35829026964, 36075710538, 36321674605, 36566919164, 36811444216, 37055249760, 37298335797,
  37540702326, 37782349348, 38023276862, 38263484869, 38502973368, 38741742360, 38979791845, 39217121822, 39453732292, 39689623255,
  39924794711, 40159246660, 40392979102, 40625992037, 40858285465, 41089859387, 41320713803, 41550848712, 41780264115, 42008960013,
  42236936405, 42464193291, 42690730672, 42916548548, 43141646920, 43366025787, 43589685150, 43812625009, 44034845364, 44256346215,
  44477127563, 44697189408, 44916531750, 45135154590, 45353057928, 45570241764, 45786706098, 46002450931, 46217476263, 46431782094,
  46645368424, 46858235254, 47070382583, 47281810412, 47492518741, 47702507571, 47911776901, 48120326731, 48328157062, 48535267894,
  48741659227, 48947331061, 49152283395, 49356516230, 49560029566, 49762823403, 49964897741, 50166252580, 50366887919, 50566803759,
  50766000099, 50964476940, 51162234281, 51359272121, 51555590461, 51751189300, 51946068638, 52140228475, 52333668810, 52526389643,
  52718390974, 52909672802, 53100235127, 53290077948, 53479201265, 53667605078, 53855289386, 54042254188, 54228499484, 54414025273,
  54598831555, 54782918330, 54966285597, 55148933355, 55330861604, 55512070343, 55692559571, 55872329288, 56051379494, 56229710188,
  56407321369, 56584213037, 56760385192, 56935837832, 57110570958, 57284584569, 57457878664, 57630453243, 57802308306, 57973443852,
  58143859881, 58313556392, 58482533386, 58650790862, 58818328819, 58985147258, 59151246178, 59316625580, 59481285463, 59645225827,
  59808446672, 59970947999, 60132729807, 60293792096, 60454134867, 60613758120, 60772661855, 60930846073, 61088310774, 61245055959,
  61401081628, 61556387781, 61710974420, 61864841545, 62017989156, 62170417255, 62322125842, 62473114919, 62623384486, 62772934545,
  62921765096, 63069876141, 63217267680, 63363939715, 63509892248, 63655125279, 63799638810, 63943432843, 64086507378, 64228862418,
  64370497963, 64511414016, 64651610577, 64791087649, 64929845233, 65067883330, 65205201942, 65341801071, 65477680718, 65612840884,
  65747281571, 65881002780, 66014004513, 66146286771, 66277849555, 66408692867, 66538816707, 66668221076, 66796905975, 66924871405,
  67052117366, 67178643859, 67304450883, 67429538439, 67553906527, 67677555146, 67800484296, 67922693977, 68044184187, 68164954926,
  68285006192, 68404337985, 68522950303, 68640843144, 68758016506, 68874470388, 68990204788, 69105219703, 69219515131, 69333091070,
  69445947517, 69558084469, 69669501924, 69780199879, 69890178331, 69999437277, 70107976714, 70215796638, 70322897047, 70429277937,
  70534939305, 70639881148, 70744103462, 70847606244, 70950389491, 71052453199, 71153797366, 71254421988, 71354327062, 71453512585,
  71551978554, 71649724966, 71746751819, 71843059109, 71938646834, 72033514992, 72127663580, 72221092597, 72313802040, 72405791908,
  72497062199, 72587612911, 72677444043, 72766555595, 72854947565, 72942619953, 73029572759, 73115805982, 73201319623, 73286113682,
  73370188160, 73453543057, 73536178375, 73618094115, 73699290279, 73779766869, 73859523888, 73938561337, 74016879220, 74094477540,
  74171356300, 74247515503, 74322955154, 74397675257, 74471675817, 74544956838, 74617518325, 74689360284, 74760482720, 74830885639,
  74900569046, 74969532949, 75037777353, 75105302266, 75172107694, 75238193644, 75303560124, 75368207141, 75432134703, 75495342817,
  75557831492, 75619600735, 75680650554, 75740980957, 75800591953, 75859483549, 75917655753, 75975108574, 76031842019, 76087856097,
  76143150815, 76197726180, 76251582200, 76304718883, 76357136235, 76408834262, 76459812971, 76510072368, 76559612458, 76608433246,
  76656534736, 76703916932, 76750579837, 76796523454, 76841747784, 76886252829, 76930038588, 76973105060, 77015452243, 77057080134,
  77097988728, 77138178020, 77177648002, 77216398666, 77254430002, 77291741997, 77328334638, 77364207910, 77399361796, 77433796279,
  77467511340, 77500506960, 77532783119, 77564339795, 77595176967, 77625294614, 77654692713, 77683371241, 77711330177, 77738569497,
  77765089180, 77790889203, 77815969544, 77840330182, 77863971096, 77886892265, 77909093669, 77930575289, 77951337106, 77971379102,
  77990701260, 78009303565, 78027186001, 78044348554, 78060791212, 78076513962, 78091516794, 78105799698, 78119362666, 78132205691,
  78144328767, 78155731890, 78166415057, 78176378266, 78185621517, 78194144811, 78201948150, 78209031538, 78215394982, 78221038488,
  78225962065, 78230165723, 78233649473, 78236413329, 78238457306, 78239781419, 78240385687, 78240270128, 78239434763, 78237879614,
  78235604704, 78232610058, 78228895701, 78224461661, 78219307965, 78213434644, 78206841727, 78199529247, 78191497236, 78182745727,
  78173274755, 78163084356, 78152174565, 78140545419, 78128196956, 78115129214, 78101342231, 78086836047, 78071610701, 78055666232,
  78039002680, 78021620086, 78003518489, 77984697929, 77965158445, 77944900077, 77923922864, 77902226844, 77879812055, 77856678534,
  77832826318, 77808255441, 77782965938, 77756957842, 77730231184, 77702785994, 77674622300, 77645740129, 77616139506, 77585820453,
  77554782990, 77523027135, 77490552902, 77457360304, 77423449351, 77388820048, 77353472398, 77317406399, 77280622047, 77243119333,
  77204898244, 77165958761, 77126300863, 77085924521, 77044829702, 77003016368, 76960484473, 76917233967, 76873264792, 76828576883,
  76783170168, 76737044566, 76690199990, 76642636343, 76594353518, 76545351399, 76495629860, 76445188764, 76394027962, 76342147292,
  76289546580, 76236225638, 76182184261, 76127422229, 76071939303, 76015735264, 75958809909, 75901163054, 75842794530, 75783704185,
  75723891882, 75663357505, 75602100949, 75540122123, 75477420951, 75413997371, 75349851334, 75284982805, 75219391762, 75153078195,
  75086042106, 75018283508, 74949802427, 74880598898, 74810672969, 74740024696, 74668654145, 74596561392, 74523746523, 74450209631,
  74375950818, 74300970194, 74225267876, 74148843989, 74071698665, 73993832043, 73915244266, 73835935486, 73755905858, 73675155543,
  73593684707, 73511493520, 73428582157, 73344950795, 73260599616, 73175528809, 73089738577, 73003229122, 72916000650, 72828053366,
  72739387476, 72650003186, 72559900703, 72469080231, 72377541980, 72285286158, 72192312971, 72098622622, 72004215312, 71909091239,
  71813250598, 71716693580, 71619420372, 71521431157, 71422726113, 71323305414, 71223169228, 71122317717, 71020751037, 70918469339,
  70815472767, 70711761462, 70607335554, 70502195166, 70396340411, 70289771393, 70182488208, 70074490940, 69965779664, 69856354443,
  69746215328, 69635362359, 69523795564, 69411514958, 69298520540, 69184812299, 69070390210, 68955254229, 68839404299, 68722840346,
  68605562277, 68487569985, 68368863341, 68249442201, 68129306398, 68008455746, 67886890038, 67764609045, 67641612516, 67517900175,
  67393471722, 67268326831, 67142465150, 67015886300, 66888589872, 66760575428, 66631842501, 66502390590, 66372219162, 66241327647,
  66109715438, 65977381892, 65844326323, 65710548005, 65576046167, 65440819991, 65304868612, 65168191113, 65030786523, 64892653814,
  64753791897, 64614199617, 64473875753, 64332819008, 64191028008, 64048501294, 63905237314, 63761234417, 63616490843, 63471004709,
  63324773999, 63177796543, 63030069997, 62881591807, 62732364095, 62582389029, 62431668657, 62280204866, 62127999588, 61975054719,
  61821372838, 61666955163, 61511803521, 61355919701, 61199305455, 61041962498, 60883892508, 60725097124, 60565577949, 60405336503,
  60244374313, 60082692870, 59920293627, 59757177998, 59593347360, 59428803003, 59263546229, 59097578300, 58930900441, 58763513837,
  58595419584, 58426618792, 58257112529, 58086901825, 57915987670, 57744371015, 57572052770, 57399033806, 57225314899, 57050896839,
  56875780375, 56699966214, 56523455022, 56346247423, 56168344674, 55989748548, 55810459409, 55630477693, 55449803677, 55268437592,
  55086379745, 54903630276, 54720189280, 54536057537, 54351235043, 54165721746, 53979517546, 53792622295, 53605035795, 53416757798,
  53227788138, 53038126464, 52847772372, 52656725406, 52464985195, 52272551172, 52079422715, 51885599290, 51691080159, 51495864968,
  51299953005, 51103343347, 50906035008, 50708026940, 50509318027, 50309907250, 50109793358, 49908975032, 49707450881, 49505219442,
  49302279349, 49098628985, 48894266656, 48689190585, 48483399178, 48276890627, 48069662636, 47861713239, 47653040281, 47443641338,
  47233514203, 47022656225, 46811065044, 46598737747, 46385671605, 46171863691, 45957310938, 45742010182, 45525958095, 45309151180,
  45091585821, 44873258247, 44654164530, 44434300587, 44213662120, 43992244831, 43770044031, 43547054822, 43323272086, 43098690468,
  42873304361, 42647107896, 42420094913, 42192258950, 41963593216, 41734090653, 41503743704, 41272544396, 41040484301, 40807554490,
  40573745482, 40339047189, 40103448843, 39866938945, 39629505079, 39391133837, 39151810669, 38911519679, 38670243380, 38427962331,
  38184654687, 37940295539, 37694855189, 37448939191, 37202555467, 36955690638, 36708325719, 36460468653, 36212116558, 35963360130,
  35714025068, 35464191659, 35213856890, 34963017709, 34711671020, 34459813686, 34207442524, 33954554309, 33701139865, 33447201780,
  33192736685, 32937741164, 32682211749, 32426144920, 32169530916, 31912372309, 31654665417, 31396406516, 31137591796, 30878210936,
  30618266495, 30357754509, 30096670922, 29835011626, 29572772446, 29309949139, 29046537388, 28782525879, 28517917086, 28252706470,
  27986889412, 27720461212, 27453417089, 27185839949, 26917798170, 26649110414, 26379786293, 26109805528, 25839162618, 25567867351,
  25295898639, 25023250689, 24750012617, 24476083231, 24201456350, 23926125698, 23650084837, 23373327212, 23095846145, 22817651934,
  22538720417, 22259044472, 21978616783, 21697447904, 21415512156, 21132801749, 20849327391, 20565062144, 20280055200, 19994259701,
  19707647392, 19420209267, 19131936048, 18842818239, 18552866950, 18262051270, 17970360917, 17677785351, 17384313691, 17089957249,
  16794682010, 16498476119, 16201327387, 15903257556, 15604237476, 15304201764, 15003190968, 14701178616, 14398127593, 14094063758,
  13788926951, 13482752596, 13175466298, 12867089257, 12557592682, 12246955751, 11935162553, 11622188815, 11308009060, 10992604390,
  10675951171, 10358024904, 10038801864, 9718249740, 9396364496, 9073090801, 8748396826, 8422249012, 8094611626, 7765446474,
  7434713775, 7102369974, 6768369646, 6432663452, 6095209946, 5755937264, 5414783607, 5071681948, 4726558764, 4379333366,
  4029917328, 3678212090, 3324112090, 2967486235, 2608193559, 2246071959, 1880931851, 1512550713, 1140656885, 764918588,
  384915357, 0]

private def eVec130 : List Nat :=
[0, 4202549, 8400873, 12594928, 16784669, 20970052, 25151032, 29327565, 33499608, 37667116,
  41830045, 45988352, 50141992, 54290923, 58435101, 62574483, 66709024, 70838683, 74963415, 79083178,
  83197929, 87307625, 91412224, 95511683, 99605959, 103695010, 107778794, 111857269, 115930392, 119998121,
  124060415, 128117232, 132168531, 136214269, 140254405, 144288898, 148317707, 152340790, 156358107, 160369616,
  164375278, 168375050, 172368893, 176356766, 180338629, 184314441, 188284162, 192247753, 196205173, 200156382,
  204101342, 208040011, 211972351, 215898323, 219817887, 223731004, 227637634, 231537740, 235431282, 239318222,
  243198520, 247072139, 250939041, 254799186, 258652537, 262499057, 266338706, 270171447, 273997244, 277816057,
  281627850, 285432585, 289230226, 293020735, 296804076, 300580211, 304349103, 308110718, 311865017, 315611964,
  319351524, 323083660, 326808336, 330525517, 334235167, 337937250, 341631730, 345318573, 348997744, 352669206,
  356332925, 359988867, 363636996, 367277278, 370909679, 374534163, 378150698, 381759249, 385359781, 388952261,
  392536656, 396112932, 399681055, 403240992, 406792709, 410336175, 413871355, 417398217, 420916728, 424426856,
  427928569, 431421833, 434906618, 438382890, 441850618, 445309770, 448760315, 452202220, 455635456, 459059989,
  462475790, 465882828, 469281070, 472670488, 476051049, 479422725, 482785483, 486139295, 489484130, 492819958,
  496146750, 499464475, 502773105, 506072610, 509362961, 512644128, 515916082, 519178796, 522432239, 525676384,
  528911203, 532136666, 535352745, 538559414, 541756643, 544944405, 548122673, 551291418, 554450615, 557600234,
  560740251, 563870636, 566991365, 570102409, 573203743, 576295341, 579377175, 582449220, 585511451, 588563840,
  591606363, 594638995, 597661708, 600674480, 603677283, 606670094, 609652888, 612625639, 615588324, 618540918,
  621483396, 624415735, 627337911, 630249900, 633151677, 636043220, 638924506, 641795510, 644656210, 647506583,
  650346606, 653176256, 655995511, 658804348, 661602746, 664390681, 667168133, 669935078, 672691496, 675437365,
  678172664, 680897371, 683611465, 686314925, 689007731, 691689861, 694361296, 697022014, 699671996, 702311221,
  704939670, 707557322, 710164159, 712760160, 715345306, 717919578, 720482957, 723035424, 725576959, 728107546,
  730627164, 733135795, 735633422, 738120027, 740595590, 743060095, 745513525, 747955860, 750387085, 752807182,
  755216134, 757613923, 760000534, 762375950, 764740154, 767093130, 769434861, 771765332, 774084528, 776392431,
  778689027, 780974300, 783248234, 785510816, 787762029, 790001859, 792230292, 794447312, 796652905, 798847058,
  801029755, 803200983, 805360728, 807508977, 809645716, 811770931, 813884610, 815986739, 818077306, 820156297,
  822223700, 824279503, 826323693, 828356257, 830377185, 832386464, 834384082, 836370028, 838344290, 840306857,
  842257718, 844196861, 846124277, 848039954, 849943881, 851836049, 853716446, 855585064, 857441891, 859286918,
  861120136, 862941534, 864751104, 866548836, 868334721, 870108750, 871870914, 873621205, 875359614, 877086132,
  878800753, 880503466, 882194265, 883873142, 885540089, 887195099, 888838163, 890469276, 892088430, 893695617,
  895290832, 896874068, 898445317, 900004575, 901551834, 903087089, 904610333, 906121561, 907620768, 909107947,
  910583094, 912046203, 913497270, 914936288, 916363255, 917778164, 919181012, 920571795, 921950507, 923317145,
  924671706, 926014185, 927344578, 928662883, 929969096, 931263214, 932545234, 933815153, 935072968, 936318676,
  937552276, 938773765, 939983140, 941180400, 942365543, 943538567, 944699471, 945848252, 946984910, 948109444,
  949221852, 950322134, 951410289, 952486317, 953550216, 954601987, 955641629, 956669143, 957684528, 958687785,
  959678914, 960657916, 961624792, 962579542, 963522167, 964452668, 965371047, 966277305, 967171443, 968053464,
  968923369, 969781160, 970626838, 971460408, 972281869, 973091227, 973888482, 974673637, 975446697, 976207663,
  976956538, 977693328, 978418033, 979130660, 979831210, 980519688, 981196099, 981860445, 982512733, 983152965,
  983781147, 984397283, 985001378, 985593438, 986173466, 986741470, 987297453, 987841421, 988373381, 988893338,
  989401297, 989897266, 990381249, 990853254, 991313287, 991761354, 992197463, 992621620, 993033831, 993434105,
  993822448, 994198868, 994563372, 994915968, 995256663, 995585466, 995902385, 996207427, 996500601, 996781916,
  997051379, 997309000, 997554786, 997788748, 998010894, 998221234, 998419775, 998606529, 998781504, 998944710,
  999096156, 999235853, 999363811, 999480040, 999584549, 999677349, 999758451, 999827866, 999885603, 999931674,
  999966090, 999988862, 1000000000, 999999517, 999987423, 999963731, 999928451, 999881596, 999823178, 999753209,
  999671700, 999578665, 999474116, 999358064, 999230524, 999091507, 998941026, 998779096, 998605728, 998420937,
  998224735, 998017137, 997798155, 997567805, 997326099, 997073052, 996808678, 996532991, 996246006, 995947738,
  995638200, 995317409, 994985378, 994642124, 994287661, 993922004, 993545169, 993157172, 992758028, 992347752,
  991926362, 991493873, 991050301, 990595663, 990129975, 989653253, 989165514, 988666774, 988157052, 987636363,
  987104725, 986562156, 986008671, 985444289, 984869028, 984282905, 983685938, 983078144, 982459542, 981830150,
  981189986, 980539069, 979877416, 979205047, 978521979, 977828233, 977123826, 976408777, 975683106, 974946832,
  974199974, 973442551, 972674583, 971896089, 971107090, 970307604, 969497651, 968677252, 967846426, 967005194,
  966153576, 965291591, 964419261, 963536606, 962643646, 961740403, 960826896, 959903147, 958969176, 958025004,
  957070653, 956106144, 955131498, 954146735, 953151878, 952146948, 951131966, 950106955, 949071935, 948026928,
  946971957, 945907043, 944832208, 943747474, 942652863, 941548397, 940434099, 939309991, 938176095, 937032433,
  935879029, 934715904, 933543082, 932360584, 931168433, 929966654, 928755267, 927534296, 926303764, 925063695,
  923814110, 922555033, 921286488, 920008497, 918721083, 917424271, 916118084, 914802545, 913477679, 912143509,
  910800061, 909447359, 908085427, 906714291, 905333975, 903944505, 902545906, 901138203, 899721423, 898295591,
  896860733, 895416875, 893964043, 892502265, 891031565, 889551971, 888063510, 886566208, 885060093, 883545191,
  882021529, 880489136, 878948037, 877398261, 875839836, 874272788, 872697146, 871112937, 869520190, 867918931,
  866309190, 864690995, 863064373, 861429353, 859785963, 858134232, 856474187, 854805858, 853129274, 851444462,
  849751451, 848050270, 846340948, 844623513, 842897994, 841164421, 839422822, 837673226, 835915662, 834150158,
  832376745, 830595450, 828806304, 827009334, 825204571, 823392042, 821571779, 819743808, 817908161, 816064865,
  814213950, 812355445, 810489379, 808615781, 806734682, 804846108, 802950091, 801046659, 799135840, 797217665,
  795292162, 793359361, 791419290, 789471979, 787517457, 785555752, 783586894, 781610911, 779627834, 777637689,
  775640508, 773636318, 771625148, 769607027, 767581984, 765550048, 763511248, 761465611, 759413168, 757353945,
  755287973, 753215280, 751135894, 749049843, 746957156, 744857862, 742751989, 740639565, 738520618, 736395176,
  734263269, 732124923, 729980167, 727829029, 725671537, 723507719, 721337603, 719161215, 716978585, 714789740,
  712594708, 710393515, 708186190, 705972761, 703753253, 701527696, 699296115, 697058539, 694814994, 692565508,
  690310108, 688048820, 685781671, 683508689, 681229917, 678945402, 676655186, 674359314, 672057829, 669750775,
  667438194, 665120128, 662796621, 660467713, 658133447, 655793863, 653449002, 651098906, 648743614, 646383166,
  644017602, 641646962, 639271284, 636890607, 634504969, 632114410, 629718965, 627318674, 624913574, 622503701,
  620089092, 617669783, 615245811, 612817212, 610384021, 607946274, 605504005, 603057249, 600606042, 598150416,
  595690407, 593226047, 590757371, 588284411, 585807200, 583325772, 580840158, 578350391, 575856502, 573358525,
  570856488, 568350426, 565840367, 563326342, 560808384, 558286520, 555760783, 553231201, 550697803, 548160620,
  545619681, 543075014, 540526648, 537974611, 535418932, 532859639, 530296759, 527730321, 525160351, 522586876,
  520009925, 517429522, 514845696, 512258471, 509667875, 507073934, 504476672, 501876116, 499272291, 496665223,
  494054935, 491441453, 488824801, 486205004, 483582086, 480956071, 478326983, 475694845, 473059681, 470421514,
  467780367, 465136264, 462489226, 459839277, 457186439, 454530734, 451872184, 449210811, 446546637, 443879683,
  441209971, 438537522, 435862356, 433184496, 430503961, 427820773, 425134950, 422446515, 419755487, 417061885,
  414365731, 411667042, 408965839, 406262142, 403555969, 400847339, 398136271, 395422785, 392706898, 389988629,
  387267996, 384545019, 381819713, 379092099, 376362193, 373630012, 370895575, 368158899, 365420001, 362678898,
  359935607, 357190145, 354442529, 351694913, 348947297, 346199681, 343452065, 340704449, 337956833, 335209217,
  332461601, 329713985, 326966369, 324218753, 321471137, 318723521, 315975905, 313228289, 310480673, 307733057,
  304985441, 302237825, 299490209, 296742593, 293994977, 291247361, 288499745, 285752129, 283004513, 280256897,
  277509281, 274761665, 272014049, 269266433, 266518817, 263771201, 261023585, 258275969, 255528353, 252780737,
  250033121, 247285505, 244537889, 241790273, 239042657, 236295041, 233547425, 230799809, 228052193, 225304577,
  222556961, 219809345, 217061729, 214314113, 211566497, 208818881, 206071265, 203323649, 200576033, 197828417,
  195080801, 192333185, 189585569, 186837953, 184090337, 181342721, 178595105, 175847488, 173099871, 170352254,
  167604637, 164857020, 162109403, 159361786, 156614169, 153866552, 151118935, 148371318, 145623701, 142876084,
  140128467, 137380850, 134633233, 131885616, 129137999, 126390382, 123642765, 120895148, 118147531, 115399914,
  112652297, 109904680, 107157063, 104409446, 101661829, 98914212, 96166595, 93418978, 90671361, 87923744,
  85176127, 82428510, 79680893, 76933276, 74185659, 71438042, 68690425, 65942808, 63195191, 60447574,
  57699957, 54952340, 52204723, 49457106, 46709489, 43961872, 41214255, 38466638, 35719021, 32971404,
  30223787, 27476170, 24728553, 21980936, 19233319, 16485702, 13738085, 10990468, 8242851, 5495234,
  2747617, 0]

private def u130 : List Nat :=
[0, 335182712, 669645917, 1003389617, 1336413812, 1668718501, 2000303685, 2331169364, 2661315537, 2990742205,
  3319449368, 3647437025, 3974705177, 4301253823, 4627082964, 4952192599, 5276582729, 5600253353, 5923204472, 6245436085,
  6566948194, 6887740796, 7207813893, 7527167484, 7845801570, 8163716150, 8480911225, 8797386794, 9113142858, 9428179416,
  9742496470, 10056094017, 10368972059, 10681130596, 10992569627, 11303289153, 11613289174, 11922569689, 12231130699, 12538972205,
  12846094205, 13152496700, 13458179689, 13763143173, 14067387152, 14370911626, 14673716595, 14975802059, 15277168019, 15577814475,
  15877741425, 16176948870, 16475436811, 16773205247, 17070254178, 17366583605, 17662193527, 17957083945, 18251254858, 18544706267,
  18837438172, 19129450572, 19420743468, 19711316859, 20001170746, 20290305129, 20578720008, 20866415383, 21153391254, 21439647620,
  21725184483, 22010001841, 22294099695, 22577478045, 22860136891, 23142076233, 23423296071, 23703796405, 23983577235, 24262638561,
  24540980382, 24818602700, 25095505513, 25371688822, 25647152627, 25921896927, 26195921723, 26469227015, 26741812802, 27013679085,
  27284825863, 27555253137, 27824960907, 28093949171, 28362217931, 28629767186, 28896596936, 29162707181, 29428097921, 29692769155,
  29956720884, 30219953108, 30482465826, 30744259040, 31005332747, 31265686948, 31525321643, 31784236832, 32042432515, 32299908692,
  32556665363, 32812702528, 33068020186, 33322618338, 33576496984, 33829656122, 34082095753, 34333815878, 34584816496, 34835097606,
  35084659209, 35333501305, 35581623894, 35829026976, 36075710550, 36321674617, 36566919177, 36811444229, 37055249773, 37298335810,
  37540702339, 37782349361, 38023276875, 38263484882, 38502973381, 38741742373, 38979791858, 39217121835, 39453732306, 39689623269,
  39924794725, 40159246674, 40392979116, 40625992051, 40858285479, 41089859401, 41320713817, 41550848726, 41780264129, 42008960027,
  42236936420, 42464193306, 42690730687, 42916548563, 43141646935, 43366025802, 43589685165, 43812625024, 44034845379, 44256346230,
  44477127578, 44697189423, 44916531765, 45135154606, 45353057944, 45570241780, 45786706114, 46002450947, 46217476279, 46431782110,
  46645368440, 46858235270, 47070382599, 47281810428, 47492518757, 47702507587, 47911776917, 48120326748, 48328157079, 48535267911,
  48741659244, 48947331078, 49152283412, 49356516247, 49560029583, 49762823420, 49964897758, 50166252597, 50366887936, 50566803776,
  50766000116, 50964476958, 51162234299, 51359272139, 51555590479, 51751189318, 51946068656, 52140228493, 52333668828, 52526389661,
  52718390992, 52909672820, 53100235145, 53290077966, 53479201283, 53667605096, 53855289405, 54042254207, 54228499503, 54414025292,
  54598831574, 54782918349, 54966285616, 55148933374, 55330861623, 55512070362, 55692559590, 55872329307, 56051379513, 56229710207,
  56407321388, 56584213056, 56760385212, 56935837852, 57110570978, 57284584589, 57457878684, 57630453263, 57802308326, 57973443872,
  58143859901, 58313556412, 58482533406, 58650790882, 58818328839, 58985147278, 59151246198, 59316625600, 59481285483, 59645225847,
  59808446693, 59970948020, 60132729828, 60293792117, 60454134888, 60613758141, 60772661876, 60930846094, 61088310795, 61245055980,
  61401081649, 61556387802, 61710974441, 61864841566, 62017989177, 62170417276, 62322125863, 62473114940, 62623384507, 62772934567,
  62921765118, 63069876163, 63217267702, 63363939737, 63509892270, 63655125301, 63799638832, 63943432865, 64086507400, 64228862440,
  64370497985, 64511414038, 64651610599, 64791087671, 64929845255, 65067883352, 65205201964, 65341801093, 65477680740, 65612840906,
  65747281593, 65881002803, 66014004536, 66146286794, 66277849578, 66408692890, 66538816730, 66668221099, 66796905998, 66924871428,
  67052117389, 67178643882, 67304450906, 67429538462, 67553906550, 67677555169, 67800484319, 67922694000, 68044184210, 68164954949,
  68285006215, 68404338008, 68522950326, 68640843167, 68758016529, 68874470411, 68990204811, 69105219727, 69219515155, 69333091094,
  69445947541, 69558084493, 69669501948, 69780199903, 69890178355, 69999437301, 70107976738, 70215796662, 70322897071, 70429277961,
  70534939329, 70639881172, 70744103486, 70847606268, 70950389515, 71052453223, 71153797390, 71254422012, 71354327086, 71453512609,
  71551978578, 71649724990, 71746751843, 71843059133, 71938646858, 72033515016, 72127663604, 72221092621, 72313802064, 72405791932,
  72497062223, 72587612936, 72677444068, 72766555620, 72854947590, 72942619978, 73029572784, 73115806007, 73201319648, 73286113707,
  73370188185, 73453543082, 73536178400, 73618094140, 73699290304, 73779766894, 73859523913, 73938561362, 74016879245, 74094477565,
  74171356325, 74247515528, 74322955179, 74397675282, 74471675842, 74544956863, 74617518350, 74689360309, 74760482745, 74830885664,
  74900569071, 74969532974, 75037777378, 75105302291, 75172107719, 75238193669, 75303560149, 75368207166, 75432134728, 75495342842,
  75557831517, 75619600760, 75680650579, 75740980982, 75800591978, 75859483574, 75917655778, 75975108599, 76031842044, 76087856122,
  76143150840, 76197726205, 76251582225, 76304718908, 76357136260, 76408834287, 76459812996, 76510072393, 76559612483, 76608433271,
  76656534761, 76703916957, 76750579862, 76796523479, 76841747809, 76886252854, 76930038613, 76973105085, 77015452268, 77057080159,
  77097988753, 77138178045, 77177648027, 77216398691, 77254430027, 77291742022, 77328334663, 77364207935, 77399361821, 77433796304,
  77467511365, 77500506985, 77532783144, 77564339820, 77595176992, 77625294639, 77654692738, 77683371266, 77711330202, 77738569522,
  77765089205, 77790889228, 77815969569, 77840330207, 77863971121, 77886892290, 77909093694, 77930575314, 77951337131, 77971379127,
  77990701285, 78009303590, 78027186026, 78044348579, 78060791237, 78076513987, 78091516819, 78105799723, 78119362691, 78132205716,
  78144328792, 78155731915, 78166415082, 78176378291, 78185621542, 78194144836, 78201948175, 78209031563, 78215395007, 78221038513,
  78225962090, 78230165748, 78233649498, 78236413354, 78238457331, 78239781444, 78240385712, 78240270153, 78239434788, 78237879639,
  78235604729, 78232610083, 78228895726, 78224461686, 78219307990, 78213434669, 78206841752, 78199529272, 78191497261, 78182745752,
  78173274780, 78163084381, 78152174590, 78140545444, 78128196981, 78115129239, 78101342256, 78086836072, 78071610726, 78055666257,
  78039002705, 78021620111, 78003518514, 77984697954, 77965158470, 77944900102, 77923922889, 77902226869, 77879812080, 77856678559,
  77832826343, 77808255466, 77782965963, 77756957867, 77730231209, 77702786019, 77674622325, 77645740153, 77616139530, 77585820477,
  77554783014, 77523027159, 77490552926, 77457360328, 77423449375, 77388820072, 77353472422, 77317406423, 77280622071, 77243119357,
  77204898268, 77165958785, 77126300887, 77085924545, 77044829726, 77003016392, 76960484497, 76917233991, 76873264816, 76828576907,
  76783170192, 76737044590, 76690200014, 76642636367, 76594353542, 76545351423, 76495629884, 76445188788, 76394027986, 76342147316,
  76289546604, 76236225662, 76182184285, 76127422253, 76071939326, 76015735287, 75958809932, 75901163077, 75842794553, 75783704208,
  75723891905, 75663357528, 75602100972, 75540122146, 75477420974, 75413997394, 75349851357, 75284982828, 75219391785, 75153078218,
  75086042129, 75018283531, 74949802450, 74880598921, 74810672992, 74740024719, 74668654168, 74596561415, 74523746546, 74450209654,
  74375950841, 74300970217, 74225267898, 74148844011, 74071698687, 73993832065, 73915244288, 73835935508, 73755905880, 73675155565,
  73593684729, 73511493542, 73428582179, 73344950817, 73260599638, 73175528831, 73089738599, 73003229144, 72916000672, 72828053388,
  72739387498, 72650003208, 72559900725, 72469080253, 72377542002, 72285286180, 72192312992, 72098622643, 72004215333, 71909091260,
  71813250619, 71716693601, 71619420393, 71521431178, 71422726134, 71323305435, 71223169249, 71122317738, 71020751058, 70918469360,
  70815472788, 70711761483, 70607335575, 70502195187, 70396340432, 70289771414, 70182488229, 70074490961, 69965779684, 69856354463,
  69746215348, 69635362379, 69523795584, 69411514978, 69298520560, 69184812319, 69070390230, 68955254249, 68839404319, 68722840366,
  68605562297, 68487570005, 68368863361, 68249442221, 68129306418, 68008455766, 67886890058, 67764609065, 67641612535, 67517900194,
  67393471741, 67268326850, 67142465169, 67015886319, 66888589891, 66760575447, 66631842520, 66502390609, 66372219181, 66241327666,
  66109715457, 65977381911, 65844326342, 65710548024, 65576046186, 65440820010, 65304868631, 65168191131, 65030786541, 64892653832,
  64753791915, 64614199635, 64473875771, 64332819026, 64191028026, 64048501312, 63905237332, 63761234435, 63616490861, 63471004727,
  63324774017, 63177796561, 63030070015, 62881591825, 62732364113, 62582389046, 62431668674, 62280204883, 62127999605, 61975054736,
  61821372855, 61666955180, 61511803538, 61355919718, 61199305472, 61041962515, 60883892525, 60725097141, 60565577966, 60405336520,
  60244374330, 60082692887, 59920293643, 59757178014, 59593347376, 59428803019, 59263546245, 59097578316, 58930900457, 58763513853,
  58595419600, 58426618808, 58257112545, 58086901841, 57915987686, 57744371031, 57572052786, 57399033822, 57225314915, 57050896854,
  56875780390, 56699966229, 56523455037, 56346247438, 56168344689, 55989748563, 55810459424, 55630477708, 55449803692, 55268437607,
  55086379760, 54903630291, 54720189295, 54536057552, 54351235058, 54165721760, 53979517560, 53792622309, 53605035809, 53416757812,
  53227788152, 53038126478, 52847772386, 52656725420, 52464985209, 52272551186, 52079422729, 51885599304, 51691080173, 51495864982,
  51299953019, 51103343360, 50906035021, 50708026953, 50509318040, 50309907263, 50109793371, 49908975045, 49707450894, 49505219455,
  49302279362, 49098628998, 48894266669, 48689190598, 48483399191, 48276890640, 48069662648, 47861713251, 47653040293, 47443641350,
  47233514215, 47022656237, 46811065056, 46598737759, 46385671617, 46171863703, 45957310950, 45742010194, 45525958107, 45309151192,
  45091585833, 44873258258, 44654164541, 44434300598, 44213662131, 43992244842, 43770044042, 43547054833, 43323272097, 43098690479,
  42873304372, 42647107907, 42420094924, 42192258961, 41963593227, 41734090664, 41503743714, 41272544406, 41040484311, 40807554500,
  40573745492, 40339047199, 40103448853, 39866938955, 39629505089, 39391133847, 39151810679, 38911519689, 38670243390, 38427962341,
  38184654696, 37940295548, 37694855198, 37448939200, 37202555476, 36955690647, 36708325728, 36460468662, 36212116567, 35963360139,
  35714025077, 35464191668, 35213856899, 34963017718, 34711671029, 34459813694, 34207442532, 33954554317, 33701139873, 33447201788,
  33192736693, 32937741172, 32682211757, 32426144928, 32169530924, 31912372317, 31654665425, 31396406524, 31137591804, 30878210944,
  30618266502, 30357754516, 30096670929, 29835011633, 29572772453, 29309949146, 29046537395, 28782525886, 28517917093, 28252706477,
  27986889419, 27720461219, 27453417096, 27185839956, 26917798176, 26649110420, 26379786299, 26109805534, 25839162624, 25567867357,
  25295898645, 25023250695, 24750012623, 24476083237, 24201456356, 23926125704, 23650084843, 23373327218, 23095846151, 22817651939,
  22538720422, 22259044477, 21978616788, 21697447909, 21415512161, 21132801754, 20849327396, 20565062149, 20280055205, 19994259706,
  19707647397, 19420209272, 19131936053, 18842818243, 18552866954, 18262051274, 17970360921, 17677785355, 17384313695, 17089957253,
  16794682014, 16498476123, 16201327391, 15903257560, 15604237480, 15304201768, 15003190972, 14701178620, 14398127596, 14094063761,
  13788926954, 13482752599, 13175466301, 12867089260, 12557592685, 12246955754, 11935162556, 11622188818, 11308009063, 10992604393,
  10675951174, 10358024907, 10038801866, 9718249742, 9396364498, 9073090803, 8748396828, 8422249014, 8094611628, 7765446476,
  7434713777, 7102369976, 6768369648, 6432663454, 6095209948, 5755937266, 5414783609, 5071681949, 4726558765, 4379333367,
  4029917329, 3678212091, 3324112091, 2967486236, 2608193560, 2246071960, 1880931852, 1512550714, 1140656886, 764918589,
  384915358, 0]

private def c169_out : List Nat :=
[0, 313633488, 626631040, 938992374, 1250717208, 1561805261, 1872256254, 2182069907, 2491245941, 2799784079,
  3107684043, 3414945557, 3721568344, 4027552130, 4332896640, 4637601600, 4941666737, 5245091779, 5547876454, 5850020491,
  6151523619, 6452385569, 6752606073, 7052184862, 7351121668, 7649416225, 7947068266, 8244077526, 8540443740, 8836166645,
  9131245977, 9425681473, 9719472871, 10012619910, 10305122330, 10596979870, 10888192272, 11178759277, 11468680627, 11757956065,
  12046585335, 12334568180, 12621904346, 12908593579, 13194635625, 13480030230, 13764777143, 14048876112, 14332326886, 14615129215,
  14897282849, 15178787539, 15459643037, 15739849095, 16019405467, 16298311906, 16576568167, 16854174005, 17131129176, 17407433436,
  17683086543, 17958088254, 18232438327, 18506136522, 18779182599, 19051576318, 19323317440, 19594405727, 19864840942, 20134622847,
  20403751207, 20672225786, 20940046348, 21207212660, 21473724488, 21739581599, 22004783761, 22269330742, 22533222311, 22796458237,
  23059038291, 23320962244, 23582229868, 23842840934, 24102795216, 24362092487, 24620732521, 24878715093, 25136039979, 25392706955,
  25648715797, 25904066283, 26158758191, 26412791299, 26666165387, 26918880235, 27170935623, 27422331333, 27673067147, 27923142847,
  28172558216, 28421313038, 28669407098, 28916840180, 29163612071, 29409722557, 29655171425, 29899958462, 30144083457, 30387546199,
  30630346477, 30872484082, 31113958804, 31354770435, 31594918768, 31834403595, 32073224709, 32311381905, 32548874977, 32785703721,
  33021867932, 33257367408, 33492201945, 33726371342, 33959875397, 34192713909, 34424886678, 34656393505, 34887234191, 35117408537,
  35346916346, 35575757421, 35803931566, 36031438585, 36258278283, 36484450465, 36709954938, 36934791508, 37158959983, 37382460172,
  37605291882, 37827454924, 38048949107, 38269774242, 38489930140, 38709416613, 38928233473, 39146380533, 39363857607, 39580664510,
  39796801056, 40012267061, 40227062341, 40441186713, 40654639994, 40867422002, 41079532556, 41290971475, 41501738578, 41711833686,
  41921256619, 42130007199, 42338085248, 42545490589, 42752223044, 42958282437, 43163668593, 43368381336, 43572420492, 43775785886,
  43978477344, 44180494694, 44381837763, 44582506378, 44782500368, 44981819562, 45180463789, 45378432878, 45575726661, 45772344967,
  45968287628, 46163554476, 46358145343, 46552060061, 46745298464, 46937860385, 47129745658, 47320954118, 47511485600, 47701339939,
  47890516972, 48079016534, 48266838463, 48453982596, 48640448770, 48826236824, 49011346597, 49195777928, 49379530657, 49562604625,
  49744999672, 49926715639, 50107752368, 50288109702, 50467787483, 50646785555, 50825103761, 51002741946, 51179699954, 51355977631,
  51531574823, 51706491376, 51880727138, 52054281955, 52227155676, 52399348150, 52570859226, 52741688753, 52911836582, 53081302564,
  53250086550, 53418188392, 53585607942, 53752345054, 53918399582, 54083771380, 54248460302, 54412466205, 54575788944, 54738428376,
  54900384359, 55061656750, 55222245408, 55382150192, 55541370962, 55699907578, 55857759901, 56014927793, 56171411115, 56327209731,
  56482323504, 56636752298, 56790495977, 56943554407, 57095927454, 57247614984, 57398616864, 57548932962, 57698563146, 57847507285,
  57995765248, 58143336906, 58290222129, 58436420788, 58581932755, 58726757903, 58870896104, 59014347232, 59157111162, 59299187767,
  59440576923, 59581278506, 59721292392, 59860618458, 59999256581, 60137206639, 60274468510, 60411042073, 60546927207, 60682123792,
  60816631708, 60950450836, 61083581056, 61216022250, 61347774300, 61478837087, 61609210494, 61738894404, 61867888701, 61996193267,
  62123807986, 62250732742, 62376967419, 62502511901, 62627366073, 62751529819, 62875003025, 62997785574, 63119877352, 63241278244,
  63361988134, 63482006907, 63601334448, 63719970641, 63837915371, 63955168521, 64071729975, 64187599617, 64302777330, 64417262996,
  64531056498, 64644157718, 64756566537, 64868282838, 64979306502, 65089637411, 65199275447, 65308220492, 65416472428, 65524031137,
  65630896502, 65737068406, 65842546731, 65947331362, 66051422182, 66154819076, 66257521928, 66359530625, 66460845052, 66561465096,
  66661390644, 66760621584, 66859157805, 66956999196, 67054145647, 67150597050, 67246353296, 67341414277, 67435779887, 67529450021,
  67622424573, 67714703440, 67806286519, 67897173707, 67987364904, 68076860009, 68165658923, 68253761549, 68341167789, 68427877547,
  68513890728, 68599207238, 68683826984, 68767749874, 68850975818, 68933504726, 69015336509, 69096471080, 69176908352, 69256648240,
  69335690659, 69414035526, 69491682759, 69568632277, 69644883999, 69720437846, 69795293740, 69869451604, 69942911361, 70015672935,
  70087736252, 70159101239, 70229767822, 70299735929, 70369005489, 70437576432, 70505448688, 70572622187, 70639096862, 70704872645,
  70769949469, 70834327267, 70898005973, 70960985522, 71023265849, 71084846889, 71145728579, 71205910854, 71265393651, 71324176906,
  71382260556, 71439644538, 71496328789, 71552313246, 71607597846, 71662182526, 71716067222, 71769251871, 71821736409, 71873520772,
  71924604894, 71974988711, 72024672157, 72073655165, 72121937667, 72169519595, 72216400881, 72262581453, 72308061241, 72352840172,
  72396918171, 72440295164, 72482971073, 72524945819, 72566219322, 72606791499, 72646662266, 72685831535, 72724299218, 72762065222,
  72799129453, 72835491814, 72871152204, 72906110520, 72940366654, 72973920495, 73006771929, 73038920837, 73070367095, 73101110575,
  73131151145, 73160488666, 73189122993, 73217053977, 73244281460, 73270805279, 73296625262, 73321741228, 73346153011, 73369860459,
  73392863435, 73415161816, 73436755491, 73457644360, 73477828335, 73497307339, 73516081308, 73534150187, 73551513934, 73568172517,
  73584125913, 73599374112, 73613917112, 73627754923, 73640887562, 73653315058, 73665037448, 73676054779, 73686367106, 73695974493,
  73704877013, 73713074748, 73720567788, 73727356233, 73733440189, 73738819771, 73743495100, 73747466306, 73750733526, 73753296902,
  73755156585, 73756312731, 73756765503, 73756515071, 73755561610, 73753905302, 73751546335, 73748484901, 73744721200, 73740255436,
  73735087818, 73729218560, 73722647881, 73715376007, 73707403167, 73698729592, 73689355520, 73679281191, 73668506850, 73657032745,
  73644859128, 73631986255, 73618414384, 73604143776, 73589174696, 73573507410, 73557142189, 73540079305, 73522319031, 73503861644,
  73484707423, 73464856647, 73444309598, 73423066559, 73401127813, 73378493646, 73355164344, 73331140195, 73306421485, 73281008503,
  73254901537, 73228100875, 73200606806, 73172419617, 73143539596, 73113967030, 73083702206, 73052745412, 73021096941, 72988757084,
  72955726130, 72922004367, 72887592080, 72852489552, 72816697064, 72780214892, 72743043314, 72705182604, 72666633032, 72627394866,
  72587468368, 72546853797, 72505551407, 72463561449, 72420884169, 72377519807, 72333468600, 72288730778, 72243306567, 72197196186,
  72150399850, 72102917767, 72054750141, 72005897170, 71956359044, 71906135947, 71855228055, 71803635536, 71751358551, 71698397254,
  71644751788, 71590422290, 71535408886, 71479711694, 71423330822, 71366266369, 71308518424, 71250087064, 71190972359, 71131174364,
  71070693125, 71009528674, 70947681033, 70885150210, 70821936200, 70758038985, 70693458534, 70628194800, 70562247722, 70495617223,
  70428303212, 70360305580, 70291624202, 70222258934, 70152209616, 70081476068, 70010058091, 69937955465, 69865167950, 69791695285,
  69717537186, 69642693345, 69567163429, 69490947080, 69414043914, 69336453518, 69258175450, 69179209238, 69099554378, 69019210332,
  68938176527, 68856452353, 68774037160, 68690930256, 68607130905, 68522638323, 68437451676, 68351570075, 68264992573, 68177718159,
  68089745752, 68001074195, 67911702245, 67821628565, 67730851705, 67639370085, 67547185570, 67454300368, 67360716835, 67266436755,
  67171461891, 67075793959, 66979434679, 66882385750, 66784648850, 66686225636, 66587117717, 66487326708, 66386854202, 66285701772,
  66183870968, 66081363294, 65978180205, 65874323190, 65769793769, 65664593334, 65558723226, 65452184876, 65344979668, 65237108990,
  65128574352, 65019377043, 64909518301, 64798999373, 64687821542, 64575986011, 64463493962, 64350346554, 64236544927, 64122090196,
  64006983488, 63891225905, 63774818499, 63657762300, 63540058345, 63421707651, 63302711276, 63183070191, 63062785250, 62941857348,
  62820287359, 62698076688, 62575225699, 62451735231, 62327606099, 62202839095, 62077434988, 61951394524, 61824718426, 61697407394,
  61569462069, 61440883103, 61311671125, 61181826739, 61051350526, 60920243043, 60788504785, 60656136259, 60523137948, 60389510309,
  60255253776, 60120368717, 59984855514, 59848714523, 59711946074, 59574550470, 59436527989, 59297878881, 59158603369, 59018701608,
  58878173767, 58737019987, 58595240380, 58452835031, 58309803994, 58166147816, 58021867443, 57876962743, 57731433642, 57585279946,
  57438501430, 57291097928, 57143069150, 56994414774, 56845135007, 56695229455, 56544697690, 56393539251, 56241753640, 56089340323,
  55936298730, 55782628356, 55628328555, 55473398643, 55317837896, 55161645658, 55004821124, 54847363448, 54689271852, 54530545403,
  54371183466, 54211185130, 54050549324, 53889274929, 53727360778, 53564805655, 53401608416, 53237767741, 53073282258, 52908150540,
  52742371103, 52575942540, 52408863251, 52241131574, 52072745785, 51903704299, 51734005368, 51563646867, 51392626924, 51220943521,
  51048594431, 50875577595, 50701890609, 50527531293, 50352497039, 50176785380, 50000393693, 49823319248, 49645559235, 49467110719,
  49287970630, 49108135804, 48927602957, 48746368678, 48564429435, 48381781527, 48198421249, 48014344592, 47829547381, 47644025267,
  47457773714, 47270787988, 47083063146, 46894594016, 46705375187, 46515400988, 46324665536, 46133162556, 45940885443, 45747827235,
  45553980573, 45359337665, 45163890238, 44967629484, 44770546020, 44572629740, 44373869760, 44174254297, 43973770509, 43772404306,
  43570140061, 43366960254, 43162844940, 42957770079, 42752305677, 42546511573, 42340415013, 42133921576, 41927029459, 41719732573,
  41512033343, 41303929910, 41095420394, 40886502894, 40677171103, 40467427472, 40257270040, 40046696826, 39835705828, 39624290500,
  39412444213, 39200174009, 38987487015, 38774362620, 38560793965, 38346797597, 38132366625, 37917503588, 37702230175, 37486510611,
  37270337752, 37053714090, 36836647052, 36619124433, 36401143803, 36182702694, 35963798628, 35744429085, 35524596620, 35304298683,
  35083527521, 34862280478, 34640560142, 34418363825, 34195699446, 33972553624, 33748907371, 33524768627, 33300134507, 33075095705,
  32849477917, 32623361426, 32396743217, 32169620235, 31941989381, 31713847514, 31485191449, 31256017957, 31026317859, 30796093740,
  30565342228, 30334059902, 30102243292, 29869888874, 29636986882, 29403539886, 29169544200, 28934996095, 28699891758, 28464220864,
  28227985968, 27991183101, 27753808203, 27515857162, 27277325799, 27038209865, 26798505040, 26558200005, 26317297228, 26075792166,
  25833680195, 25590956610, 25347616624, 25103743138, 24859404525, 24614419441, 24368797492, 24122518393, 23875576638, 23627982009,
  23379713410, 23130765042, 22881226015, 22630995130, 22380066199, 22128432939, 21876088905, 21623027534, 21369242141, 21114743015,
  20859505986, 20603523924, 20346789503, 20089313270, 19831069536, 19572050501, 19312266864, 19051691677, 18790374122, 18528267330,
  18265343034, 18001592217, 17737005591, 17471573646, 17205307480, 16938176169, 16670169418, 16401276672, 16131487037, 15860811809,
  15589216958, 15316690612, 15043220565, 14768828542, 14493485375, 14217125661, 13939789929, 13661451686, 13382073795, 13101682093,
  12820216396, 12537712103, 12254094792, 11969385637, 11683555817, 11396584479, 11108455680, 10819145113, 10528627265, 10236883200,
  9943889243, 9649620852, 9354054255, 9057157092, 8758925274, 8459303414, 8158259621, 7855760271, 7551769558, 7246249210,
  6939159361, 6630456364, 6320094691, 6008024891, 5694205391, 5378564187, 5061039323, 4741563591, 4420063265, 4096457419,
  3770657352, 3442564177, 3112071944, 2779049080, 2443354023, 2104823904, 1763268113, 1418462698, 1070133849, 717946206,
  361472141, 0]

private def c170_m0 : List Nat :=
[0, 282254729, 563907653, 844958733, 1125407929, 1405255203, 1684500515, 1963143826, 2241185097, 2518624290,
  2795461366, 3071696287, 3347329014, 3622359509, 3896787734, 4170613651, 4443837222, 4716458409, 4988477175, 5259893483,
  5530707295, 5800918574, 6070527283, 6339533385, 6607936844, 6875737622, 7142935684, 7409530993, 7675523513, 7940913208,
  8205700042, 8469883979, 8733464983, 8996443020, 9258818053, 9520590048, 9781758970, 10042324784, 10302287455, 10561646949,
  10820403231, 11078556267, 11336106023, 11593052465, 11849395559, 12105135271, 12360271568, 12614804417, 12868733784, 13122059637,
  13374781942, 13626900667, 13878415779, 14129327246, 14379635035, 14629339115, 14878439453, 15126936017, 15374828776, 15622117699,
  15868802754, 16114883909, 16360361134, 16605234398, 16849503670, 17093168919, 17336230115, 17578687227, 17820540225, 18061789079,
  18302433759, 18542474235, 18781910478, 19020742457, 19258970144, 19496593509, 19733612523, 19970027157, 20205837381, 20441043167,
  20675644486, 20909641310, 21143033610, 21375821357, 21608004523, 21839583080, 22070557000, 22300926254, 22530690814, 22759850653,
  22988405742, 23216356054, 23443701561, 23670442235, 23896578048, 24122108973, 24347034982, 24571356047, 24795072142, 25018183238,
  25240689309, 25462590327, 25683886265, 25904577095, 26124662791, 26344143325, 26563018670, 26781288799, 26998953686, 27216013303,
  27432467623, 27648316620, 27863560267, 28078198538, 28292231406, 28505658844, 28718480826, 28930697325, 29142308316, 29353313772,
  29563713667, 29773507975, 29982696670, 30191279726, 30399257118, 30606628820, 30813394806, 31019555051, 31225109530, 31430058217,
  31634401088, 31838138117, 32041269280, 32243794552, 32445713908, 32647027325, 32847734777, 33047836241, 33247331693, 33446221109,
  33644504466, 33842181740, 34039252908, 34235717946, 34431576832, 34626829543, 34821476056, 35015516349, 35208950400, 35401778187,
  35593999689, 35785614883, 35976623748, 36167026264, 36356822409, 36546012162, 36734595503, 36922572412, 37109942869, 37296706854,
  37482864348, 37668415331, 37853359784, 38037697688, 38221429025, 38404553777, 38587071925, 38768983452, 38950288340, 39130986571,
  39311078129, 39490562997, 39669441159, 39847712598, 40025377299, 40202435246, 40378886423, 40554730815, 40729968408, 40904599187,
  41078623137, 41252040245, 41424850497, 41597053880, 41768650380, 41939639985, 42110022682, 42279798458, 42448967302, 42617529202,
  42785484146, 42952832124, 43119573124, 43285707135, 43451234148, 43616154152, 43780467137, 43944173094, 44107272013, 44269763885,
  44431648701, 44592926453, 44753597133, 44913660732, 45073117242, 45231966656, 45390208966, 45547844165, 45704872246, 45861293202,
  46017107027, 46172313714, 46326913257, 46480905650, 46634290887, 46787068962, 46939239869, 47090803603, 47241760159, 47392109531,
  47541851714, 47690986704, 47839514495, 47987435082, 48134748460, 48281454625, 48427553572, 48573045296, 48717929792, 48862207056,
  49005877083, 49148939868, 49291395406, 49433243692, 49574484721, 49715118487, 49855144986, 49994564211, 50133376157, 50271580819,
  50409178190, 50546168263, 50682551032, 50818326490, 50953494630, 51088055443, 51222008922, 51355355058, 51488093843, 51620225266,
  51751749318, 51882665988, 52012975265, 52142677137, 52271771592, 52400258616, 52528138195, 52655410314, 52782074958, 52908132111,
  53033581757, 53158423879, 53282658460, 53406285483, 53529304931, 53651716786, 53773521029, 53894717643, 54015306610, 54135287911,
  54254661529, 54373427445, 54491585642, 54609136102, 54726078807, 54842413739, 54958140882, 55073260218, 55187771731, 55301675404,
  55414971222, 55527659169, 55639739230, 55751211390, 55862075635, 55972331951, 56081980326, 56191020746, 56299453200, 56407277676,
  56514494163, 56621102652, 56727103132, 56832495595, 56937280033, 57041456438, 57145024803, 57247985123, 57350337392, 57452081606,
  57553217760, 57653745852, 57753665880, 57852977842, 57951681738, 58049777568, 58147265333, 58244145035, 58340416677, 58436080262,
  58531135795, 58625583281, 58719422726, 58812654137, 58905277522, 58997292889, 59088700248, 59179499609, 59269690983, 59359274383,
  59448249821, 59536617310, 59624376865, 59711528501, 59798072235, 59884008083, 59969336062, 60054056191, 60138168490, 60221672978,
  60304569675, 60386858603, 60468539784, 60549613241, 60630078998, 60709937078, 60789187506, 60867830308, 60945865509, 61023293136,
  61100113217, 61176325780, 61251930853, 61326928465, 61401318646, 61475101425, 61548276834, 61620844903, 61692805663, 61764159147,
  61834905386, 61905044413, 61974576261, 62043500962, 62111818550, 62179529058, 62246632519, 62313128968, 62379018437, 62444300961,
  62508976573, 62573045307, 62636507196, 62699362274, 62761610574, 62823252130, 62884286973, 62944715137, 63004536653, 63063751553,
  63122359869, 63180361631, 63237756869, 63294545612, 63350727890, 63406303730, 63461273160, 63515636206, 63569392893, 63622543246,
  63675087288, 63727025042, 63778356528, 63829081767, 63879200776, 63928713573, 63977620173, 64025920591, 64073614838, 64120702925,
  64167184861, 64213060653, 64258330305, 64302993820, 64347051199, 64390502439, 64433347537, 64475586485, 64517219274, 64558245892,
  64598666323, 64638480550, 64677688551, 64716290302, 64754285775, 64791674938, 64828457756, 64864634189, 64900204195, 64935167726,
  64969524729, 65003275149, 65036418923, 65068955986, 65100886265, 65132209682, 65162926154, 65193035592, 65222537899, 65251432972,
  65279720700, 65307400965, 65334473641, 65360938592, 65386795673, 65412044748, 65436685691, 65460718387, 65484142731, 65506958629,
  65529165995, 65550764750, 65571754823, 65592136152, 65611908681, 65631072364, 65649627161, 65667573039, 65684909972, 65701637942,
  65717756938, 65733266954, 65748167991, 65762460056, 65776143164, 65789217334, 65801682592, 65813538968, 65824786500, 65835425230,
  65845455207, 65854876485, 65863689123, 65871893184, 65879488737, 65886475854, 65892854613, 65898625095, 65903787386, 65908341576,
  65912287758, 65915626029, 65918356490, 65920479246, 65921994404, 65922902075, 65923202373, 65922895416, 65921981324, 65920460219,
  65918332225, 65915597474, 65912256094, 65908308218, 65903753980, 65898593516, 65892826964, 65886454463, 65879476154, 65871892180,
  65863702684, 65854907810, 65845507705, 65835502514, 65824892385, 65813677466, 65801857905, 65789433850, 65776405450, 65762772853,
  65748536208, 65733695663, 65718251366, 65702203464, 65685552104, 65668297431, 65650439591, 65631978727, 65612914982, 65593248497,
  65572979411, 65552107863, 65530633989, 65508557923, 65485879797, 65462599744, 65438717901, 65414234401, 65389149373, 65363462945,
  65337175240, 65310286378, 65282796475, 65254705643, 65226013993, 65196721632, 65166828661, 65136335178, 65105241275, 65073547039,
  65041252552, 65008357891, 64974863127, 64940768325, 64906073545, 64870778840, 64834884258, 64798389840, 64761295620, 64723601625,
  64685307878, 64646414394, 64606921180, 64566828237, 64526135556, 64484843120, 64442950905, 64400458876, 64357366992, 64313675199,
  64269383437, 64224491634, 64178999709, 64132907570, 64086215114, 64038922229, 63991028792, 63942534667, 63893439706, 63843743749,
  63793446623, 63742548143, 63691048109, 63638946309, 63586242515, 63532936486, 63479027965, 63424516679, 63369402340, 63313684642,
  63257363263, 63200437863, 63142908084, 63084773547, 63026033856, 62966688593, 62906737320, 62846179577, 62785014881, 62723242726,
  62660862581, 62597873889, 62534276067, 62470068503, 62405250557, 62339821558, 62273780804, 62207127558, 62139861049, 62071980468,
  62003484967, 61934373657, 61864645604, 61794299826, 61723335293, 61651750920, 61579545564, 61506718017, 61433267005, 61359191176,
  61284489094, 61209159228, 61133199938, 61056609453, 60979389205, 60901540606, 60823065414, 60743965535, 60664242309, 60583897058,
  60502931060, 60421345599, 60339141942, 60256321337, 60172885012, 60088834153, 60004169952, 59918893582, 59833006199, 59746508940,
  59659402896, 59571689113, 59483368672, 59394442690, 59304912156, 59214778014, 59124041297, 59032702994, 58940764102, 58848225740,
  58755088810, 58661354166, 58567022673, 58472095233, 58376572672, 58280455797, 58183745395, 58086442234, 57988547062, 57890060639,
  57790983705, 57691316950, 57591061044, 57490216668, 57388784484, 57286765197, 57184159428, 57080967683, 56977190512, 56872828445,
  56767882542, 56662352832, 56556239815, 56449543971, 56342265759, 56234405617, 56125963963, 56016941193, 55907337681, 55797153745,
  55686389718, 55575045909, 55463122607, 55350620077, 55237538563, 55123878250, 55009639336, 54894821998, 54779426388, 54663452636,
  54546900811, 54429770995, 54312063247, 54193777602, 54074914070, 53955472636, 53835453262, 53714855883, 53593680368, 53471926602,
  53349594444, 53226683726, 53103194254, 52979125806, 52854478649, 52729253452, 52603449812, 52477067386, 52350105712, 52222564300,
  52094442720, 51965740420, 51836456817, 51706591857, 51576144889, 51445115231, 51313502167, 51181304948, 51048522790, 50915154876,
  50781200452, 50646658628, 50511528477, 50375809034, 50239499402, 50102598537, 49965105357, 49827018849, 49688337846, 49549061479,
  49409188607, 49268717930, 49127648103, 48985977734, 48843705383, 48700829683, 48557349095, 48413262027, 48268566836, 48123261822,
  47977345363, 47830815647, 47683670801, 47535908893, 47387528129, 47238526555, 47088901842, 46938651915, 46787774554, 46636267335,
  46484127999, 46331353947, 46177942803, 46023891768, 45869198182, 45713859234, 45557872005, 45401233500, 45243940598, 45085990047,
  44927378502, 44768102500, 44608158452, 44447542651, 44286251222, 44124280289, 43961625672, 43798283028, 43634247842, 43469515415,
  43304080851, 43137939048, 42971084677, 42803512172, 42635215710, 42466189258, 42296426393, 42125920367, 41954664076, 41782650023,
  41609870281, 41436316447, 41261979585, 41086850189, 40910918035, 40734172126, 40556600573, 40378190434, 40198927526, 40018796140,
  39837778685, 39655855159, 39473001492, 39289760024, 39106129015, 38922168304, 38737905137, 38553245093, 38368186369, 38182722876,
  37996857039, 37810586999, 37623910876, 37436826769, 37249328371, 37061418133, 36873094094, 36684354273, 36495196668, 36305614733,
  36115601839, 35925165028, 35734311427, 35543020425, 35351285163, 35159122188, 34966524609, 34773494965, 34580054946, 34386168775,
  34191829309, 33997039040, 33801805395, 33606116169, 33409968933, 33213361217, 33016290544, 32818754394, 32620755322, 32422290778,
  32223353010, 32023939361, 31824052418, 31623689494, 31422858508, 31221546079, 31019733219, 30817427868, 30614627141, 30411421732,
  30207637337, 30003354239, 29798569424, 29593279835, 29387482374, 29181173900, 28974351229, 28767011130, 28559144426, 28350753700,
  28141835581, 27932386648, 27722403431, 27511882406, 27300813808, 27089200205, 26877037912, 26664323200, 26451052256, 26237214755,
  26022813252, 25807843778, 25592302274, 25376184627, 25159486657, 24942204116, 24724332684, 24505861042, 24286791658, 24067119989,
  23846841411, 23625951219, 23404444626, 23182404534, 22959899314, 22736747623, 22512959067, 22288513362, 22063405001, 21837643765,
  21611208560, 21384093586, 21156387953, 20927990461, 20698894923, 20469095056, 20238584415, 20007356437, 19775404437, 19542738704,
  19309335068, 19075186399, 18840285372, 18604642532, 18368232191, 18131046549, 17893096305, 17654354511, 17414870349, 17174596950,
  16933506047, 16691588624, 16448835391, 16205236839, 15960804066, 15715506148, 15469332790, 15222273437, 14974317195, 14725475360,
  14475713902, 14225020949, 13973384296, 13720825666, 13467315892, 13212789571, 12957287233, 12700782383, 12443237885, 12184679576,
  11925047272, 11664376372, 11402592454, 11139716692, 10875720265, 10610582320, 10344286915, 10076809742, 9808125287, 9538214616,
  9267054053, 8994619055, 8720885851, 8445822082, 8169423658, 7891635191, 7612424791, 7331758834, 7049601514, 6765914559,
  6480658104, 6193788501, 5905260221, 5615023814, 5323037707, 5029229896, 4733538425, 4435896086, 4136229153, 3834456700,
  3530490026, 3224230245, 2915571405, 2604381934, 2290520271, 1973823545, 1654101148, 1331129126, 1004633670, 674279420,
  339638748, 0]

private def c170_out : List Nat :=
[0, 281151924, 561703499, 841654697, 1121005489, 1399755848, 1677905745, 1955455152, 2232404041, 2508752385,
  2784500155, 3059647324, 3334193865, 3608139749, 3881484950, 4154229440, 4426373192, 4697916179, 4968858374, 5239199750,
  5508940280, 5778079937, 6046618695, 6314556528, 6581893409, 6848629312, 7114764210, 7380298078, 7645230889, 7909562618,
  8173293239, 8436422727, 8698951056, 8960878200, 9222204135, 9482928835, 9743052275, 10002574430, 10261495276, 10519814787,
  10777532939, 11034649708, 11291165069, 11547078998, 11802391471, 12057102464, 12311211953, 12564719914, 12817626324, 13069931159,
  13321634396, 13572736011, 13823235981, 14073134283, 14322430895, 14571125793, 14819218955, 15066710358, 15313599979, 15559887796,
  15805573787, 16050657930, 16295140202, 16539020582, 16782299048, 17024975578, 17267050151, 17508522745, 17749393339, 17989661911,
  18229328440, 18468392905, 18706855285, 18944715559, 19181973706, 19418629705, 19654683536, 19890135178, 20124984611, 20359231814,
  20592876767, 20825919449, 21058359840, 21290197920, 21521433669, 21752067067, 21982098094, 22211526729, 22440352953, 22668576746,
  22896198088, 23123216959, 23349633339, 23575447209, 23800658548, 24025267337, 24249273556, 24472677185, 24695478204, 24917676594,
  25139272335, 25360265407, 25580655791, 25800443467, 26019628415, 26238210615, 26456190048, 26673566694, 26890340534, 27106511548,
  27322079717, 27537045021, 27751407440, 27965166955, 28178323546, 28390877195, 28602827881, 28814175585, 29024920288, 29235061971,
  29444600615, 29653536200, 29861868707, 30069598117, 30276724412, 30483247572, 30689167578, 30894484412, 31099198054, 31303308487,
  31506815691, 31709719648, 31912020340, 32113717749, 32314811856, 32515302643, 32715190092, 32914474186, 33113154906, 33311232235,
  33508706156, 33705576651, 33901843703, 34097507294, 34292567408, 34487024028, 34680877137, 34874126719, 35066772757, 35258815235,
  35450254137, 35641089447, 35831321150, 36020949229, 36209973670, 36398394457, 36586211576, 36773425011, 36960034748, 37146040772,
  37331443070, 37516241627, 37700436429, 37884027463, 38067014715, 38249398172, 38431177821, 38612353650, 38792925646, 38972893796,
  39152258089, 39331018512, 39509175054, 39686727704, 39863676450, 40040021281, 40215762187, 40390899157, 40565432181, 40739361249,
  40912686351, 41085407478, 41257524621, 41429037770, 41599946917, 41770252053, 41939953170, 42109050259, 42277543313, 42445432324,
  42612717285, 42779398189, 42945475029, 43110947798, 43275816490, 43440081098, 43603741617, 43766798041, 43929250364, 44091098581,
  44252342687, 44412982677, 44573018546, 44732450290, 44891277904, 45049501384, 45207120726, 45364135927, 45520546982, 45676353889,
  45831556644, 45986155244, 46140149686, 46293539966, 46446326083, 46598508033, 46750085814, 46901059424, 47051428860, 47201194120,
  47350355202, 47498912103, 47646864822, 47794213356, 47940957704, 48087097863, 48232633831, 48377565606, 48521893186, 48665616569,
  48808735752, 48951250734, 49093161511, 49234468082, 49375170443, 49515268592, 49654762525, 49793652239, 49931937731, 50069618997,
  50206696033, 50343168835, 50479037399, 50614301719, 50748961790, 50883017606, 51016469161, 51149316449, 51281559462, 51413198193,
  51544232633, 51674662774, 51804488606, 51933710119, 52062327302, 52190340143, 52317748629, 52444552748, 52570752486, 52696347828,
  52821338759, 52945725265, 53069507329, 53192684936, 53315258069, 53437226712, 53558590848, 53679350461, 53799505533, 53919056047,
  54038001986, 54156343334, 54274080073, 54391212186, 54507739657, 54623662469, 54738980605, 54853694050, 54967802787, 55081306801,
  55194206077, 55306500599, 55418190353, 55529275326, 55639755503, 55749630871, 55858901417, 55967567130, 56075627997, 56183084007,
  56289935150, 56396181416, 56501822796, 56606859281, 56711290862, 56815117533, 56918339286, 57020956116, 57122968017, 57224374985,
  57325177016, 57425374107, 57524966255, 57623953459, 57722335718, 57820113032, 57917285401, 58013852827, 58109815313, 58205172861,
  58299925476, 58394073162, 58487615925, 58580553771, 58672886707, 58764614741, 58855737881, 58946256138, 59036169521, 59125478042,
  59214181712, 59302280545, 59389774553, 59476663751, 59562948154, 59648627778, 59733702640, 59818172756, 59902038145, 59985298825,
  60067954815, 60150006136, 60231452808, 60312294853, 60392532293, 60472165150, 60551193448, 60629617211, 60707436463, 60784651230,
  60861261537, 60937267410, 61012668877, 61087465964, 61161658700, 61235247113, 61308231231, 61380611084, 61452386701, 61523558112,
  61594125347, 61664088437, 61733447412, 61802202304, 61870353143, 61937899961, 62004842789, 62071181658, 62136916600, 62202047647,
  62266574830, 62330498180, 62393817729, 62456533507, 62518645546, 62580153876, 62641058528, 62701359531, 62761056915, 62820150709,
  62878640942, 62936527642, 62993810837, 63050490553, 63106566816, 63162039652, 63216909085, 63271175139, 63324837837, 63377897200,
  63430353249, 63482206003, 63533455480, 63584101697, 63634144670, 63683584412, 63732420937, 63780654255, 63828284375, 63875311305,
  63921735050, 63967555614, 64012772999, 64057387204, 64101398226, 64144806060, 64187610699, 64229812132, 64271410347, 64312405328,
  64352797057, 64392585512, 64431770668, 64470352498, 64508330970, 64545706049, 64582477696, 64618645869, 64654210520, 64689171599,
  64723529050, 64757282813, 64790432822, 64822979008, 64854921294, 64886259599, 64916993836, 64947123912, 64976649727, 65005571173,
  65033888137, 65061600496, 65088708119, 65115210868, 65141108594, 65166401156, 65191088425, 65215170281, 65238646616, 65261517331,
  65283782335, 65305441546, 65326494888, 65346942295, 65366783708, 65386019075, 65404648351, 65422671499, 65440088490, 65456899300,
  65473103912, 65488702317, 65503694511, 65518080497, 65531860284, 65545033886, 65557601325, 65569562626, 65580917821, 65591666948,
  65601810051, 65611347178, 65620278383, 65628603725, 65636323267, 65643437076, 65649945225, 65655847790, 65661144851, 65665836492,
  65669922801, 65673403871, 65676279797, 65678550677, 65680216614, 65681277713, 65681734083, 65681585836, 65680833086, 65679475950,
  65677514547, 65674949001, 65671779437, 65668005981, 65663628761, 65658647908, 65653063553, 65646875831, 65640084876, 65632690825,
  65624693815, 65616093986, 65606891477, 65597086428, 65586678981, 65575669278, 65564057460, 65551843670, 65539028051, 65525610745,
  65511591895, 65496971643, 65481750130, 65465927498, 65449503887, 65432479437, 65414854287, 65396628574, 65377802435, 65358376005,
  65338349417, 65317722803, 65296496293, 65274670015, 65252244095, 65229218660, 65205593839, 65181369760, 65156546547, 65131124320,
  65105103196, 65078483289, 65051264708, 65023447559, 64995031947, 64966017972, 64936405730, 64906195312, 64875386803, 64843980285,
  64811975832, 64779373515, 64746173400, 64712375545, 64677980003, 64642986821, 64607396040, 64571207695, 64534421814, 64497038417,
  64459057521, 64420479135, 64381303259, 64341529888, 64301159006, 64260190590, 64218624609, 64176461023, 64133699783, 64090340830,
  64046384096, 64001829503, 63956676964, 63910926381, 63864577644, 63817630635, 63770085224, 63721941269, 63673198615, 63623857096,
  63573916533, 63523376734, 63472237493, 63420498591, 63368159794, 63315220855, 63261681509, 63207541478, 63152800467, 63097458165,
  63041514243, 62984968354, 62927820133, 62870069196, 62811715139, 62752757539, 62693195951, 62633029909, 62572258924, 62510882483,
  62448900049, 62386311059, 62323114923, 62259311023, 62194898712, 62129877314, 62064246119, 61998004385, 61931151334, 61863686152,
  61795607984, 61726915934, 61657609061, 61587686379, 61517146851, 61445989385, 61374212832, 61301815979, 61228797544, 61155156169,
  61080890412, 61005998736, 60930479496, 60854330913, 60777554409, 60700151386, 60622123589, 60543472915, 60464200693, 60384308234,
  60303796806, 60222667683, 60140922120, 60058561355, 59975586607, 59891999051, 59807799869, 59722990224, 59637571262, 59551544109,
  59464909847, 59377669512, 59289824176, 59201374946, 59112322801, 59022668674, 58932413590, 58841558528, 58750104476, 58658052543,
  58565403622, 58472158558, 58378318206, 58283883459, 58188855134, 58093234029, 57997020922, 57900216571, 57802821717, 57704837110,
  57606263481, 57507101512, 57407351864, 57307015209, 57206092201, 57104583536, 57002489827, 56899811571, 56796549310, 56692703565,
  56588275388, 56483264799, 56377672291, 56271498336, 56164743384, 56057407866, 55949492191, 55840996746, 55731921899, 55622267960,
  55512035253, 55401224080, 55289834722, 55177867437, 55065322460, 54952199969, 54838500155, 54724223187, 54609369210, 54493938346,
  54377930656, 54261346216, 54144185077, 54026447267, 53908132788, 53789241620, 53669773716, 53549729004, 53429107347, 53307908622,
  53186132681, 53063779349, 52940848425, 52817339681, 52693253378, 52568590177, 52443349668, 52317531501, 52191135209, 52064160294,
  51936606320, 51808472728, 51679758930, 51550464863, 51420589872, 51290133267, 51159094327, 51027472296, 50895266384, 50762475767,
  50629099686, 50495137244, 50360587508, 50225449507, 50089722338, 49953404951, 49816496258, 49678995240, 49540900725, 49402211837,
  49262927429, 49123046196, 48982566787, 48841487804, 48699807801, 48557525407, 48414639076, 48271147211, 48127048162, 47982340225,
  47837021772, 47691090985, 47544545987, 47397384839, 47249605743, 47101206738, 46952185491, 46802539922, 46652267805, 46501366711,
  46349834376, 46197668195, 46044865788, 45891424350, 45737341217, 45582613572, 45427238491, 45271212975, 45114533897, 44957198001,
  44799201937, 44640542236, 44481215305, 44321217433, 44160544739, 43999193342, 43837159058, 43674437539, 43511024266, 43346914535,
  43182103445, 43016585890, 42850356536, 42683409813, 42515739893, 42347340738, 42178205922, 42008328692, 41837701939, 41666318163,
  41494169431, 41321247336, 41147542939, 40973046728, 40797748476, 40621637182, 40444700951, 40266926838, 40088300657, 39908806693,
  39728427352, 39547142628, 39364928447, 39182326465, 38999334942, 38816013717, 38632390036, 38448369477, 38263950238, 38079126231,
  37893899880, 37708269326, 37522232688, 37335788067, 37148929154, 36961658401, 36773973848, 36585873512, 36397355392, 36208412943,
  36019039534, 35829242209, 35639028094, 35448376577, 35257280801, 35065757312, 34873799219, 34681409060, 34488608526, 34295361841,
  34101661861, 33907511078, 33712916919, 33517867179, 33322359428, 33126391198, 32929960011, 32733063347, 32535703760, 32337878702,
  32139580419, 31940806255, 31741558798, 31541835359, 31341643859, 31140970915, 30939797541, 30738131675, 30535970434, 30333404510,
  30130259600, 29926615988, 29722470658, 29517820555, 29312662580, 29106993592, 28900810406, 28694109793, 28486882574, 28279131334,
  28070852700, 27862043253, 27652699521, 27442817981, 27232388868, 27021414750, 26809891942, 26597816715, 26385185257, 26171987241,
  25958225223, 25743895235, 25528993216, 25313515054, 25097456569, 24880813514, 24663581568, 24445749411, 24227319513, 24008287330,
  23788648238, 23568397532, 23347530425, 23126129818, 22904264084, 22681751878, 22458602808, 22234796588, 22010327712, 21785205961,
  21559410241, 21332934752, 21105868604, 20878110598, 20649654546, 20420494165, 20190623010, 19960034518, 19728722003, 19496695756,
  19263931605, 19030422421, 18796160879, 18561157525, 18325386670, 18088840514, 17851529755, 17613427446, 17374582770, 17134948856,
  16894497439, 16653219501, 16411105753, 16168146687, 15924353400, 15679694967, 15434161095, 15187741228, 14940424471, 14692222121,
  14443100148, 14193046680, 13942049512, 13690130368, 13437260079, 13183373244, 12928510391, 12672645027, 12415740015, 12157821192,
  11898828373, 11638796958, 11377652526, 11115416249, 10852059308, 10587560848, 10321904928, 10055067240, 9787022271, 9517751085,
  9247230007, 8975434494, 8702340776, 8427916492, 8152157553, 7875008571, 7596437656, 7316411184, 7034893349, 6751845879,
  6467228909, 6180998791, 5893109997, 5603513075, 5312166454, 5018998129, 4723946143, 4426943290, 4127915842, 3826782875,
  3523455687, 3217835391, 2909816036, 2599266051, 2286043873, 1969986632, 1650903720, 1328571183, 1002715213, 673000449,
  338999263, 0]

private def c171_out : List Nat :=
[0, 278949111, 557301840, 835058170, 1112218084, 1388781564, 1664748594, 1940119157, 2214893236, 2489070815,
  2762651876, 3035636403, 3308024380, 3579815789, 3851010615, 4121608840, 4391610449, 4661015425, 4929823752, 5198035414,
  5465650394, 5732668677, 5999090246, 6264915086, 6530143181, 6794774515, 7058809072, 7322246837, 7585087794, 7847331928,
  8108979223, 8370029663, 8630483234, 8890339920, 9149599706, 9408262577, 9666328518, 9923797514, 10180669551, 10436944613,
  10692622686, 10947703755, 11202187805, 11456074822, 11709364792, 11962057700, 12214153532, 12465652274, 12716553911, 12966858430,
  13216565817, 13465676057, 13714189137, 13962105043, 14209423761, 14456145278, 14702269580, 14947796654, 15192726486, 15437059062,
  15680794370, 15923932396, 16166473127, 16408416549, 16649762650, 16890511417, 17130662836, 17370216895, 17609173580, 17847532879,
  18085294779, 18322459267, 18559026331, 18794995958, 19030368135, 19265142849, 19499320088, 19732899839, 19965882090, 20198266827,
  20430054039, 20661243713, 20891835836, 21121830395, 21351227378, 21580026772, 21808228565, 22035832744, 22262839296, 22489248209,
  22715059469, 22940273064, 23164888982, 23388907209, 23612327732, 23835150539, 24057375617, 24279002952, 24500032532, 24720464344,
  24940298374, 25159534610, 25378173038, 25596213645, 25813656418, 26030501344, 26246748410, 26462397603, 26677448909, 26891902315,
  27105757808, 27319015374, 27531675000, 27743736673, 27955200380, 28166066107, 28376333841, 28586003569, 28795075277, 29003548952,
  29211424581, 29418702151, 29625381649, 29831463061, 30036946374, 30241831576, 30446118653, 30649807592, 30852898380, 31055391005,
  31257285453, 31458581712, 31659279769, 31859379611, 32058881226, 32257784602, 32456089725, 32653796584, 32850905166, 33047415459,
  33243327452, 33438641132, 33633356487, 33827473506, 34020992177, 34213912488, 34406234428, 34597957986, 34789083151, 34979609911,
  35169538256, 35358868175, 35547599658, 35735732694, 35923267272, 36110203383, 36296541016, 36482280162, 36667420811, 36851962954,
  37035906581, 37219251683, 37401998251, 37584146276, 37765695750, 37946646664, 38126999009, 38306752778, 38485907963, 38664464556,
  38842422549, 39019781935, 39196542707, 39372704858, 39548268381, 39723233269, 39897599516, 40071367116, 40244536063, 40417106351,
  40589077975, 40760450929, 40931225207, 41101400805, 41270977718, 41439955941, 41608335470, 41776116301, 41943298429, 42109881851,
  42275866563, 42441252561, 42606039842, 42770228403, 42933818241, 43096809353, 43259201736, 43420995388, 43582190307, 43742786490,
  43902783935, 44062182641, 44220982606, 44379183828, 44536786305, 44693790036, 44850195020, 45006001256, 45161208743, 45315817479,
  45469827464, 45623238697, 45776051177, 45928264904, 46079879877, 46230896095, 46381313558, 46531132265, 46680352215, 46828973408,
  46976995844, 47124419521, 47271244439, 47417470598, 47563097996, 47708126633, 47852556507, 47996387617, 48139619962, 48282253541,
  48424288352, 48565724393, 48706561662, 48846800157, 48986439876, 49125480815, 49263922971, 49401766341, 49539010922, 49675656709,
  49811703697, 49947151882, 50082001258, 50216251819, 50349903558, 50482956469, 50615410543, 50747265773, 50878522149, 51009179662,
  51139238302, 51268698057, 51397558915, 51525820863, 51653483888, 51780547976, 51907013112, 52032879281, 52158146468, 52282814657,
  52406883832, 52530353977, 52653225075, 52775497109, 52897170063, 53018243919, 53138718660, 53258594270, 53377870731, 53496548026,
  53614626138, 53732105050, 53848984746, 53965265209, 54080946423, 54196028372, 54310511041, 54424394414, 54537678475, 54650363211,
  54762448607, 54873934649, 54984821323, 55095108617, 55204796518, 55313885014, 55422374094, 55530263747, 55637553963, 55744244732,
  55850336045, 55955827894, 56060720270, 56165013167, 56268706577, 56371800495, 56474294916, 56576189836, 56677485250, 56778181156,
  56878277551, 56977774433, 57076671802, 57174969657, 57272667999, 57369766830, 57466266151, 57562165966, 57657466278, 57752167092,
  57846268413, 57939770246, 58032672599, 58124975478, 58216678892, 58307782851, 58398287363, 58488192439, 58577498091, 58666204330,
  58754311169, 58841818622, 58928726702, 59015035424, 59100744804, 59185854858, 59270365603, 59354277056, 59437589235, 59520302159,
  59602415848, 59683930321, 59764845599, 59845161703, 59924878655, 60003996477, 60082515192, 60160434823, 60237755394, 60314476930,
  60390599455, 60466122995, 60541047575, 60615373222, 60689099962, 60762227821, 60834756827, 60906687007, 60978018389, 61048751001,
  61118884870, 61188420025, 61257356494, 61325694306, 61393433488, 61460574069, 61527116078, 61593059542, 61658404490, 61723150950,
  61787298949, 61850848515, 61913799675, 61976152456, 62037906885, 62099062988, 62159620790, 62219580317, 62278941592, 62337704640,
  62395869484, 62453436147, 62510404650, 62566775014, 62622547259, 62677721404, 62732297466, 62786275463, 62839655409, 62892437320,
  62944621208, 62996207085, 63047194961, 63097584844, 63147376742, 63196570660, 63245166601, 63293164567, 63340564558, 63387366571,
  63433570602, 63479176644, 63524184688, 63568594723, 63612406734, 63655620705, 63698236616, 63740254445, 63781674166, 63822495751,
  63862719167, 63902344380, 63941371351, 63979800036, 64017630390, 64054862362, 64091495896, 64127530934, 64162967412, 64197805260,
  64232044405, 64265684768, 64298726264, 64331168802, 64363012285, 64394256610, 64424901667, 64454947338, 64484393498, 64513240014,
  64541486743, 64569133534, 64596180244, 64622626740, 64648472896, 64673718599, 64698363745, 64722408240, 64745851998, 64768694940,
  64790936995, 64812578099, 64833618196, 64854057237, 64873895180, 64893131991, 64911767641, 64929802108, 64947235378, 64964067442,
  64980298297, 64995927947, 65010956401, 65025383674, 65039209786, 65052434763, 65065058637, 65077081444, 65088503227, 65099324034,
  65109543916, 65119162931, 65128181140, 65136598608, 65144415405, 65151631605, 65158247286, 65164262529, 65169677419, 65174492044,
  65178706497, 65182320872, 65185335268, 65187749787, 65189564533, 65190779614, 65191395139, 65191411221, 65190827974, 65189645518,
  65187863972, 65185483457, 65182504096, 65178926013, 65174749336, 65169974191, 65164600709, 65158629020, 65152059255, 65144891547,
  65137126029, 65128762835, 65119802100, 65110243959, 65100088548, 65089336002, 65077986457, 65066040048, 65053496910, 65040357178,
  65026620987, 65012288470, 64997359761, 64981834991, 64965714292, 64948997794, 64931685625, 64913777912, 64895274781, 64876176356,
  64856482759, 64836194110, 64815310526, 64793832127, 64771759033, 64749091364, 64725829235, 64701972758, 64677522041, 64652477190,
  64626838306, 64600605486, 64573778826, 64546358418, 64518344349, 64489736702, 64460535553, 64430740975, 64400353034, 64369371792,
  64337797306, 64305629626, 64272868796, 64239514855, 64205567835, 64171027762, 64135894656, 64100168529, 64063849389, 64026937236,
  63989432063, 63951333855, 63912642588, 63873358231, 63833480745, 63793010081, 63751946182, 63710288981, 63668038402, 63625194360,
  63581756759, 63537725493, 63493100445, 63447881488, 63402068485, 63355661286, 63308659730, 63261063643, 63212872838, 63164087116,
  63114706264, 63064730057, 63014158253, 62962990598, 62911226822, 62858866639, 62805909748, 62752355832, 62698204555, 62643455566,
  62588108493, 62532162947, 62475618518, 62418474778, 62360731278, 62302387546, 62243443089, 62183897389, 62123749905, 62063000070,
  62001647290, 61939690945, 61877130384, 61813964927, 61750193863, 61685816448, 61620831901, 61555239407, 61489038110, 61422227113,
  61354805476, 61286772212, 61218126284, 61148866603, 61078992020, 61008501326, 60937393242, 60865666414, 60793319405, 60720350684,
  60646758612, 60572541420, 60497700506, 60422237250, 60346153013, 60269449498, 60192128558, 60114191483, 60035639544, 59956473971,
  59876695998, 59796306844, 59715307708, 59633699771, 59551484170, 59468662051, 59385234540, 59301202747, 59216567762, 59131330631,
  59045492355, 58959053971, 58872016550, 58784381038, 58696148335, 58607319431, 58517895272, 58427876812, 58337265126, 58246061075,
  58154265472, 58061879140, 57968902940, 57875337658, 57781184061, 57686442896, 57591114892, 57495200758, 57398701215, 57301616965,
  57203948659, 57105696930, 57006862422, 56907445759, 56807447609, 56706868557, 56605709073, 56503969672, 56401650848, 56298753623,
  56195277993, 56091224425, 55986593364, 55881385236, 55775600445, 55669239375, 55562302390, 55454789831, 55346701984, 55238039150,
  55128801607, 55018989611, 54908603397, 54797643179, 54686109110, 54574001360, 54461320075, 54348065378, 54234237369, 54119836088,
  54004861590, 53889313905, 53773193040, 53656498977, 53539231675, 53421391067, 53302977063, 53183989505, 53064428252, 52944293137,
  52823583967, 52702300522, 52580442556, 52458010308, 52335004417, 52211424457, 52087270061, 51962540745, 51837235996, 51711355361,
  51584898266, 51457864108, 51330252807, 51202063692, 51073296060, 50943949175, 50814022268, 50683514536, 50552425141, 50420753312,
  50288498139, 50155658676, 50022233941, 49888223018, 49753624847, 49618438328, 49482662431, 49346295973, 49209338067, 49071787555,
  48933643123, 48794903410, 48655567010, 48515632469, 48375098406, 48233963268, 48092225450, 47949883296, 47806935094, 47663379210,
  47519213820, 47374437041, 47229046929, 47083041680, 46936419328, 46789177538, 46641314224, 46492827158, 46343713909, 46193972209,
  46043599453, 45892593257, 45740950817, 45588669469, 45435746395, 45282178673, 45127963304, 44973097164, 44817576999, 44661399462,
  44504561089, 44347058291, 44188887362, 44030044428, 43870525614, 43710326744, 43549443479, 43387871309, 43225605542, 43062641288,
  42898973454, 42734596721, 42569505535, 42403694084, 42237156349, 42069885923, 41901876076, 41733119723, 41563609390, 41393337173,
  41222294696, 41050473054, 40877862773, 40704453667, 40530234780, 40355194268, 40179319242, 40002595578, 39825007635, 39646537901,
  39467166465, 39286869372, 39106186210, 38925115247, 38743654743, 38561864537, 38379771875, 38197282335, 38014394115, 37831101127,
  37647405795, 37463306260, 37278800641, 37093887039, 36908559146, 36722819413, 36536665879, 36350096562, 36163109461, 35975698031,
  35787855642, 35599589336, 35410906240, 35221785743, 35032220986, 34842228516, 34651801442, 34460942303, 34269672788, 34077957122,
  33885788161, 33693168397, 33500105257, 33306586536, 33112609804, 32918172593, 32723272425, 32527906780, 32332078213, 32135784174,
  31939016910, 31741773765, 31544057327, 31345864907, 31147204426, 30948062501, 30748420146, 30548285299, 30347655077, 30146620172,
  29945006281, 29742893688, 29540279377, 29337160293, 29133533337, 28929395368, 28724743201, 28519573607, 28313877407, 28107657186,
  27900909572, 27693631144, 27485818431, 27277467911, 27068569817, 26859126718, 26649134930, 26438590722, 26227490283, 26015823287,
  25803592288, 25590793319, 25377422319, 25163475176, 24948947711, 24733835675, 24518134748, 24301833611, 24084934732, 23867433568,
  23649325495, 23430605808, 23211269720, 22991400132, 22771065417, 22550084230, 22328466179, 22106190978, 21883253121, 21659662389,
  21435397688, 21210453218, 20984918089, 20758691102, 20531766069, 20304136707, 20075796571, 19846739098, 19616957602, 19386462374,
  19155229243, 18923251078, 18690520555, 18457048220, 18222808384, 17987793247, 17752013508, 17515442218, 17278128561, 17040025667,
  16801105269, 16561358350, 16320775621, 16079347574, 15837085306, 15593957893, 15349955040, 15105066192, 14859280454, 14612609123,
  14365018170, 14116495722, 13867029573, 13616641448, 13365302178, 13112946362, 12859614528, 12605280183, 12349906190, 12093518386,
  11836056587, 11577556191, 11317942778, 11057237521, 10795411599, 10532444158, 10268319257, 10003012588, 9736498638, 9468758471,
  9199768412, 8929503919, 8657941220, 8385047955, 8110820035, 7835202072, 7558162177, 7279666724, 6999679909, 6718163458,
  6435077507, 6150378408, 5864020633, 5575954731, 5286139129, 4994501823, 4700980857, 4405509023, 4108012595, 3808410647,
  3506614478, 3202525201, 2896036865, 2587017899, 2275326740, 1960800518, 1643248625, 1322447107, 998122156, 669938411,
  337468244, 0]

private def c172_out : List Nat :=
[0, 278123875, 555653464, 832588749, 1108929711, 1384676331, 1659828590, 1934386470, 2208349952, 2481719017,
  2754493647, 3026673823, 3298259527, 3569250741, 3839647446, 4109449625, 4378657259, 4647270330, 4915288820, 5182712712,
  5449541988, 5715776630, 5981416620, 6246461941, 6510912575, 6774768506, 7038029715, 7300696186, 7562767902, 7824244845,
  8085126999, 8345414346, 8605106870, 8864204554, 9122707382, 9380615337, 9637928402, 9894646562, 10150769800, 10406298099,
  10661231444, 10915569819, 11169313207, 11422461593, 11675014961, 11926973295, 12178336580, 12429104800, 12679277940, 12928855985,
  13177838919, 13426226727, 13674019393, 13921216903, 14167819242, 14413826395, 14659238347, 14904055083, 15148276589, 15391902850,
  15634933851, 15877369578, 16119210017, 16360455153, 16601104972, 16841159459, 17080618601, 17319482383, 17557750791, 17795423812,
  18032501431, 18268983634, 18504870408, 18740161739, 18974857612, 19208958014, 19442462931, 19675372350, 19907686257, 20139404638,
  20370527479, 20601054766, 20830986486, 21060322625, 21289063169, 21517208105, 21744757419, 21971711096, 22198069124, 22423831488,
  22648998174, 22873569169, 23097544459, 23320924030, 23543707867, 23765895957, 23987488286, 24208484840, 24428885605, 24648690567,
  24867899712, 25086513025, 25304530493, 25521952102, 25738777837, 25955007684, 26170641629, 26385679658, 26600121757, 26813967912,
  27027218108, 27239872331, 27451930567, 27663392802, 27874259022, 28084529213, 28294203361, 28503281451, 28711763470, 28919649403,
  29126939237, 29333632957, 29539730550, 29745232001, 29950137297, 30154446424, 30358159368, 30561276116, 30763796654, 30965720968,
  31167049045, 31367780872, 31567916435, 31767455721, 31966398717, 32164745410, 32362495786, 32559649833, 32756207538, 32952168888,
  33147533871, 33342302474, 33536474685, 33730050492, 33923029882, 34115412844, 34307199365, 34498389434, 34688983040, 34878980170,
  35068380814, 35257184960, 35445392598, 35633003716, 35820018304, 36006436351, 36192257847, 36377482781, 36562111144, 36746142925,
  36929578115, 37112416704, 37294658683, 37476304043, 37657352775, 37837804869, 38017660317, 38196919111, 38375581243, 38553646704,
  38731115486, 38907987582, 39084262984, 39259941685, 39435023677, 39609508954, 39783397509, 39956689335, 40129384426, 40301482776,
  40472984379, 40643889229, 40814197320, 40983908647, 41153023205, 41321540989, 41489461994, 41656786215, 41823513648, 41989644289,
  42155178133, 42320115176, 42484455415, 42648198846, 42811345466, 42973895271, 43135848258, 43297204424, 43457963766, 43618126282,
  43777691969, 43936660825, 44095032847, 44252808033, 44409986381, 44566567889, 44722552555, 44877940377, 45032731354, 45186925483,
  45340522764, 45493523194, 45645926773, 45797733498, 45948943369, 46099556383, 46249572540, 46398991838, 46547814275, 46696039850,
  46843668561, 46990700407, 47137135386, 47282973496, 47428214736, 47572859103, 47716906595, 47860357210, 48003210945, 48145467798,
  48287127765, 48428190844, 48568657031, 48708526322, 48847798713, 48986474200, 49124552778, 49262034443, 49398919188, 49535207008,
  49670897897, 49805991847, 49940488851, 50074388902, 50207691990, 50340398107, 50472507242, 50604019386, 50734934526, 50865252651,
  50994973747, 51124097801, 51252624799, 51380554726, 51507887566, 51634623303, 51760761922, 51886303405, 52011247736, 52135594897,
  52259344871, 52382497640, 52505053187, 52627011493, 52748372541, 52869136312, 52989302789, 53108871953, 53227843787, 53346218273,
  53463995393, 53581175129, 53697757465, 53813742383, 53929129867, 54043919901, 54158112468, 54271707552, 54384705139, 54497105213,
  54608907759, 54720112764, 54830720214, 54940730096, 55050142397, 55158957106, 55267174211, 55374793701, 55481815565, 55588239794,
  55694066379, 55799295311, 55903926582, 56007960186, 56111396115, 56214234364, 56316474928, 56418117802, 56519162982, 56619610466,
  56719460251, 56818712336, 56917366719, 57015423401, 57112882382, 57209743663, 57306007247, 57401673136, 57496741334, 57591211845,
  57685084675, 57778359829, 57871037314, 57963117137, 58054599306, 58145483829, 58235770717, 58325459979, 58414551626, 58503045670,
  58590942123, 58678240998, 58764942309, 58851046070, 58936552296, 59021461002, 59105772205, 59189485921, 59272602168, 59355120964,
  59437042327, 59518366277, 59599092833, 59679222016, 59758753846, 59837688345, 59916025534, 59993765436, 60070908073, 60147453469,
  60223401647, 60298752631, 60373506446, 60447663116, 60521222666, 60594185121, 60666550506, 60738318848, 60809490172, 60880064503,
  60950041868, 61019422293, 61088205804, 61156392427, 61223982188, 61290975114, 61357371229, 61423170560, 61488373132, 61552978970,
  61616988099, 61680400544, 61743216329, 61805435478, 61867058014, 61928083960, 61988513338, 62048346169, 62107582475, 62166222275,
  62224265589, 62281712435, 62338562831, 62394816793, 62450474337, 62505535478, 62560000228, 62613868600, 62667140604, 62719816250,
  62771895546, 62823378497, 62874265109, 62924555385, 62974249326, 63023346931, 63071848198, 63119753122, 63167061697, 63213773913,
  63259889760, 63305409224, 63350332288, 63394658934, 63438389140, 63481522882, 63524060132, 63566000860, 63607345032, 63648092610,
  63688243554, 63727797819, 63766755357, 63805116116, 63842880039, 63880047065, 63916617128, 63952590157, 63987966078, 64022744809,
  64056926264, 64090510352, 64123496973, 64155886024, 64187677392, 64218870960, 64249466600, 64279464179, 64308863553, 64337664570,
  64365867086, 64393470967, 64420476086, 64446882328, 64472689588, 64497897770, 64522506786, 64546516555, 64569927004, 64592738068,
  64614949688, 64636561812, 64657574397, 64677987404, 64697800803, 64717014570, 64735628687, 64753643142, 64771057930, 64787873050,
  64804088509, 64819704319, 64834720497, 64849137065, 64862954051, 64876171487, 64888789414, 64900807875, 64912226918, 64923046596,
  64933266967, 64942888092, 64951910037, 64960332871, 64968156668, 64975381505, 64982007463, 64988034626, 64993463082, 64998292922,
  65002524239, 65006157130, 65009191696, 65011628040, 65013466267, 65014706485, 65015348803, 65015393336, 65014840199, 65013689508,
  65011941381, 65009595938, 65006653300, 65003113591, 64998976936, 64994243460, 64988913289, 64982986552, 64976463377, 64969343893,
  64961628230, 64953316518, 64944408887, 64934905469, 64924806394, 64914111792, 64902821794, 64890936530, 64878456130, 64865380722,
  64851710435, 64837445396, 64822585731, 64807131565, 64791083023, 64774440226, 64757203296, 64739372351, 64720947509, 64701928885,
  64682316593, 64662110746, 64641311462, 64619918854, 64597933033, 64575354107, 64552182179, 64528417351, 64504059719, 64479109376,
  64453566414, 64427430920, 64400702977, 64373382664, 64345470053, 64316965212, 64287868204, 64258179087, 64227897913, 64197024729,
  64165559576, 64133502489, 64100853496, 64067612620, 64033779877, 63999355276, 63964338821, 63928730509, 63892530330, 63855738266,
  63818354291, 63780378370, 63741810461, 63702650513, 63662898466, 63622554251, 63581617789, 63540088993, 63497967765, 63455253996,
  63411947568, 63368048353, 63323556212, 63278470992, 63232792531, 63186520654, 63139655173, 63092195888, 63044142585, 62995495038,
  62946253005, 62896416231, 62845984446, 62794957364, 62743334684, 62691116089, 62638301244, 62584889797, 62530881378, 62476275599,
  62421072052, 62365270309, 62308869922, 62251870422, 62194271318, 62136072095, 62077272213, 62017871109, 61957868192, 61897262844,
  61836054419, 61774242241, 61711825603, 61648803765, 61585175952, 61520941354, 61456099120, 61390648361, 61324588142, 61257917484,
  61190635359, 61122740684, 61054232320, 60985109067, 60915369657, 60845012746, 60774036910, 60702440630, 60630222282, 60557380112,
  60483915512, 60409829857, 60335124502, 60259800786, 60183860387, 60107305132, 60030136288, 59952355104, 59873962788, 59794960553,
  59715349596, 59635131094, 59554306208, 59472876054, 59390841757, 59308204424, 59224965144, 59141124987, 59056684979, 58971646103,
  58886009375, 58799775849, 58712946451, 58625522062, 58537503656, 58448892158, 58359688506, 58269893756, 58179508750, 58088534285,
  57996971167, 57904820241, 57812082276, 57718758021, 57624848208, 57530353550, 57435274741, 57339612486, 57243367471, 57146540332,
  57049131687, 56951142166, 56852572378, 56753422975, 56653694529, 56553387496, 56452502377, 56351039653, 56249000329, 56146384391,
  56043192292, 55939424465, 55835081323, 55730163257, 55624670640, 55518603822, 55411963133, 55304748848, 55196961255, 55088600622,
  54979667193, 54870161193, 54760082824, 54649432229, 54538209568, 54426414976, 54314048566, 54201110429, 54087600595, 53973519109,
  53858865992, 53743641242, 53627844833, 53511476715, 53394536812, 53277025025, 53158941190, 53040285157, 52921056751, 52801255771,
  52680881991, 52559935157, 52438415499, 52316323643, 52193659157, 52070421668, 51946610686, 51822225693, 51697266231, 51571731721,
  51445621554, 51318935643, 51191673313, 51063833857, 50935416535, 50806420575, 50676845170, 50546689480, 50415952728, 50284634003,
  50152732357, 50020246805, 49887176429, 49753520166, 49619276916, 49484445645, 49349025171, 49213014603, 49076412783, 48939218395,
  48801430080, 48663046431, 48524065995, 48384487391, 48244309068, 48103529422, 47962146798, 47820159487, 47677565856, 47534364084,
  47390552290, 47246128535, 47101091016, 46955437772, 46809166472, 46662275036, 46514761240, 46366622658, 46217857028, 46068461752,
  45918434452, 45767772331, 45616472733, 45464532848, 45311949762, 45158720485, 45004841904, 44850310774, 44695123760, 44539277409,
  44382768144, 44225592272, 44067745933, 43909225265, 43750026107, 43590144136, 43429574860, 43268313604, 43106355498, 42943695469,
  42780328218, 42616248214, 42451449670, 42285926591, 42119672598, 41952680989, 41784944710, 41616456320, 41447207950, 41277191261,
  41106397388, 40934816902, 40762439663, 40589254768, 40415250429, 40240413820, 40064730886, 39888186062, 39710761924, 39532438664,
  39353192451, 39173561873, 38993545226, 38813140778, 38632346789, 38451223098, 38269796950, 38087973925, 37905752220, 37723125746,
  37540096929, 37356663909, 37172824805, 36988577718, 36803916339, 36618843120, 36433356101, 36247453299, 36061132713, 35874387798,
  35687211923, 35499612132, 35311595551, 35123141568, 34934243325, 34744917370, 34555156810, 34364964185, 34174361185, 33983312034,
  33791809588, 33599856338, 33407459713, 33214607507, 33021297290, 32827526593, 32633292939, 32438593809, 32243431756, 32047804232,
  31851703483, 31655126853, 31458076930, 31260551025, 31062557059, 30864081649, 30665105809, 30465637477, 30265673770, 30065305380,
  29864358004, 29662911925, 29460964129, 29258511559, 29055551118, 28852079664, 28648094012, 28443590933, 28238561248, 28033007541,
  27826926441, 27620314527, 27413168329, 27205484323, 26997252744, 26788476160, 26579150886, 26369273193, 26158839269, 25947838787,
  25736274303, 25524141848, 25311437363, 25098156735, 24884295784, 24669850263, 24454815851, 24239181228, 24022948863, 23806114213,
  23588672654, 23370619481, 23151949908, 22932746835, 22713078635, 22492763963, 22271812426, 22050203740, 21827932398, 21605008181,
  21381409995, 21157132040, 20932263426, 20706702954, 20480444436, 20253481589, 20025807968, 19797417010, 19568302029, 19338473316,
  19107906699, 18876595049, 18644531041, 18411725221, 18178151899, 17943803277, 17708690052, 17472785277, 17236138135, 16998701755,
  16760447872, 16521367468, 16281451254, 16040689722, 15799093969, 15556633070, 15313296731, 15069074398, 14823955175, 14577950359,
  14331025920, 14083169986, 13834370352, 13584648742, 13333975987, 13082286686, 12829621367, 12575953536, 12321246058, 12065524768,
  11808729483, 11550895602, 11291948703, 11031909960, 10770750552, 10508449626, 10244991240, 9980351086, 9714503651, 9447429999,
  9179106455, 8909508476, 8638612292, 8366385542, 8092824137, 7817872689, 7541499308, 7263670370, 6984350069, 6703500133,
  6421080697, 6137048113, 5851356853, 5563957465, 5274808377, 4983837586, 4690983134, 4396177815, 4099347901, 3800412468,
  3499282813, 3195860051, 2890038230, 2581685779, 2270661135, 1956801428, 1639916050, 1319781047, 996122611, 668605381,
  336801729, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 931 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 801 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117153672 118061840 1000000 tailC_130_1024 801 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 714859634003 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    714859634003 * 908168 ^ 250 ≤ 25 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 25 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 931, (runPrimalTours 931 130 1024 250 (gsInitList180 931)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 931) (b := 130) (epsP := 1024) (s_sub_b := 801) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117153672) (bp := 118061840) (p := 908168) (q := 1000000)
    (D := 1000000000) (A := 714859634003) (B := 25) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 931 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 762) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 931 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 761) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 931 170 44000 2 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 761) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 931 170 44000 16 c169_out = c170_out := by
  have ha0 : runPrimalTours 931 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 931 170 44000 16 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 931 170 44000 t c169_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 931 170 44000 14 2 c169_out).trans
        ((congrArg (runPrimalTours 931 170 44000 2) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 931 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 760) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 931 172 44000 2 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 759) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 931 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 931 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 277006131 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 931 W14_D_FIN W14_EPS_172 (runCone 931 w14OuterCone c172_out) = 277006131 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 277006131 D24 (38484530 * 38484530) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 931 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 931 931 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 931 931 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 931, (gsSchedUQ24_180 931 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 931 w14OuterStages = (runPrimalTours 931 172 W14_EPS_172 2 (runPrimalTours 931 171 W14_EPS_172 5 (runPrimalTours 931 170 W14_EPS_172 16 (runPrimalTours 931 169 W14_EPS_172 3 (runPrimalTours 931 130 W14_EPS_PRE 250 (gsInitList180 931)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 931 w14OuterStages = (runPrimalTours 931 172 44000 2 (runPrimalTours 931 171 44000 5 (runPrimalTours 931 170 44000 16 (runPrimalTours 931 169 44000 3 (runPrimalTours 931 130 1024 250 (gsInitList180 931)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 931, (runPrimalTours 931 169 44000 3 (runPrimalTours 931 130 1024 250 (gsInitList180 931))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 931, (runPrimalTours 931 170 44000 16 (runPrimalTours 931 169 44000 3 (runPrimalTours 931 130 1024 250 (gsInitList180 931)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h1 r hr
  have h3 : ∀ r ≤ 931, (runPrimalTours 931 171 44000 5 (runPrimalTours 931 170 44000 16 (runPrimalTours 931 169 44000 3 (runPrimalTours 931 130 1024 250 (gsInitList180 931))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 931 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 931) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 931) (le_refl 931)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 931) (le_refl 931)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 277006131 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 931 W14_D_FIN W14_EPS_172
            (runCone 931 w14OuterCone (gsSchedUQ24_180 931 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 931 W14_D_FIN W14_EPS_172 (runCone 931 w14OuterCone c172_out) := hmono_n
      _ = 277006131 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((277006131 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((38484530 * 38484530 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
