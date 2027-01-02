import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 979` Hermite Multiplier (`gamma = 59459682 / 10000 = 5945.968200`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x1 -> 170x20 -> 171x6` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `291603737` (`gamma_exact = 5945.967749 <= 5945.968200`).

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
def W14_GAMMA_NUM : Nat := 59459682
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 20 W14_EPS_172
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
[0, 2470318464, 4935585152, 7395800064, 9850963200, 12301074560, 14746134144, 17186141952, 19621097984, 22051002240,
  24475854720, 26895655424, 29310404352, 31720101504, 34124746880, 36524340480, 38918882304, 41308372352, 43692810624, 46072197120,
  48446531840, 50815814784, 53180045952, 55539225344, 57893352960, 60242428800, 62586452864, 64925425152, 67259345664, 69588214400,
  71912031360, 74230796544, 76544509952, 78853171584, 81156781440, 83455339520, 85748845824, 88037300352, 90320703104, 92599054080,
  94872353280, 97140600704, 99403796352, 101661940224, 103915032320, 106163072640, 108406061184, 110643997952, 112876882944, 115104716160,
  117327497600, 119545227264, 121757905152, 123965531264, 126168105600, 128365628160, 130558098944, 132745517952, 134927885184, 137105200640,
  139277464320, 141444676224, 143606836352, 145763944704, 147916001280, 150063006080, 152204959104, 154341860352, 156473709824, 158600507520,
  160722253440, 162838947584, 164950589952, 167057180544, 169158719360, 171255206400, 173346641664, 175433025152, 177514356864, 179590636800,
  181661864960, 183728041344, 185789165952, 187845238784, 189896259840, 191942229120, 193983146624, 196019012352, 198049826304, 200075588480,
  202096298880, 204111957504, 206122564352, 208128119424, 210128622720, 212124074240, 214114473984, 216099821952, 218080118144, 220055362560,
  222025555200, 223990696064, 225950785152, 227905822464, 229855808000, 231800741760, 233740623744, 235675453952, 237605232384, 239529959040,
  241449633920, 243364257024, 245273828352, 247178347904, 249077815680, 250972231680, 252861595904, 254745908352, 256625169024, 258499377920,
  260368535040, 262232640384, 264091693952, 265945695744, 267794645760, 269638544000, 271477390464, 273311185152, 275139928064, 276963619200,
  278782258560, 280595846144, 282404381952, 284207865984, 286006298240, 287799678720, 289588007424, 291371284352, 293149509504, 294922682880,
  296690804480, 298453874304, 300211892352, 301964858624, 303712773120, 305455635840, 307193446784, 308926205952, 310653913344, 312376568960,
  314094172800, 315806724864, 317514225152, 319216673664, 320914070400, 322606415360, 324293708544, 325975949952, 327653139584, 329325277440,
  330992363520, 332654397824, 334311380352, 335963311104, 337610190080, 339252017280, 340888792704, 342520516352, 344147188224, 345768808320,
  347385376640, 348996893184, 350603357952, 352204770944, 353801132160, 355392441600, 356978699264, 358559905152, 360136059264, 361707161600,
  363273212160, 364834210944, 366390157952, 367941053184, 369486896640, 371027688320, 372563428224, 374094116352, 375619752704, 377140337280,
  378655870080, 380166351104, 381671780352, 383172157824, 384667483520, 386157757440, 387642979584, 389123149952, 390598268544, 392068335360,
  393533350400, 394993313664, 396448225152, 397898084864, 399342892800, 400782648960, 402217353344, 403647005952, 405071606784, 406491155840,
  407905653120, 409315098624, 410719492352, 412118834304, 413513124480, 414902362880, 416286549504, 417665684352, 419039767424, 420408798720,
  421772778240, 423131705984, 424485581952, 425834406144, 427178178560, 428516899200, 429850568064, 431179185152, 432502750464, 433821264000,
  435134725760, 436443135744, 437746493952, 439044800384, 440338055040, 441626257920, 442909409024, 444187508352, 445460555904, 446728551680,
  447991495680, 449249387904, 450502228352, 451750017024, 452992753920, 454230439040, 455463072384, 456690653952, 457913183744, 459130661760,
  460343088000, 461550462464, 462752785152, 463950056064, 465142275200, 466329442560, 467511558144, 468688621952, 469860633984, 471027594240,
  472189502720, 473346359424, 474498164352, 475644917504, 476786618880, 477923268480, 479054866304, 480181412352, 481302906624, 482419349120,
  483530739840, 484637078784, 485738365952, 486834601344, 487925784960, 489011916800, 490092996864, 491169025152, 492240001664, 493305926400,
  494366799360, 495422620544, 496473389952, 497519107584, 498559773440, 499595387520, 500625949824, 501651460352, 502671919104, 503687326080,
  504697681280, 505702984704, 506703236352, 507698436224, 508688584320, 509673680640, 510653725184, 511628717952, 512598658944, 513563548160,
  514523385600, 515478171264, 516427905152, 517372587264, 518312217600, 519246796160, 520176322944, 521100797952, 522020221184, 522934592640,
  523843912320, 524748180224, 525647396352, 526541560704, 527430673280, 528314734080, 529193743104, 530067700352, 530936605824, 531800459520,
  532659261440, 533513011584, 534361709952, 535205356544, 536043951360, 536877494400, 537705985664, 538529425152, 539347812864, 540161148800,
  540969432960, 541772665344, 542570845952, 543363974784, 544152051840, 544935077120, 545713050624, 546485972352, 547253842304, 548016660480,
  548774426880, 549527141504, 550274804352, 551017415424, 551754974720, 552487482240, 553214937984, 553937341952, 554654694144, 555366994560,
  556074243200, 556776440064, 557473585152, 558165678464, 558852720000, 559534709760, 560211647744, 560883533952, 561550368384, 562212151040,
  562868881920, 563520561024, 564167188352, 564808763904, 565445287680, 566076759680, 566703179904, 567324548352, 567940865024, 568552129920,
  569158343040, 569759504384, 570355613952, 570946671744, 571532677760, 572113632000, 572689534464, 573260385152, 573826184064, 574386931200,
  574942626560, 575493270144, 576038861952, 576579401984, 577114890240, 577645326720, 578170711424, 578691044352, 579206325504, 579716554880,
  580221732480, 580721858304, 581216932352, 581706954624, 582191925120, 582671843840, 583146710784, 583616525952, 584081289344, 584541000960,
  584995660800, 585445268864, 585889825152, 586329329664, 586763782400, 587193183360, 587617532544, 588036829952, 588451075584, 588860269440,
  589264411520, 589663501824, 590057540352, 590446527104, 590830462080, 591209345280, 591583176704, 591951956352, 592315684224, 592674360320,
  593027984640, 593376557184, 593720077952, 594058546944, 594391964160, 594720329600, 595043643264, 595361905152, 595675115264, 595983273600,
  596286380160, 596584434944, 596877437952, 597165389184, 597448288640, 597726136320, 597998932224, 598266676352, 598529368704, 598787009280,
  599039598080, 599287135104, 599529620352, 599767053824, 599999435520, 600226765440, 600449043584, 600666269952, 600878444544, 601085567360,
  601287638400, 601484657664, 601676625152, 601863540864, 602045404800, 602222216960, 602393977344, 602560685952, 602722342784, 602878947840,
  603030501120, 603177002624, 603318452352, 603454850304, 603586196480, 603712490880, 603833733504, 603949924352, 604061063424, 604167150720,
  604268186240, 604364169984, 604455101952, 604540982144, 604621810560, 604697587200, 604768312064, 604833985152, 604894606464, 604950176000,
  605000693760, 605046159744, 605086573952, 605121936384, 605152247040, 605177505920, 605197713024, 605212868352, 605222971904, 605228023680,
  605228023680, 605222971904, 605212868352, 605197713024, 605177505920, 605152247040, 605121936384, 605086573952, 605046159744, 605000693760,
  604950176000, 604894606464, 604833985152, 604768312064, 604697587200, 604621810560, 604540982144, 604455101952, 604364169984, 604268186240,
  604167150720, 604061063424, 603949924352, 603833733504, 603712490880, 603586196480, 603454850304, 603318452352, 603177002624, 603030501120,
  602878947840, 602722342784, 602560685952, 602393977344, 602222216960, 602045404800, 601863540864, 601676625152, 601484657664, 601287638400,
  601085567360, 600878444544, 600666269952, 600449043584, 600226765440, 599999435520, 599767053824, 599529620352, 599287135104, 599039598080,
  598787009280, 598529368704, 598266676352, 597998932224, 597726136320, 597448288640, 597165389184, 596877437952, 596584434944, 596286380160,
  595983273600, 595675115264, 595361905152, 595043643264, 594720329600, 594391964160, 594058546944, 593720077952, 593376557184, 593027984640,
  592674360320, 592315684224, 591951956352, 591583176704, 591209345280, 590830462080, 590446527104, 590057540352, 589663501824, 589264411520,
  588860269440, 588451075584, 588036829952, 587617532544, 587193183360, 586763782400, 586329329664, 585889825152, 585445268864, 584995660800,
  584541000960, 584081289344, 583616525952, 583146710784, 582671843840, 582191925120, 581706954624, 581216932352, 580721858304, 580221732480,
  579716554880, 579206325504, 578691044352, 578170711424, 577645326720, 577114890240, 576579401984, 576038861952, 575493270144, 574942626560,
  574386931200, 573826184064, 573260385152, 572689534464, 572113632000, 571532677760, 570946671744, 570355613952, 569759504384, 569158343040,
  568552129920, 567940865024, 567324548352, 566703179904, 566076759680, 565445287680, 564808763904, 564167188352, 563520561024, 562868881920,
  562212151040, 561550368384, 560883533952, 560211647744, 559534709760, 558852720000, 558165678464, 557473585152, 556776440064, 556074243200,
  555366994560, 554654694144, 553937341952, 553214937984, 552487482240, 551754974720, 551017415424, 550274804352, 549527141504, 548774426880,
  548016660480, 547253842304, 546485972352, 545713050624, 544935077120, 544152051840, 543363974784, 542570845952, 541772665344, 540969432960,
  540161148800, 539347812864, 538529425152, 537705985664, 536877494400, 536043951360, 535205356544, 534361709952, 533513011584, 532659261440,
  531800459520, 530936605824, 530067700352, 529193743104, 528314734080, 527430673280, 526541560704, 525647396352, 524748180224, 523843912320,
  522934592640, 522020221184, 521100797952, 520176322944, 519246796160, 518312217600, 517372587264, 516427905152, 515478171264, 514523385600,
  513563548160, 512598658944, 511628717952, 510653725184, 509673680640, 508688584320, 507698436224, 506703236352, 505702984704, 504697681280,
  503687326080, 502671919104, 501651460352, 500625949824, 499595387520, 498559773440, 497519107584, 496473389952, 495422620544, 494366799360,
  493305926400, 492240001664, 491169025152, 490092996864, 489011916800, 487925784960, 486834601344, 485738365952, 484637078784, 483530739840,
  482419349120, 481302906624, 480181412352, 479054866304, 477923268480, 476786618880, 475644917504, 474498164352, 473346359424, 472189502720,
  471027594240, 469860633984, 468688621952, 467511558144, 466329442560, 465142275200, 463950056064, 462752785152, 461550462464, 460343088000,
  459130661760, 457913183744, 456690653952, 455463072384, 454230439040, 452992753920, 451750017024, 450502228352, 449249387904, 447991495680,
  446728551680, 445460555904, 444187508352, 442909409024, 441626257920, 440338055040, 439044800384, 437746493952, 436443135744, 435134725760,
  433821264000, 432502750464, 431179185152, 429850568064, 428516899200, 427178178560, 425834406144, 424485581952, 423131705984, 421772778240,
  420408798720, 419039767424, 417665684352, 416286549504, 414902362880, 413513124480, 412118834304, 410719492352, 409315098624, 407905653120,
  406491155840, 405071606784, 403647005952, 402217353344, 400782648960, 399342892800, 397898084864, 396448225152, 394993313664, 393533350400,
  392068335360, 390598268544, 389123149952, 387642979584, 386157757440, 384667483520, 383172157824, 381671780352, 380166351104, 378655870080,
  377140337280, 375619752704, 374094116352, 372563428224, 371027688320, 369486896640, 367941053184, 366390157952, 364834210944, 363273212160,
  361707161600, 360136059264, 358559905152, 356978699264, 355392441600, 353801132160, 352204770944, 350603357952, 348996893184, 347385376640,
  345768808320, 344147188224, 342520516352, 340888792704, 339252017280, 337610190080, 335963311104, 334311380352, 332654397824, 330992363520,
  329325277440, 327653139584, 325975949952, 324293708544, 322606415360, 320914070400, 319216673664, 317514225152, 315806724864, 314094172800,
  312376568960, 310653913344, 308926205952, 307193446784, 305455635840, 303712773120, 301964858624, 300211892352, 298453874304, 296690804480,
  294922682880, 293149509504, 291371284352, 289588007424, 287799678720, 286006298240, 284207865984, 282404381952, 280595846144, 278782258560,
  276963619200, 275139928064, 273311185152, 271477390464, 269638544000, 267794645760, 265945695744, 264091693952, 262232640384, 260368535040,
  258499377920, 256625169024, 254745908352, 252861595904, 250972231680, 249077815680, 247178347904, 245273828352, 243364257024, 241449633920,
  239529959040, 237605232384, 235675453952, 233740623744, 231800741760, 229855808000, 227905822464, 225950785152, 223990696064, 222025555200,
  220055362560, 218080118144, 216099821952, 214114473984, 212124074240, 210128622720, 208128119424, 206122564352, 204111957504, 202096298880,
  200075588480, 198049826304, 196019012352, 193983146624, 191942229120, 189896259840, 187845238784, 185789165952, 183728041344, 181661864960,
  179590636800, 177514356864, 175433025152, 173346641664, 171255206400, 169158719360, 167057180544, 164950589952, 162838947584, 160722253440,
  158600507520, 156473709824, 154341860352, 152204959104, 150063006080, 147916001280, 145763944704, 143606836352, 141444676224, 139277464320,
  137105200640, 134927885184, 132745517952, 130558098944, 128365628160, 126168105600, 123965531264, 121757905152, 119545227264, 117327497600,
  115104716160, 112876882944, 110643997952, 108406061184, 106163072640, 103915032320, 101661940224, 99403796352, 97140600704, 94872353280,
  92599054080, 90320703104, 88037300352, 85748845824, 83455339520, 81156781440, 78853171584, 76544509952, 74230796544, 71912031360,
  69588214400, 67259345664, 64925425152, 62586452864, 60242428800, 57893352960, 55539225344, 53180045952, 50815814784, 48446531840,
  46072197120, 43692810624, 41308372352, 38918882304, 36524340480, 34124746880, 31720101504, 29310404352, 26895655424, 24475854720,
  22051002240, 19621097984, 17186141952, 14746134144, 12301074560, 9850963200, 7395800064, 4935585152, 2470318464, 0]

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

private def sStar130 : List Nat :=
[0, 352420782, 704122059, 1055103831, 1405366098, 1754908860, 2103732117, 2451835869, 2799220116, 3145884858,
  3491830095, 3837055828, 4181562056, 4525348779, 4868415997, 5210763710, 5552391918, 5893300621, 6233489819, 6572959512,
  6911709700, 7249740383, 7587051562, 7923643236, 8259515405, 8594668069, 8929101228, 9262814882, 9595809031, 9928083675,
  10259638814, 10590474448, 10920590577, 11249987201, 11578664320, 11906621934, 12233860043, 12560378647, 12886177745, 13211257338,
  13535617426, 13859258009, 14182179087, 14504380660, 14825862728, 15146625290, 15466668347, 15785991899, 16104595946, 16422480487,
  16739645523, 17056091054, 17371817079, 17686823599, 18001110614, 18314678123, 18627526127, 18939654625, 19251063618, 19561753106,
  19871723088, 20180973565, 20489504536, 20797316002, 21104407962, 21410780417, 21716433366, 22021366810, 22325580748, 22629075181,
  22931850108, 23233905530, 23535241446, 23835857857, 24135754762, 24434932162, 24733390056, 25031128445, 25328147328, 25624446706,
  25920026579, 26214886946, 26509027808, 26802449164, 27095151015, 27387133361, 27678396202, 27968939537, 28258763367, 28547867692,
  28836252512, 29123917827, 29410863637, 29697089942, 29982596742, 30267384037, 30551451827, 30834800112, 31117428892, 31399338168,
  31680527939, 31960998205, 32240748967, 32519780224, 32798091977, 33075684225, 33352556969, 33628710208, 33904143943, 34178858174,
  34452852900, 34726128122, 34998683840, 35270520053, 35541636762, 35812033967, 36081711668, 36350669865, 36618908558, 36886427747,
  37153227432, 37419307613, 37684668289, 37949309461, 38213231129, 38476433293, 38738915953, 39000679109, 39261722761, 39522046909,
  39781651553, 40040536692, 40298702327, 40556148458, 40812875085, 41068882207, 41324169825, 41578737938, 41832586547, 42085715651,
  42338125251, 42589815346, 42840785936, 43091037021, 43340568601, 43589380676, 43837473246, 44084846311, 44331499871, 44577433925,
  44822648474, 45067143517, 45310919054, 45553975086, 45796311612, 46037928632, 46278826146, 46519004154, 46758462655, 46997201650,
  47235221139, 47472521121, 47709101596, 47944962565, 48180104027, 48414525982, 48648228430, 48881211371, 49113474805, 49345018732,
  49575843151, 49805948063, 50035333468, 50263999365, 50491945755, 50719172637, 50945680012, 51171467879, 51396536239, 51620885091,
  51844514436, 52067424273, 52289614603, 52511085425, 52731836740, 52951868548, 53171180848, 53389773641, 53607646927, 53824800706,
  54041234978, 54256949743, 54471945002, 54686220754, 54899777000, 55112613740, 55324730974, 55536128702, 55746806924, 55956765641,
  56166004853, 56374524560, 56582324762, 56789405459, 56995766652, 57201408341, 57406330526, 57610533208, 57814016387, 58016780063,
  58218824236, 58420148906, 58620754074, 58820639740, 59019805905, 59218252568, 59415979730, 59612987391, 59809275551, 60004844211,
  60199693371, 60393823031, 60587233191, 60779923851, 60971895011, 61163146672, 61353678834, 61543491496, 61732584659, 61920958323,
  62108612488, 62295547154, 62481762321, 62667257989, 62852034157, 63036090826, 63219427996, 63402045666, 63583943837, 63765122508,
  63945581679, 64125321350, 64304341520, 64482642190, 64660223359, 64837085026, 65013227192, 65188649856, 65363353017, 65537336675,
  65710600830, 65883145482, 66054970630, 66226076273, 66396462411, 66566129043, 66735076169, 66903303789, 67070811902, 67237600507,
  67403669604, 67569019192, 67733649271, 67897559840, 68060750899, 68223222447, 68384974483, 68546007007, 68706320019, 68865913518,
  69024787503, 69182941974, 69340376930, 69497092371, 69653088297, 69808364707, 69962921600, 70116758976, 70269876835, 70422275177,
  70573954001, 70724913307, 70875153095, 71024673364, 71173474115, 71321555347, 71468917060, 71615559254, 71761481930, 71906685087,
  72051168725, 72194932845, 72337977446, 72480302529, 72621908095, 72762794143, 72902960674, 73042407689, 73181135188, 73319143172,
  73456431641, 73593000596, 73728850038, 73863979967, 73998390385, 74132081292, 74265052690, 74397304579, 74528836960, 74659649835,
  74789743205, 74919117071, 75047771434, 75175706296, 75302921658, 75429417521, 75555193887, 75680250757, 75804588133, 75928206016,
  76051104408, 76173283310, 76294742724, 76415482651, 76535503093, 76654804052, 76773385529, 76891247526, 77008390043, 77124813083,
  77240516647, 77355500736, 77469765351, 77583310493, 77696136163, 77808242363, 77919629093, 78030296353, 78140244144, 78249472467,
  78357981322, 78465770709, 78572840627, 78679191077, 78784822058, 78889733569, 78993925610, 79097398179, 79200151276, 79302184899,
  79403499047, 79504093718, 79603968911, 79703124623, 79801560853, 79899277598, 79996274856, 80092552625, 80188110902, 80282949685,
  80377068970, 80470468755, 80563149037, 80655109813, 80746351080, 80836872835, 80926675074, 81015757794, 81104120992, 81191764665,
  81278688809, 81364893421, 81450378498, 81535144037, 81619190034, 81702516486, 81785123390, 81867010743, 81948178542, 82028626785,
  82108355468, 82187364589, 82265654145, 82343224133, 82420074552, 82496205399, 82571616672, 82646308370, 82720280491, 82793533034,
  82866065997, 82937879379, 83008973180, 83079347399, 83149002035, 83217937089, 83286152560, 83353648449, 83420424757, 83486481485,
  83551818634, 83616436205, 83680334200, 83743512621, 83805971470, 83867710750, 83928730463, 83989030613, 84048611203, 84107472237,
  84165613719, 84223035652, 84279738042, 84335720893, 84390984210, 84445527999, 84499352265, 84552457014, 84604842252, 84656507985,
  84707454220, 84757680963, 84807188221, 84855976002, 84904044313, 84951393161, 84998022553, 85043932498, 85089123003, 85133594076,
  85177345725, 85220377959, 85262690785, 85304284211, 85345158246, 85385312897, 85424748173, 85463464081, 85501460629, 85538737825,
  85575295676, 85611134189, 85646253371, 85680653229, 85714333768, 85747294995, 85779536915, 85811059533, 85841862853, 85871946880,
  85901311616, 85929957063, 85957883224, 85985090099, 86011577688, 86037345990, 86062395003, 86086724724, 86110335148, 86133226270,
  86155398083, 86176850577, 86197583743, 86217597569, 86236892040, 86255467142, 86273322859, 86290459172, 86306876064, 86322573514,
  86337551503, 86351810010, 86365349013, 86378168490, 86390268419, 86401648778, 86412309544, 86422250695, 86431472208, 86439974061,
  86447756233, 86454818701, 86461161445, 86466784444, 86471687678, 86475871128, 86479334775, 86482078601, 86484102590, 86485406725,
  86485990992, 86485855376, 86484999864, 86483424445, 86481129107, 86478113842, 86474378640, 86469923495, 86464748402, 86458853356,
  86452238353, 86444903392, 86436848473, 86428073597, 86418578766, 86408363985, 86397429259, 86385774595, 86373400002, 86360305490,
  86346491071, 86331956758, 86316702565, 86300728509, 86284034607, 86266620879, 86248487344, 86229634025, 86210060945, 86189768129,
  86168755602, 86147023392, 86124571527, 86101400036, 86077508950, 86052898300, 86027568119, 86001518441, 85974749300, 85947260731,
  85919052770, 85890125455, 85860478822, 85830112910, 85799027758, 85767223404, 85734699888, 85701457249, 85667495528, 85632814764,
  85597414997, 85561296267, 85524458614, 85486902076, 85448626693, 85409632504, 85369919546, 85329487856, 85288337470, 85246468424,
  85203880751, 85160574485, 85116549657, 85071806297, 85026344434, 84980164094, 84933265301, 84885648078, 84837312445, 84788258420,
  84738486018, 84687995251, 84636786128, 84584858655, 84532212835, 84478848667, 84424766146, 84369965262, 84314446003, 84258208351,
  84201252283, 84143577771, 84085184783, 84026073279, 83966243215, 83905694539, 83844427194, 83782441115, 83719736230, 83656312459,
  83592169713, 83527307896, 83461726901, 83395426613, 83328406905, 83260667639, 83192208667, 83123029828, 83053130947, 82982511835,
  82911172288, 82839112086, 82766330991, 82692828782, 82618605257, 82543660232, 82467993538, 82391605023, 82314494550, 82236662004,
  82158107278, 82078830283, 81998830941, 81918109191, 81836664984, 81754498285, 81671609072, 81587997335, 81503663076, 81418606309,
  81332827058, 81246325360, 81159101261, 81071154818, 80982486097, 80893095175, 80802982136, 80712147074, 80620590091, 80528311297,
  80435310809, 80341588753, 80247145260, 80151980468, 80056094522, 79959487572, 79862159775, 79764111291, 79665342286, 79565852930,
  79465643397, 79364713865, 79263064516, 79160695540, 79057607138, 78953799514, 78849272872, 78744027418, 78638063358, 78531380899,
  78423980246, 78315861604, 78207025183, 78097471191, 77987199834, 77876211315, 77764505836, 77652083594, 77538944783, 77425089595,
  77310518217, 77195230832, 77079227619, 76962508751, 76845074395, 76726924714, 76608059865, 76488479997, 76368185256, 76247175781,
  76125451703, 76003013145, 75879860220, 75755993033, 75631411678, 75506116241, 75380106796, 75253383405, 75125946120, 74997794982,
  74868930018, 74739351242, 74609058655, 74478052245, 74346331986, 74213897836, 74080749736, 73946887613, 73812311375, 73677020913,
  73541016100, 73404296790, 73266862817, 73128713996, 72989850119, 72850270957, 72709976258, 72568965747, 72427239124, 72284796063,
  72141636212, 71997759192, 71853164594, 71707851981, 71561820884, 71415070804, 71267601206, 71119411521, 70970501143, 70820869427,
  70670515689, 70519439201, 70367639193, 70215114847, 70061865298, 69907889630, 69753186871, 69597755992, 69441595905, 69284705456,
  69127083422, 68968728507, 68809639337, 68649814453, 68489252303, 68327951237, 68165909493, 68003125189, 67839596309, 67675320684,
  67510295969, 67344519609, 67177993727, 67010720491, 66842701950, 66673939989, 66504436541, 66334193502, 66163213451, 65991497607,
  65819047795, 65645865806, 65471953391, 65297312265, 65121944105, 64945850551, 64769033206, 64591493590, 64413233231, 64234253618,
  64054556205, 63874142406, 63693013598, 63511171071, 63328616127, 63145350028, 62961373999, 62776689225, 62591296803, 62405197841,
  62218393408, 62030884534, 61842672209, 61653757384, 61464140970, 61273823836, 61082806760, 60891090531, 60698675897, 60505563567,
  60311754205, 60117248436, 59922047517, 59726153221, 59529565912, 59332286027, 59134313841, 58935649587, 58736293570, 58536245931,
  58335506765, 58134076852, 57931956188, 57729144721, 57525642351, 57321448930, 57116564260, 56910988093, 56704720263, 56497760419,
  56290108158, 56081763023, 55872724642, 55662992449, 55452565823, 55241444228, 55029626927, 54817113566, 54603903433, 54389995605,
  54175389097, 53960082859, 53744075777, 53527366830, 53309954769, 53091838273, 52873015952, 52653486343, 52433248080, 52212299547,
  51990639048, 51768264807, 51545175230, 51321368509, 51096842349, 50871594782, 50645623654, 50418926541, 50191501237, 49963345089,
  49734455738, 49504830271, 49274465960, 49043359876, 48811508953, 48578910027, 48345559770, 48111454685, 47876591156, 47640965413,
  47404573526, 47167411413, 46929474776, 46690759317, 46451260348, 46210972969, 45969892063, 45728012275, 45485327998, 45241833363,
  44997522210, 44752388077, 44506424173, 44259623440, 44011978322, 43763480844, 43514122579, 43263894598, 43012787420, 42760790957,
  42507894441, 42254086374, 41999354338, 41743684926, 41487063588, 41229474428, 40970899959, 40711320740, 40450714927, 40189057609,
  39926319089, 39663104921, 39399423027, 39135260028, 38870596940, 38605441704, 38339791439, 38073736841, 37807103609, 37539972030,
  37272339091, 37004201740, 36735556881, 36466401377, 36196732045, 35926545660, 35655833046, 35384596791, 35112833527, 34840539836,
  34567712251, 34294347253, 34020435079, 33745978302, 33470973241, 33195416170, 32919303281, 32642624251, 32365381641, 32087571485,
  31809189729, 31530232264, 31250694915, 30970573438, 30689863518, 30408553840, 30126646877, 29844138091, 29561022863, 29277296493,
  28992954200, 28708078890, 28422738941, 28136753015, 27850130724, 27562851789, 27274910710, 26986317273, 26697050391, 26407104271,
  26116568029, 25825340473, 25533415422, 25240786600, 24947447569, 24653391774, 24358612538, 24063120158, 23766890471, 23469916356,
  23172190497, 22873723449, 22574489531, 22274480954, 21973708426, 21672145009, 21369839896, 21066746228, 20762835749, 20458099454,
  20152528065, 19846112086, 19538862627, 19230748777, 18921760254, 18611886518, 18301116688, 17989462076, 17676888668, 17363384607,
  17048937705, 16733569704, 16417251454, 16099917572, 15781608606, 15462298084, 15141948891, 14820586886, 14498151909, 14174679384,
  13850094916, 13524419706, 13197624962, 12869689861, 12540598493, 12210326585, 11878848660, 11546145821, 11212194433, 10876969996,
  10540448786, 10202598492, 9863415078, 9522843213, 9180851068, 8837405085, 8492469530, 8146006208, 7797975339, 7448333368,
  7097034870, 6744030506, 6389278830, 6032707978, 5674256152, 5313856323, 4951434969, 4586911401, 4220197194, 3851193786,
  3479795617, 3105871592, 2729280746, 2349860977, 1967422699, 1581743391, 1192551393, 799514927, 402213526, 0]

private def eVec130 : List Nat :=
[0, 3955196, 7906799, 11854772, 15799077, 19739674, 23676527, 27609597, 31538847, 35464239,
  39385735, 43303297, 47216889, 51126472, 55032009, 58933463, 62830797, 66723973, 70612954, 74497705,
  78378186, 82254363, 86126197, 89993653, 93856693, 97715282, 101569382, 105418957, 109263972, 113104389,
  116940174, 120771288, 124597698, 128419366, 132236258, 136048337, 139855567, 143657914, 147455341, 151247814,
  155035297, 158817754, 162595151, 166367453, 170134625, 173896631, 177653437, 181405008, 185151311, 188892309,
  192627969, 196358256, 200083137, 203802576, 207516540, 211224995, 214927906, 218625241, 222316965, 226003045,
  229683446, 233358136, 237027082, 240690249, 244347605, 247999117, 251644751, 255284475, 258918255, 262546060,
  266167856, 269783610, 273393292, 276996867, 280594303, 284185570, 287770633, 291349463, 294922025, 298488289,
  302048224, 305601796, 309148975, 312689730, 316224029, 319751840, 323273133, 326787876, 330296040, 333797592,
  337292501, 340780739, 344262273, 347737073, 351205109, 354666351, 358120768, 361568331, 365009009, 368442772,
  371869592, 375289437, 378702279, 382108088, 385506834, 388898489, 392283023, 395660407, 399030612, 402393610,
  405749371, 409097866, 412439068, 415772948, 419099477, 422418627, 425730370, 429034678, 432331523, 435620877,
  438902712, 442177001, 445443717, 448702830, 451954316, 455198145, 458434292, 461662728, 464883428, 468096363,
  471301509, 474498837, 477688322, 480869937, 484043656, 487209452, 490367300, 493517174, 496659048, 499792895,
  502918691, 506036410, 509146026, 512247514, 515340849, 518426006, 521502960, 524571686, 527632158, 530684354,
  533728247, 536763814, 539791030, 542809871, 545820312, 548822330, 551815902, 554801002, 557777608, 560745695,
  563705241, 566656222, 569598615, 572532397, 575457544, 578374034, 581281843, 584180950, 587071332, 589952966,
  592825830, 595689901, 598545158, 601391579, 604229141, 607057823, 609877603, 612688460, 615490372, 618283318,
  621067276, 623842226, 626608146, 629365016, 632112815, 634851521, 637581116, 640301578, 643012887, 645715022,
  648407964, 651091693, 653766188, 656431431, 659087401, 661734079, 664371445, 666999481, 669618167, 672227484,
  674827413, 677417935, 679999032, 682570685, 685132875, 687685585, 690228795, 692762488, 695286647, 697801252,
  700306286, 702801731, 705287571, 707763787, 710230362, 712687279, 715134521, 717572071, 719999912, 722418028,
  724826401, 727225016, 729613855, 731992903, 734362144, 736721561, 739071139, 741410861, 743740713, 746060678,
  748370741, 750670887, 752961100, 755241366, 757511669, 759771995, 762022330, 764262657, 766492963, 768713234,
  770923454, 773123611, 775313690, 777493677, 779663558, 781823320, 783972949, 786112432, 788241755, 790360905,
  792469869, 794568634, 796657188, 798735517, 800803609, 802861451, 804909032, 806946338, 808973358, 810990080,
  812996491, 814992581, 816978336, 818953747, 820918801, 822873487, 824817794, 826751711, 828675227, 830588331,
  832491013, 834383261, 836265065, 838136416, 839997302, 841847714, 843687641, 845517075, 847336004, 849144420,
  850942313, 852729673, 854506491, 856272759, 858028467, 859773605, 861508166, 863232141, 864945520, 866648297,
  868340461, 870022006, 871692923, 873353203, 875002840, 876641826, 878270152, 879887811, 881494797, 883091101,
  884676717, 886251638, 887815856, 889369365, 890912158, 892444229, 893965572, 895476179, 896976045, 898465164,
  899943529, 901411136, 902867977, 904314049, 905749344, 907173858, 908587586, 909990522, 911382662, 912764000,
  914134532, 915494252, 916843158, 918181243, 919508505, 920824938, 922130538, 923425302, 924709226, 925982306,
  927244538, 928495920, 929736446, 930966116, 932184924, 933392869, 934589946, 935776155, 936951491, 938115952,
  939269536, 940412241, 941544063, 942665002, 943775055, 944874221, 945962497, 947039882, 948106374, 949161972,
  950206675, 951240481, 952263390, 953275400, 954276511, 955266721, 956246031, 957214440, 958171948, 959118553,
  960054257, 960979058, 961892958, 962795956, 963688052, 964569248, 965439543, 966298938, 967147434, 967985032,
  968811732, 969627537, 970432447, 971226463, 972009587, 972781821, 973543166, 974293624, 975033196, 975761886,
  976479694, 977186624, 977882677, 978567857, 979242165, 979905604, 980558177, 981199887, 981830738, 982450731,
  983059872, 983658161, 984245605, 984822205, 985387965, 985942890, 986486984, 987020249, 987542691, 988054314,
  988555122, 989045120, 989524312, 989992702, 990450297, 990897100, 991333116, 991758352, 992172811, 992576500,
  992969424, 993351588, 993722998, 994083660, 994433580, 994772763, 995101217, 995418947, 995725959, 996022260,
  996307856, 996582755, 996846962, 997100485, 997343331, 997575507, 997797019, 998007876, 998208084, 998397652,
  998576586, 998744895, 998902585, 999049666, 999186145, 999312030, 999427330, 999532052, 999626206, 999709799,
  999782841, 999845339, 999897304, 999938743, 999969666, 999990082, 1000000000, 999999430, 999988380, 999966861,
  999934882, 999892452, 999839582, 999776282, 999702561, 999618429, 999523897, 999418976, 999303674, 999178003,
  999041974, 998895597, 998738882, 998571841, 998394485, 998206824, 998008871, 997800635, 997582128, 997353362,
  997114348, 996865098, 996605623, 996335936, 996056048, 995765971, 995465717, 995155299, 994834729, 994504018,
  994163180, 993812228, 993451173, 993080029, 992698808, 992307524, 991906190, 991494819, 991073423, 990642017,
  990200614, 989749228, 989287871, 988816559, 988335304, 987844122, 987343025, 986832029, 986311146, 985780393,
  985239782, 984689330, 984129050, 983558957, 982979066, 982389392, 981789950, 981180755, 980561823, 979933168,
  979294807, 978646754, 977989025, 977321637, 976644604, 975957942, 975261669, 974555799, 973840349, 973115335,
  972380773, 971636680, 970883073, 970119967, 969347380, 968565329, 967773829, 966972899, 966162555, 965342814,
  964513694, 963675211, 962827384, 961970229, 961103764, 960228007, 959342975, 958448686, 957545157, 956632408,
  955710455, 954779317, 953839012, 952889558, 951930973, 950963276, 949986485, 949000619, 948005695, 947001734,
  945988753, 944966771, 943935807, 942895880, 941847009, 940789213, 939722511, 938646922, 937562465, 936469160,
  935367025, 934256081, 933136347, 932007842, 930870586, 929724599, 928569899, 927406508, 926234444, 925053727,
  923864378, 922666417, 921459862, 920244736, 919021056, 917788844, 916548120, 915298904, 914041217, 912775078,
  911500508, 910217527, 908926157, 907626417, 906318328, 905001910, 903677185, 902344172, 901002894, 899653369,
  898295620, 896929666, 895555530, 894173231, 892782791, 891384231, 889977574, 888562839, 887140050, 885709228,
  884270396, 882823574, 881368787, 879906056, 878435403, 876956852, 875470426, 873976146, 872474038, 870964122,
  869446424, 867920966, 866387771, 864846864, 863298268, 861742006, 860178103, 858606582, 857027468, 855440785,
  853846557, 852244807, 850635561, 849018843, 847394678, 845763089, 844124101, 842477740, 840824030, 839162995,
  837494661, 835819052, 834136193, 832446109, 830748826, 829044368, 827332761, 825614029, 823888198, 822155293,
  820415340, 818668363, 816914387, 815153439, 813385543, 811610726, 809829011, 808040425, 806244994, 804442742,
  802633695, 800817878, 798995318, 797166039, 795330067, 793487428, 791638147, 789782249, 787919761, 786050707,
  784175113, 782293005, 780404408, 778509347, 776607848, 774699938, 772785640, 770864980, 768937985, 767004678,
  765065087, 763119236, 761167150, 759208855, 757244376, 755273739, 753296968, 751314090, 749325129, 747330110,
  745329059, 743322000, 741308960, 739289963, 737265034, 735234197, 733197479, 731154904, 729106497, 727052283,
  724992287, 722926533, 720855046, 718777851, 716694973, 714606437, 712512266, 710412486, 708307120, 706196194,
  704079732, 701957759, 699830298, 697697373, 695559010, 693415232, 691266064, 689111529, 686951651, 684786455,
  682615965, 680440204, 678259195, 676072964, 673881533, 671684927, 669483168, 667276281, 665064288, 662847214,
  660625081, 658397914, 656165750, 653928628, 651686586, 649439662, 647187894, 644931319, 642669974, 640403895,
  638133119, 635857683, 633577621, 631292970, 629003765, 626710040, 624411831, 622109173, 619802098, 617490643,
  615174839, 612854720, 610530320, 608201672, 605868808, 603531761, 601190563, 598845245, 596495840, 594142379,
  591784893, 589423413, 587057970, 584688595, 582315316, 579938166, 577557173, 575172366, 572783777, 570391432,
  567995362, 565595594, 563192158, 560785082, 558374393, 555960119, 553542288, 551120928, 548696065, 546267727,
  543835939, 541400730, 538962124, 536520148, 534074829, 531626191, 529174260, 526719062, 524260622, 521798964,
  519334114, 516866096, 514394934, 511920653, 509443276, 506962828, 504479331, 501992810, 499503288, 497010787,
  494515332, 492016943, 489515645, 487011459, 484504407, 481994512, 479481796, 476966279, 474447985, 471926933,
  469403146, 466876644, 464347449, 461815580, 459281059, 456743906, 454204141, 451661784, 449116855, 446569375,
  444019362, 441466836, 438911816, 436354322, 433794373, 431231987, 428667184, 426099981, 423530398, 420958452,
  418384162, 415807546, 413228622, 410647407, 408063919, 405478176, 402890195, 400299993, 397707587, 395112994,
  392516231, 389917315, 387316262, 384713089, 382107812, 379500447, 376891011, 374279518, 371665986, 369050429,
  366432864, 363813305, 361191768, 358568269, 355942822, 353315442, 350686145, 348054944, 345421855, 342786893,
  340150071, 337513249, 334876427, 332239605, 329602783, 326965961, 324329139, 321692317, 319055495, 316418673,
  313781851, 311145029, 308508207, 305871385, 303234563, 300597741, 297960919, 295324097, 292687275, 290050453,
  287413631, 284776809, 282139987, 279503165, 276866343, 274229521, 271592699, 268955877, 266319055, 263682233,
  261045411, 258408589, 255771767, 253134945, 250498123, 247861301, 245224479, 242587657, 239950835, 237314013,
  234677191, 232040369, 229403547, 226766725, 224129903, 221493081, 218856259, 216219437, 213582615, 210945793,
  208308971, 205672149, 203035327, 200398505, 197761683, 195124861, 192488039, 189851217, 187214395, 184577573,
  181940751, 179303929, 176667107, 174030285, 171393463, 168756641, 166119819, 163482997, 160846175, 158209353,
  155572531, 152935709, 150298887, 147662065, 145025243, 142388421, 139751599, 137114777, 134477955, 131841133,
  129204311, 126567489, 123930667, 121293845, 118657023, 116020201, 113383379, 110746557, 108109735, 105472913,
  102836091, 100199269, 97562447, 94925625, 92288803, 89651981, 87015159, 84378336, 81741513, 79104690,
  76467867, 73831044, 71194221, 68557398, 65920575, 63283752, 60646929, 58010106, 55373283, 52736460,
  50099637, 47462814, 44825991, 42189168, 39552345, 36915522, 34278699, 31641876, 29005053, 26368230,
  23731407, 21094584, 18457761, 15820938, 13184115, 10547292, 7910469, 5273646, 2636823, 0]

private def u130 : List Nat :=
[0, 352420783, 704122060, 1055103832, 1405366099, 1754908861, 2103732118, 2451835870, 2799220117, 3145884859,
  3491830096, 3837055829, 4181562057, 4525348780, 4868415998, 5210763711, 5552391919, 5893300622, 6233489820, 6572959513,
  6911709701, 7249740384, 7587051563, 7923643237, 8259515406, 8594668070, 8929101229, 9262814883, 9595809032, 9928083676,
  10259638815, 10590474449, 10920590578, 11249987202, 11578664321, 11906621935, 12233860044, 12560378648, 12886177746, 13211257339,
  13535617427, 13859258010, 14182179088, 14504380661, 14825862729, 15146625291, 15466668348, 15785991900, 16104595947, 16422480488,
  16739645524, 17056091055, 17371817080, 17686823600, 18001110615, 18314678124, 18627526128, 18939654626, 19251063619, 19561753107,
  19871723089, 20180973566, 20489504537, 20797316003, 21104407963, 21410780418, 21716433368, 22021366812, 22325580750, 22629075183,
  22931850110, 23233905532, 23535241448, 23835857859, 24135754764, 24434932164, 24733390058, 25031128447, 25328147330, 25624446708,
  25920026581, 26214886948, 26509027810, 26802449166, 27095151017, 27387133363, 27678396204, 27968939539, 28258763369, 28547867694,
  28836252514, 29123917829, 29410863639, 29697089944, 29982596744, 30267384039, 30551451829, 30834800114, 31117428894, 31399338170,
  31680527941, 31960998207, 32240748969, 32519780226, 32798091979, 33075684227, 33352556971, 33628710210, 33904143945, 34178858176,
  34452852902, 34726128124, 34998683842, 35270520055, 35541636764, 35812033969, 36081711670, 36350669867, 36618908560, 36886427749,
  37153227434, 37419307615, 37684668291, 37949309463, 38213231131, 38476433295, 38738915955, 39000679111, 39261722763, 39522046911,
  39781651555, 40040536694, 40298702329, 40556148460, 40812875087, 41068882209, 41324169827, 41578737940, 41832586549, 42085715653,
  42338125254, 42589815349, 42840785939, 43091037024, 43340568604, 43589380679, 43837473249, 44084846314, 44331499874, 44577433928,
  44822648477, 45067143520, 45310919057, 45553975089, 45796311615, 46037928635, 46278826149, 46519004157, 46758462658, 46997201653,
  47235221142, 47472521124, 47709101599, 47944962568, 48180104030, 48414525985, 48648228433, 48881211374, 49113474808, 49345018735,
  49575843154, 49805948066, 50035333471, 50263999368, 50491945758, 50719172640, 50945680015, 51171467882, 51396536242, 51620885094,
  51844514439, 52067424276, 52289614606, 52511085428, 52731836743, 52951868551, 53171180851, 53389773644, 53607646930, 53824800709,
  54041234981, 54256949746, 54471945005, 54686220757, 54899777003, 55112613743, 55324730977, 55536128705, 55746806927, 55956765644,
  56166004856, 56374524563, 56582324765, 56789405462, 56995766655, 57201408344, 57406330529, 57610533211, 57814016390, 58016780066,
  58218824239, 58420148909, 58620754077, 58820639743, 59019805908, 59218252571, 59415979733, 59612987394, 59809275554, 60004844214,
  60199693374, 60393823034, 60587233194, 60779923854, 60971895014, 61163146675, 61353678837, 61543491499, 61732584662, 61920958326,
  62108612491, 62295547158, 62481762325, 62667257993, 62852034161, 63036090830, 63219428000, 63402045670, 63583943841, 63765122512,
  63945581683, 64125321354, 64304341524, 64482642194, 64660223363, 64837085030, 65013227196, 65188649860, 65363353021, 65537336679,
  65710600834, 65883145486, 66054970634, 66226076277, 66396462415, 66566129047, 66735076173, 66903303793, 67070811906, 67237600511,
  67403669608, 67569019196, 67733649275, 67897559844, 68060750903, 68223222451, 68384974487, 68546007011, 68706320023, 68865913522,
  69024787507, 69182941978, 69340376934, 69497092375, 69653088301, 69808364711, 69962921604, 70116758980, 70269876839, 70422275181,
  70573954005, 70724913311, 70875153099, 71024673368, 71173474119, 71321555351, 71468917064, 71615559258, 71761481934, 71906685091,
  72051168729, 72194932849, 72337977450, 72480302533, 72621908099, 72762794147, 72902960678, 73042407693, 73181135192, 73319143176,
  73456431645, 73593000600, 73728850042, 73863979971, 73998390389, 74132081296, 74265052694, 74397304583, 74528836964, 74659649839,
  74789743209, 74919117075, 75047771438, 75175706300, 75302921662, 75429417525, 75555193891, 75680250761, 75804588137, 75928206020,
  76051104412, 76173283314, 76294742728, 76415482655, 76535503097, 76654804056, 76773385533, 76891247530, 77008390047, 77124813087,
  77240516651, 77355500740, 77469765355, 77583310497, 77696136167, 77808242367, 77919629097, 78030296357, 78140244148, 78249472471,
  78357981326, 78465770713, 78572840631, 78679191081, 78784822062, 78889733573, 78993925614, 79097398183, 79200151280, 79302184903,
  79403499051, 79504093722, 79603968915, 79703124627, 79801560857, 79899277602, 79996274860, 80092552629, 80188110906, 80282949689,
  80377068974, 80470468759, 80563149041, 80655109817, 80746351084, 80836872839, 80926675078, 81015757798, 81104120996, 81191764669,
  81278688813, 81364893425, 81450378502, 81535144041, 81619190038, 81702516490, 81785123394, 81867010747, 81948178546, 82028626789,
  82108355472, 82187364593, 82265654149, 82343224137, 82420074556, 82496205403, 82571616676, 82646308374, 82720280495, 82793533038,
  82866066001, 82937879383, 83008973184, 83079347403, 83149002039, 83217937093, 83286152564, 83353648453, 83420424761, 83486481489,
  83551818638, 83616436209, 83680334204, 83743512625, 83805971474, 83867710754, 83928730467, 83989030617, 84048611207, 84107472241,
  84165613723, 84223035656, 84279738046, 84335720897, 84390984214, 84445528003, 84499352269, 84552457018, 84604842256, 84656507989,
  84707454224, 84757680967, 84807188225, 84855976006, 84904044317, 84951393165, 84998022557, 85043932502, 85089123007, 85133594080,
  85177345729, 85220377963, 85262690789, 85304284215, 85345158250, 85385312901, 85424748177, 85463464085, 85501460633, 85538737829,
  85575295680, 85611134193, 85646253375, 85680653233, 85714333772, 85747294999, 85779536919, 85811059537, 85841862857, 85871946884,
  85901311620, 85929957067, 85957883228, 85985090103, 86011577692, 86037345994, 86062395007, 86086724728, 86110335152, 86133226274,
  86155398087, 86176850581, 86197583747, 86217597573, 86236892044, 86255467146, 86273322863, 86290459176, 86306876068, 86322573518,
  86337551507, 86351810014, 86365349017, 86378168494, 86390268423, 86401648782, 86412309548, 86422250699, 86431472212, 86439974065,
  86447756237, 86454818705, 86461161449, 86466784448, 86471687682, 86475871132, 86479334779, 86482078605, 86484102594, 86485406729,
  86485990996, 86485855380, 86484999868, 86483424449, 86481129111, 86478113846, 86474378644, 86469923499, 86464748406, 86458853360,
  86452238357, 86444903396, 86436848477, 86428073601, 86418578770, 86408363989, 86397429263, 86385774599, 86373400006, 86360305494,
  86346491075, 86331956762, 86316702569, 86300728513, 86284034611, 86266620883, 86248487348, 86229634029, 86210060949, 86189768133,
  86168755606, 86147023396, 86124571531, 86101400040, 86077508954, 86052898304, 86027568123, 86001518445, 85974749304, 85947260735,
  85919052774, 85890125459, 85860478826, 85830112914, 85799027762, 85767223408, 85734699892, 85701457253, 85667495532, 85632814768,
  85597415001, 85561296271, 85524458618, 85486902080, 85448626697, 85409632508, 85369919550, 85329487860, 85288337474, 85246468428,
  85203880755, 85160574489, 85116549661, 85071806301, 85026344438, 84980164098, 84933265305, 84885648082, 84837312449, 84788258424,
  84738486022, 84687995255, 84636786132, 84584858659, 84532212839, 84478848671, 84424766150, 84369965266, 84314446007, 84258208355,
  84201252287, 84143577775, 84085184787, 84026073283, 83966243219, 83905694543, 83844427198, 83782441119, 83719736234, 83656312463,
  83592169717, 83527307900, 83461726905, 83395426617, 83328406909, 83260667643, 83192208671, 83123029832, 83053130951, 82982511839,
  82911172292, 82839112090, 82766330995, 82692828786, 82618605261, 82543660236, 82467993542, 82391605027, 82314494554, 82236662008,
  82158107282, 82078830287, 81998830945, 81918109195, 81836664988, 81754498289, 81671609076, 81587997339, 81503663080, 81418606313,
  81332827062, 81246325364, 81159101265, 81071154822, 80982486101, 80893095179, 80802982140, 80712147078, 80620590095, 80528311301,
  80435310813, 80341588757, 80247145264, 80151980472, 80056094526, 79959487576, 79862159779, 79764111295, 79665342290, 79565852934,
  79465643401, 79364713869, 79263064520, 79160695544, 79057607142, 78953799518, 78849272876, 78744027422, 78638063362, 78531380903,
  78423980250, 78315861608, 78207025187, 78097471195, 77987199838, 77876211319, 77764505840, 77652083598, 77538944787, 77425089599,
  77310518221, 77195230836, 77079227623, 76962508755, 76845074399, 76726924718, 76608059869, 76488480001, 76368185260, 76247175785,
  76125451707, 76003013149, 75879860224, 75755993037, 75631411682, 75506116245, 75380106800, 75253383409, 75125946124, 74997794986,
  74868930022, 74739351246, 74609058659, 74478052249, 74346331990, 74213897840, 74080749740, 73946887617, 73812311378, 73677020916,
  73541016103, 73404296793, 73266862820, 73128713999, 72989850122, 72850270960, 72709976261, 72568965750, 72427239127, 72284796066,
  72141636215, 71997759195, 71853164597, 71707851984, 71561820887, 71415070807, 71267601209, 71119411524, 70970501146, 70820869430,
  70670515692, 70519439204, 70367639196, 70215114850, 70061865301, 69907889633, 69753186874, 69597755995, 69441595908, 69284705459,
  69127083425, 68968728510, 68809639340, 68649814456, 68489252306, 68327951240, 68165909496, 68003125192, 67839596312, 67675320687,
  67510295972, 67344519612, 67177993730, 67010720494, 66842701953, 66673939992, 66504436544, 66334193505, 66163213454, 65991497610,
  65819047798, 65645865809, 65471953394, 65297312268, 65121944108, 64945850554, 64769033209, 64591493593, 64413233234, 64234253621,
  64054556208, 63874142409, 63693013601, 63511171074, 63328616130, 63145350031, 62961374002, 62776689228, 62591296806, 62405197844,
  62218393411, 62030884537, 61842672212, 61653757387, 61464140973, 61273823839, 61082806763, 60891090534, 60698675900, 60505563570,
  60311754208, 60117248439, 59922047520, 59726153224, 59529565915, 59332286030, 59134313844, 58935649590, 58736293573, 58536245934,
  58335506768, 58134076855, 57931956191, 57729144724, 57525642354, 57321448933, 57116564263, 56910988096, 56704720266, 56497760422,
  56290108161, 56081763026, 55872724645, 55662992452, 55452565826, 55241444231, 55029626930, 54817113569, 54603903435, 54389995607,
  54175389099, 53960082861, 53744075779, 53527366832, 53309954771, 53091838275, 52873015954, 52653486345, 52433248082, 52212299549,
  51990639050, 51768264809, 51545175232, 51321368511, 51096842351, 50871594784, 50645623656, 50418926543, 50191501239, 49963345091,
  49734455740, 49504830273, 49274465962, 49043359878, 48811508955, 48578910029, 48345559772, 48111454687, 47876591158, 47640965415,
  47404573528, 47167411415, 46929474778, 46690759319, 46451260350, 46210972971, 45969892065, 45728012277, 45485328000, 45241833365,
  44997522212, 44752388079, 44506424175, 44259623442, 44011978324, 43763480846, 43514122581, 43263894600, 43012787422, 42760790959,
  42507894443, 42254086376, 41999354340, 41743684928, 41487063590, 41229474430, 40970899961, 40711320742, 40450714929, 40189057611,
  39926319091, 39663104923, 39399423029, 39135260030, 38870596942, 38605441706, 38339791441, 38073736843, 37807103611, 37539972032,
  37272339093, 37004201742, 36735556883, 36466401379, 36196732047, 35926545662, 35655833048, 35384596793, 35112833529, 34840539838,
  34567712253, 34294347255, 34020435081, 33745978304, 33470973243, 33195416172, 32919303283, 32642624253, 32365381643, 32087571487,
  31809189731, 31530232266, 31250694917, 30970573440, 30689863520, 30408553841, 30126646878, 29844138092, 29561022864, 29277296494,
  28992954201, 28708078891, 28422738942, 28136753016, 27850130725, 27562851790, 27274910711, 26986317274, 26697050392, 26407104272,
  26116568030, 25825340474, 25533415423, 25240786601, 24947447570, 24653391775, 24358612539, 24063120159, 23766890472, 23469916357,
  23172190498, 22873723450, 22574489532, 22274480955, 21973708427, 21672145010, 21369839897, 21066746229, 20762835750, 20458099455,
  20152528066, 19846112087, 19538862628, 19230748778, 18921760255, 18611886519, 18301116689, 17989462077, 17676888669, 17363384608,
  17048937706, 16733569705, 16417251455, 16099917573, 15781608607, 15462298085, 15141948892, 14820586887, 14498151910, 14174679385,
  13850094917, 13524419707, 13197624963, 12869689862, 12540598494, 12210326586, 11878848661, 11546145822, 11212194434, 10876969997,
  10540448787, 10202598493, 9863415079, 9522843214, 9180851069, 8837405086, 8492469531, 8146006209, 7797975340, 7448333369,
  7097034871, 6744030507, 6389278831, 6032707979, 5674256153, 5313856324, 4951434970, 4586911402, 4220197195, 3851193787,
  3479795618, 3105871593, 2729280747, 2349860978, 1967422700, 1581743392, 1192551394, 799514928, 402213527, 0]

private def c169_out : List Nat :=
[0, 342308948, 683958224, 1024947474, 1365276347, 1704944492, 2043951561, 2382297209, 2719981092, 3057002869,
  3393362199, 3729058745, 4064092172, 4398462146, 4732168335, 5065210409, 5397588041, 5729300905, 6060348677, 6390731035,
  6720447658, 7049498229, 7377882431, 7705599950, 8032650474, 8359033691, 8684749293, 9009796973, 9334176425, 9657887347,
  9980929436, 10303302393, 10625005919, 10946039718, 11266403496, 11586096960, 11905119819, 12223471783, 12541152565, 12858161879,
  13174499441, 13490164968, 13805158179, 14119478795, 14433126539, 14746101135, 15058402308, 15370029786, 15680983297, 15991262572,
  16300867344, 16609797346, 16918052313, 17225631983, 17532536093, 17838764384, 18144316598, 18449192477, 18753391766, 19056914211,
  19359759560, 19661927561, 19963417966, 20264230526, 20564364995, 20863821128, 21162598681, 21460697412, 21758117081, 22054857448,
  22350918276, 22646299327, 22941000367, 23235021163, 23528361481, 23821021091, 24112999764, 24404297271, 24694913386, 24984847883,
  25274100537, 25562671126, 25850559429, 26137765225, 26424288295, 26710128422, 26995285389, 27279758981, 27563548985, 27846655188,
  28129077378, 28410815346, 28691868883, 28972237781, 29251921834, 29530920837, 29809234586, 30086862878, 30363805512, 30640062287,
  30915633004, 31190517465, 31464715474, 31738226835, 32011051353, 32283188835, 32554639089, 32825401924, 33095477150, 33364864578,
  33633564020, 33901575290, 34168898202, 34435532572, 34701478217, 34966734954, 35231302603, 35495180983, 35758369915, 36020869222,
  36282678726, 36543798252, 36804227624, 37063966669, 37323015215, 37581373089, 37839040121, 38096016142, 38352300982, 38607894474,
  38862796451, 39117006748, 39370525200, 39623351643, 39875485914, 40126927852, 40377677296, 40627734086, 40877098063, 41125769069,
  41373746947, 41621031541, 41867622696, 42113520257, 42358724071, 42603233986, 42847049851, 43090171514, 43332598827, 43574331640,
  43815369805, 44055713176, 44295361606, 44534314950, 44772573064, 45010135804, 45247003027, 45483174592, 45718650358, 45953430184,
  46187513931, 46420901461, 46653592636, 46885587320, 47116885376, 47347486669, 47577391065, 47806598430, 48035108632, 48262921538,
  48490037018, 48716454941, 48942175177, 49167197597, 49391522073, 49615148478, 49838076685, 50060306569, 50281838004, 50502670866,
  50722805031, 50942240376, 51160976779, 51379014119, 51596352274, 51812991125, 52028930552, 52244170437, 52458710661, 52672551107,
  52885691659, 53098132200, 53309872616, 53520912791, 53731252612, 53940891965, 54149830738, 54358068818, 54565606094, 54772442456,
  54978577793, 55184011996, 55388744956, 55592776565, 55796106715, 55998735300, 56200662212, 56401887347, 56602410598, 56802231862,
  57001351034, 57199768012, 57397482692, 57594494972, 57790804751, 57986411928, 58181316402, 58375518073, 58569016843, 58761812612,
  58953905283, 59145294758, 59335980940, 59525963732, 59715243039, 59903818766, 60091690818, 60278859100, 60465323520, 60651083984,
  60836140400, 61020492675, 61204140719, 61387084441, 61569323750, 61750858557, 61931688772, 62111814307, 62291235074, 62469950985,
  62647961954, 62825267893, 63001868717, 63177764341, 63352954679, 63527439647, 63701219162, 63874293140, 64046661498, 64218324155,
  64389281028, 64559532036, 64729077099, 64897916136, 65066049068, 65233475816, 65400196301, 65566210445, 65731518170, 65896119400,
  66060014057, 66223202066, 66385683351, 66547457837, 66708525449, 66868886113, 67028539756, 67187486304, 67345725685, 67503257826,
  67660082656, 67816200104, 67971610098, 68126312569, 68280307446, 68433594660, 68586174143, 68738045825, 68889209639, 69039665517,
  69189413392, 69338453196, 69486784864, 69634408329, 69781323526, 69927530390, 70073028856, 70217818860, 70361900337, 70505273224,
  70647937457, 70789892973, 70931139710, 71071677605, 71211506597, 71350626623, 71489037622, 71626739533, 71763732295, 71900015847,
  72035590129, 72170455081, 72304610642, 72438056753, 72570793355, 72702820388, 72834137793, 72964745512, 73094643485, 73223831655,
  73352309963, 73480078351, 73607136761, 73733485136, 73859123419, 73984051552, 74108269479, 74231777142, 74354574486, 74476661454,
  74598037990, 74718704038, 74838659543, 74957904450, 75076438704, 75194262250, 75311375033, 75427776999, 75543468094, 75658448265,
  75772717458, 75886275620, 75999122698, 76111258640, 76222683393, 76333396906, 76443399127, 76552690005, 76661269489, 76769137528,
  76876294072, 76982739071, 77088472476, 77193494238, 77297804308, 77401402637, 77504289178, 77606463883, 77707926705, 77808677597,
  77908716513, 78008043407, 78106658233, 78204560947, 78301751503, 78398229858, 78493995968, 78589049789, 78683391279, 78777020395,
  78869937095, 78962141338, 79053633083, 79144412289, 79234478916, 79323832925, 79412474276, 79500402930, 79587618850, 79674121997,
  79759912334, 79844989824, 79929354431, 80013006119, 80095944852, 80178170596, 80259683315, 80340482976, 80420569544, 80499942986,
  80578603270, 80656550362, 80733784231, 80810304845, 80886112172, 80961206181, 81035586842, 81109254124, 81182207998, 81254448433,
  81325975400, 81396788870, 81466888814, 81536275204, 81604948011, 81672907207, 81740152764, 81806684654, 81872502849, 81937607322,
  82001998045, 82065674990, 82128638131, 82190887439, 82252422888, 82313244449, 82373352095, 82432745799, 82491425532, 82549391266,
  82606642973, 82663180624, 82719004189, 82774113640, 82828508946, 82882190077, 82935157002, 82987409689, 83038948106, 83089772220,
  83139881996, 83189277400, 83237958396, 83285924947, 83333177015, 83379714561, 83425537544, 83470645924, 83515039658, 83558718704,
  83601683019, 83643932560, 83685467283, 83726287144, 83766392098, 83805782101, 83844457109, 83882417077, 83919661961, 83956191717,
  83992006302, 84027105672, 84061489784, 84095158595, 84128112063, 84160350147, 84191872806, 84222680000, 84252771690, 84282147837,
  84310808403, 84338753352, 84365982647, 84392496254, 84418294138, 84443376267, 84467742609, 84491393132, 84514327807, 84536546605,
  84558049499, 84578836463, 84598907471, 84618262500, 84636901526, 84654824529, 84672031488, 84688522384, 84704297200, 84719355920,
  84733698529, 84747325013, 84760235360, 84772429559, 84783907601, 84794669477, 84804715180, 84814044704, 84822658045, 84830555199,
  84837736164, 84844200939, 84849949523, 84854981918, 84859298126, 84862898150, 84865781994, 84867949664, 84869401165, 84870136504,
  84870155689, 84869458728, 84868045630, 84865916405, 84863071063, 84859509616, 84855232075, 84850238451, 84844528758, 84838103007,
  84830961212, 84823103385, 84814529539, 84805239688, 84795233844, 84784512021, 84773074231, 84760920486, 84748050798, 84734465178,
  84720163638, 84705146187, 84689412834, 84672963588, 84655798456, 84637917444, 84619320557, 84600007799, 84579979171, 84559234674,
  84537774307, 84515598066, 84492705945, 84469097937, 84444774032, 84419734218, 84393978479, 84367506797, 84340319151, 84312415517,
  84283795867, 84254460169, 84224408388, 84193640484, 84162156414, 84129956129, 84097039577, 84063406698, 84029057430, 83993991702,
  83958209440, 83921710561, 83884494977, 83846562592, 83807913303, 83768546999, 83728463560, 83687662857, 83646144751, 83603909094,
  83560955725, 83517284473, 83472895153, 83427787567, 83381961529, 83335416869, 83288153428, 83240171061, 83191469635, 83142049027,
  83091909133, 83041049854, 82989471105, 82937172810, 82884154905, 82830417336, 82775960059, 82720783041, 82664886258, 82608269695,
  82550933346, 82492877214, 82434101311, 82374605657, 82314390281, 82253455217, 82191800509, 82129426207, 82066332368, 82002519056,
  81937986341, 81872734299, 81806763012, 81740072568, 81672663060, 81604534585, 81535687247, 81466121153, 81395836414, 81324833145,
  81253111466, 81180671499, 81107513370, 81033637207, 80959043146, 80883731333, 80807701913, 80730955035, 80653490847, 80575309499,
  80496411141, 80416795924, 80336463997, 80255415514, 80173650627, 80091169488, 80007972247, 79924059053, 79839430051, 79754085385,
  79668025198, 79581249628, 79493758811, 79405552880, 79316631964, 79226996189, 79136645675, 79045580539, 78953800893, 78861306846,
  78768098503, 78674175962, 78579539315, 78484188646, 78388124034, 78291345550, 78193853258, 78095647213, 77996727463, 77897094045,
  77796746989, 77695686315, 77593912032, 77491424140, 77388222628, 77284307476, 77179678650, 77074336103, 76968279778, 76861509602,
  76754025490, 76645827342, 76536915045, 76427288469, 76316947469, 76205891882, 76094121530, 75981636216, 75868435725, 75754519822,
  75639888253, 75524540742, 75408476992, 75291696684, 75174199474, 75055984996, 74937052859, 74817402643, 74697033903, 74575946162,
  74454138915, 74331611625, 74208363720, 74084394595, 73959703607, 73834290076, 73708153281, 73581292459, 73453706800, 73325395446,
  73196357490, 73066591969, 72936097862, 72804874087, 72672919494, 72540232860, 72406812885, 72272658181, 72137767265, 72002138549,
  71865770323, 71728660742, 71590807794, 71452213064, 71312878173, 71172804654, 71031993919, 70890447417, 70748166574, 70605153342,
  70461408630, 70316933819, 70171730261, 70025799284, 69879142190, 69731760253, 69583654722, 69434826819, 69285277705, 69135008548,
  68984020491, 68832314650, 68679892112, 68526753938, 68372901125, 68218334679, 68063055579, 67907064775, 67750363189, 67592951677,
  67434831106, 67276002312, 67116466104, 66956223262, 66795274535, 66633620644, 66471262279, 66308200060, 66144434618, 65979966552,
  65814796432, 65648924796, 65482352150, 65315079488, 65147108203, 64978438607, 64809071066, 64639005824, 64468243092, 64296783137,
  64124626100, 63951772086, 63778221727, 63603975054, 63429032059, 63253392698, 63077056889, 62900024512, 62722295408, 62543869480,
  62364746489, 62184926154, 62004408153, 61823192228, 61641277972, 61458664933, 61275352726, 61091340807, 60906628929, 60721216567,
  60535103032, 60348287587, 60160769445, 59972547765, 59783621779, 59593990539, 59403653043, 59212608232, 59020854989, 58828392270,
  58635218837, 58441333389, 58246734559, 58051421119, 57855391674, 57658644451, 57461177928, 57262990435, 57064080091, 56864445181,
  56664083644, 56462993639, 56261172898, 56058619290, 55855330527, 55651304212, 55446537867, 55241028886, 55034774526, 54827771951,
  54620018199, 54411510183, 54202244692, 53992218344, 53781427753, 53569869226, 53357538902, 53144432746, 52930546534, 52715875842,
  52500416037, 52284162255, 52067109392, 51849252082, 51630584746, 51411101413, 51190795781, 50969661189, 50747690581, 50524876464,
  50301210867, 50076685283, 49851290631, 49625017107, 49397854131, 49169790227, 48940812866, 48710908274, 48480061153, 48248254332,
  48015468253, 47781679645, 47547501496, 47312993645, 47078183337, 46842976152, 46607370287, 46371359653, 46134946676, 45898129496,
  45660906232, 45423274985, 45185229446, 44946772067, 44707900888, 44468613926, 44228909180, 43988780105, 43748220070, 43507236119,
  43265835378, 43023997235, 42781714832, 42539004717, 42295859997, 42052283212, 41808296052, 41563862741, 41318976135, 41073638726,
  40827857941, 40581621575, 40334927198, 40087772342, 39840154529, 39592071239, 39343525026, 39094513342, 38845028433, 38595067643,
  38344633560, 38093723495, 37842345369, 37590485799, 37338125799, 37085273307, 36831925440, 36578172890, 36323841354, 36069011116,
  35813679160, 35557842430, 35301497829, 35044642215, 34787272403, 34529385164, 34270971319, 34012033452, 33752568192, 33492572119,
  33232041761, 32970973595, 32709357856, 32447197112, 32184487678, 31921225825, 31657407741, 31393023099, 31128074455, 30862557841,
  30596469196, 30329804408, 30062559297, 29794729616, 29526311044, 29257292261, 28987675736, 28717456926, 28446631208, 28175193876,
  27903140143, 27630552910, 27357500550, 27083801718, 26809466022, 26534473176, 26258817674, 25982509297, 25705526951, 25427864836,
  25149612062, 24870667430, 24591024752, 24310677745, 24029619964, 23747844846, 23465345705, 23182132832, 22898182055, 22613486245,
  22328038077, 22041848097, 21754890616, 21467157834, 21178660449, 20889371514, 20599340212, 20308519672, 20016881629, 19724417065,
  19431116691, 19136970999, 18841991086, 18546146027, 18249425528, 17951819035, 17653315652, 17353926676, 17053618077, 16752377983,
  16450194189, 16147088419, 15843031504, 15537958043, 15231908564, 14924856574, 14616764936, 14307659487, 13997480042, 13686262001,
  13373930942, 13060508039, 12745964472, 12430279386, 12113436840, 11795412526, 11476180931, 11155723119, 10834015415, 10511033276,
  10186752932, 9861142022, 9534196457, 9205860849, 8876103308, 8544890210, 8212185749, 7877951653, 7542148057, 7204731313,
  6865655893, 6524872345, 6182339097, 5837984146, 5491745534, 5143556055, 4793341981, 4441022388, 4086508573, 3729701651,
  3370495670, 3008759059, 2644350255, 2277106388, 1906836850, 1533317687, 1156275091, 775373701, 390185889, 0]

private def c170_m0 : List Nat :=
[0, 299681563, 598758088, 897229511, 1195095767, 1492356791, 1789012520, 2085062889, 2380507833, 2675347290,
  2969581195, 3263209485, 3556232096, 3848648965, 4140460029, 4431665226, 4722264492, 5012257765, 5301644982, 5590426082,
  5878601002, 6166169680, 6453132054, 6739488063, 7025237645, 7310380739, 7594917284, 7878847219, 8162170483, 8444887015,
  8726996755, 9008499643, 9289395618, 9569684621, 9849366592, 10128441471, 10406909199, 10684769717, 10962022966, 11238668886,
  11514707419, 11790138507, 12064962091, 12339178113, 12612786515, 12885787240, 13158180229, 13429965426, 13701142773, 13971712213,
  14241673689, 14511027145, 14779772524, 15047909770, 15315438827, 15582359639, 15848672150, 16114376305, 16379472048, 16643959324,
  16907838079, 17171108258, 17433769806, 17695822669, 17957266794, 18218102126, 18478328611, 18737946197, 18996954830, 19255354457,
  19513145025, 19770326481, 20026898774, 20282861851, 20538215660, 20792960149, 21047095267, 21300620963, 21553537185, 21805843883,
  22057541006, 22308628504, 22559106326, 22808974423, 23058232745, 23306881242, 23554919865, 23802348565, 24049167293, 24295376001,
  24540974640, 24785963162, 25030341519, 25274109664, 25517267549, 25759815127, 26001752351, 26243079174, 26483795549, 26723901430,
  26963396771, 27202281527, 27440555651, 27678219098, 27915271824, 28151713783, 28387544930, 28622765221, 28857374612, 29091373058,
  29324760516, 29557536942, 29789702293, 30021256525, 30252199596, 30482531463, 30712252083, 30941361414, 31169859414, 31397746041,
  31625021254, 31851685011, 32077737270, 32303177991, 32528007133, 32752224655, 32975830516, 33198824677, 33421207097, 33642977736,
  33864136554, 34084683512, 34304618571, 34523941691, 34742652833, 34960751958, 35178239027, 35395114002, 35611376844, 35827027515,
  36042065976, 36256492190, 36470306118, 36683507723, 36896096967, 37108073812, 37319438221, 37530190157, 37740329582, 37949856459,
  38158770752, 38367072424, 38574761437, 38781837756, 38988301344, 39194152165, 39399390182, 39604015360, 39808027662, 40011427053,
  40214213498, 40416386961, 40617947406, 40818894799, 41019229104, 41218950287, 41418058312, 41616553146, 41814434754, 42011703101,
  42208358154, 42404399879, 42599828242, 42794643209, 42988844748, 43182432825, 43375407407, 43567768461, 43759515955, 43950649857,
  44141170134, 44331076755, 44520369687, 44709048899, 44897114360, 45084566039, 45271403905, 45457627928, 45643238077, 45828234322,
  46012616633, 46196384981, 46379539336, 46562079669, 46744005951, 46925318154, 47106016250, 47286100210, 47465570007, 47644425613,
  47822667002, 48000294146, 48177307019, 48353705594, 48529489846, 48704659749, 48879215277, 49053156406, 49226483110, 49399195366,
  49571293149, 49742776436, 49913645203, 50083899427, 50253539085, 50422564155, 50590974614, 50758770441, 50925951615, 51092518114,
  51258469918, 51423807006, 51588529359, 51752636956, 51916129778, 52079007807, 52241271023, 52402919409, 52563952946, 52724371617,
  52884175405, 53043364292, 53201938263, 53359897301, 53517241390, 53673970515, 53830084661, 53985583814, 54140467958, 54294737080,
  54448391166, 54601430203, 54753854178, 54905663078, 55056856891, 55207435605, 55357399209, 55506747690, 55655481039, 55803599244,
  55951102295, 56097990182, 56244262895, 56389920425, 56534962762, 56679389898, 56823201825, 56966398533, 57108980015, 57250946264,
  57392297271, 57533033030, 57673153533, 57812658773, 57951548744, 58089823440, 58227482854, 58364526981, 58500955814, 58636769348,
  58771967578, 58906550498, 59040518103, 59173870387, 59306607346, 59438728975, 59570235269, 59701126223, 59831401832, 59961062092,
  60090106998, 60218536545, 60346350728, 60473549543, 60600132985, 60726101048, 60851453728, 60976191019, 61100312916, 61223819414,
  61346710506, 61468986187, 61590646450, 61711691289, 61832120696, 61951934665, 62071133187, 62189716255, 62307683860, 62425035992,
  62541772643, 62657893802, 62773399458, 62888289599, 63002564213, 63116223288, 63229266810, 63341694765, 63453507139, 63564703918,
  63675285087, 63785250631, 63894600534, 64003334782, 64111453359, 64218956250, 64325843439, 64432114911, 64537770651, 64642810643,
  64747234873, 64851043325, 64954235985, 65056812839, 65158773873, 65260119073, 65360848426, 65460961919, 65560459539, 65659341275,
  65757607115, 65855257048, 65952291064, 66048709153, 66144511306, 66239697514, 66334267769, 66428222064, 66521560392, 66614282748,
  66706389126, 66797879522, 66888753932, 66979012353, 67068654783, 67157681221, 67246091666, 67333886119, 67421064581, 67507627054,
  67593573540, 67678904044, 67763618570, 67847717124, 67931199712, 68014066341, 68096317020, 68177951757, 68258970563, 68339373448,
  68419160425, 68498331506, 68576886705, 68654826036, 68732149515, 68808857158, 68884948982, 68960425006, 69035285249, 69109529730,
  69183158471, 69256171493, 69328568819, 69400350472, 69471516477, 69542066858, 69612001642, 69681320855, 69750024525, 69818112680,
  69885585349, 69952442562, 70018684350, 70084310744, 70149321776, 70213717479, 70277497887, 70340663033, 70403212953, 70465147682,
  70526467256, 70587171713, 70647261089, 70706735422, 70765594751, 70823839115, 70881468553, 70938483105, 70994882811, 71050667712,
  71105837849, 71160393263, 71214333996, 71267660089, 71320371585, 71372468525, 71423950952, 71474818908, 71525072436, 71574711578,
  71623736376, 71672146873, 71719943111, 71767125132, 71813692978, 71859646690, 71904986310, 71949711878, 71993823435, 72037321021,
  72080204675, 72122474436, 72164130343, 72205172433, 72245600742, 72285415307, 72324616163, 72363203344, 72401176883, 72438536812,
  72475283162, 72511415963, 72546935243, 72581841029, 72616133346, 72649812219, 72682877670, 72715329720, 72747168387, 72778393689,
  72809005641, 72839004255, 72868389543, 72897161513, 72925320171, 72952865521, 72979797564, 73006116298, 73031821719, 73056913820,
  73081392589, 73105258013, 73128510075, 73151148754, 73173174026, 73194585862, 73215384230, 73235569094, 73255140413, 73274098141,
  73292442227, 73310172616, 73327289247, 73343792054, 73359680965, 73374955901, 73389616777, 73403663501, 73417095974, 73429914090,
  73442117733, 73453706779, 73464681095, 73475040556, 73484785048, 73493914467, 73502428722, 73510327729, 73517611414, 73524279711,
  73530332561, 73535769914, 73540591728, 73544797968, 73548388607, 73551363625, 73553723009, 73555466754, 73556594860, 73557107336,
  73557004195, 73556285459, 73554951154, 73553001314, 73550435977, 73547255188, 73543458997, 73539047461, 73534020642, 73528378608,
  73522121431, 73515249189, 73507761964, 73499659843, 73490942917, 73481611282, 73471665038, 73461104288, 73449929141, 73438139708,
  73425736104, 73412718447, 73399086860, 73384841469, 73369982402, 73354509792, 73338423773, 73321724482, 73304412059, 73286486648,
  73267948395, 73248797446, 73229033950, 73208658058, 73187669923, 73166069700, 73143857545, 73121033615, 73097598068, 73073551065,
  73048892766, 73023623333, 72997742929, 72971251717, 72944149860, 72916437522, 72888114866, 72859182057, 72829639259, 72799486635,
  72768724349, 72737352563, 72705371440, 72672781141, 72639581826, 72605773655, 72571356786, 72536331376, 72500697580, 72464455552,
  72427605444, 72390147405, 72352081584, 72313408129, 72274127193, 72234238924, 72193743468, 72152640968, 72110931563, 72068615388,
  72025692576, 71982163254, 71938027549, 71893285583, 71847937475, 71801983337, 71755423277, 71708257399, 71660485800, 71612108572,
  71563125803, 71513537574, 71463343960, 71412545031, 71361140850, 71309131474, 71256516953, 71203297330, 71149472643, 71095042924,
  71040008196, 70984368475, 70928123768, 70871274074, 70813819385, 70755759682, 70697094939, 70637825119, 70577950176, 70517470055,
  70456384691, 70394694007, 70332397917, 70269496324, 70205989121, 70141876187, 70077157390, 70011832586, 69945901618, 69879364317,
  69812220498, 69744469965, 69676112506, 69607147895, 69537575890, 69467396235, 69396608657, 69325212866, 69253208555, 69180595400,
  69107373058, 69033541166, 68959099343, 68884047187, 68808384276, 68732110165, 68655224386, 68577726449, 68499615838, 68420892012,
  68341554403, 68261602415, 68181035422, 68099852769, 68018053769, 67935637701, 67852603809, 67768951299, 67684679339, 67599787054,
  67514273526, 67428137788, 67341378825, 67253995567, 67165986886, 67077351590, 66988088419, 66898196036, 66807673020, 66716517855,
  66624728917, 66532304449, 66439245908, 66345554733, 66251232706, 66156281758, 66060703254, 65964498541, 65867668921, 65770215704,
  65672140180, 65573443621, 65474127280, 65374192366, 65273640095, 65172471664, 65070688252, 64968291020, 64865281081, 64761659505,
  64657427396, 64552585894, 64447136010, 64341078710, 64234415051, 64127146044, 64019272707, 63910796182, 63801717392, 63692037213,
  63581756532, 63470876272, 63359397281, 63247320387, 63134646397, 63021376101, 62907510269, 62793049680, 62677995095, 62562347225,
  62446106760, 62329274402, 62211850832, 62093836775, 61975232873, 61856039651, 61736257679, 61615887507, 61494930213, 61373385846,
  61251254926, 61128537951, 61005235400, 60881347730, 60756875376, 60631818754, 60506178256, 60379954219, 60253146994, 60125756909,
  59997784269, 59869229359, 59740092441, 59610373716, 59480073402, 59349191692, 59217728756, 59085684741, 58953059733, 58819853832,
  58686067114, 58551699630, 58416751408, 58281222450, 58145112733, 58008422210, 57871150766, 57733298303, 57594864696, 57455849792,
  57316253414, 57176075356, 57035315902, 56893975735, 56752054469, 56609551776, 56466467210, 56322800296, 56178550619, 56033717643,
  55888300800, 55742300050, 55595714758, 55448544257, 55300787846, 55152444790, 55003514321, 54853995634, 54703887992, 54553190519,
  54401902301, 54250022388, 54097549897, 53944483799, 53790823025, 53636566575, 53481713298, 53326262337, 53170212565, 53013562696,
  52856311398, 52698457293, 52539998954, 52380935028, 52221263988, 52060984256, 51900094200, 51738592135, 51576476452, 51413745350,
  51250396970, 51086429393, 50921840837, 50756629360, 50590792646, 50424328632, 50257235111, 50089509671, 49921150064, 49752153704,
  49582518227, 49412240845, 49241318912, 49069749627, 48897530083, 48724657296, 48551128158, 48376939428, 48202087772, 48026569738,
  47850381750, 47673520111, 47495980957, 47317760423, 47138854340, 46959258377, 46778968030, 46597978610, 46416285232, 46233882804,
  46050766008, 45866929290, 45682366836, 45497072623, 45311040240, 45124262948, 44936733654, 44748444872, 44559388684, 44369556697,
  44178939985, 43987529053, 43795313686, 43602282897, 43408424807, 43213726483, 43018173753, 42821750917, 42624440394, 42426222191,
  42227072248, 42027534504, 41827607219, 41627350232, 41426790788, 41225834467, 41024479466, 40822719696, 40620557583, 40417991267,
  40215018867, 40011638484, 39807843809, 39603637294, 39399016979, 39193980881, 38988526999, 38782648788, 38576339617, 38369606530,
  38162456653, 37954869374, 37746837835, 37538378584, 37329484728, 37120158807, 36910422511, 36700240064, 36489604322, 36278517776,
  36066987855, 35855002353, 35642558840, 35429654847, 35216287898, 35002455472, 34788160123, 34573399303, 34358165258, 34142455332,
  33926272113, 33709612912, 33492485650, 33274876944, 33056767808, 32838166180, 32619069177, 32399567491, 32179486819, 31958907444,
  31737826352, 31516240486, 31294146749, 31071541999, 30848423051, 30624786676, 30400623695, 30175936692, 29950722296, 29724977087,
  29498697593, 29271880291, 29044515416, 28816605536, 28588146966, 28359135977, 28129568757, 27899434979, 27668737199, 27437471448,
  27205633667, 26973219743, 26740225496, 26506646679, 26272478971, 26037711052, 25802345391, 25566377445, 25329802590, 25092616121,
  24854813252, 24616476883, 24377675387, 24138227419, 23898142586, 23657400604, 23415995966, 23173938453, 22931206971, 22687795720,
  22443793810, 22199100042, 21953708228, 21707612085, 21460805168, 21213280914, 20965032637, 20716070628, 20466370715, 20215925769,
  19964728465, 19712789349, 19460082731, 19206600813, 18952354292, 18697316221, 18441535783, 18184966107, 17927578928, 17669365228,
  17410315718, 17150420890, 16889691841, 16628097646, 16365628011, 16102272382, 15838019863, 15572881751, 15306824016, 15039834786,
  14771901856, 14503046950, 14233240899, 13962418302, 13690619687, 13417818560, 13143977786, 12869123200, 12593194619, 12316227442,
  12038147247, 11758975208, 11478682504, 11197248282, 10914656600, 10630883150, 10345902419, 10059695471, 9772238631, 9483507356,
  9193477876, 8902117830, 8609423129, 8315338385, 8019831708, 7722869474, 7424415877, 7124432645, 6822879913, 6519714033,
  6214889477, 5908356793, 5600074409, 5289970322, 4977982574, 4664043959, 4348080749, 4030012020, 3709749069, 3387193011,
  3062237894, 2734752147, 2404594207, 2071601204, 1735582530, 1396314231, 1053522499, 706871973, 355935025, 0]

private def c170_out : List Nat :=
[0, 295496856, 590393651, 884690358, 1178386951, 1471483404, 1763979690, 2055875783, 2347171658, 2637867288,
  2927962647, 3217457709, 3506352448, 3794646839, 4082340855, 4369434471, 4655927661, 4941820400, 5227112662, 5511804422,
  5795895654, 6079386333, 6362276433, 6644565930, 6926254798, 7207343012, 7487830547, 7767717378, 8047003480, 8325688828,
  8603773398, 8881257164, 9158140102, 9434422188, 9710103397, 9985183704, 10259663085, 10533541516, 10806818973, 11079495431,
  11351570866, 11623045254, 11893918572, 12164190795, 12433861900, 12702931863, 12971400660, 13239268268, 13506534663, 13773199822,
  14039263721, 14304726337, 14569587647, 14833847628, 15097506257, 15360563511, 15623019368, 15884873804, 16146126797, 16406778324,
  16666828363, 16926276891, 17185123887, 17443369328, 17701013191, 17958055455, 18214496098, 18470335098, 18725572434, 18980208083,
  19234242025, 19487674238, 19740504700, 19992733390, 20244360288, 20495385372, 20745808621, 20995630014, 21244849531, 21493467151,
  21741482854, 21988896619, 22235708426, 22481918255, 22727526085, 22972531897, 23216935671, 23460737387, 23703937025, 23946534566,
  24188529991, 24429923280, 24670714414, 24910903374, 25150490141, 25389474696, 25627857021, 25865637096, 26102814903, 26339390424,
  26575363641, 26810734535, 27045503088, 27279669282, 27513233099, 27746194522, 27978553532, 28210310112, 28441464245, 28672015913,
  28901965100, 29131311787, 29360055958, 29588197596, 29815736684, 30042673205, 30269007143, 30494738481, 30719867202, 30944393290,
  31168316729, 31391637503, 31614355595, 31836470989, 32057983669, 32278893620, 32499200825, 32718905269, 32938006935, 33156505808,
  33374401873, 33591695114, 33808385515, 34024473061, 34239957736, 34454839525, 34669118413, 34882794384, 35095867423, 35308337514,
  35520204642, 35731468792, 35942129948, 36152188095, 36361643218, 36570495302, 36778744331, 36986390290, 37193433163, 37399872936,
  37605709593, 37810943118, 38015573497, 38219600714, 38423024754, 38625845602, 38828063242, 39029677659, 39230688838, 39431096764,
  39630901422, 39830102796, 40028700871, 40226695632, 40424087064, 40620875152, 40817059881, 41012641236, 41207619201, 41401993762,
  41595764904, 41788932612, 41981496871, 42173457667, 42364814985, 42555568810, 42745719127, 42935265922, 43124209181, 43312548889,
  43500285032, 43687417596, 43873946566, 44059871929, 44245193670, 44429911776, 44614026233, 44797537028, 44980444147, 45162747576,
  45344447303, 45525543314, 45706035596, 45885924136, 46065208922, 46243889940, 46421967179, 46599440626, 46776310269, 46952576096,
  47128238095, 47303296254, 47477750562, 47651601007, 47824847579, 47997490266, 48169529057, 48340963942, 48511794910, 48682021951,
  48851645055, 49020664212, 49189079412, 49356890646, 49524097905, 49690701179, 49856700460, 50022095739, 50186887007, 50351074256,
  50514657479, 50677636667, 50840011813, 51001782909, 51162949948, 51323512924, 51483471829, 51642826658, 51801577404, 51959724060,
  52117266622, 52274205083, 52430539438, 52586269683, 52741395812, 52895917820, 53049835704, 53203149459, 53355859081, 53507964566,
  53659465910, 53810363111, 53960656165, 54110345069, 54259429821, 54407910418, 54555786858, 54703059139, 54849727259, 54995791216,
  55141251009, 55286106637, 55430358098, 55574005391, 55717048516, 55859487472, 56001322259, 56142552876, 56283179323, 56423201600,
  56562619707, 56701433644, 56839643411, 56977249009, 57114250439, 57250647701, 57386440795, 57521629723, 57656214485, 57790195082,
  57923571514, 58056343783, 58188511890, 58320075835, 58451035619, 58581391243, 58711142708, 58840290014, 58968833162, 59096772153,
  59224106987, 59350837664, 59476964184, 59602486547, 59727404753, 59851718801, 59975428691, 60098534422, 60221035992, 60342933400,
  60464226644, 60584915721, 60705000629, 60824481365, 60943357926, 61061630307, 61179298504, 61296362512, 61412822325, 61528677937,
  61643929340, 61758576528, 61872619492, 61986058222, 62098892709, 62211122942, 62322748909, 62433770599, 62544187999, 62654001097,
  62763209879, 62871814332, 62979814441, 63087210193, 63194001574, 63300188568, 63405771162, 63510749340, 63615123088, 63718892391,
  63822057234, 63924617603, 64026573483, 64127924860, 64228671720, 64328814049, 64428351833, 64527285058, 64625613712, 64723337782,
  64820457255, 64916972119, 65012882363, 65108187976, 65202888947, 65296985266, 65390476923, 65483363910, 65575646217, 65667323837,
  65758396763, 65848864987, 65938728504, 66027987308, 66116641395, 66204690760, 66292135400, 66378975312, 66465210495, 66550840947,
  66635866667, 66720287656, 66804103915, 66887315446, 66969922251, 67051924333, 67133321697, 67214114347, 67294302289, 67373885530,
  67452864076, 67531237936, 67609007119, 67686171634, 67762731491, 67838686702, 67914037279, 67988783234, 68062924581, 68136461334,
  68209393509, 68281721121, 68353444187, 68424562724, 68495076750, 68564986284, 68634291345, 68702991953, 68771088130, 68838579896,
  68905467274, 68971750287, 69037428959, 69102503313, 69166973374, 69230839168, 69294100720, 69356758057, 69418811206, 69480260195,
  69541105052, 69601345805, 69660982484, 69720015118, 69778443737, 69836268372, 69893489053, 69950105811, 70006118678, 70061527686,
  70116332866, 70170534250, 70224131871, 70277125761, 70329515953, 70381302479, 70432485372, 70483064665, 70533040390, 70582412579,
  70631181265, 70679346480, 70726908256, 70773866624, 70820221616, 70865973263, 70911121595, 70955666643, 70999608436, 71042947003,
  71085682373, 71127814573, 71169343631, 71210269572, 71250592423, 71290312207, 71329428948, 71367942669, 71405853391, 71443161134,
  71479865918, 71515967760, 71551466676, 71586362681, 71620655788, 71654346010, 71687433356, 71719917834, 71751799451, 71783078211,
  71813754116, 71843827166, 71873297360, 71902164693, 71930429158, 71958090746, 71985149444, 72011605238, 72037458110, 72062708038,
  72087354999, 72111398966, 72134839907, 72157677789, 72179912572, 72201544215, 72222572672, 72242997892, 72262819820, 72282038396,
  72300653555, 72318665228, 72336073340, 72352877809, 72369078549, 72384675467, 72399668464, 72414057433, 72427842260, 72441022823,
  72453598992, 72465570629, 72476937585, 72487699720, 72497856905, 72507409020, 72516355958, 72524697620, 72532433916, 72539564763,
  72546090087, 72552009821, 72557323906, 72562032291, 72566134931, 72569631790, 72572522837, 72574808050, 72576487412, 72577560914,
  72578028552, 72577890329, 72577146254, 72575796342, 72573840613, 72571279094, 72568111817, 72564338819, 72559960144, 72554975841,
  72549385964, 72543190571, 72536389725, 72528983494, 72520971950, 72512355169, 72503133232, 72493306222, 72482874228, 72471837341,
  72460195656, 72447949273, 72435098293, 72421642822, 72407582968, 72392918843, 72377650561, 72361778239, 72345301995, 72328221954,
  72310538240, 72292250979, 72273360299, 72253866330, 72233769204, 72213069054, 72191766015, 72169860224, 72147351817, 72124240933,
  72100527712, 72076212294, 72051294819, 72025775430, 71999654268, 71972931475, 71945607193, 71917681564, 71889154731, 71860026835,
  71830298018, 71799968420, 71769038182, 71737507442, 71705376339, 71672645011, 71639313593, 71605382220, 71570851025, 71535720140,
  71499989693, 71463659813, 71426730625, 71389202255, 71351074833, 71312348485, 71273023335, 71233099502, 71192577103, 71151456252,
  71109737057, 71067419624, 71024504057, 70980990456, 70936878916, 70892169527, 70846862374, 70800957537, 70754455092, 70707355108,
  70659657650, 70611362776, 70562470539, 70512980985, 70462894155, 70412210082, 70360928794, 70309050312, 70256574650, 70203501817,
  70149831814, 70095564633, 70040700259, 69985238668, 69929179829, 69872523700, 69815270232, 69757419366, 69698971032, 69639925153,
  69580281641, 69520040396, 69459201309, 69397764261, 69335729121, 69273095745, 69209863979, 69146033657, 69081604598, 69016576609,
  68950949484, 68884723004, 68817896934, 68750471025, 68682445013, 68613818619, 68544591547, 68474763485, 68404334103, 68333303054,
  68261669972, 68189434472, 68116596151, 68043154583, 67969109324, 67894459907, 67819205842, 67743346615, 67666881689, 67589810499,
  67512132455, 67433846939, 67354953303, 67275450869, 67195338928, 67114616736, 67033283515, 66951338449, 66868780684, 66785609322,
  66701823423, 66617421999, 66532404012, 66446768370, 66360513923, 66273639457, 66186143689, 66098025261, 66009282730, 65919914559,
  65829919101, 65739294577, 65648042407, 65556163991, 65463661074, 65370535550, 65276788746, 65182421973, 65087436496, 64991833588,
  64895614503, 64798780477, 64701332727, 64603272427, 64504600757, 64405318879, 64305427937, 64204929056, 64103823316, 64002111752,
  63899795434, 63796875468, 63693352831, 63589228456, 63484503366, 63379178538, 63273254959, 63166733736, 63059615761, 62951901877,
  62843592939, 62734689838, 62625193390, 62515104390, 62404423616, 62293151825, 62181289756, 62068838158, 61955797760, 61842169243,
  61727953267, 61613150503, 61497761603, 61381787262, 61265228091, 61148084587, 61030357290, 60912046721, 60793153929, 60673678934,
  60553622227, 60432984279, 60311765539, 60189966436, 60067587379, 59944628754, 59821090926, 59696974205, 59572278914, 59447005354,
  59321153804, 59194724521, 59067717739, 58940133635, 58811972399, 58683234199, 58553919178, 58424027458, 58293559099, 58162514175,
  58030892736, 57898694809, 57765920395, 57632569473, 57498641994, 57364137887, 57229057012, 57093399246, 56957164440, 56820352418,
  56682962978, 56544995890, 56406451414, 56267330211, 56127631870, 55987356040, 55846502252, 55705070008, 55563058870, 55420468279,
  55277297645, 55133546906, 54989215404, 54844302449, 54698807318, 54552729255, 54406067470, 54258821137, 54110989496, 53962571649,
  53813566663, 53663973565, 53513791451, 53363019272, 53211655937, 53059700427, 52907151568, 52754008484, 52600270028, 52445934893,
  52291001728, 52135469133, 51979335662, 51822599943, 51665260429, 51507315522, 51348763572, 51189602873, 51029831797, 50869448525,
  50708451179, 50546837820, 50384606648, 50221755702, 50058282648, 49894185405, 49729461747, 49564109243, 49398125629, 49231508299,
  49064254872, 48896362543, 48727828647, 48558650366, 48388824775, 48218348874, 48047219536, 47875433504, 47702987427, 47529877836,
  47356101137, 47181653618, 47006531398, 46830730595, 46654247023, 46477076335, 46299214011, 46120655346, 45941395438, 45761429180,
  45580751238, 45399356042, 45217237763, 45034390361, 44850807410, 44666482157, 44481407492, 44295575914, 44108979490, 43921609812,
  43733457939, 43544514361, 43354768849, 43164210401, 42972827122, 42780606066, 42587533046, 42393592348, 42198766376, 42003035124,
  41806374516, 41609326107, 41411888157, 41214120505, 41016050397, 40817583412, 40618717747, 40419447313, 40219774535, 40019697554,
  39819214490, 39618323442, 39417018103, 39215300924, 39013169944, 38810623182, 38607658636, 38404269760, 38200449925, 37996206173,
  37791545631, 37586447688, 37380905485, 37174935569, 36968531049, 36761694464, 36554447504, 36346754392, 36138607985, 35930010775,
  35720970189, 35511474022, 35301519845, 35091105188, 34880227574, 34668884483, 34457078470, 34244806986, 34032062277, 33818841687,
  33605147803, 33390977938, 33176340011, 32961220641, 32745600840, 32529488548, 32312880880, 32095868530, 31878277194, 31660187155,
  31441595399, 31222498869, 31002894467, 30782779053, 30562149441, 30341002401, 30119328756, 29897131089, 29674406029, 29451150155,
  29227359997, 29003032031, 28778156492, 28552735948, 28326766714, 28100245061, 27873167176, 27645522734, 27417314290, 27188537875,
  26959189430, 26729264842, 26498759931, 26267670449, 26035992076, 25803713493, 25570837168, 25337358558, 25103273039, 24868575906,
  24633262372, 24397415339, 24161103178, 23924144546, 23686549049, 23448296403, 23209381101, 22969812924, 22729570778, 22488648863,
  22247136289, 22004931856, 21762029378, 21518422570, 21274104988, 21029070069, 20783311128, 20536838454, 20289627877, 20041672267,
  19792964299, 19543514518, 19293297236, 19042304653, 18790547468, 18537998733, 18284707630, 18030627290, 17775729446, 17520005082,
  17263444908, 17006039415, 16747799701, 16488694842, 16228714543, 15967848249, 15706085066, 15443436290, 15179867891, 14915367997,
  14649924403, 14383558832, 14116242117, 13847908856, 13578599577, 13308287786, 13036936347, 12764571097, 12491131852, 12216654011,
  11941063152, 11664380449, 11386577081, 11107632195, 10827529849, 10546245735, 10263754339, 9980036727, 9695069223, 9408827284,
  9121287139, 8832416429, 8542211064, 8250615656, 7957598315, 7663125417, 7367161156, 7069667260, 6770603864, 6469927320,
  6167592099, 5863548751, 5557755703, 5250140951, 4940642539, 4629193259, 4315719385, 4000139991, 3682366376, 3362299654,
  3039833873, 2714837461, 2387168857, 2056665190, 1723135852, 1386356889, 1046054492, 701893302, 353445689, 0]

private def c171_out : List Nat :=
[0, 293098720, 585601342, 877507851, 1168818232, 1459532470, 1749650550, 2039172457, 2328098176, 2616427692,
  2904160990, 3191298056, 3477838874, 3763783429, 4049131707, 4333883693, 4618039372, 4901598730, 5184561752, 5466928423,
  5748698728, 6029872653, 6310450183, 6590431303, 6869815999, 7148604257, 7426796061, 7704391398, 7981390253, 8257792612,
  8533598460, 8808807783, 9083420566, 9357436796, 9630856458, 9903679537, 10175906020, 10447535893, 10718569141, 10989005751,
  11258845708, 11528088998, 11796735608, 12064785523, 12332238730, 12599095215, 12865354964, 13131017964, 13396084200, 13660553659,
  13924426328, 14187702193, 14450381240, 14712463457, 14973948829, 15234837344, 15495128988, 15754823747, 16013921609, 16272422561,
  16530326589, 16787633681, 17044343823, 17300457003, 17555973208, 17810892424, 18065214640, 18318939842, 18572068018, 18824599156,
  19076533243, 19327870267, 19578610215, 19828753075, 20078298835, 20327247482, 20575599005, 20823353391, 21070510629, 21317070707,
  21563033612, 21808399334, 22053167860, 22297339179, 22540913279, 22783890149, 23026269778, 23268052154, 23509237266, 23749825102,
  23989815652, 24229208904, 24468004848, 24706203472, 24943804766, 25180808719, 25417215321, 25653024560, 25888236426, 26122850909,
  26356867998, 26590287683, 26823109953, 27055334799, 27286962210, 27517992176, 27748424687, 27978259732, 28207497302, 28436137387,
  28664179978, 28891625064, 29118472636, 29344722684, 29570375198, 29795430169, 30019887587, 30243747443, 30467009727, 30689674430,
  30911741542, 31133211055, 31354082958, 31574357243, 31794033900, 32013112919, 32231594292, 32449478009, 32666764061, 32883452438,
  33099543132, 33315036133, 33529931431, 33744229018, 33957928884, 34171031019, 34383535414, 34595442060, 34806750947, 35017462066,
  35227575407, 35437090961, 35646008718, 35854328668, 36062050802, 36269175110, 36475701582, 36681630208, 36886960979, 37091693885,
  37295828915, 37499366060, 37702305310, 37904646655, 38106390085, 38307535590, 38508083160, 38708032785, 38907384455, 39106138159,
  39304293888, 39501851631, 39698811378, 39895173119, 40090936844, 40286102543, 40480670206, 40674639823, 40868011383, 41060784876,
  41252960293, 41444537623, 41635516856, 41825897983, 42015680993, 42204865877, 42393452624, 42581441225, 42768831670, 42955623949,
  43141818053, 43327413972, 43512411697, 43696811218, 43880612525, 44063815610, 44246420463, 44428427075, 44609835437, 44790645540,
  44970857376, 45150470935, 45329486209, 45507903189, 45685721867, 45862942235, 46039564284, 46215588006, 46391013394, 46565840439,
  46740069134, 46913699472, 47086731445, 47259165046, 47431000268, 47602237103, 47772875545, 47942915588, 48112357225, 48281200449,
  48449445255, 48617091636, 48784139587, 48950589102, 49116440175, 49281692802, 49446346977, 49610402695, 49773859951, 49936718741,
  50098979061, 50260640906, 50421704272, 50582169155, 50742035552, 50901303459, 51059972873, 51218043791, 51375516210, 51532390127,
  51688665540, 51844342447, 51999420845, 52153900732, 52307782107, 52461064967, 52613749312, 52765835140, 52917322450, 53068211241,
  53218501513, 53368193265, 53517286496, 53665781207, 53813677397, 53960975066, 54107674215, 54253774844, 54399276953, 54544180543,
  54688485615, 54832192169, 54975300207, 55117809730, 55259720739, 55401033235, 55541747220, 55681862695, 55821379662, 55960298122,
  56098618077, 56236339529, 56373462480, 56509986931, 56645912884, 56781240341, 56915969304, 57050099774, 57183631754, 57316565245,
  57448900248, 57580636766, 57711774799, 57842314349, 57972255418, 58101598006, 58230342114, 58358487744, 58486034896, 58612983570,
  58739333766, 58865085485, 58990238726, 59114793489, 59238749772, 59362107575, 59484866896, 59607027732, 59728590082, 59849553942,
  59969919309, 60089686180, 60208854550, 60327424414, 60445395766, 60562768600, 60679542910, 60795718687, 60911295923, 61026274609,
  61140654735, 61254436291, 61367619264, 61480203643, 61592189415, 61703576568, 61814365088, 61924554961, 62034146172, 62143138708,
  62251532554, 62359327694, 62466524114, 62573121799, 62679120734, 62784520903, 62889322291, 62993524883, 63097128664, 63200133619,
  63302539732, 63404346990, 63505555378, 63606164881, 63706175486, 63805587179, 63904399947, 64002613776, 64100228654, 64197244569,
  64293661510, 64389479465, 64484698423, 64579318374, 64673339308, 64766761216, 64859584089, 64951807919, 65043432699, 65134458422,
  65224885081, 65314712671, 65403941186, 65492570623, 65580600978, 65668032247, 65754864429, 65841097521, 65926731523, 66011766435,
  66096202257, 66180038991, 66263276639, 66345915203, 66427954687, 66509395095, 66590236432, 66670478704, 66750121918, 66829166080,
  66907611199, 66985457283, 67062704342, 67139352386, 67215401427, 67290851475, 67365702544, 67439954646, 67513607795, 67586662006,
  67659117294, 67730973675, 67802231166, 67872889784, 67942949547, 68012410473, 68081272582, 68149535894, 68217200429, 68284266208,
  68350733252, 68416601584, 68481871226, 68546542202, 68610614536, 68674088252, 68736963375, 68799239930, 68860917943, 68921997440,
  68982478448, 69042360994, 69101645105, 69160330809, 69218418134, 69275907108, 69332797760, 69389090118, 69444784211, 69499880068,
  69554377718, 69608277190, 69661578514, 69714281718, 69766386832, 69817893884, 69868802904, 69919113920, 69968826960, 70017942053,
  70066459226, 70114378508, 70161699925, 70208423504, 70254549272, 70300077254, 70345007475, 70389339960, 70433074732, 70476211815,
  70518751231, 70560693001, 70602037146, 70642783685, 70682932636, 70722484017, 70761437843, 70799794130, 70837552891, 70874714138,
  70911277882, 70947244131, 70982612894, 71017384175, 71051557979, 71085134308, 71118113162, 71150494539, 71182278435, 71213464843,
  71244053755, 71274045160, 71303439044, 71332235390, 71360434179, 71388035389, 71415038995, 71441444969, 71467253279, 71492463890,
  71517076763, 71541091856, 71564509122, 71587328511, 71609549969, 71631173436, 71652198849, 71672626138, 71692455231, 71711686048,
  71730318504, 71748352509, 71765787966, 71782624772, 71798862817, 71814501984, 71829542147, 71843983173, 71857824920, 71871067237,
  71883709980, 71895753017, 71907196222, 71918039481, 71928282691, 71937925758, 71946968595, 71955411123, 71963253272, 71970494977,
  71977136182, 71983176839, 71988616905, 71993456345, 71997695130, 72001333239, 72004370657, 72006807375, 72008643390, 72009878705,
  72010513329, 72010547277, 72009980569, 72008813230, 72007045292, 72004676790, 72001707768, 71998138272, 71993968355, 71989198072,
  71983827485, 71977856659, 71971285663, 71964114570, 71956343458, 71947972407, 71939001502, 71929430831, 71919260485, 71908490559,
  71897121151, 71885152362, 71872584296, 71859417061, 71845650765, 71831285520, 71816321440, 71800758644, 71784597250, 71767837379,
  71750479153, 71732522696, 71713968134, 71694815595, 71675065206, 71654717098, 71633771402, 71612228249, 71590087772, 71567350105,
  71544015381, 71520083735, 71495555302, 71470430216, 71444708612, 71418390625, 71391476389, 71363966039, 71335859708, 71307157529,
  71277859634, 71247966155, 71217477222, 71186392964, 71154713509, 71122438983, 71089569511, 71056105216, 71022046220, 70987392641,
  70952144596, 70916302203, 70879865583, 70842834853, 70805210128, 70766991519, 70728179134, 70688773078, 70648773450, 70608180347,
  70566993864, 70525214092, 70482841117, 70439875020, 70396315877, 70352163760, 70307418734, 70262080861, 70216150196, 70169626788,
  70122510680, 70074801911, 70026500512, 69977606507, 69928119915, 69878040748, 69827369012, 69776104707, 69724247824, 69671798347,
  69618756253, 69565121508, 69510894072, 69456073896, 69400660922, 69344655081, 69288056297, 69230864483, 69173079542, 69114701367,
  69055729841, 68996164836, 68936006213, 68875253821, 68813907498, 68751967069, 68689432346, 68626303130, 68562579206, 68498260347,
  68433346312, 68367836844, 68301731673, 68235030512, 68167733059, 68099838995, 68031347985, 67962259674, 67892573691, 67822289645,
  67751407126, 67679925704, 67607844929, 67535164328, 67461883407, 67388001647, 67313518506, 67238433416, 67162745782, 67086454982,
  67009560365, 66932061249, 66853956923, 66775246640, 66695929620, 66616005046, 66535472060, 66454329766, 66372577221, 66290213438,
  66207237379, 66123647953, 66039444011, 65954624342, 65869187666, 65783132629, 65696457792, 65609161623, 65521242482, 65432698598,
  65343531368, 65253742169, 65163332360, 65072303642, 64980657866, 64888396320, 64795520273, 64702030952, 64607929590, 64513217403,
  64417895588, 64321965324, 64225427746, 64128283998, 64030535204, 63932182472, 63833226890, 63733669502, 63633511307, 63532753340,
  63431396670, 63329442241, 63226890951, 63123743789, 63020001697, 62915665629, 62810736658, 62705215642, 62599103392, 62492400730,
  62385108516, 62277227533, 62168758546, 62059702300, 61950059523, 61839830922, 61729017216, 61617619105, 61505637239, 61393072249,
  61279924777, 61166195445, 61051884920, 60936993784, 60821522507, 60705471601, 60588841559, 60471633401, 60353847122, 60235483186,
  60116542037, 59997024099, 59876929776, 59756259449, 59635013480, 59513192209, 59390795921, 59267824914, 59144279465, 59020159829,
  58895466240, 58770198909, 58644357989, 58517943647, 58390956027, 58263395252, 58135261421, 58006554571, 57877274756, 57747422004,
  57616996321, 57485997688, 57354426062, 57222281376, 57089563536, 56956272385, 56822407779, 56687969550, 56552957504, 56417371419,
  56281211048, 56144476629, 56007168799, 55869287131, 55730831256, 55591800689, 55452194916, 55312013483, 55171255814, 55029921304,
  54888009873, 54745520848, 54602453525, 54458807167, 54314581003, 54169774229, 54024386007, 53878415563, 53731861986, 53584724330,
  53437001611, 53288692912, 53139797171, 52990313287, 52840240229, 52689576813, 52538322150, 52386475083, 52234034294, 52080998423,
  51927366062, 51773135755, 51618306121, 51462875606, 51306842604, 51150205456, 50992962451, 50835111953, 50676652137, 50517581119,
  50357896954, 50197597836, 50036681799, 49875146506, 49712989871, 49550209665, 49386803454, 49222768971, 49058103609, 48892804984,
  48726870290, 48560296862, 48393081882, 48225222425, 48056715492, 47887557959, 47717746570, 47547277977, 47376148715, 47204355195,
  47031893709, 46858760382, 46684951338, 46510462400, 46335289229, 46159427314, 45982871961, 45805618280, 45627661176, 45448995330,
  45269615186, 45089514933, 44908688549, 44727129628, 44544831438, 44361786893, 44177988519, 43993428410, 43808098190, 43621988952,
  43435091223, 43247394814, 43058888769, 42869561244, 42679399349, 42488388959, 42296514431, 42103758253, 41910100514, 41715517257,
  41520547931, 41325190804, 41129444136, 40933367766, 40736988940, 40540213236, 40343038852, 40145459700, 39947478204, 39749092505,
  39550300722, 39351100956, 39151486899, 38951461001, 38751021303, 38550165822, 38348892557, 38147194963, 37945066410, 37742513940,
  37539544680, 37336138019, 37132287098, 36928008464, 36723295226, 36518149922, 36312594243, 36106592413, 35900137288, 35693231360,
  35485882056, 35278077171, 35069814275, 34861090900, 34651904568, 34442252759, 34232138027, 34021557824, 33810504396, 33598975087,
  33386972485, 33174493901, 32961547256, 32748119167, 32534190648, 32319769637, 32104853251, 31889532182, 31673632127, 31457233370,
  31240332895, 31022927647, 30805014527, 30586590394, 30367652063, 30148196305, 29928213941, 29707707556, 29486673778, 29265109186,
  29043010309, 28820373625, 28597189367, 28373460104, 28149182152, 27924351780, 27698965177, 27473012016, 27246494853, 27019409720,
  26791752556, 26563519249, 26334705620, 26105307420, 25875320329, 25644733028, 25413547985, 25181760657, 24949366420, 24716360569,
  24482738317, 24248582565, 24013961686, 23778694335, 23542790120, 23306228755, 23069004734, 22831127838, 22592576973, 22353346339,
  22113525046, 21873011895, 21631800698, 21389885172, 21147258872, 20903915235, 20659847575, 20415066183, 20169546888, 19923282559,
  19676265872, 19428507373, 19179981373, 18930680072, 18680614169, 18429756715, 18178156894, 17925767836, 17672561274, 17418528191,
  17163659298, 16907945087, 16651396655, 16393983078, 16135694061, 15876519049, 15616447147, 15355489652, 15093612535, 14830803923,
  14567051610, 14302377321, 14036751887, 13770109907, 13502491909, 13233871400, 12964211243, 12693537275, 12421789312, 12149002752,
  11875103175, 11600111753, 11323999667, 11046746062, 10768334997, 10488742164, 10207942050, 9925915719, 9642639496, 9358088839,
  9072239976, 8785060547, 8496546463, 8206642336, 7915316277, 7622534660, 7328261681, 7032459066, 6735086951, 6436101688,
  6135457749, 5833105683, 5529003917, 5223080447, 4915273317, 4605515319, 4293732727, 3979844615, 3663762282, 3345386841,
  3024612341, 2701307211, 2375329888, 2046517502, 1714679445, 1379591763, 1040980648, 698510739, 351754408, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 979 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 849 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118246818 119163460 1000000 tailC_130_1024 849 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 784316936708 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    784316936708 * 916642 ^ 300 ≤ 4 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 979, (runPrimalTours 979 130 1024 300 (gsInitList180 979)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 979) (b := 130) (epsP := 1024) (s_sub_b := 849) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118246818) (bp := 119163460) (p := 916642) (q := 1000000)
    (D := 1000000000) (A := 784316936708) (B := 4) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 979 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 810) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 979 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 809) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 979 170 44000 6 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 809) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 979 170 44000 20 c169_out = c170_out := by
  have ha0 : runPrimalTours 979 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 979 170 44000 20 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 979 170 44000 t c169_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 979 170 44000 14 6 c169_out).trans
        ((congrArg (runPrimalTours 979 170 44000 6) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 979 171 44000 6 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 808) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 979 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 979 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 291603737 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 979 W14_D_FIN W14_EPS_172 (runCone 979 w14OuterCone c171_out) = 291603737 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 291603737 D24 (59459682 * 59459682) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 979 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 979 979 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 979 979 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 979, (gsSchedUQ24_180 979 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 979 w14OuterStages = (runPrimalTours 979 171 W14_EPS_172 6 (runPrimalTours 979 170 W14_EPS_172 20 (runPrimalTours 979 169 W14_EPS_172 1 (runPrimalTours 979 130 W14_EPS_PRE 300 (gsInitList180 979))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 979 w14OuterStages = (runPrimalTours 979 171 44000 6 (runPrimalTours 979 170 44000 20 (runPrimalTours 979 169 44000 1 (runPrimalTours 979 130 1024 300 (gsInitList180 979))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 979, (runPrimalTours 979 169 44000 1 (runPrimalTours 979 130 1024 300 (gsInitList180 979))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 979, (runPrimalTours 979 170 44000 20 (runPrimalTours 979 169 44000 1 (runPrimalTours 979 130 1024 300 (gsInitList180 979)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 979 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 979) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 979) (le_refl 979)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 979) (le_refl 979)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 291603737 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 979 W14_D_FIN W14_EPS_172
            (runCone 979 w14OuterCone (gsSchedUQ24_180 979 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 979 W14_D_FIN W14_EPS_172 (runCone 979 w14OuterCone c171_out) := hmono_n
      _ = 291603737 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((291603737 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((59459682 * 59459682 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
