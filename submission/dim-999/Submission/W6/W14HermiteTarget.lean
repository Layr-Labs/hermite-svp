import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 999` Hermite Multiplier (`gamma = 71433364 / 10000 = 7143.336400`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x23 -> 171x4` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `297759671` (`gamma_exact = 7143.296970 <= 7143.336400`).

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
def W14_GAMMA_NUM : Nat := 71433364
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 23 W14_EPS_172
  , .primal 171 4 W14_EPS_172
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
[0, 2520836224, 5036620672, 7547353344, 10053034240, 12553663360, 15049240704, 17539766272, 20025240064, 22505662080,
  24981032320, 27451350784, 29916617472, 32376832384, 34831995520, 37282106880, 39727166464, 42167174272, 44602130304, 47032034560,
  49456887040, 51876687744, 54291436672, 56701133824, 59105779200, 61505372800, 63899914624, 66289404672, 68673842944, 71053229440,
  73427564160, 75796847104, 78161078272, 80520257664, 82874385280, 85223461120, 87567485184, 89906457472, 92240377984, 94569246720,
  96893063680, 99211828864, 101525542272, 103834203904, 106137813760, 108436371840, 110729878144, 113018332672, 115301735424, 117580086400,
  119853385600, 122121633024, 124384828672, 126642972544, 128896064640, 131144104960, 133387093504, 135625030272, 137857915264, 140085748480,
  142308529920, 144526259584, 146738937472, 148946563584, 151149137920, 153346660480, 155539131264, 157726550272, 159908917504, 162086232960,
  164258496640, 166425708544, 168587868672, 170744977024, 172897033600, 175044038400, 177185991424, 179322892672, 181454742144, 183581539840,
  185703285760, 187819979904, 189931622272, 192038212864, 194139751680, 196236238720, 198327673984, 200414057472, 202495389184, 204571669120,
  206642897280, 208709073664, 210770198272, 212826271104, 214877292160, 216923261440, 218964178944, 221000044672, 223030858624, 225056620800,
  227077331200, 229092989824, 231103596672, 233109151744, 235109655040, 237105106560, 239095506304, 241080854272, 243061150464, 245036394880,
  247006587520, 248971728384, 250931817472, 252886854784, 254836840320, 256781774080, 258721656064, 260656486272, 262586264704, 264510991360,
  266430666240, 268345289344, 270254860672, 272159380224, 274058848000, 275953264000, 277842628224, 279726940672, 281606201344, 283480410240,
  285349567360, 287213672704, 289072726272, 290926728064, 292775678080, 294619576320, 296458422784, 298292217472, 300120960384, 301944651520,
  303763290880, 305576878464, 307385414272, 309188898304, 310987330560, 312780711040, 314569039744, 316352316672, 318130541824, 319903715200,
  321671836800, 323434906624, 325192924672, 326945890944, 328693805440, 330436668160, 332174479104, 333907238272, 335634945664, 337357601280,
  339075205120, 340787757184, 342495257472, 344197705984, 345895102720, 347587447680, 349274740864, 350956982272, 352634171904, 354306309760,
  355973395840, 357635430144, 359292412672, 360944343424, 362591222400, 364233049600, 365869825024, 367501548672, 369128220544, 370749840640,
  372366408960, 373977925504, 375584390272, 377185803264, 378782164480, 380373473920, 381959731584, 383540937472, 385117091584, 386688193920,
  388254244480, 389815243264, 391371190272, 392922085504, 394467928960, 396008720640, 397544460544, 399075148672, 400600785024, 402121369600,
  403636902400, 405147383424, 406652812672, 408153190144, 409648515840, 411138789760, 412624011904, 414104182272, 415579300864, 417049367680,
  418514382720, 419974345984, 421429257472, 422879117184, 424323925120, 425763681280, 427198385664, 428628038272, 430052639104, 431472188160,
  432886685440, 434296130944, 435700524672, 437099866624, 438494156800, 439883395200, 441267581824, 442646716672, 444020799744, 445389831040,
  446753810560, 448112738304, 449466614272, 450815438464, 452159210880, 453497931520, 454831600384, 456160217472, 457483782784, 458802296320,
  460115758080, 461424168064, 462727526272, 464025832704, 465319087360, 466607290240, 467890441344, 469168540672, 470441588224, 471709584000,
  472972528000, 474230420224, 475483260672, 476731049344, 477973786240, 479211471360, 480444104704, 481671686272, 482894216064, 484111694080,
  485324120320, 486531494784, 487733817472, 488931088384, 490123307520, 491310474880, 492492590464, 493669654272, 494841666304, 496008626560,
  497170535040, 498327391744, 499479196672, 500625949824, 501767651200, 502904300800, 504035898624, 505162444672, 506283938944, 507400381440,
  508511772160, 509618111104, 510719398272, 511815633664, 512906817280, 513992949120, 515074029184, 516150057472, 517221033984, 518286958720,
  519347831680, 520403652864, 521454422272, 522500139904, 523540805760, 524576419840, 525606982144, 526632492672, 527652951424, 528668358400,
  529678713600, 530684017024, 531684268672, 532679468544, 533669616640, 534654712960, 535634757504, 536609750272, 537579691264, 538544580480,
  539504417920, 540459203584, 541408937472, 542353619584, 543293249920, 544227828480, 545157355264, 546081830272, 547001253504, 547915624960,
  548824944640, 549729212544, 550628428672, 551522593024, 552411705600, 553295766400, 554174775424, 555048732672, 555917638144, 556781491840,
  557640293760, 558494043904, 559342742272, 560186388864, 561024983680, 561858526720, 562687017984, 563510457472, 564328845184, 565142181120,
  565950465280, 566753697664, 567551878272, 568345007104, 569133084160, 569916109440, 570694082944, 571467004672, 572234874624, 572997692800,
  573755459200, 574508173824, 575255836672, 575998447744, 576736007040, 577468514560, 578195970304, 578918374272, 579635726464, 580348026880,
  581055275520, 581757472384, 582454617472, 583146710784, 583833752320, 584515742080, 585192680064, 585864566272, 586531400704, 587193183360,
  587849914240, 588501593344, 589148220672, 589789796224, 590426320000, 591057792000, 591684212224, 592305580672, 592921897344, 593533162240,
  594139375360, 594740536704, 595336646272, 595927704064, 596513710080, 597094664320, 597670566784, 598241417472, 598807216384, 599367963520,
  599923658880, 600474302464, 601019894272, 601560434304, 602095922560, 602626359040, 603151743744, 603672076672, 604187357824, 604697587200,
  605202764800, 605702890624, 606197964672, 606687986944, 607172957440, 607652876160, 608127743104, 608597558272, 609062321664, 609522033280,
  609976693120, 610426301184, 610870857472, 611310361984, 611744814720, 612174215680, 612598564864, 613017862272, 613432107904, 613841301760,
  614245443840, 614644534144, 615038572672, 615427559424, 615811494400, 616190377600, 616564209024, 616932988672, 617296716544, 617655392640,
  618009016960, 618357589504, 618701110272, 619039579264, 619372996480, 619701361920, 620024675584, 620342937472, 620656147584, 620964305920,
  621267412480, 621565467264, 621858470272, 622146421504, 622429320960, 622707168640, 622979964544, 623247708672, 623510401024, 623768041600,
  624020630400, 624268167424, 624510652672, 624748086144, 624980467840, 625207797760, 625430075904, 625647302272, 625859476864, 626066599680,
  626268670720, 626465689984, 626657657472, 626844573184, 627026437120, 627203249280, 627375009664, 627541718272, 627703375104, 627859980160,
  628011533440, 628158034944, 628299484672, 628435882624, 628567228800, 628693523200, 628814765824, 628930956672, 629042095744, 629148183040,
  629249218560, 629345202304, 629436134272, 629522014464, 629602842880, 629678619520, 629749344384, 629815017472, 629875638784, 629931208320,
  629981726080, 630027192064, 630067606272, 630102968704, 630133279360, 630158538240, 630178745344, 630193900672, 630204004224, 630209056000,
  630209056000, 630204004224, 630193900672, 630178745344, 630158538240, 630133279360, 630102968704, 630067606272, 630027192064, 629981726080,
  629931208320, 629875638784, 629815017472, 629749344384, 629678619520, 629602842880, 629522014464, 629436134272, 629345202304, 629249218560,
  629148183040, 629042095744, 628930956672, 628814765824, 628693523200, 628567228800, 628435882624, 628299484672, 628158034944, 628011533440,
  627859980160, 627703375104, 627541718272, 627375009664, 627203249280, 627026437120, 626844573184, 626657657472, 626465689984, 626268670720,
  626066599680, 625859476864, 625647302272, 625430075904, 625207797760, 624980467840, 624748086144, 624510652672, 624268167424, 624020630400,
  623768041600, 623510401024, 623247708672, 622979964544, 622707168640, 622429320960, 622146421504, 621858470272, 621565467264, 621267412480,
  620964305920, 620656147584, 620342937472, 620024675584, 619701361920, 619372996480, 619039579264, 618701110272, 618357589504, 618009016960,
  617655392640, 617296716544, 616932988672, 616564209024, 616190377600, 615811494400, 615427559424, 615038572672, 614644534144, 614245443840,
  613841301760, 613432107904, 613017862272, 612598564864, 612174215680, 611744814720, 611310361984, 610870857472, 610426301184, 609976693120,
  609522033280, 609062321664, 608597558272, 608127743104, 607652876160, 607172957440, 606687986944, 606197964672, 605702890624, 605202764800,
  604697587200, 604187357824, 603672076672, 603151743744, 602626359040, 602095922560, 601560434304, 601019894272, 600474302464, 599923658880,
  599367963520, 598807216384, 598241417472, 597670566784, 597094664320, 596513710080, 595927704064, 595336646272, 594740536704, 594139375360,
  593533162240, 592921897344, 592305580672, 591684212224, 591057792000, 590426320000, 589789796224, 589148220672, 588501593344, 587849914240,
  587193183360, 586531400704, 585864566272, 585192680064, 584515742080, 583833752320, 583146710784, 582454617472, 581757472384, 581055275520,
  580348026880, 579635726464, 578918374272, 578195970304, 577468514560, 576736007040, 575998447744, 575255836672, 574508173824, 573755459200,
  572997692800, 572234874624, 571467004672, 570694082944, 569916109440, 569133084160, 568345007104, 567551878272, 566753697664, 565950465280,
  565142181120, 564328845184, 563510457472, 562687017984, 561858526720, 561024983680, 560186388864, 559342742272, 558494043904, 557640293760,
  556781491840, 555917638144, 555048732672, 554174775424, 553295766400, 552411705600, 551522593024, 550628428672, 549729212544, 548824944640,
  547915624960, 547001253504, 546081830272, 545157355264, 544227828480, 543293249920, 542353619584, 541408937472, 540459203584, 539504417920,
  538544580480, 537579691264, 536609750272, 535634757504, 534654712960, 533669616640, 532679468544, 531684268672, 530684017024, 529678713600,
  528668358400, 527652951424, 526632492672, 525606982144, 524576419840, 523540805760, 522500139904, 521454422272, 520403652864, 519347831680,
  518286958720, 517221033984, 516150057472, 515074029184, 513992949120, 512906817280, 511815633664, 510719398272, 509618111104, 508511772160,
  507400381440, 506283938944, 505162444672, 504035898624, 502904300800, 501767651200, 500625949824, 499479196672, 498327391744, 497170535040,
  496008626560, 494841666304, 493669654272, 492492590464, 491310474880, 490123307520, 488931088384, 487733817472, 486531494784, 485324120320,
  484111694080, 482894216064, 481671686272, 480444104704, 479211471360, 477973786240, 476731049344, 475483260672, 474230420224, 472972528000,
  471709584000, 470441588224, 469168540672, 467890441344, 466607290240, 465319087360, 464025832704, 462727526272, 461424168064, 460115758080,
  458802296320, 457483782784, 456160217472, 454831600384, 453497931520, 452159210880, 450815438464, 449466614272, 448112738304, 446753810560,
  445389831040, 444020799744, 442646716672, 441267581824, 439883395200, 438494156800, 437099866624, 435700524672, 434296130944, 432886685440,
  431472188160, 430052639104, 428628038272, 427198385664, 425763681280, 424323925120, 422879117184, 421429257472, 419974345984, 418514382720,
  417049367680, 415579300864, 414104182272, 412624011904, 411138789760, 409648515840, 408153190144, 406652812672, 405147383424, 403636902400,
  402121369600, 400600785024, 399075148672, 397544460544, 396008720640, 394467928960, 392922085504, 391371190272, 389815243264, 388254244480,
  386688193920, 385117091584, 383540937472, 381959731584, 380373473920, 378782164480, 377185803264, 375584390272, 373977925504, 372366408960,
  370749840640, 369128220544, 367501548672, 365869825024, 364233049600, 362591222400, 360944343424, 359292412672, 357635430144, 355973395840,
  354306309760, 352634171904, 350956982272, 349274740864, 347587447680, 345895102720, 344197705984, 342495257472, 340787757184, 339075205120,
  337357601280, 335634945664, 333907238272, 332174479104, 330436668160, 328693805440, 326945890944, 325192924672, 323434906624, 321671836800,
  319903715200, 318130541824, 316352316672, 314569039744, 312780711040, 310987330560, 309188898304, 307385414272, 305576878464, 303763290880,
  301944651520, 300120960384, 298292217472, 296458422784, 294619576320, 292775678080, 290926728064, 289072726272, 287213672704, 285349567360,
  283480410240, 281606201344, 279726940672, 277842628224, 275953264000, 274058848000, 272159380224, 270254860672, 268345289344, 266430666240,
  264510991360, 262586264704, 260656486272, 258721656064, 256781774080, 254836840320, 252886854784, 250931817472, 248971728384, 247006587520,
  245036394880, 243061150464, 241080854272, 239095506304, 237105106560, 235109655040, 233109151744, 231103596672, 229092989824, 227077331200,
  225056620800, 223030858624, 221000044672, 218964178944, 216923261440, 214877292160, 212826271104, 210770198272, 208709073664, 206642897280,
  204571669120, 202495389184, 200414057472, 198327673984, 196236238720, 194139751680, 192038212864, 189931622272, 187819979904, 185703285760,
  183581539840, 181454742144, 179322892672, 177185991424, 175044038400, 172897033600, 170744977024, 168587868672, 166425708544, 164258496640,
  162086232960, 159908917504, 157726550272, 155539131264, 153346660480, 151149137920, 148946563584, 146738937472, 144526259584, 142308529920,
  140085748480, 137857915264, 135625030272, 133387093504, 131144104960, 128896064640, 126642972544, 124384828672, 122121633024, 119853385600,
  117580086400, 115301735424, 113018332672, 110729878144, 108436371840, 106137813760, 103834203904, 101525542272, 99211828864, 96893063680,
  94569246720, 92240377984, 89906457472, 87567485184, 85223461120, 82874385280, 80520257664, 78161078272, 75796847104, 73427564160,
  71053229440, 68673842944, 66289404672, 63899914624, 61505372800, 59105779200, 56701133824, 54291436672, 51876687744, 49456887040,
  47032034560, 44602130304, 42167174272, 39727166464, 37282106880, 34831995520, 32376832384, 29916617472, 27451350784, 24981032320,
  22505662080, 20025240064, 17539766272, 15049240704, 12553663360, 10053034240, 7547353344, 5036620672, 2520836224, 0]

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
[0, 359604163, 718488821, 1076653974, 1434099622, 1790825765, 2146832403, 2502119536, 2856687164, 3210535287,
  3563663905, 3916073018, 4267762626, 4618732729, 4968983327, 5318514420, 5667326008, 6015418091, 6362790669, 6709443742,
  7055377310, 7400591373, 7745085931, 8088860984, 8431916532, 8774252575, 9115869114, 9456766148, 9796943677, 10136401701,
  10475140220, 10813159234, 11150458743, 11487038747, 11822899246, 12158040240, 12492461729, 12826163714, 13159146194, 13491409169,
  13822952639, 14153776604, 14483881064, 14813266019, 15141931469, 15469877414, 15797103854, 16123610789, 16449398219, 16774466144,
  17098814564, 17422443479, 17745352889, 18067542794, 18389013194, 18709764089, 19029795479, 19349107364, 19667699744, 19985572619,
  20302725989, 20619159854, 20934874213, 21249869067, 21564144416, 21877700260, 22190536599, 22502653432, 22814050760, 23124728583,
  23434686900, 23743925712, 24052445019, 24360244820, 24667325116, 24973685907, 25279327192, 25584248972, 25888451246, 26191934015,
  26494697279, 26796741037, 27098065290, 27398670037, 27698555279, 27997721015, 28296167246, 28593893971, 28890901191, 29187188905,
  29482757114, 29777605817, 30071735015, 30365144707, 30657834894, 30949805575, 31241056751, 31531588421, 31821400586, 32110493245,
  32398866399, 32686520048, 32973454191, 33259668829, 33545163962, 33829939589, 34113995711, 34397332328, 34679949440, 34961847047,
  35243025148, 35523483744, 35803222835, 36082242421, 36360542502, 36638123078, 36914984150, 37191125717, 37466547779, 37741250336,
  38015233389, 38288496937, 38561040980, 38832865519, 39103970553, 39374356083, 39644022108, 39912968629, 40181195645, 40448703157,
  40715491165, 40981559668, 41246908667, 41511538162, 41775448153, 42038638640, 42301109623, 42562861101, 42823893075, 43084205545,
  43343798511, 43602671973, 43860825931, 44118260385, 44374975335, 44630970781, 44886246723, 45140803161, 45394640094, 45647757523,
  45900155448, 46151833869, 46402792786, 46653032198, 46902552106, 47151352510, 47399433409, 47646794804, 47893436694, 48139359080,
  48384561961, 48629045337, 48872809209, 49115853576, 49358178438, 49599783795, 49840669647, 50080835993, 50320282834, 50559010170,
  50797018000, 51034306325, 51270875144, 51506724457, 51741854264, 51976264565, 52209955360, 52442926649, 52675178432, 52906710709,
  53137523479, 53367616743, 53596990500, 53825644750, 54053579493, 54280794730, 54507290460, 54733066682, 54958123397, 55182460605,
  55406078306, 55628976500, 55851155186, 56072614365, 56293354036, 56513374200, 56732674856, 56951256005, 57169117646, 57386259780,
  57602682406, 57818385525, 58033369136, 58247633240, 58461177837, 58674002926, 58886108508, 59097494583, 59308161151, 59518108212,
  59727335766, 59935843813, 60143632353, 60350701387, 60557050915, 60762680936, 60967591451, 61171782461, 61375253965, 61578005963,
  61780038456, 61981351444, 62181944928, 62381818907, 62580973382, 62779408353, 62977123820, 63174119783, 63370396243, 63565953200,
  63760790654, 63954908606, 64148307056, 64340986004, 64532945450, 64724185395, 64914705839, 65104506782, 65293588224, 65481950166,
  65669592607, 65856515548, 66042718989, 66228202931, 66412967373, 66597012315, 66780337758, 66962943702, 67144830147, 67325997093,
  67506444539, 67686172486, 67865180934, 68043469883, 68221039333, 68397889284, 68574019735, 68749430687, 68924122139, 69098094092,
  69271346545, 69443879497, 69615692949, 69786786900, 69957161350, 70126816299, 70295751746, 70463967691, 70631464134, 70798241074,
  70964298511, 71129636444, 71294254873, 71458153798, 71621333218, 71783793132, 71945533540, 72106554441, 72266855835, 72426437722,
  72585300101, 72743442971, 72900866332, 73057570183, 73213554523, 73368819352, 73523364670, 73677190476, 73830296769, 73982683549,
  74134350816, 74285298568, 74435526806, 74585035529, 74733824736, 74881894427, 75029244602, 75175875260, 75321786401, 75466978024,
  75611450130, 75755202718, 75898235787, 76040549338, 76182143370, 76323017884, 76463172879, 76602608355, 76741324312, 76879320751,
  77016597671, 77153155072, 77288992955, 77424111320, 77558510167, 77692189497, 77825149310, 77957389607, 78088910388, 78219711653,
  78349793404, 78479155641, 78607798364, 78735721575, 78862925274, 78989409463, 79115174142, 79240219313, 79364544976, 79488151133,
  79611037784, 79733204931, 79854652576, 79975380719, 80095389362, 80214678507, 80333248154, 80451098306, 80568228963, 80684640128,
  80800331801, 80915303985, 81029556681, 81143089890, 81255903614, 81367997855, 81479372614, 81590027892, 81699963691, 81809180012,
  81917676857, 82025454227, 82132512123, 82238850547, 82344469499, 82449368980, 82553548991, 82657009533, 82759750606, 82861772211,
  82963074347, 83063657015, 83163520215, 83262663946, 83361088208, 83458793001, 83555778323, 83652044174, 83747590552, 83842417457,
  83936524887, 84029912840, 84122581314, 84214530308, 84305759820, 84396269847, 84486060387, 84575131438, 84663482997, 84751115061,
  84838027628, 84924220695, 85009694259, 85094448317, 85178482866, 85261797902, 85344393423, 85426269425, 85507425905, 85587862860,
  85667580286, 85746578180, 85824856539, 85902415359, 85979254638, 86055374372, 86130774558, 86205455193, 86279416274, 86352657798,
  86425179763, 86496982165, 86568065002, 86638428272, 86708071972, 86776996101, 86845200656, 86912685636, 86979451039, 87045496863,
  87110823107, 87175429771, 87239316853, 87302484353, 87364932271, 87426660606, 87487669359, 87547958530, 87607528120, 87666378129,
  87724508559, 87781919411, 87838610687, 87894582389, 87949834520, 88004367081, 88058180076, 88111273508, 88163647380, 88215301695,
  88266236458, 88316451673, 88365947345, 88414723478, 88462780077, 88510117148, 88556734696, 88602632727, 88647811246, 88692270261,
  88736009777, 88779029802, 88821330342, 88862911404, 88903772996, 88943915125, 88983337799, 89022041025, 89060024812, 89097289167,
  89133834098, 89169659613, 89204765721, 89239152429, 89272819745, 89305767678, 89337996235, 89369505425, 89400295255, 89430365732,
  89459716864, 89488348659, 89516261123, 89543454262, 89569928083, 89595682592, 89620717794, 89645033694, 89668630296, 89691507604,
  89713665621, 89735104350, 89755823792, 89775823949, 89795104820, 89813666404, 89831508699, 89848631702, 89865035408, 89880719812,
  89895684906, 89909930682, 89923457130, 89936264237, 89948351990, 89959720374, 89970369372, 89980298967, 89989509140, 89997999872,
  90005771143, 90012822931, 90019155215, 90024767974, 90029661185, 90033834825, 90037288873, 90040023305, 90042038100, 90043333235,
  90043908688, 90043764438, 90042900464, 90041316745, 90039013261, 90035989993, 90032246922, 90027784030, 90022601300, 90016698717,
  90010076265, 90002733930, 89994671700, 89985889562, 89976387506, 89966165522, 89955223602, 89943561739, 89931179927, 89918078162,
  89904256441, 89889714762, 89874453125, 89858471531, 89841769982, 89824348482, 89806207037, 89787345655, 89767764344, 89747463114,
  89726441976, 89704700944, 89682240033, 89659059258, 89635158638, 89610538191, 89585197938, 89559137901, 89532358103, 89504858569,
  89476639324, 89447700396, 89418041812, 89387663603, 89356565798, 89324748430, 89292211531, 89258955134, 89224979274, 89190283987,
  89154869308, 89118735274, 89081881923, 89044309293, 89006017422, 88967006350, 88927276116, 88886826759, 88845658319, 88803770837,
  88761164352, 88717838904, 88673794532, 88629031276, 88583549175, 88537348267, 88490428590, 88442790181, 88394433077, 88345357312,
  88295562921, 88245049937, 88193818391, 88141868313, 88089199731, 88035812672, 87981707161, 87926883220, 87871340869, 87815080126,
  87758101005, 87700403519, 87641987678, 87582853487, 87523000949, 87462430062, 87401140822, 87339133220, 87276407243, 87212962872,
  87148800086, 87083918856, 87018319149, 86952000927, 86884964144, 86817208750, 86748734687, 86679541890, 86609630287, 86538999797,
  86467650333, 86395581798, 86322794085, 86249287078, 86175060651, 86100114667, 86024448977, 85948063419, 85870957819, 85793131989,
  85714585724, 85635318804, 85555330990, 85474622062, 85393191819, 85311040076, 85228166664, 85144571431, 85060254240, 84975214975,
  84889453531, 84802969817, 84715763757, 84627835289, 84539184364, 84449810947, 84359715016, 84268896561, 84177355584, 84085092098,
  83992106129, 83898397712, 83803966895, 83708813734, 83612938295, 83516340654, 83419020897, 83320979117, 83222215416, 83122729904,
  83022522698, 82921593923, 82819943711, 82717572200, 82614479535, 82510665867, 82406131351, 82300876148, 82194900424, 82088204349,
  81980788098, 81872651848, 81763795781, 81654220086, 81543924966, 81432910623, 81321177263, 81208725091, 81095554313, 80981665135,
  80867057764, 80751732404, 80635689265, 80518928555, 80401450480, 80283255243, 80164343045, 80044714084, 79924368555, 79803306649,
  79681528553, 79559034450, 79435824518, 79311898931, 79187257857, 79061901458, 78935829890, 78809043303, 78681541843, 78553325650,
  78424394854, 78294749578, 78164389935, 78033316029, 77901527956, 77769025800, 77635809636, 77501879527, 77367235524, 77231877667,
  77095805984, 76959020490, 76821521184, 76683308055, 76544381078, 76404740209, 76264385391, 76123316550, 75981533593, 75839036413,
  75695824881, 75551898853, 75407258162, 75261902622, 75115832026, 74969046145, 74821544728, 74673327499, 74524394158, 74374744379,
  74224377810, 74073294072, 73921492756, 73768973424, 73615735609, 73461778810, 73307102493, 73151706090, 72995588993, 72838750559,
  72681190102, 72522906896, 72363900170, 72204169106, 72043712839, 71882530452, 71720620974, 71557983377, 71394616572, 71230519404,
  71065690652, 70900129019, 70733833131, 70566801529, 70399032661, 70230524876, 70061276414, 69891285392, 69720549794, 69549067450,
  69376836016, 69203852938, 69030120338, 68855640384, 68680415124, 68504446445, 68327736279, 68150286522, 67972099753, 67793177190,
  67613520660, 67433131952, 67252012818, 67070164973, 66887590095, 66704289823, 66520265760, 66335519426, 66150052348, 65963866017,
  65776961886, 65589341369, 65401005842, 65211956597, 65022194935, 64831722118, 64640539371, 64448647878, 64256048737, 64062743056,
  63868731905, 63674016313, 63478597270, 63282475727, 63085652594, 62888128742, 62689904947, 62490981999, 62291360647, 62091041598,
  61890025518, 61688313031, 61485905394, 61282804379, 61079010352, 60874523748, 60669344844, 60463473871, 60256911135, 60049656777,
  59841710893, 59633074262, 59423746880, 59213728695, 59003019607, 58791619468, 58579528080, 58366745195, 58153270647, 57939104085,
  57724245105, 57508693251, 57292448152, 57075509241, 56857875896, 56639547583, 56420523564, 56200803484, 55980386633, 55759272087,
  55537458860, 55314945904, 55091732103, 54867816438, 54643197658, 54417874444, 54191845405, 53965109078, 53737664097, 53509508845,
  53280641628, 53051060669, 52820764374, 52589750935, 52358018056, 52125563771, 51892385925, 51658482094, 51423850071, 51188487205,
  50952391136, 50715558950, 50477987920, 50239675118, 50000617477, 49760811833, 49520254858, 49278943055, 49036872808, 48794040346,
  48550441740, 48306072909, 48060929553, 47815007376, 47568301688, 47320807591, 47072519966, 46823433460, 46573542465, 46322841111,
  46071323239, 45818982388, 45565811766, 45311804315, 45056952478, 44801248282, 44544683299, 44287248600, 44028934704, 43769731523,
  43509628289, 43248613503, 42986674748, 42723798618, 42459970562, 42195174684, 41929393497, 41662607560, 41394795028, 41125930992,
  40855985754, 40585564868, 40314676256, 40043306539, 39771436732, 39499074778, 39226217795, 38952956479, 38679116529, 38404778231,
  38129938574, 37854594505, 37578742928, 37302380705, 37025504655, 36748111551, 36470192219, 36191749246, 35912779263, 35633278854,
  35353244551, 35072672834, 34791553942, 34509890447, 34227678667, 33944914877, 33661595269, 33377709521, 33093260192, 32808243318,
  32522654843, 32236490659, 31949746591, 31662418396, 31374501757, 31085985360, 30796871679, 30507156175, 30216834229, 29925901141,
  29634352130, 29342270102, 29049723435, 28756530790, 28462701780, 28168216126, 27873068328, 27577268173, 27280794573, 26983641734,
  26685898774, 26387464499, 26088332730, 25788497190, 25487951441, 25186688928, 24884702973, 24582003874, 24278567469, 23974386636,
  23669454059, 23363780292, 23057339656, 22750124361, 22442145115, 22133374979, 21823863147, 21513562760, 21202445563, 20890502550,
  20577724443, 20264101746, 19949645569, 19634325001, 19318129760, 19001049306, 18683072758, 18364211428, 18044431301, 17723720522,
  17402066902, 17079492183, 16755967215, 16431426615, 16105910931, 15779393691, 15451837780, 15123269057, 14793627362, 14462948119,
  14131156932, 13798275003, 13464273540, 13129131721, 12792833635, 12455355009, 12116670366, 11776760808, 11435602701, 11093171546,
  10749443618, 10404386606, 10057996474, 9710217891, 9361019028, 9010366326, 8658224052, 8304554011, 7949316424, 7592467735,
  7233962519, 6873751437, 6511793043, 6148015473, 5782356928, 5414750381, 5045122309, 4673392023, 4299471097, 3923260971,
  3544656083, 3163525339, 2779727775, 2393101287, 2003456291, 1610570265, 1214171549, 813928364, 409420245, 0]

private def eVec130 : List Nat :=
[0, 3860374, 7717381, 11570987, 15421155, 19267849, 23111034, 26950675, 30786735, 34619179,
  38447971, 42273077, 46094461, 49912088, 53725923, 57535930, 61342074, 65144321, 68942636, 72736983,
  76527329, 80313638, 84095876, 87874008, 91648000, 95417818, 99183426, 102944792, 106701880, 110454657,
  114203088, 117947140, 121686779, 125421970, 129152681, 132878877, 136600526, 140317592, 144030044, 147737847,
  151440969, 155139375, 158833034, 162521911, 166205975, 169885191, 173559528, 177228952, 180893431, 184552932,
  188207423, 191856871, 195501243, 199140509, 202774635, 206403589, 210027339, 213645853, 217259100, 220867048,
  224469664, 228066917, 231658776, 235245209, 238826185, 242401673, 245971640, 249536057, 253094892, 256648113,
  260195691, 263737594, 267273792, 270804253, 274328948, 277847846, 281360916, 284868129, 288369453, 291864859,
  295354317, 298837796, 302315267, 305786701, 309252067, 312711335, 316164477, 319611462, 323052262, 326486847,
  329915188, 333337255, 336753021, 340162455, 343565529, 346962215, 350352483, 353736305, 357113653, 360484498,
  363848812, 367206567, 370557734, 373902285, 377240194, 380571431, 383895969, 387213780, 390524837, 393829112,
  397126578, 400417208, 403700974, 406977850, 410247807, 413510820, 416766862, 420015905, 423257923, 426492890,
  429720779, 432941563, 436155217, 439361714, 442561029, 445753134, 448938005, 452115616, 455285940, 458448952,
  461604627, 464752939, 467893864, 471027375, 474153447, 477272056, 480383177, 483486784, 486582854, 489671361,
  492752280, 495825588, 498891261, 501949273, 504999600, 508042219, 511077106, 514104237, 517123587, 520135134,
  523138853, 526134722, 529122717, 532102815, 535074992, 538039225, 540995492, 543943769, 546884034, 549816265,
  552740438, 555656531, 558564522, 561464388, 564356107, 567239658, 570115018, 572982166, 575841079, 578691736,
  581534116, 584368197, 587193957, 590011376, 592820431, 595621104, 598413371, 601197213, 603972608, 606739536,
  609497977, 612247910, 614989315, 617722171, 620446459, 623162158, 625869248, 628567710, 631257524, 633938671,
  636611130, 639274883, 641929910, 644576191, 647213709, 649842444, 652462377, 655073489, 657675761, 660269176,
  662853715, 665429358, 667996089, 670553889, 673102739, 675642623, 678173521, 680695417, 683208293, 685712131,
  688206914, 690692625, 693169246, 695636761, 698095152, 700544402, 702984496, 705415415, 707837144, 710249667,
  712652966, 715047025, 717431830, 719807362, 722173608, 724530550, 726878173, 729216462, 731545401, 733864974,
  736175167, 738475964, 740767351, 743049311, 745321832, 747584897, 749838492, 752082602, 754317214, 756542313,
  758757885, 760963916, 763160391, 765347297, 767524620, 769692347, 771850463, 773998956, 776137813, 778267019,
  780386563, 782496430, 784596608, 786687085, 788767847, 790838882, 792900177, 794951721, 796993501, 799025505,
  801047721, 803060137, 805062741, 807055521, 809038466, 811011565, 812974806, 814928178, 816871669, 818805269,
  820728967, 822642751, 824546612, 826440539, 828324520, 830198546, 832062607, 833916692, 835760791, 837594895,
  839418993, 841233076, 843037133, 844831157, 846615137, 848389063, 850152927, 851906720, 853650433, 855384057,
  857107582, 858821002, 860524306, 862217486, 863900535, 865573444, 867236205, 868888810, 870531251, 872163520,
  873785610, 875397513, 876999222, 878590729, 880172028, 881743110, 883303970, 884854600, 886394993, 887925143,
  889445043, 890954687, 892454068, 893943180, 895422018, 896890574, 898348844, 899796821, 901234499, 902661874,
  904078939, 905485689, 906882120, 908268225, 909644000, 911009439, 912364539, 913709294, 915043700, 916367752,
  917681446, 918984777, 920277742, 921560336, 922832555, 924094396, 925345855, 926586928, 927817611, 929037902,
  930247796, 931447292, 932636384, 933815072, 934983351, 936141219, 937288673, 938425711, 939552330, 940668528,
  941774303, 942869652, 943954574, 945029067, 946093128, 947146756, 948189949, 949222707, 950245027, 951256908,
  952258350, 953249350, 954229908, 955200024, 956159696, 957108923, 958047706, 958976043, 959893935, 960801381,
  961698381, 962584935, 963461043, 964326705, 965181922, 966026693, 966861020, 967684903, 968498342, 969301340,
  970093895, 970876010, 971647685, 972408922, 973159722, 973900087, 974630018, 975349516, 976058584, 976757223,
  977445435, 978123223, 978790588, 979447532, 980094059, 980730170, 981355868, 981971156, 982576036, 983170512,
  983754586, 984328262, 984891542, 985444430, 985986930, 986519044, 987040777, 987552132, 988053112, 988543723,
  989023967, 989493850, 989953374, 990402545, 990841367, 991269844, 991687982, 992095784, 992493255, 992880401,
  993257227, 993623737, 993979937, 994325832, 994661427, 994986729, 995301742, 995606473, 995900927, 996185110,
  996459029, 996722689, 996976096, 997219257, 997452178, 997674867, 997887328, 998089570, 998281598, 998463420,
  998635043, 998796474, 998947720, 999088788, 999219686, 999340422, 999451002, 999551434, 999641727, 999721888,
  999791925, 999851846, 999901659, 999941372, 999970995, 999990535, 1000000000, 999999400, 999988743, 999968037,
  999937292, 999896517, 999845721, 999784913, 999714102, 999633297, 999542508, 999441745, 999331017, 999210333,
  999079704, 998939140, 998788650, 998628244, 998457932, 998277726, 998087634, 997887668, 997677838, 997458154,
  997228627, 996989268, 996740088, 996481097, 996212307, 995933729, 995645373, 995347251, 995039375, 994721755,
  994394403, 994057331, 993710551, 993354074, 992987912, 992612077, 992226581, 991831436, 991426654, 991012248,
  990588231, 990154613, 989711409, 989258631, 988796291, 988324402, 987842978, 987352031, 986851574, 986341621,
  985822184, 985293278, 984754916, 984207111, 983649877, 983083228, 982507177, 981921738, 981326926, 980722754,
  980109237, 979486389, 978854225, 978212758, 977562003, 976901976, 976232690, 975554160, 974866402, 974169430,
  973463259, 972747905, 972023382, 971289706, 970546893, 969794957, 969033915, 968263782, 967484573, 966696305,
  965898994, 965092655, 964277304, 963452957, 962619631, 961777343, 960926107, 960065941, 959196861, 958318884,
  957432027, 956536305, 955631737, 954718338, 953796126, 952865118, 951925331, 950976781, 950019487, 949053465,
  948078733, 947095308, 946103208, 945102451, 944093053, 943075033, 942048408, 941013197, 939969417, 938917085,
  937856221, 936786842, 935708966, 934622611, 933527796, 932424539, 931312858, 930192772, 929064300, 927927459,
  926782268, 925628746, 924466912, 923296784, 922118381, 920931722, 919736826, 918533712, 917322399, 916102906,
  914875251, 913639455, 912395535, 911143512, 909883405, 908615233, 907339016, 906054772, 904762521, 903462283,
  902154077, 900837922, 899513840, 898181848, 896841966, 895494215, 894138614, 892775183, 891403941, 890024909,
  888638106, 887243553, 885841268, 884431273, 883013587, 881588231, 880155226, 878714591, 877266349, 875810519,
  874347123, 872876182, 871397717, 869911750, 868418302, 866917395, 865409051, 863893291, 862370137, 860839612,
  859301738, 857756537, 856204031, 854644243, 853077195, 851502910, 849921411, 848332720, 846736860, 845133854,
  843523726, 841906497, 840282192, 838650834, 837012445, 835367050, 833714671, 832055331, 830389056, 828715867,
  827035789, 825348844, 823655058, 821954453, 820247054, 818532883, 816811966, 815084325, 813349985, 811608969,
  809861302, 808107008, 806346110, 804578633, 802804600, 801024036, 799236964, 797443410, 795643396, 793836948,
  792024089, 790204843, 788379235, 786547288, 784709027, 782864477, 781013660, 779156602, 777293327, 775423858,
  773548220, 771666437, 769778533, 767884533, 765984460, 764078339, 762166193, 760248048, 758323926, 756393852,
  754457851, 752515945, 750568159, 748614518, 746655044, 744689763, 742718697, 740741872, 738759310, 736771035,
  734777072, 732777445, 730772176, 728761290, 726744810, 724722761, 722695165, 720662046, 718623429, 716579335,
  714529790, 712474816, 710414437, 708348677, 706277557, 704201103, 702119337, 700032282, 697939961, 695842398,
  693739616, 691631638, 689518486, 687400184, 685276755, 683148221, 681014606, 678875931, 676732221, 674583497,
  672429781, 670271098, 668107468, 665938915, 663765461, 661587129, 659403939, 657215916, 655023081, 652825456,
  650623063, 648415924, 646204076, 643987555, 641766397, 639540638, 637310313, 635075456, 632836104, 630592290,
  628344049, 626091415, 623834422, 621573103, 619307491, 617037620, 614763522, 612485231, 610202777, 607916193,
  605625511, 603330763, 601031979, 598729191, 596422429, 594111725, 591797108, 589478608, 587156256, 584830081,
  582500112, 580166379, 577828910, 575487735, 573142881, 570794378, 568442252, 566086533, 563727248, 561364423,
  558998087, 556628266, 554254988, 551878278, 549498163, 547114669, 544727823, 542337650, 539944176, 537547426,
  535147425, 532744198, 530337771, 527928167, 525515412, 523099529, 520680542, 518258476, 515833353, 513405199,
  510974035, 508539885, 506102772, 503662719, 501219748, 498773882, 496325144, 493873554, 491419136, 488961910,
  486501899, 484039124, 481573606, 479105367, 476634426, 474160806, 471684526, 469205608, 466724070, 464239934,
  461753220, 459263947, 456772135, 454277804, 451780972, 449281660, 446779886, 444275669, 441769028, 439259981,
  436748548, 434234746, 431718594, 429200110, 426679311, 424156216, 421630842, 419103207, 416573328, 414041222,
  411506907, 408970399, 406431716, 403890873, 401347889, 398802778, 396255558, 393706245, 391154855, 388601404,
  386045907, 383488381, 380928840, 378367302, 375803780, 373238290, 370670848, 368101468, 365530165, 362956954,
  360381850, 357804867, 355226020, 352645322, 350062790, 347478435, 344892273, 342304317, 339714582, 337123080,
  334529826, 331936572, 329343318, 326750064, 324156810, 321563556, 318970302, 316377048, 313783794, 311190540,
  308597286, 306004032, 303410778, 300817524, 298224270, 295631016, 293037762, 290444508, 287851254, 285258000,
  282664746, 280071492, 277478238, 274884984, 272291730, 269698476, 267105222, 264511968, 261918714, 259325460,
  256732206, 254138952, 251545698, 248952444, 246359190, 243765936, 241172682, 238579428, 235986174, 233392920,
  230799666, 228206412, 225613158, 223019904, 220426650, 217833396, 215240142, 212646888, 210053634, 207460380,
  204867126, 202273872, 199680618, 197087364, 194494110, 191900856, 189307602, 186714348, 184121094, 181527840,
  178934586, 176341332, 173748078, 171154824, 168561570, 165968316, 163375062, 160781808, 158188554, 155595300,
  153002045, 150408790, 147815535, 145222280, 142629025, 140035770, 137442515, 134849260, 132256005, 129662750,
  127069495, 124476240, 121882985, 119289730, 116696475, 114103220, 111509965, 108916710, 106323455, 103730200,
  101136945, 98543690, 95950435, 93357180, 90763925, 88170670, 85577415, 82984160, 80390905, 77797650,
  75204395, 72611140, 70017885, 67424630, 64831375, 62238120, 59644865, 57051610, 54458355, 51865100,
  49271845, 46678590, 44085335, 41492080, 38898825, 36305570, 33712315, 31119060, 28525805, 25932550,
  23339295, 20746040, 18152785, 15559530, 12966275, 10373020, 7779765, 5186510, 2593255, 0]

private def u130 : List Nat :=
[0, 359604164, 718488822, 1076653975, 1434099623, 1790825766, 2146832404, 2502119537, 2856687165, 3210535288,
  3563663906, 3916073019, 4267762627, 4618732730, 4968983328, 5318514421, 5667326009, 6015418092, 6362790670, 6709443743,
  7055377311, 7400591374, 7745085932, 8088860985, 8431916534, 8774252577, 9115869116, 9456766150, 9796943679, 10136401703,
  10475140222, 10813159236, 11150458745, 11487038749, 11822899248, 12158040242, 12492461731, 12826163716, 13159146196, 13491409171,
  13822952641, 14153776606, 14483881066, 14813266021, 15141931471, 15469877416, 15797103856, 16123610791, 16449398221, 16774466147,
  17098814567, 17422443482, 17745352892, 18067542797, 18389013197, 18709764092, 19029795482, 19349107367, 19667699747, 19985572622,
  20302725992, 20619159857, 20934874216, 21249869070, 21564144419, 21877700263, 22190536602, 22502653435, 22814050763, 23124728586,
  23434686903, 23743925715, 24052445022, 24360244823, 24667325120, 24973685911, 25279327196, 25584248976, 25888451250, 26191934019,
  26494697283, 26796741041, 27098065294, 27398670041, 27698555283, 27997721019, 28296167250, 28593893975, 28890901195, 29187188909,
  29482757118, 29777605821, 30071735019, 30365144711, 30657834898, 30949805579, 31241056755, 31531588425, 31821400590, 32110493249,
  32398866404, 32686520053, 32973454196, 33259668834, 33545163967, 33829939594, 34113995716, 34397332333, 34679949445, 34961847052,
  35243025153, 35523483749, 35803222840, 36082242426, 36360542507, 36638123083, 36914984155, 37191125722, 37466547784, 37741250341,
  38015233394, 38288496942, 38561040985, 38832865524, 39103970558, 39374356088, 39644022113, 39912968634, 40181195651, 40448703163,
  40715491171, 40981559674, 41246908673, 41511538168, 41775448159, 42038638646, 42301109629, 42562861107, 42823893081, 43084205551,
  43343798517, 43602671979, 43860825937, 44118260391, 44374975341, 44630970787, 44886246729, 45140803167, 45394640100, 45647757529,
  45900155454, 46151833875, 46402792792, 46653032204, 46902552112, 47151352516, 47399433415, 47646794810, 47893436701, 48139359087,
  48384561968, 48629045344, 48872809216, 49115853583, 49358178445, 49599783802, 49840669654, 50080836000, 50320282841, 50559010177,
  50797018007, 51034306332, 51270875151, 51506724464, 51741854271, 51976264572, 52209955367, 52442926656, 52675178439, 52906710716,
  53137523486, 53367616750, 53596990507, 53825644757, 54053579500, 54280794737, 54507290467, 54733066689, 54958123404, 55182460612,
  55406078314, 55628976508, 55851155194, 56072614373, 56293354044, 56513374208, 56732674864, 56951256013, 57169117654, 57386259788,
  57602682414, 57818385533, 58033369144, 58247633248, 58461177845, 58674002934, 58886108516, 59097494591, 59308161159, 59518108220,
  59727335774, 59935843821, 60143632361, 60350701395, 60557050923, 60762680944, 60967591459, 61171782469, 61375253973, 61578005971,
  61780038464, 61981351452, 62181944936, 62381818915, 62580973390, 62779408361, 62977123828, 63174119792, 63370396252, 63565953209,
  63760790663, 63954908615, 64148307065, 64340986013, 64532945459, 64724185404, 64914705848, 65104506791, 65293588233, 65481950175,
  65669592616, 65856515557, 66042718998, 66228202940, 66412967382, 66597012324, 66780337767, 66962943711, 67144830156, 67325997102,
  67506444548, 67686172495, 67865180943, 68043469892, 68221039342, 68397889293, 68574019744, 68749430696, 68924122148, 69098094101,
  69271346554, 69443879506, 69615692958, 69786786909, 69957161359, 70126816308, 70295751755, 70463967700, 70631464143, 70798241084,
  70964298521, 71129636454, 71294254883, 71458153808, 71621333228, 71783793142, 71945533550, 72106554451, 72266855845, 72426437732,
  72585300111, 72743442981, 72900866342, 73057570193, 73213554533, 73368819362, 73523364680, 73677190486, 73830296779, 73982683559,
  74134350826, 74285298578, 74435526816, 74585035539, 74733824746, 74881894437, 75029244612, 75175875270, 75321786411, 75466978034,
  75611450140, 75755202728, 75898235797, 76040549348, 76182143380, 76323017894, 76463172889, 76602608365, 76741324322, 76879320761,
  77016597681, 77153155082, 77288992965, 77424111330, 77558510177, 77692189507, 77825149320, 77957389617, 78088910398, 78219711663,
  78349793414, 78479155651, 78607798374, 78735721585, 78862925285, 78989409474, 79115174153, 79240219324, 79364544987, 79488151144,
  79611037795, 79733204942, 79854652587, 79975380730, 80095389373, 80214678518, 80333248165, 80451098317, 80568228974, 80684640139,
  80800331812, 80915303996, 81029556692, 81143089901, 81255903625, 81367997866, 81479372625, 81590027903, 81699963702, 81809180023,
  81917676868, 82025454238, 82132512134, 82238850558, 82344469510, 82449368991, 82553549002, 82657009544, 82759750617, 82861772222,
  82963074358, 83063657026, 83163520226, 83262663957, 83361088219, 83458793012, 83555778334, 83652044185, 83747590563, 83842417468,
  83936524898, 84029912851, 84122581325, 84214530319, 84305759831, 84396269858, 84486060398, 84575131449, 84663483008, 84751115072,
  84838027639, 84924220706, 85009694270, 85094448328, 85178482877, 85261797913, 85344393434, 85426269436, 85507425916, 85587862871,
  85667580297, 85746578191, 85824856550, 85902415370, 85979254649, 86055374383, 86130774569, 86205455204, 86279416285, 86352657809,
  86425179774, 86496982176, 86568065013, 86638428283, 86708071983, 86776996112, 86845200667, 86912685647, 86979451050, 87045496874,
  87110823118, 87175429782, 87239316864, 87302484364, 87364932282, 87426660617, 87487669370, 87547958541, 87607528131, 87666378140,
  87724508570, 87781919422, 87838610698, 87894582400, 87949834531, 88004367092, 88058180087, 88111273519, 88163647391, 88215301706,
  88266236469, 88316451684, 88365947356, 88414723489, 88462780088, 88510117159, 88556734707, 88602632738, 88647811257, 88692270272,
  88736009788, 88779029813, 88821330353, 88862911415, 88903773007, 88943915136, 88983337810, 89022041036, 89060024823, 89097289178,
  89133834109, 89169659624, 89204765732, 89239152440, 89272819756, 89305767689, 89337996246, 89369505436, 89400295266, 89430365743,
  89459716875, 89488348670, 89516261134, 89543454273, 89569928094, 89595682603, 89620717805, 89645033705, 89668630307, 89691507615,
  89713665632, 89735104361, 89755823803, 89775823960, 89795104831, 89813666415, 89831508710, 89848631713, 89865035419, 89880719823,
  89895684917, 89909930693, 89923457141, 89936264248, 89948352001, 89959720385, 89970369383, 89980298978, 89989509151, 89997999883,
  90005771154, 90012822942, 90019155226, 90024767985, 90029661196, 90033834836, 90037288884, 90040023316, 90042038111, 90043333246,
  90043908699, 90043764449, 90042900475, 90041316756, 90039013272, 90035990004, 90032246933, 90027784041, 90022601311, 90016698728,
  90010076276, 90002733941, 89994671711, 89985889573, 89976387517, 89966165533, 89955223613, 89943561750, 89931179938, 89918078173,
  89904256452, 89889714773, 89874453136, 89858471542, 89841769993, 89824348493, 89806207048, 89787345666, 89767764355, 89747463125,
  89726441987, 89704700955, 89682240044, 89659059269, 89635158649, 89610538202, 89585197949, 89559137912, 89532358114, 89504858580,
  89476639335, 89447700407, 89418041823, 89387663614, 89356565809, 89324748441, 89292211542, 89258955145, 89224979285, 89190283998,
  89154869319, 89118735285, 89081881934, 89044309304, 89006017433, 88967006361, 88927276127, 88886826770, 88845658330, 88803770848,
  88761164363, 88717838915, 88673794543, 88629031287, 88583549186, 88537348278, 88490428601, 88442790192, 88394433088, 88345357323,
  88295562932, 88245049948, 88193818402, 88141868324, 88089199742, 88035812683, 87981707172, 87926883231, 87871340880, 87815080137,
  87758101016, 87700403530, 87641987689, 87582853498, 87523000960, 87462430073, 87401140833, 87339133231, 87276407254, 87212962883,
  87148800097, 87083918867, 87018319160, 86952000938, 86884964155, 86817208760, 86748734697, 86679541900, 86609630297, 86538999807,
  86467650343, 86395581808, 86322794095, 86249287088, 86175060661, 86100114677, 86024448987, 85948063429, 85870957829, 85793131999,
  85714585734, 85635318814, 85555331000, 85474622072, 85393191829, 85311040086, 85228166674, 85144571441, 85060254250, 84975214985,
  84889453541, 84802969827, 84715763767, 84627835299, 84539184374, 84449810957, 84359715026, 84268896571, 84177355594, 84085092108,
  83992106139, 83898397722, 83803966905, 83708813744, 83612938305, 83516340664, 83419020907, 83320979127, 83222215426, 83122729914,
  83022522708, 82921593933, 82819943721, 82717572210, 82614479545, 82510665877, 82406131361, 82300876158, 82194900434, 82088204359,
  81980788108, 81872651858, 81763795791, 81654220096, 81543924976, 81432910633, 81321177272, 81208725100, 81095554322, 80981665144,
  80867057773, 80751732413, 80635689274, 80518928564, 80401450489, 80283255252, 80164343054, 80044714093, 79924368564, 79803306658,
  79681528562, 79559034459, 79435824527, 79311898940, 79187257866, 79061901467, 78935829899, 78809043312, 78681541852, 78553325659,
  78424394863, 78294749587, 78164389944, 78033316038, 77901527965, 77769025809, 77635809645, 77501879536, 77367235533, 77231877676,
  77095805993, 76959020499, 76821521193, 76683308064, 76544381087, 76404740218, 76264385400, 76123316559, 75981533602, 75839036422,
  75695824890, 75551898862, 75407258171, 75261902631, 75115832034, 74969046153, 74821544736, 74673327507, 74524394166, 74374744387,
  74224377818, 74073294080, 73921492764, 73768973432, 73615735617, 73461778818, 73307102501, 73151706098, 72995589001, 72838750567,
  72681190110, 72522906904, 72363900178, 72204169114, 72043712847, 71882530460, 71720620982, 71557983385, 71394616580, 71230519412,
  71065690660, 70900129027, 70733833139, 70566801537, 70399032669, 70230524884, 70061276422, 69891285400, 69720549802, 69549067458,
  69376836024, 69203852946, 69030120346, 68855640392, 68680415132, 68504446453, 68327736287, 68150286529, 67972099760, 67793177197,
  67613520667, 67433131959, 67252012825, 67070164980, 66887590102, 66704289830, 66520265767, 66335519433, 66150052355, 65963866024,
  65776961893, 65589341376, 65401005849, 65211956604, 65022194942, 64831722125, 64640539378, 64448647885, 64256048744, 64062743063,
  63868731912, 63674016320, 63478597277, 63282475734, 63085652601, 62888128749, 62689904954, 62490982006, 62291360654, 62091041605,
  61890025525, 61688313038, 61485905401, 61282804386, 61079010359, 60874523755, 60669344850, 60463473877, 60256911141, 60049656783,
  59841710899, 59633074268, 59423746886, 59213728701, 59003019613, 58791619474, 58579528086, 58366745201, 58153270653, 57939104091,
  57724245111, 57508693257, 57292448158, 57075509247, 56857875902, 56639547589, 56420523570, 56200803490, 55980386639, 55759272093,
  55537458866, 55314945910, 55091732109, 54867816444, 54643197664, 54417874450, 54191845411, 53965109084, 53737664103, 53509508851,
  53280641634, 53051060675, 52820764380, 52589750940, 52358018061, 52125563776, 51892385930, 51658482099, 51423850076, 51188487210,
  50952391141, 50715558955, 50477987925, 50239675123, 50000617482, 49760811838, 49520254863, 49278943060, 49036872813, 48794040351,
  48550441745, 48306072914, 48060929558, 47815007381, 47568301693, 47320807596, 47072519971, 46823433465, 46573542470, 46322841116,
  46071323244, 45818982393, 45565811771, 45311804320, 45056952483, 44801248287, 44544683304, 44287248605, 44028934709, 43769731527,
  43509628293, 43248613507, 42986674752, 42723798622, 42459970566, 42195174688, 41929393501, 41662607564, 41394795032, 41125930996,
  40855985758, 40585564872, 40314676260, 40043306543, 39771436736, 39499074782, 39226217799, 38952956483, 38679116533, 38404778235,
  38129938578, 37854594509, 37578742932, 37302380709, 37025504659, 36748111555, 36470192223, 36191749250, 35912779267, 35633278858,
  35353244555, 35072672838, 34791553946, 34509890451, 34227678670, 33944914880, 33661595272, 33377709524, 33093260195, 32808243321,
  32522654846, 32236490662, 31949746594, 31662418399, 31374501760, 31085985363, 30796871682, 30507156178, 30216834232, 29925901144,
  29634352133, 29342270105, 29049723438, 28756530793, 28462701783, 28168216129, 27873068331, 27577268176, 27280794576, 26983641737,
  26685898777, 26387464502, 26088332733, 25788497193, 25487951444, 25186688931, 24884702976, 24582003877, 24278567472, 23974386638,
  23669454061, 23363780294, 23057339658, 22750124363, 22442145117, 22133374981, 21823863149, 21513562762, 21202445565, 20890502552,
  20577724445, 20264101748, 19949645571, 19634325003, 19318129762, 19001049308, 18683072760, 18364211430, 18044431303, 17723720524,
  17402066904, 17079492185, 16755967217, 16431426617, 16105910933, 15779393693, 15451837782, 15123269059, 14793627364, 14462948121,
  14131156934, 13798275005, 13464273542, 13129131723, 12792833636, 12455355010, 12116670367, 11776760809, 11435602702, 11093171547,
  10749443619, 10404386607, 10057996475, 9710217892, 9361019029, 9010366327, 8658224053, 8304554012, 7949316425, 7592467736,
  7233962520, 6873751438, 6511793044, 6148015474, 5782356929, 5414750382, 5045122310, 4673392024, 4299471098, 3923260972,
  3544656084, 3163525340, 2779727776, 2393101288, 2003456292, 1610570266, 1214171550, 813928365, 409420246, 0]

private def c170_m0 : List Nat :=
[0, 307562783, 614518678, 920867606, 1226609488, 1531744244, 1836271796, 2140192065, 2443504973, 2746210442,
  3048308393, 3349798749, 3650681432, 3950956364, 4250623468, 4549682667, 4848133884, 5145977042, 5443212065, 5739838876,
  6035857399, 6331267558, 6626069278, 6920262482, 7213847096, 7506823044, 7799190251, 8090948642, 8382098143, 8672638679,
  8962570175, 9251892558, 9540605754, 9828709689, 10116204290, 10403089484, 10689365197, 10975031357, 11260087891, 11544534726,
  11828371790, 12111599011, 12394216318, 12676223638, 12957620900, 13238408033, 13518584966, 13798151628, 14077107949, 14355453858,
  14633189284, 14910314158, 15186828410, 15462731970, 15738024770, 16012706739, 16286777809, 16560237912, 16833086978, 17105324940,
  17376951729, 17647967278, 17918371519, 18188164385, 18457345808, 18725915722, 18993874059, 19261220754, 19527955740, 19794078951,
  20059590321, 20324489785, 20588777277, 20852452732, 21115516086, 21377967274, 21639806231, 21901032893, 22161647197, 22421649078,
  22681038474, 22939815321, 23197979556, 23455531116, 23712469939, 23968795963, 24224509126, 24479609367, 24734096623, 24987970834,
  25241231939, 25493879877, 25745914588, 25997336011, 26248144087, 26498338756, 26747919958, 26996887635, 27245241727, 27492982176,
  27740108924, 27986621912, 28232521083, 28477806380, 28722477744, 28966535119, 29209978449, 29452807676, 29695022745, 29936623600,
  30177610185, 30417982444, 30657740323, 30896883766, 31135412719, 31373327128, 31610626938, 31847312096, 32083382549, 32318838243,
  32553679125, 32787905142, 33021516242, 33254512373, 33486893483, 33718659521, 33949810435, 34180346174, 34410266687, 34639571924,
  34868261834, 35096336367, 35323795474, 35550639105, 35776867211, 36002479743, 36227476652, 36451857890, 36675623408, 36898773159,
  37121307095, 37343225168, 37564527331, 37785213537, 38005283740, 38224737893, 38443575949, 38661797863, 38879403589, 39096393081,
  39312766294, 39528523182, 39743663701, 39958187806, 40172095453, 40385386597, 40598061194, 40810119200, 41021560571, 41232385263,
  41442593234, 41652184440, 41861158838, 42069516385, 42277257038, 42484380755, 42690887493, 42896777210, 43102049864, 43306705414,
  43510743817, 43714165032, 43916969018, 44119155733, 44320725137, 44521677189, 44722011848, 44921729073, 45120828824, 45319311061,
  45517175745, 45714422835, 45911052292, 46107064076, 46302458149, 46497234471, 46691393004, 46884933709, 47077856547, 47270161480,
  47461848471, 47652917482, 47843368475, 48033201413, 48222416259, 48411012975, 48598991526, 48786351875, 48973093986, 49159217823,
  49344723350, 49529610532, 49713879334, 49897529721, 50080561658, 50262975111, 50444770046, 50625946429, 50806504227, 50986443407,
  51165763935, 51344465779, 51522548907, 51700013287, 51876858887, 52053085675, 52228693621, 52403682693, 52578052862, 52751804097,
  52924936368, 53097449646, 53269343902, 53440619107, 53611275232, 53781312250, 53950730133, 54119528853, 54287708383, 54455268697,
  54622209769, 54788531572, 54954234081, 55119317271, 55283781117, 55447625594, 55610850679, 55773456348, 55935442577, 56096809344,
  56257556626, 56417684401, 56577192647, 56736081343, 56894350468, 57052000001, 57209029922, 57365440211, 57521230849, 57676401818,
  57830953098, 57984884671, 58138196520, 58290888627, 58442960975, 58594413548, 58745246329, 58895459303, 59045052454, 59194025767,
  59342379228, 59490112823, 59637226537, 59783720357, 59929594270, 60074848263, 60219482324, 60363496441, 60506890603, 60649664798,
  60791819015, 60933353244, 61074267474, 61214561696, 61354235900, 61493290077, 61631724218, 61769538315, 61906732359, 62043306343,
  62179260259, 62314594099, 62449307856, 62583401524, 62716875096, 62849728566, 62981961927, 63113575174, 63244568301, 63374941303,
  63504694174, 63633826910, 63762339506, 63890231956, 64017504257, 64144156404, 64270188392, 64395600217, 64520391876, 64644563364,
  64768114677, 64891045810, 65013356760, 65135047523, 65256118095, 65376568472, 65496398649, 65615608622, 65734198387, 65852167939,
  65969517273, 66086246385, 66202355269, 66317843920, 66432712332, 66546960499, 66660588414, 66773596071, 66885983463, 66997750581,
  67108897418, 67219423965, 67329330212, 67438616150, 67547281767, 67655327053, 67762751996, 67869556583, 67975740803, 68081304642,
  68186248088, 68290571128, 68394273748, 68497355935, 68599817675, 68701658955, 68802879762, 68903480083, 69003459904, 69102819212,
  69201557994, 69299676238, 69397173931, 69494051062, 69590307619, 69685943590, 69780958965, 69875353733, 69969127885, 70062281410,
  70154814301, 70246726548, 70338018144, 70428689082, 70518739355, 70608168958, 70696977885, 70785166132, 70872733696, 70959680573,
  71046006761, 71131712259, 71216797066, 71301261182, 71385104609, 71468327348, 71550929402, 71632910774, 71714271469, 71795011492,
  71875130849, 71954629548, 72033507597, 72111765004, 72189401780, 72266417935, 72342813482, 72418588433, 72493742801, 72568276602,
  72642189850, 72715482563, 72788154758, 72860206453, 72931637667, 73002448421, 73072638736, 73142208635, 73211158140, 73279487275,
  73347196066, 73414284538, 73480752718, 73546600634, 73611828314, 73676435788, 73740423085, 73803790237, 73866537276, 73928664235,
  73990171147, 74051058047, 74111324970, 74170971951, 74229999028, 74288406238, 74346193619, 74403361210, 74459909050, 74515837180,
  74571145641, 74625834475, 74679903723, 74733353429, 74786183636, 74838394388, 74889985729, 74940957704, 74991310359, 75041043739,
  75090157890, 75138652859, 75186528693, 75233785439, 75280423144, 75326441855, 75371841620, 75416622487, 75460784503, 75504327716,
  75547252174, 75589557925, 75631245017, 75672313497, 75712763413, 75752594811, 75791807739, 75830402243, 75868378369, 75905736163,
  75942475670, 75978596935, 76014100002, 76048984914, 76083251713, 76116900442, 76149931141, 76182343851, 76214138611, 76245315459,
  76275874431, 76305815564, 76335138891, 76363844446, 76391932261, 76419402365, 76446254788, 76472489556, 76498106694, 76523106226,
  76547488172, 76571252552, 76594399384, 76616928682, 76638840458, 76660134723, 76680811484, 76700870746, 76720312511, 76739136778,
  76757343542, 76774932797, 76791904532, 76808258732, 76823995380, 76839114454, 76853615929, 76867499774, 76880765955, 76893414433,
  76905445165, 76916858102, 76927653189, 76937830367, 76947389571, 76956330728, 76964653761, 76972358585, 76979445107, 76985913227,
  76991762838, 76996993822, 77001606052, 77005599411, 77008973792, 77011729098, 77013865244, 77015382155, 77016279763, 77016558010,
  77016216844, 77015256223, 77013676111, 77011476482, 77008657316, 77005218600, 77001160330, 76996482507, 76991185140, 76985268245,
  76978731844, 76971575966, 76963800645, 76955405923, 76946391846, 76936758467, 76926505845, 76915634043, 76904143133, 76892033190,
  76879304295, 76865956534, 76851989997, 76837404780, 76822200983, 76806378709, 76789938066, 76772879167, 76755202128, 76736907069,
  76717994114, 76698463390, 76678315028, 76657549162, 76636165930, 76614165473, 76591547933, 76568313457, 76544462193, 76519994294,
  76494909914, 76469209209, 76442892337, 76415959457, 76388410731, 76360246323, 76331466398, 76302071122, 76272060662, 76241435188,
  76210194869, 76178339876, 76145870381, 76112786555, 76079088572, 76044776604, 76009850824, 75974311405, 75938158520, 75901392342,
  75864013044, 75826020797, 75787415773, 75748198142, 75708368074, 75667925738, 75626871301, 75585204929, 75542926786, 75500037036,
  75456535839, 75412423355, 75367699741, 75322365156, 75276419760, 75229863711, 75182697165, 75134920274, 75086533186, 75037536046,
  74987928995, 74937712171, 74886885709, 74835449742, 74783404396, 74730749794, 74677486053, 74623613286, 74569131599, 74514041095,
  74458341870, 74402034014, 74345117613, 74287592745, 74229459482, 74170717891, 74111368031, 74051409955, 73990843710, 73929669337,
  73867886869, 73805496330, 73742497738, 73678891100, 73614676418, 73549853682, 73484422875, 73418383970, 73351736931, 73284481711,
  73216618254, 73148146494, 73079066353, 73009377744, 72939080568, 72868174714, 72796660060, 72724536471, 72651803799, 72578461883,
  72504510548, 72429949608, 72354778859, 72278998085, 72202607054, 72125605518, 72047993213, 71969769859, 71890935158, 71811488795,
  71731430435, 71650759726, 71569476296, 71487579751, 71405069678, 71321945642, 71238207184, 71153853823, 71068885052, 70983300338,
  70897099123, 70810280820, 70722844812, 70634790453, 70546117065, 70456823935, 70366910317, 70276375426, 70185218438, 70093438488,
  70001034666, 69908006015, 69814351528, 69720070144, 69625160744, 69529622145, 69433453095, 69336652267, 69239218248, 69141149531,
  69042444501, 68943101409, 68843121728, 68742506911, 68641258755, 68539379206, 68436869643, 68333731427, 68229965875, 68125574311,
  68020558040, 67914918347, 67808656500, 67701773721, 67594271241, 67486150270, 67377412001, 67268057608, 67158088219, 67047504916,
  66936308817, 66824501075, 66712082715, 66599054716, 66485418147, 66371174032, 66256323404, 66140867416, 66024807004, 65908143058,
  65790876476, 65673008194, 65554539073, 65435469952, 65315801652, 65195534975, 65074670702, 64953209625, 64831152517, 64708500101,
  64585253078, 64461412163, 64336978049, 64211951472, 64086333085, 63960123426, 63833323076, 63705932596, 63577953076, 63449384575,
  63320227625, 63190482736, 63060150397, 62929231076, 62797725220, 62665633254, 62532955583, 62399692554, 62265844528, 62131411843,
  61996394817, 61860793744, 61724608896, 61587840486, 61450488740, 61312553863, 61174036035, 61034935413, 60895252093, 60754986185,
  60614137775, 60472706924, 60330693670, 60188098024, 60044919974, 59901159482, 59756816443, 59611890768, 59466382341, 59320291020,
  59173616636, 59026358993, 58878518384, 58730095502, 58581089969, 58431501467, 58281329559, 58130573779, 57979233721, 57827308857,
  57674798629, 57521703006, 57368021361, 57213753035, 57058897337, 56903453540, 56747420884, 56590798575, 56433585882, 56275781937,
  56117385836, 55958396637, 55798813465, 55638635299, 55477861078, 55316489811, 55154520354, 54991951858, 54828783205, 54665013117,
  54500640269, 54335663290, 54170080762, 54003891340, 53837093504, 53669685684, 53501666256, 53333033542, 53163785940, 52993921658,
  52823438843, 52652335583, 52480610105, 52308260473, 52135284379, 51961679768, 51787444439, 51612575986, 51437072170, 51260930412,
  51084148354, 50906723215, 50728652356, 50549932983, 50370562196, 50190537019, 50009854349, 49828510952, 49646503501, 49463828551,
  49280482531, 49096461752, 48911762357, 48726380486, 48540311977, 48353552505, 48166097573, 47977942499, 47789082403, 47599512200,
  47409226578, 47218219989, 47026486625, 46834020470, 46640815118, 46446863837, 46252159539, 46056694745, 45860461542, 45663451543,
  45465655829, 45267064909, 45067668576, 44867455848, 44666414850, 44464532657, 44261795101, 44058186488, 43853689243, 43648283379,
  43441944840, 43235218500, 43028102619, 42820657036, 42612908997, 42404764081, 42196220485, 41987272120, 41777921411, 41568166499,
  41358005504, 41147436525, 40936453255, 40725058145, 40513249234, 40301024541, 40088382064, 39875315257, 39661817491, 39447895809,
  39233557336, 39018781462, 38803561328, 38587913482, 38371831031, 38155316515, 37938391624, 37721020582, 37503196244, 37284921103,
  37066202586, 36847028489, 36627396381, 36407303793, 36186748248, 35965727226, 35744243282, 35522293867, 35299871227, 35076972706,
  34853600892, 34629753096, 34405437238, 34180639937, 33955342205, 33729551982, 33503266384, 33276576103, 33049306836, 32821538866,
  32593269179, 32364494718, 32135212386, 31905419041, 31675111498, 31444286527, 31212934951, 30981059353, 30748656362, 30515722557,
  30282254468, 30048248571, 29813695101, 29578596626, 29342949461, 29106749877, 28869994062, 28632671689, 28394785314, 28156330968,
  27917304592, 27677702073, 27437519231, 27196751818, 26955395514, 26713439000, 26470884744, 26227728203, 25983964753, 25739589689,
  25494598225, 25249073261, 25003083169, 24756446606, 24509173178, 24261242601, 24012649368, 23763403260, 23513483183, 23262883337,
  23011692832, 22759810468, 22507230059, 22253945320, 21999949807, 21745236957, 21489800085, 21233649480, 20976760972, 20719127431,
  20460741532, 20201613821, 19941718608, 19681048094, 19419612978, 19157386312, 18894417278, 18630659007, 18366083232, 18100680937,
  17834442832, 17567359408, 17299441763, 17030658973, 16761000743, 16490456518, 16219015404, 15946688697, 15673442367, 15399264542,
  15124143017, 14848099516, 14571104870, 14293093678, 14014106468, 13734116746, 13453087377, 13171044196, 12887927020, 12603771248,
  12318502458, 12032141824, 11744660525, 11456037708, 11166257431, 10875295386, 10583126059, 10289730516, 9995085081, 9699165211,
  9401947135, 9103398494, 8803515198, 8502241859, 8199546587, 7895395758, 7589753566, 7282581739, 6973840412, 6663485937,
  6351472786, 6037751507, 5722280528, 5404987846, 5085811503, 4764684292, 4441532487, 4116275162, 3788823616, 3459078963,
  3126935251, 2792260908, 2454914373, 2114732775, 1771525506, 1425068612, 1075088284, 721249163, 363123620, 0]

private def c170_out : List Nat :=
[0, 301038393, 601477328, 901316783, 1200556736, 1499197165, 1797238049, 2094679367, 2391521097, 2687763218,
  2983405708, 3278448546, 3572891710, 3866735180, 4159978934, 4452622951, 4744667210, 5036111690, 5326956370, 5617201229,
  5906846247, 6195891402, 6484336673, 6772182040, 7059427482, 7346072978, 7632118508, 7917564051, 8202409587, 8486655095,
  8770300554, 9053345944, 9335791245, 9617636437, 9898881499, 10179526411, 10459571153, 10739015704, 11017860045, 11296104156,
  11573748016, 11850791606, 12127234906, 12403077896, 12678320556, 12952962867, 13227004808, 13500446361, 13773287505, 14045528221,
  14317168490, 14588208292, 14858647608, 15128486418, 15397724704, 15666362446, 15934399624, 16201836220, 16468672215, 16734907590,
  17000542326, 17265576404, 17530009805, 17793842511, 18057074503, 18319705762, 18581736270, 18843166008, 19103994958, 19364223102,
  19623850421, 19882876898, 20141302514, 20399127251, 20656351091, 20912974016, 21168996008, 21424417049, 21679237122, 21933456209,
  22187074293, 22440091356, 22692507381, 22944322351, 23195536248, 23446149055, 23696160755, 23945571331, 24194380766, 24442589043,
  24690196146, 24937202058, 25183606762, 25429410242, 25674612482, 25919213465, 26163213175, 26406611596, 26649408712, 26891604507,
  27133198965, 27374192070, 27614583807, 27854374160, 28093563114, 28332150653, 28570136762, 28807521426, 29044304629, 29280486357,
  29516066595, 29751045327, 29985422540, 30219198218, 30452372347, 30684944913, 30916915901, 31148285297, 31379053087, 31609219256,
  31838783791, 32067746678, 32296107903, 32523867452, 32751025312, 32977581470, 33203535911, 33428888623, 33653639592, 33877788806,
  34101336251, 34324281914, 34546625782, 34768367843, 34989508083, 35210046490, 35429983052, 35649317756, 35868050589, 36086181539,
  36303710594, 36520637742, 36736962971, 36952686268, 37167807621, 37382327019, 37596244449, 37809559900, 38022273360, 38234384817,
  38445894259, 38656801675, 38867107052, 39076810380, 39285911646, 39494410839, 39702307947, 39909602959, 40116295863, 40322386648,
  40527875301, 40732761812, 40937046168, 41140728358, 41343808370, 41546286193, 41748161815, 41949435224, 42150106409, 42350175358,
  42549642059, 42748506501, 42946768671, 43144428558, 43341486151, 43537941437, 43733794405, 43929045043, 44123693339, 44317739281,
  44511182857, 44704024056, 44896262866, 45087899275, 45278933271, 45469364843, 45659193979, 45848420667, 46037044895, 46225066652,
  46412485925, 46599302704, 46785516976, 46971128730, 47156137955, 47340544639, 47524348771, 47707550339, 47890149332, 48072145738,
  48253539547, 48434330747, 48614519327, 48794105276, 48973088583, 49151469238, 49329247229, 49506422546, 49682995179, 49858965117,
  50034332349, 50209096865, 50383258655, 50556817709, 50729774017, 50902127570, 51073878357, 51245026369, 51415571597, 51585514032,
  51754853664, 51923590484, 52091724483, 52259255653, 52426183985, 52592509471, 52758232103, 52923351872, 53087868771, 53251782792,
  53415093928, 53577802171, 53739907514, 53901409949, 54062309471, 54222606072, 54382299746, 54541390487, 54699878289, 54857763146,
  55015045052, 55171724002, 55327799990, 55483273012, 55638143063, 55792410138, 55946074233, 56099135343, 56251593464, 56403448593,
  56554700726, 56705349860, 56855395991, 57004839117, 57153679235, 57301916342, 57449550436, 57596581515, 57743009577, 57888834620,
  58034056643, 58178675644, 58322691623, 58466104578, 58608914509, 58751121415, 58892725296, 59033726151, 59174123981, 59313918786,
  59453110566, 59591699322, 59729685054, 59867067764, 60003847452, 60140024119, 60275597767, 60410568397, 60544936011, 60678700610,
  60811862196, 60944420771, 61076376337, 61207728896, 61338478450, 61468625001, 61598168552, 61727109104, 61855446660, 61983181223,
  62110312795, 62236841378, 62362766974, 62488089586, 62612809216, 62736925866, 62860439539, 62983350236, 63105657960, 63227362712,
  63348464494, 63468963308, 63588859155, 63708152036, 63826841953, 63944928906, 64062412895, 64179293921, 64295571984, 64411247083,
  64526319218, 64640788387, 64754654590, 64867917824, 64980578086, 65092635374, 65204089685, 65314941014, 65425189357, 65534834708,
  65643877062, 65752316412, 65860152750, 65967386068, 66074016357, 66180043608, 66285467810, 66390288952, 66494507023, 66598122010,
  66701133901, 66803542684, 66905348345, 67006550871, 67107150249, 67207146465, 67306539505, 67405329355, 67503516001, 67601099429,
  67698079625, 67794456575, 67890230265, 67985400681, 68079967810, 68173931639, 68267292154, 68360049343, 68452203193, 68543753692,
  68634700827, 68725044588, 68814784963, 68903921942, 68992455514, 69080385670, 69167712401, 69254435698, 69340555553, 69426071958,
  69510984906, 69595294391, 69679000407, 69762102949, 69844602012, 69926497593, 70007789688, 70088478295, 70168563413, 70248045040,
  70326923176, 70405197821, 70482868976, 70559936644, 70636400827, 70712261528, 70787518752, 70862172503, 70936222787, 71009669611,
  71082512982, 71154752908, 71226389397, 71297422459, 71367852105, 71437678346, 71506901193, 71575520659, 71643536758, 71710949504,
  71777758912, 71843964997, 71909567776, 71974567265, 72038963483, 72102756448, 72165946180, 72228532698, 72290516023, 72351896176,
  72412673179, 72472847054, 72532417825, 72591385515, 72649750149, 72707511752, 72764670349, 72821225966, 72877178630, 72932528368,
  72987275208, 73041419178, 73094960307, 73147898623, 73200234156, 73251966936, 73303096993, 73353624358, 73403549062, 73452871135,
  73501590609, 73549707516, 73597221887, 73644133753, 73690443147, 73736150100, 73781254645, 73825756813, 73869656636, 73912954146,
  73955649375, 73997742353, 74039233112, 74080121683, 74120408096, 74160092382, 74199174570, 74237654689, 74275532769, 74312808837,
  74349482921, 74385555048, 74421025244, 74455893534, 74490159943, 74523824495, 74556887212, 74589348115, 74621207225, 74652464561,
  74683120141, 74713173982, 74742626099, 74771476506, 74799725215, 74827372236, 74854417579, 74880861250, 74906703255, 74931943597,
  74956582278, 74980619296, 75004054648, 75026888329, 75049120330, 75070750641, 75091779249, 75112206137, 75132031286, 75151254675,
  75169876278, 75187896066, 75205314007, 75222130066, 75238344203, 75253956374, 75268966532, 75283374625, 75297180597, 75310384386,
  75322985927, 75334985148, 75346381973, 75357176320, 75367368101, 75376957221, 75385943579, 75394327067, 75402107570, 75409284965,
  75415859121, 75421829897, 75427197143, 75431960718, 75436120491, 75439676341, 75442628159, 75444975845, 75446719307, 75447858460,
  75448393229, 75448323545, 75447649347, 75446370583, 75444487206, 75441999178, 75438906467, 75435209048, 75430906903, 75426000021,
  75420488396, 75414372030, 75407650929, 75400325107, 75392394582, 75383859379, 75374719528, 75364975064, 75354626030, 75343672472,
  75332114442, 75319951996, 75307185195, 75293814106, 75279838798, 75265259345, 75250075825, 75234288321, 75217896918, 75200901706,
  75183302778, 75165100231, 75146294164, 75126884681, 75106871888, 75086255895, 75065036814, 75043214759, 75020789847, 74997762200,
  74974131939, 74949899189, 74925064075, 74899626725, 74873587268, 74846945836, 74819702561, 74791857577, 74763411019, 74734363023,
  74704713727, 74674463268, 74643611785, 74612159417, 74580106303, 74547452583, 74514198397, 74480343885, 74445889186, 74410834440,
  74375179785, 74338925360, 74302071303, 74264617750, 74226564838, 74187912701, 74148661473, 74108811286, 74068362270, 74027314554,
  73985668266, 73943423530, 73900580470, 73857139209, 73813099875, 73768462591, 73723227478, 73677394654, 73630964233, 73583936325,
  73536311037, 73488088472, 73439268732, 73389851913, 73339838109, 73289227407, 73238019889, 73186215634, 73133814714, 73080817196,
  73027223142, 72973032608, 72918245643, 72862862292, 72806882593, 72750306577, 72693134268, 72635365685, 72577000840, 72518039740,
  72458482382, 72398328756, 72337578845, 72276232622, 72214290052, 72151751093, 72088615692, 72024883787, 71960555307, 71895630171,
  71830108288, 71763989557, 71697273866, 71629961092, 71562051103, 71493543753, 71424438884, 71354736327, 71284435899, 71213537405,
  71142040636, 71069945371, 70997251371, 70923958386, 70850066149, 70775574378, 70700482774, 70624791023, 70548498793, 70471605733,
  70394111476, 70316015634, 70237317801, 70158017549, 70078114430, 69997607976, 69916497693, 69834783066, 69752463554, 69669538591,
  69586007584, 69501869911, 69417124923, 69331771939, 69245810247, 69159239102, 69072057722, 68984265289, 68895860946, 68806843793,
  68717212887, 68626967238, 68536105805, 68444627494, 68352531151, 68259815561, 68166479438, 68072521422, 67977940067, 67882733833,
  67786901071, 67690440000, 67593352035, 67495638572, 67397301351, 67298342262, 67198762628, 67098563754, 66997746902, 66896313341,
  66794264321, 66691601073, 66588324810, 66484436701, 66379937923, 66274829634, 66169112973, 66062789062, 65955858977, 65848323748,
  65740184441, 65631442158, 65522097873, 65412152514, 65301607100, 65190462605, 65078720012, 64966380424, 64853444729, 64739913767,
  64625788388, 64511069480, 64395757854, 64279854304, 64163359602, 64046274502, 63928599739, 63810336059, 63691484188, 63572044802,
  63452018558, 63331406124, 63210208148, 63088425321, 62966058251, 62843107432, 62719573400, 62595456672, 62470758295, 62345478285,
  62219617129, 62093175295, 61966153230, 61838551359, 61710370086, 61581609795, 61452270849, 61322353553, 61191858228, 61060785171,
  60929134658, 60796906943, 60664102258, 60530720775, 60396762682, 60262228143, 60127117299, 59991430269, 59855167109, 59718327890,
  59580912660, 59442921442, 59304354235, 59165211014, 59025491729, 58885196304, 58744324598, 58602876484, 58460851810, 58318250398,
  58175072042, 58031316510, 57886984060, 57742075348, 57596589962, 57450527548, 57303887634, 57156669720, 57008873365, 56860498007,
  56711543054, 56562008440, 56411893505, 56261197557, 56109919871, 55958059687, 55805616212, 55652588619, 55498976145, 55344777890,
  55189992917, 55034620251, 54878658987, 54722108071, 54564966412, 54407232987, 54248906621, 54089986435, 53930471279, 53770359844,
  53609650776, 53448342674, 53286434089, 53123923647, 52960809798, 52797090942, 52632765427, 52467831545, 52302287665, 52136131967,
  51969362569, 51801977531, 51633975050, 51465353164, 51296109536, 51126242083, 50955748577, 50784626585, 50612873840, 50440487735,
  50267465886, 50093805486, 49919503868, 49744558213, 49568965593, 49392723006, 49215827324, 49038275286, 48860063541, 48681188617,
  48501646918, 48321434730, 48140548170, 47958983354, 47776736096, 47593802045, 47410176679, 47225855292, 47040832980, 46855104634,
  46668664918, 46481508260, 46293628829, 46105020584, 45915677097, 45725591612, 45534757019, 45343165814, 45150810063, 44957681356,
  44763770750, 44569068733, 44373565075, 44177248772, 43980107927, 43782129593, 43583299580, 43383602173, 43183019775, 42981532377,
  42779115903, 42576311628, 42373117812, 42169594294, 41965768320, 41761545469, 41556923938, 41351897638, 41146468994, 40940636147,
  40734397217, 40527750303, 40320689098, 40113216053, 39905329207, 39697026579, 39488306167, 39279161425, 39069585724, 38859586106,
  38649169698, 38438315889, 38227017820, 38015292038, 37803131652, 37590539201, 37377536374, 37164087396, 36950185123, 36735832047,
  36521035595, 36305783562, 36090073518, 35873902995, 35657269515, 35440170558, 35222608679, 35004581328, 34786080752, 34567104295,
  34347654545, 34127728814, 33907335021, 33686459785, 33465084118, 33243215960, 33020852426, 32798084210, 32574737008, 32350891103,
  32126543480, 31901691084, 31676330816, 31450459535, 31224074056, 30997171150, 30769741638, 30541788105, 30313307179, 30084295439,
  29854749415, 29624665583, 29394034177, 29162857767, 28931132667, 28698855148, 28466021397, 28232621089, 27998656779, 27764124498,
  27529020187, 27293339733, 27057078956, 26820233608, 26582799369, 26344764920, 26106132729, 25866898253, 25627056868, 25386603869,
  25145534469, 24903931569, 24661863542, 24419149044, 24175797681, 23931789168, 23687117999, 23441793956, 23195795943, 22949118161,
  22701849720, 22453889421, 22205231076, 21955868402, 21705794954, 21455004169, 21203489362, 20951260822, 20698294379, 20444582903,
  20190119068, 19934913421, 19678940273, 19422191824, 19164678773, 18906374172, 18647327203, 18387490997, 18126837287, 17865357056,
  17603041016, 17339879657, 17075884077, 16811023352, 16545287187, 16278665027, 16011145978, 15742741336, 15473417071, 15203161311,
  14931961850, 14659840413, 14386767832, 14112678704, 13837613558, 13561545901, 13284438596, 13006317480, 12727122369, 12446888662,
  12165541937, 11883103368, 11599544134, 11314843382, 11028985169, 10741945189, 10453697927, 10164224448, 9873501077, 9581503272,
  9288207261, 8993580684, 8697619452, 8400268178, 8101494971, 7801266207, 7499546080, 7196296318, 6891477055, 6585044644,
  6276953557, 5967154343, 5655605429, 5342234811, 5026980533, 4709775387, 4390545647, 4069210387, 3745680906, 3419858317,
  3091636670, 2760884392, 2427459921, 2091200388, 1751915183, 1409380354, 1063322091, 713405034, 359201555, 0]

private def c171_out : List Nat :=
[0, 299417583, 598238752, 896463490, 1194091779, 1491123603, 1787558944, 2083397786, 2378640111, 2673285902,
  2967335142, 3260787815, 3553643903, 3845903389, 4137566257, 4428632490, 4719102071, 5008974983, 5298251209, 5586930733,
  5875013538, 6162499608, 6449388925, 6735681474, 7021377237, 7306476198, 7590978341, 7874883649, 8158192106, 8440903695,
  8723018400, 9004536204, 9285457092, 9565781047, 9845508052, 10124638092, 10403171150, 10681107210, 10958446256, 11235188272,
  11511333242, 11786881150, 12061831979, 12336185714, 12609942339, 12883101838, 13155664195, 13427629395, 13698997421, 13969768258,
  14239941890, 14509518302, 14778497478, 15046879402, 15314664059, 15581851433, 15848441509, 16114434271, 16379829705, 16644627794,
  16908828524, 17172431879, 17435437844, 17697846404, 17959657544, 18220871248, 18481487502, 18741506291, 19000927600, 19259751414,
  19517977718, 19775606498, 20032637739, 20289071426, 20544907545, 20800146081, 21054787020, 21308830347, 21562276048, 21815124109,
  22067374515, 22319027253, 22570082308, 22820539666, 23070399313, 23319661236, 23568325420, 23816391852, 24063860518, 24310731404,
  24557004497, 24802679784, 25047757250, 25292236883, 25536118669, 25779402595, 26022088648, 26264176815, 26505667083, 26746559438,
  26986853868, 27226550360, 27465648902, 27704149481, 27942052084, 28179356698, 28416063312, 28652171913, 28887682488, 29122595026,
  29356909514, 29590625940, 29823744293, 30056264560, 30288186730, 30519510791, 30750236731, 30980364538, 31209894201, 31438825709,
  31667159050, 31894894213, 32122031186, 32348569959, 32574510520, 32799852858, 33024596962, 33248742822, 33472290426, 33695239764,
  33917590825, 34139343598, 34360498073, 34581054239, 34801012085, 35020371601, 35239132777, 35457295602, 35674860066, 35891826159,
  36108193870, 36323963189, 36539134106, 36753706611, 36967680694, 37181056345, 37393833553, 37606012309, 37817592602, 38028574422,
  38238957760, 38448742605, 38657928947, 38866516776, 39074506082, 39281896855, 39488689085, 39694882761, 39900477873, 40105474411,
  40309872365, 40513671725, 40716872480, 40919474620, 41121478134, 41322883013, 41523689245, 41723896820, 41923505728, 42122515958,
  42320927500, 42518740342, 42715954475, 42912569887, 43108586568, 43304004508, 43498823695, 43693044119, 43886665769, 44079688634,
  44272112703, 44463937966, 44655164412, 44845792030, 45035820809, 45225250738, 45414081807, 45602314004, 45789947319, 45976981741,
  46163417260, 46349253864, 46534491543, 46719130286, 46903170083, 47086610923, 47269452795, 47451695689, 47633339594, 47814384500,
  47994830397, 48174677274, 48353925121, 48532573927, 48710623683, 48888074379, 49064926004, 49241178549, 49416832004, 49591886359,
  49766341604, 49940197731, 50113454729, 50286112590, 50458171304, 50629630862, 50800491255, 50970752474, 51140414511, 51309477356,
  51477941002, 51645805440, 51813070662, 51979736660, 52145803426, 52311270952, 52476139230, 52640408254, 52804078015, 52967148507,
  53129619723, 53291491655, 53452764297, 53613437643, 53773511686, 53932986420, 54091861840, 54250137939, 54407814711, 54564892152,
  54721370256, 54877249017, 55032528431, 55187208493, 55341289199, 55494770544, 55647652524, 55799935135, 55951618373, 56102702235,
  56253186717, 56403071816, 56552357529, 56701043852, 56849130784, 56996618321, 57143506461, 57289795202, 57435484542, 57580574479,
  57725065012, 57868956139, 58012247858, 58154940169, 58297033070, 58438526560, 58579420639, 58719715306, 58859410560, 58998506401,
  59137002829, 59274899844, 59412197446, 59548895635, 59684994411, 59820493775, 59955393727, 60089694267, 60223395396, 60356497115,
  60488999424, 60620902324, 60752205816, 60882909901, 61013014579, 61142519851, 61271425718, 61399732181, 61527439240, 61654546896,
  61781055150, 61906964002, 62032273453, 62156983503, 62281094153, 62404605402, 62527517251, 62649829699, 62771542746, 62892656391,
  63013170634, 63133085473, 63252400907, 63371116934, 63489233553, 63606750761, 63723668556, 63839986934, 63955705893, 64070825428,
  64185345535, 64299266209, 64412587445, 64525309236, 64637431576, 64748954458, 64859877874, 64970201816, 65079926274, 65189051237,
  65297576695, 65405502636, 65512829047, 65619555916, 65725683229, 65831210972, 65936139130, 66040467689, 66144196634, 66247325949,
  66349855618, 66451785626, 66553115957, 66653846594, 66753977522, 66853508724, 66952440184, 67050771887, 67148503816, 67245635955,
  67342168288, 67438100800, 67533433475, 67628166298, 67722299255, 67815832331, 67908765511, 68001098782, 68092832131, 68183965544,
  68274499009, 68364432514, 68453766047, 68542499597, 68630633153, 68718166705, 68805100244, 68891433761, 68977167248, 69062300697,
  69146834101, 69230767453, 69314100748, 69396833981, 69478967147, 69560500242, 69641433264, 69721766210, 69801499079, 69880631870,
  69959164583, 70037097218, 70114429777, 70191162262, 70267294675, 70342827021, 70417759304, 70492091529, 70565823702, 70638955829,
  70711487918, 70783419977, 70854752016, 70925484044, 70995616071, 71065148108, 71134080168, 71202412263, 71270144407, 71337276613,
  71403808897, 71469741274, 71535073760, 71599806372, 71663939128, 71727472046, 71790405144, 71852738442, 71914471961, 71975605720,
  72036139742, 72096074048, 72155408660, 72214143601, 72272278896, 72329814568, 72386750641, 72443087141, 72498824094, 72553961525,
  72608499461, 72662437928, 72715776954, 72768516566, 72820656792, 72872197661, 72923139200, 72973481438, 73023224404, 73072368126,
  73120912634, 73168857957, 73216204123, 73262951162, 73309099103, 73354647974, 73399597805, 73443948624, 73487700460, 73530853341,
  73573407295, 73615362349, 73656718531, 73697475867, 73737634384, 73777194108, 73816155064, 73854517277, 73892280770, 73929445567,
  73966011690, 74001979161, 74037348000, 74072118226, 74106289859, 74139862916, 74172837413, 74205213365, 74236990786, 74268169688,
  74298750082, 74328731978, 74358115383, 74386900303, 74415086742, 74442674703, 74469664186, 74496055190, 74521847711, 74547041743,
  74571637277, 74595634303, 74619032807, 74641832774, 74664034184, 74685637016, 74706641245, 74727046843, 74746853780, 74766062020,
  74784671526, 74802682255, 74820094162, 74836907197, 74853121305, 74868736429, 74883752505, 74898169464, 74911987234, 74925205736,
  74937824887, 74949844596, 74961264767, 74972085298, 74982306079, 74991926993, 75000947916, 75009368715, 75017189249, 75024409367,
  75031028928, 75037047798, 75042465853, 75047282980, 75051499076, 75055114048, 75058127811, 75060540286, 75062351403, 75063561100,
  75064169321, 75064176018, 75063581150, 75062384683, 75060586589, 75058186848, 75055185446, 75051582375, 75047377634, 75042571226,
  75037163162, 75031153457, 75024542133, 75017329217, 75009514741, 75001098743, 74992081266, 74982462359, 74972242075, 74961420471,
  74949997610, 74937973559, 74925348388, 74912122172, 74898294989, 74883866922, 74868838057, 74853208483, 74836978293, 74820147583,
  74802716453, 74784685005, 74766053345, 74746821582, 74726989826, 74706558191, 74685526792, 74663895749, 74641665183, 74618835215,
  74595405970, 74571377573, 74546750152, 74521523836, 74495698755, 74469275041, 74442252826, 74414632244, 74386413429, 74357596517,
  74328181643, 74298168943, 74267558554, 74236350612, 74204545254, 74172142617, 74139142837, 74105546049, 74071352389, 74036561992,
  74001174992, 73965191523, 73928611716, 73891435703, 73853663613, 73815295575, 73776331715, 73736772158, 73696617027, 73655866443,
  73614520525, 73572579392, 73530043168, 73486911972, 73443185920, 73398865126, 73353949700, 73308439747, 73262335370, 73215636668,
  73168343737, 73120456671, 73071975557, 73022900479, 72973231515, 72922968738, 72872112216, 72820662012, 72768618183, 72715980781,
  72662749852, 72608925435, 72554507564, 72499496265, 72443891559, 72387693460, 72330901976, 72273517109, 72215538853, 72156967194,
  72097802109, 72038043569, 71977691534, 71916745958, 71855206784, 71793073947, 71730347372, 71667026974, 71603112658, 71538604320,
  71473501844, 71407805105, 71341513966, 71274628278, 71207147881, 71139072602, 71070402256, 71001136644, 70931275555, 70860818764,
  70789766032, 70718117104, 70645871712, 70573029571, 70499590382, 70425553827, 70350919573, 70275687268, 70199856543, 70123427009,
  70046398259, 69968769864, 69890541376, 69811712325, 69732282219, 69652250541, 69571616751, 69490380283, 69408540544, 69326096915,
  69243048747, 69159395360, 69075136044, 68990270056, 68904796617, 68818714912, 68732024087, 68644723245, 68556811448, 68468287710,
  68379150995, 68289400214, 68199034221, 68108051806, 68016451692, 67924232526, 67831392872, 67737931200, 67643845872, 67549135120,
  67453800344, 67357842925, 67261264226, 67164065953, 67066249960, 66967817538, 66868769961, 66769108459, 66668834270, 66567948613,
  66466452688, 66364347679, 66261634725, 66158314973, 66054389551, 65949859570, 65844726122, 65738990254, 65632652970, 65525715307,
  65418178339, 65310043013, 65201310230, 65091980982, 64982056216, 64871536888, 64760424076, 64648718640, 64536421396, 64423533168,
  64310054819, 64195987136, 64081330887, 63966086821, 63850255669, 63733838141, 63616834959, 63499246826, 63381074396, 63262318303,
  63142979192, 63023057689, 62902554462, 62781470098, 62659805069, 62537559891, 62414735059, 62291331597, 62167349502, 62042789242,
  61917651264, 61791935995, 61665643840, 61538775185, 61411330394, 61283309810, 61154713721, 61025542428, 60895796211, 60765475328,
  60634580015, 60503110486, 60371066896, 60238449416, 60105258193, 59971493352, 59837154994, 59702243161, 59566757907, 59430699265,
  59294067242, 59156861822, 59019082965, 58880730605, 58741804653, 58602304953, 58462231365, 58321583722, 58180361833, 58038565479,
  57896194414, 57753248880, 57609729516, 57465635897, 57320967658, 57175724315, 57029905357, 56883510331, 56736538666, 56588989758,
  56440863528, 56292159307, 56142876393, 55993014051, 55842571513, 55691547977, 55539942606, 55387754630, 55234983140, 55081627191,
  54927685802, 54773158058, 54618042900, 54462339229, 54306046015, 54149162077, 53991686528, 53833618213, 53674955817, 53515697981,
  53355843299, 53195390318, 53034337659, 52872683769, 52710427045, 52547565830, 52384098415, 52220023166, 52055338259, 51890041812,
  51724131883, 51557606668, 51390464203, 51222702153, 51054318433, 50885310816, 50715676871, 50545414332, 50374520594, 50202993275,
  50030829571, 49858026819, 49684582202, 49510492798, 49335755609, 49160367512, 48984325254, 48807625489, 48630264753, 48452239459,
  48273545901, 48094180206, 47914138500, 47733416607, 47552010189, 47369914737, 47187125559, 47003637767, 46819446268, 46634545744,
  46448930641, 46262595149, 46075533249, 45887738535, 45699204277, 45509923392, 45319888406, 45129091416, 44937524046, 44745177392,
  44552041981, 44358107627, 44163363375, 43967797382, 43771396759, 43574147384, 43376033616, 43177037943, 42977140456, 42776317200,
  42575107874, 42373510747, 42171524079, 41969207709, 41766588883, 41563573180, 41360158797, 41156339645, 40952118149, 40747492450,
  40542460668, 40337020902, 40131166845, 39924900948, 39718221250, 39511125770, 39303612506, 39095674912, 38887306359, 38678513889,
  38469304629, 38259657968, 38049567047, 37839048413, 37628095175, 37416709872, 37204914193, 36992672363, 36779977238, 36566831310,
  36353242006, 36139197121, 35924694225, 35709730850, 35494304518, 35278412709, 35062057978, 34845237775, 34627944347, 34410175038,
  34191932436, 33973213853, 33754027208, 33534359120, 33314190601, 33093529591, 32872373205, 32650812137, 32428672083, 32206033326,
  31982892851, 31759247603, 31535094483, 31310430350, 31085252019, 30859556261, 30633333898, 30406587513, 30179313735, 29951509143,
  29723170267, 29494293583, 29264869326, 29034900064, 28804382112, 28573311741, 28341685138, 28109491978, 27876734816, 27643409683,
  27409512520, 27175039214, 26939985585, 26704347385, 26468120294, 26231292993, 25993867950, 25755840622, 25517206385, 25277960534,
  25038098282, 24797702531, 24556841652, 24315334302, 24073190087, 23830388722, 23586924702, 23342807807, 23098016943, 22852546309,
  22606485017, 22359731866, 22112280669, 21864125143, 21615258843, 21365675206, 21115367547, 20864346155, 20612586860, 20360082532,
  20106825846, 19852827347, 19598061347, 19342520046, 19086214143, 18829116690, 18571276869, 18312647811, 18053201249, 17792928167,
  17531819275, 17269865064, 17007076632, 16743423055, 16478894038, 16213479026, 15947167125, 15679969631, 15411852514, 15142803902,
  14872811589, 14601897300, 14330031867, 14057149887, 13783291890, 13508431381, 13232531224, 12955617256, 12677629293, 12398602734,
  12118463157, 11837231736, 11554879650, 11271386046, 10986734982, 10700902150, 10413862036, 10125595706, 9836079484, 9545288827,
  9253199964, 8959780536, 8665026452, 8368882326, 8071316267, 7772294651, 7471781672, 7169739058, 6866126944, 6560901682,
  6254017743, 5945425677, 5635083911, 5322920441, 5008873311, 4692875313, 4374852721, 4054724609, 3732402276, 3407786836,
  3080772337, 2751227207, 2419009885, 2083957500, 1745879443, 1404551762, 1059700647, 710990738, 357994407, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 999 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 869 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118658586 119578420 1000000 tailC_130_1024 869 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 814195279292 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    814195279292 * 919834 ^ 300 ≤ 11 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 11 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 999, (runPrimalTours 999 130 1024 300 (gsInitList180 999)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 999) (b := 130) (epsP := 1024) (s_sub_b := 869) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118658586) (bp := 119578420) (p := 919834) (q := 1000000)
    (D := 1000000000) (A := 814195279292) (B := 11) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 999 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 829) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 999 170 44000 9 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 829) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 999 170 44000 23 u130 = c170_out := by
  have ha0 : runPrimalTours 999 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 999 170 44000 23 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 999 170 44000 t u130) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 999 170 44000 14 9 u130).trans
        ((congrArg (runPrimalTours 999 170 44000 9) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 999 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 828) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 999 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 999 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 297759671 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 999 W14_D_FIN W14_EPS_172 (runCone 999 w14OuterCone c171_out) = 297759671 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 297759671 D24 (71433364 * 71433364) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 999 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 999 999 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 999 999 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 999, (gsSchedUQ24_180 999 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 999 w14OuterStages = (runPrimalTours 999 171 W14_EPS_172 4 (runPrimalTours 999 170 W14_EPS_172 23 (runPrimalTours 999 130 W14_EPS_PRE 300 (gsInitList180 999)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 999 w14OuterStages = (runPrimalTours 999 171 44000 4 (runPrimalTours 999 170 44000 23 (runPrimalTours 999 130 1024 300 (gsInitList180 999)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 999, (runPrimalTours 999 170 44000 23 (runPrimalTours 999 130 1024 300 (gsInitList180 999))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 999 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 999) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 999) (le_refl 999)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 999) (le_refl 999)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 297759671 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 999 W14_D_FIN W14_EPS_172
            (runCone 999 w14OuterCone (gsSchedUQ24_180 999 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 999 W14_D_FIN W14_EPS_172 (runCone 999 w14OuterCone c171_out) := hmono_n
      _ = 297759671 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((297759671 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((71433364 * 71433364 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
