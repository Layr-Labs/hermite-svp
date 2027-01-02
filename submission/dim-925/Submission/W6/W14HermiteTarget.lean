import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 925` Hermite Multiplier (`gamma = 36446455 / 10000 = 3644.645500`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 169x1 -> 170x18 -> 171x7 -> 172x1` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `275180375` (`gamma_exact = 3644.645016 <= 3644.645500`).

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
def W14_GAMMA_NUM : Nat := 36446455
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 18 W14_EPS_172
  , .primal 171 7 W14_EPS_172
  , .primal 172 1 W14_EPS_172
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
[0, 2333920512, 4662789248, 6986606208, 9305371392, 11619084800, 13927746432, 16231356288, 18529914368, 20823420672,
  23111875200, 25395277952, 27673628928, 29946928128, 32215175552, 34478371200, 36736515072, 38989607168, 41237647488, 43480636032,
  45718572800, 47951457792, 50179291008, 52402072448, 54619802112, 56832480000, 59040106112, 61242680448, 63440203008, 65632673792,
  67820092800, 70002460032, 72179775488, 74352039168, 76519251072, 78681411200, 80838519552, 82990576128, 85137580928, 87279533952,
  89416435200, 91548284672, 93675082368, 95796828288, 97913522432, 100025164800, 102131755392, 104233294208, 106329781248, 108421216512,
  110507600000, 112588931712, 114665211648, 116736439808, 118802616192, 120863740800, 122919813632, 124970834688, 127016803968, 129057721472,
  131093587200, 133124401152, 135150163328, 137170873728, 139186532352, 141197139200, 143202694272, 145203197568, 147198649088, 149189048832,
  151174396800, 153154692992, 155129937408, 157100130048, 159065270912, 161025360000, 162980397312, 164930382848, 166875316608, 168815198592,
  170750028800, 172679807232, 174604533888, 176524208768, 178438831872, 180348403200, 182252922752, 184152390528, 186046806528, 187936170752,
  189820483200, 191699743872, 193573952768, 195443109888, 197307215232, 199166268800, 201020270592, 202869220608, 204713118848, 206551965312,
  208385760000, 210214502912, 212038194048, 213856833408, 215670420992, 217478956800, 219282440832, 221080873088, 222874253568, 224662582272,
  226445859200, 228224084352, 229997257728, 231765379328, 233528449152, 235286467200, 237039433472, 238787347968, 240530210688, 242268021632,
  244000780800, 245728488192, 247451143808, 249168747648, 250881299712, 252588800000, 254291248512, 255988645248, 257680990208, 259368283392,
  261050524800, 262727714432, 264399852288, 266066938368, 267728972672, 269385955200, 271037885952, 272684764928, 274326592128, 275963367552,
  277595091200, 279221763072, 280843383168, 282459951488, 284071468032, 285677932800, 287279345792, 288875707008, 290467016448, 292053274112,
  293634480000, 295210634112, 296781736448, 298347787008, 299908785792, 301464732800, 303015628032, 304561471488, 306102263168, 307638003072,
  309168691200, 310694327552, 312214912128, 313730444928, 315240925952, 316746355200, 318246732672, 319742058368, 321232332288, 322717554432,
  324197724800, 325672843392, 327142910208, 328607925248, 330067888512, 331522800000, 332972659712, 334417467648, 335857223808, 337291928192,
  338721580800, 340146181632, 341565730688, 342980227968, 344389673472, 345794067200, 347193409152, 348587699328, 349976937728, 351361124352,
  352740259200, 354114342272, 355483373568, 356847353088, 358206280832, 359560156800, 360908980992, 362252753408, 363591474048, 364925142912,
  366253760000, 367577325312, 368895838848, 370209300608, 371517710592, 372821068800, 374119375232, 375412629888, 376700832768, 377983983872,
  379262083200, 380535130752, 381803126528, 383066070528, 384323962752, 385576803200, 386824591872, 388067328768, 389305013888, 390537647232,
  391765228800, 392987758592, 394205236608, 395417662848, 396625037312, 397827360000, 399024630912, 400216850048, 401404017408, 402586132992,
  403763196800, 404935208832, 406102169088, 407264077568, 408420934272, 409572739200, 410719492352, 411861193728, 412997843328, 414129441152,
  415255987200, 416377481472, 417493923968, 418605314688, 419711653632, 420812940800, 421909176192, 423000359808, 424086491648, 425167571712,
  426243600000, 427314576512, 428380501248, 429441374208, 430497195392, 431547964800, 432593682432, 433634348288, 434669962368, 435700524672,
  436726035200, 437746493952, 438761900928, 439772256128, 440777559552, 441777811200, 442773011072, 443763159168, 444748255488, 445728300032,
  446703292800, 447673233792, 448638123008, 449597960448, 450552746112, 451502480000, 452447162112, 453386792448, 454321371008, 455250897792,
  456175372800, 457094796032, 458009167488, 458918487168, 459822755072, 460721971200, 461616135552, 462505248128, 463389308928, 464268317952,
  465142275200, 466011180672, 466875034368, 467733836288, 468587586432, 469436284800, 470279931392, 471118526208, 471952069248, 472780560512,
  473604000000, 474422387712, 475235723648, 476044007808, 476847240192, 477645420800, 478438549632, 479226626688, 480009651968, 480787625472,
  481560547200, 482328417152, 483091235328, 483849001728, 484601716352, 485349379200, 486091990272, 486829549568, 487562057088, 488289512832,
  489011916800, 489729268992, 490441569408, 491148818048, 491851014912, 492548160000, 493240253312, 493927294848, 494609284608, 495286222592,
  495958108800, 496624943232, 497286725888, 497943456768, 498595135872, 499241763200, 499883338752, 500519862528, 501151334528, 501777754752,
  502399123200, 503015439872, 503626704768, 504232917888, 504834079232, 505430188800, 506021246592, 506607252608, 507188206848, 507764109312,
  508334960000, 508900758912, 509461506048, 510017201408, 510567844992, 511113436800, 511653976832, 512189465088, 512719901568, 513245286272,
  513765619200, 514280900352, 514791129728, 515296307328, 515796433152, 516291507200, 516781529472, 517266499968, 517746418688, 518221285632,
  518691100800, 519155864192, 519615575808, 520070235648, 520519843712, 520964400000, 521403904512, 521838357248, 522267758208, 522692107392,
  523111404800, 523525650432, 523934844288, 524338986368, 524738076672, 525132115200, 525521101952, 525905036928, 526283920128, 526657751552,
  527026531200, 527390259072, 527748935168, 528102559488, 528451132032, 528794652800, 529133121792, 529466539008, 529794904448, 530118218112,
  530436480000, 530749690112, 531057848448, 531360955008, 531659009792, 531952012800, 532239964032, 532522863488, 532800711168, 533073507072,
  533341251200, 533603943552, 533861584128, 534114172928, 534361709952, 534604195200, 534841628672, 535074010368, 535301340288, 535523618432,
  535740844800, 535953019392, 536160142208, 536362213248, 536559232512, 536751200000, 536938115712, 537119979648, 537296791808, 537468552192,
  537635260800, 537796917632, 537953522688, 538105075968, 538251577472, 538393027200, 538529425152, 538660771328, 538787065728, 538908308352,
  539024499200, 539135638272, 539241725568, 539342761088, 539438744832, 539529676800, 539615556992, 539696385408, 539772162048, 539842886912,
  539908560000, 539969181312, 540024750848, 540075268608, 540120734592, 540161148800, 540196511232, 540226821888, 540252080768, 540272287872,
  540287443200, 540297546752, 540302598528, 540302598528, 540297546752, 540287443200, 540272287872, 540252080768, 540226821888, 540196511232,
  540161148800, 540120734592, 540075268608, 540024750848, 539969181312, 539908560000, 539842886912, 539772162048, 539696385408, 539615556992,
  539529676800, 539438744832, 539342761088, 539241725568, 539135638272, 539024499200, 538908308352, 538787065728, 538660771328, 538529425152,
  538393027200, 538251577472, 538105075968, 537953522688, 537796917632, 537635260800, 537468552192, 537296791808, 537119979648, 536938115712,
  536751200000, 536559232512, 536362213248, 536160142208, 535953019392, 535740844800, 535523618432, 535301340288, 535074010368, 534841628672,
  534604195200, 534361709952, 534114172928, 533861584128, 533603943552, 533341251200, 533073507072, 532800711168, 532522863488, 532239964032,
  531952012800, 531659009792, 531360955008, 531057848448, 530749690112, 530436480000, 530118218112, 529794904448, 529466539008, 529133121792,
  528794652800, 528451132032, 528102559488, 527748935168, 527390259072, 527026531200, 526657751552, 526283920128, 525905036928, 525521101952,
  525132115200, 524738076672, 524338986368, 523934844288, 523525650432, 523111404800, 522692107392, 522267758208, 521838357248, 521403904512,
  520964400000, 520519843712, 520070235648, 519615575808, 519155864192, 518691100800, 518221285632, 517746418688, 517266499968, 516781529472,
  516291507200, 515796433152, 515296307328, 514791129728, 514280900352, 513765619200, 513245286272, 512719901568, 512189465088, 511653976832,
  511113436800, 510567844992, 510017201408, 509461506048, 508900758912, 508334960000, 507764109312, 507188206848, 506607252608, 506021246592,
  505430188800, 504834079232, 504232917888, 503626704768, 503015439872, 502399123200, 501777754752, 501151334528, 500519862528, 499883338752,
  499241763200, 498595135872, 497943456768, 497286725888, 496624943232, 495958108800, 495286222592, 494609284608, 493927294848, 493240253312,
  492548160000, 491851014912, 491148818048, 490441569408, 489729268992, 489011916800, 488289512832, 487562057088, 486829549568, 486091990272,
  485349379200, 484601716352, 483849001728, 483091235328, 482328417152, 481560547200, 480787625472, 480009651968, 479226626688, 478438549632,
  477645420800, 476847240192, 476044007808, 475235723648, 474422387712, 473604000000, 472780560512, 471952069248, 471118526208, 470279931392,
  469436284800, 468587586432, 467733836288, 466875034368, 466011180672, 465142275200, 464268317952, 463389308928, 462505248128, 461616135552,
  460721971200, 459822755072, 458918487168, 458009167488, 457094796032, 456175372800, 455250897792, 454321371008, 453386792448, 452447162112,
  451502480000, 450552746112, 449597960448, 448638123008, 447673233792, 446703292800, 445728300032, 444748255488, 443763159168, 442773011072,
  441777811200, 440777559552, 439772256128, 438761900928, 437746493952, 436726035200, 435700524672, 434669962368, 433634348288, 432593682432,
  431547964800, 430497195392, 429441374208, 428380501248, 427314576512, 426243600000, 425167571712, 424086491648, 423000359808, 421909176192,
  420812940800, 419711653632, 418605314688, 417493923968, 416377481472, 415255987200, 414129441152, 412997843328, 411861193728, 410719492352,
  409572739200, 408420934272, 407264077568, 406102169088, 404935208832, 403763196800, 402586132992, 401404017408, 400216850048, 399024630912,
  397827360000, 396625037312, 395417662848, 394205236608, 392987758592, 391765228800, 390537647232, 389305013888, 388067328768, 386824591872,
  385576803200, 384323962752, 383066070528, 381803126528, 380535130752, 379262083200, 377983983872, 376700832768, 375412629888, 374119375232,
  372821068800, 371517710592, 370209300608, 368895838848, 367577325312, 366253760000, 364925142912, 363591474048, 362252753408, 360908980992,
  359560156800, 358206280832, 356847353088, 355483373568, 354114342272, 352740259200, 351361124352, 349976937728, 348587699328, 347193409152,
  345794067200, 344389673472, 342980227968, 341565730688, 340146181632, 338721580800, 337291928192, 335857223808, 334417467648, 332972659712,
  331522800000, 330067888512, 328607925248, 327142910208, 325672843392, 324197724800, 322717554432, 321232332288, 319742058368, 318246732672,
  316746355200, 315240925952, 313730444928, 312214912128, 310694327552, 309168691200, 307638003072, 306102263168, 304561471488, 303015628032,
  301464732800, 299908785792, 298347787008, 296781736448, 295210634112, 293634480000, 292053274112, 290467016448, 288875707008, 287279345792,
  285677932800, 284071468032, 282459951488, 280843383168, 279221763072, 277595091200, 275963367552, 274326592128, 272684764928, 271037885952,
  269385955200, 267728972672, 266066938368, 264399852288, 262727714432, 261050524800, 259368283392, 257680990208, 255988645248, 254291248512,
  252588800000, 250881299712, 249168747648, 247451143808, 245728488192, 244000780800, 242268021632, 240530210688, 238787347968, 237039433472,
  235286467200, 233528449152, 231765379328, 229997257728, 228224084352, 226445859200, 224662582272, 222874253568, 221080873088, 219282440832,
  217478956800, 215670420992, 213856833408, 212038194048, 210214502912, 208385760000, 206551965312, 204713118848, 202869220608, 201020270592,
  199166268800, 197307215232, 195443109888, 193573952768, 191699743872, 189820483200, 187936170752, 186046806528, 184152390528, 182252922752,
  180348403200, 178438831872, 176524208768, 174604533888, 172679807232, 170750028800, 168815198592, 166875316608, 164930382848, 162980397312,
  161025360000, 159065270912, 157100130048, 155129937408, 153154692992, 151174396800, 149189048832, 147198649088, 145203197568, 143202694272,
  141197139200, 139186532352, 137170873728, 135150163328, 133124401152, 131093587200, 129057721472, 127016803968, 124970834688, 122919813632,
  120863740800, 118802616192, 116736439808, 114665211648, 112588931712, 110507600000, 108421216512, 106329781248, 104233294208, 102131755392,
  100025164800, 97913522432, 95796828288, 93675082368, 91548284672, 89416435200, 87279533952, 85137580928, 82990576128, 80838519552,
  78681411200, 76519251072, 74352039168, 72179775488, 70002460032, 67820092800, 65632673792, 63440203008, 61242680448, 59040106112,
  56832480000, 54619802112, 52402072448, 50179291008, 47951457792, 45718572800, 43480636032, 41237647488, 38989607168, 36736515072,
  34478371200, 32215175552, 29946928128, 27673628928, 25395277952, 23111875200, 20823420672, 18529914368, 16231356288, 13927746432,
  11619084800, 9305371392, 6986606208, 4662789248, 2333920512, 0]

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
[0, 333028169, 665336833, 996925992, 1327795645, 1657945793, 1987376435, 2316087572, 2644079203, 2971351329,
  3297903949, 3623737064, 3948850673, 4273244777, 4596919375, 4919874468, 5242110055, 5563626137, 5884422713, 6204499784,
  6523857349, 6842495409, 7160413963, 7477613012, 7794092555, 8109852593, 8424893126, 8739214153, 9052815675, 9365697692,
  9677860203, 9989303209, 10300026710, 10610030706, 10919315196, 11227880181, 11535725661, 11842851636, 12149258106, 12454945071,
  12759912531, 13064160486, 13367688936, 13670497881, 13972587322, 14273957258, 14574607689, 14874538615, 15173750037, 15472241954,
  15770014367, 16067067275, 16363400679, 16659014578, 16953908973, 17248083864, 17541539250, 17834275132, 18126291510, 18417588384,
  18708165753, 18998023618, 19287161979, 19575580836, 19863280189, 20150260038, 20436520383, 20722061224, 21006882561, 21290984394,
  21574366722, 21857029546, 22138972866, 22420196682, 22700700994, 22980485802, 23259551106, 23537896906, 23815523201, 24092429992,
  24368617279, 24644085061, 24918833339, 25192862112, 25466171381, 25738761145, 26010631405, 26281782160, 26552213410, 26821925155,
  27090917395, 27359190130, 27626743360, 27893577085, 28159691305, 28425086019, 28689761228, 28953716931, 29216953129, 29479469821,
  29741267007, 30002344687, 30262702861, 30522341529, 30781260690, 31039460345, 31296940494, 31553701136, 31809742272, 32065063901,
  32319666023, 32573548638, 32826711746, 33079155347, 33330879441, 33581884028, 33832169108, 34081734680, 34330580745, 34578707302,
  34826114352, 35072801895, 35318769930, 35564018457, 35808547477, 36052356989, 36295446994, 36537817491, 36779468481, 37020399964,
  37260611939, 37500104407, 37738877368, 37976930821, 38214264767, 38450879206, 38686774138, 38921949564, 39156405483, 39390141895,
  39623158801, 39855456201, 40087034095, 40317892483, 40548031365, 40777450742, 41006150614, 41234130981, 41461391843, 41687933201,
  41913755054, 42138857403, 42363240249, 42586903591, 42809847430, 43032071766, 43253576599, 43474361930, 43694427758, 43913774085,
  44132400910, 44350308233, 44567496055, 44783964376, 44999713197, 45214742517, 45429052337, 45642642657, 45855513477, 46067664797,
  46279096618, 46489808939, 46699801761, 46909075083, 47117628906, 47325463230, 47532578055, 47738973381, 47944649208, 48149605536,
  48353842365, 48557359694, 48760157524, 48962235855, 49163594686, 49364234017, 49564153848, 49763354179, 49961835010, 50159596340,
  50356638169, 50552960496, 50748563322, 50943446646, 51137610467, 51331054786, 51523779601, 51715784913, 51907070721, 52097637024,
  52287483822, 52476611115, 52665018902, 52852707182, 53039675955, 53225925220, 53411454977, 53596265225, 53780355964, 53963727193,
  54146378912, 54328311120, 54509523816, 54690017000, 54869790672, 55048844831, 55227179476, 55404794607, 55581690223, 55757866324,
  55933322910, 56108059980, 56282077533, 56455375570, 56627954089, 56799813091, 56970952575, 57141372541, 57311072989, 57480053919,
  57648315330, 57815857222, 57982679595, 58148782450, 58314165786, 58478829603, 58642773901, 58805998681, 58968503943, 59130289687,
  59291355913, 59451702622, 59611329814, 59770237489, 59928425648, 60085894292, 60242643421, 60398673036, 60553983138, 60708573728,
  60862444806, 61015596373, 61168028431, 61319740980, 61470734021, 61621007556, 61770561586, 61919396112, 62067511135, 62214906657,
  62361582679, 62507539202, 62652776228, 62797293758, 62941091794, 63084170337, 63226529389, 63368168951, 63509089025, 63649289613,
  63788770716, 63927532335, 64065574472, 64202897129, 64339500307, 64475384007, 64610548231, 64744992980, 64878718255, 65011724057,
  65144010388, 65275577248, 65406424638, 65536552558, 65665961010, 65794649993, 65922619508, 66049869555, 66176400133, 66302211243,
  66427302884, 66551675055, 66675327756, 66798260985, 66920474742, 67041969025, 67162743833, 67282799164, 67402135017, 67520751390,
  67638648280, 67755825686, 67872283605, 67988022034, 68103040971, 68217340414, 68330920360, 68443780805, 68555921747, 68667343183,
  68778045110, 68888027525, 68997290424, 69105833804, 69213657662, 69320761995, 69427146799, 69532812072, 69637757809, 69741984008,
  69845490665, 69948277777, 70050345342, 70151693356, 70252321816, 70352230719, 70451420062, 70549889843, 70647640059, 70744670708,
  70840981787, 70936573294, 71031445228, 71125597586, 71219030367, 71311743570, 71403737193, 71495011235, 71585565696, 71675400575,
  71764515871, 71852911585, 71940587717, 72027544267, 72113781235, 72199298623, 72284096432, 72368174663, 72451533318, 72534172399,
  72616091908, 72697291848, 72777772221, 72857533031, 72936574281, 73014895975, 73092498117, 73169380711, 73245543761, 73320987272,
  73395711249, 73469715698, 73543000624, 73615566033, 73687411931, 73758538324, 73828945219, 73898632622, 73967600541, 74035848982,
  74103377953, 74170187461, 74236277513, 74301648118, 74366299283, 74430231016, 74493443325, 74555936219, 74617709705, 74678763791,
  74739098486, 74798713797, 74857609733, 74915786301, 74973243509, 75029981365, 75085999876, 75141299049, 75195878891, 75249739409,
  75302880609, 75355302496, 75407005076, 75457988354, 75508252335, 75557797022, 75606622418, 75654728526, 75702115347, 75748782882,
  75794731131, 75839960093, 75884469766, 75928260147, 75971331232, 76013683014, 76055315487, 76096228642, 76136422468, 76175896954,
  76214652085, 76252687847, 76290004224, 76326601198, 76362478750, 76397636861, 76432075510, 76465794677, 76498794340, 76531074477,
  76562635066, 76593476085, 76623597511, 76652999322, 76681681495, 76709644008, 76736886840, 76763409969, 76789213373, 76814297032,
  76838660926, 76862305036, 76885229343, 76907433829, 76928918478, 76949683273, 76969728200, 76989053244, 77007658392, 77025543633,
  77042708955, 77059154350, 77074879809, 77089885325, 77104170892, 77117736506, 77130582163, 77142707862, 77154113603, 77164799387,
  77174765216, 77184011095, 77192537029, 77200343025, 77207429092, 77213795240, 77219441481, 77224367828, 77228574295, 77232060899,
  77234827657, 77236874589, 77238201715, 77238809056, 77238696636, 77237864480, 77236312613, 77234041063, 77231049858, 77227339027,
  77222908601, 77217758611, 77211889090, 77205300072, 77197991591, 77189963682, 77181216381, 77171749726, 77161563753, 77150658501,
  77139034009, 77126690315, 77113627459, 77099845480, 77085344419, 77070124315, 77054185208, 77037527138, 77020150145, 77002054268,
  76983239545, 76963706016, 76943453718, 76922482688, 76900792962, 76878384576, 76855257563, 76831411957, 76806847789, 76781565089,
  76755563886, 76728844206, 76701406073, 76673249510, 76644374537, 76614781172, 76584469430, 76553439323, 76521690860, 76489224047,
  76456038887, 76422135379, 76387513518, 76352173295, 76316114696, 76279337704, 76241842296, 76203628444, 76164696116, 76125045272,
  76084675868, 76043587852, 76001781167, 75959255748, 75916011523, 75872048412, 75827366326, 75781965169, 75735844834, 75689005206,
  75641446158, 75593167552, 75544169240, 75494451061, 75444012840, 75392854388, 75340975501, 75288375959, 75235055524, 75181013975,
  75126251110, 75070766745, 75014560711, 74957632856, 74899983043, 74841611157, 74782517092, 74722700757, 74662162076, 74600900986,
  74538917440, 74476211402, 74412782849, 74348631772, 74283758173, 74218162066, 74151843475, 74084802437, 74017038998, 73948553215,
  73879345155, 73809414893, 73738762514, 73667388112, 73595291789, 73522473655, 73448933828, 73374672432, 73299689599, 73223985467,
  73147560181, 73070413891, 72992546754, 72913958930, 72834650585, 72754621889, 72673873016, 72592404144, 72510215455, 72427307139,
  72343679397, 72259332433, 72174266451, 72088481658, 72001978258, 71914756459, 71826816466, 71738158484, 71648782723, 71558689391,
  71467878694, 71376350836, 71284106017, 71191144435, 71097466284, 71003071756, 70907961038, 70812134314, 70715591761, 70618333553,
  70520359857, 70421670836, 70322266647, 70222147439, 70121313358, 70019764543, 69917501125, 69814523227, 69710830962, 69606424435,
  69501303740, 69395468963, 69288920178, 69181657448, 69073680824, 68964990346, 68855586042, 68745467926, 68634635999, 68523090249,
  68410830650, 68297857160, 68184169720, 68069768257, 67954652679, 67838822877, 67722278724, 67605020074, 67487046761, 67368358600,
  67248955383, 67128836881, 67008002842, 66886452991, 66764187028, 66641204627, 66517505436, 66393089076, 66267955138, 66142103185,
  66015532748, 65888243328, 65760234390, 65631505365, 65502055647, 65371884591, 65240991513, 65109375685, 64977036337, 64843972651,
  64710183762, 64575668754, 64440426655, 64304456436, 64167757009, 64030327220, 63892165846, 63753271591, 63613643081, 63473278857,
  63332177367, 63190336961, 63047755877, 62904432234, 62760364014, 62615549049, 62469984994, 62323669294, 62176604072, 62028791497,
  61880233616, 61730932315, 61580889527, 61430107148, 61278587757, 61126332573, 60973343422, 60819622093, 60665170338, 60509989872,
  60354082372, 60197449478, 60040092793, 59882013837, 59723214138, 59563695186, 59403458433, 59242505294, 59080837146, 58918455280,
  58755360996, 58591555558, 58427040189, 58261816075, 58095884313, 57929246011, 57761902238, 57593854024, 57425102359, 57255648194,
  57085492440, 56914635966, 56743079550, 56570823981, 56397870007, 56224218337, 56049869636, 55874824527, 55699084268, 55522650632,
  55345523983, 55167704758, 54989193232, 54809989638, 54630094281, 54449507302, 54268228796, 54086259543, 53903599539, 53720248732,
  53536207023, 53351474262, 53166050252, 52979934746, 52793127576, 52605628392, 52417436791, 52228552316, 52038974595, 51848703063,
  51657737097, 51466076162, 51273719521, 51080666820, 50886917347, 50692470179, 50497324331, 50301478753, 50104932331, 49907684044,
  49709732643, 49511076807, 49311715146, 49111646197, 48910868594, 48709380721, 48507180882, 48304267302, 48100638385, 47896292324,
  47691226824, 47485439917, 47278929449, 47071692996, 46863728352, 46655032864, 46445604173, 46235439366, 46024535715, 45812890291,
  45600500028, 45387361762, 45173472165, 44958827740, 44743424871, 44527259788, 44310328561, 44092627108, 43874151131, 43654896332,
  43434858023, 43214031305, 42992411059, 42769991931, 42546768314, 42322734339, 42097883846, 41872210373, 41645707129, 41418367056,
  41190182598, 40961145780, 40731248175, 40500480854, 40268834336, 40036298533, 39802862677, 39568515270, 39333243894, 39097035142,
  38859874465, 38621745965, 38382632156, 38142513597, 37901368444, 37659171786, 37415893927, 37172140419, 36927919185, 36683216846,
  36438014418, 36192319842, 35946130237, 35699536299, 35452363727, 35204692808, 34956520529, 34707843838, 34458659640, 34208964796,
  33958756125, 33708030400, 33456778446, 33205002851, 32952700247, 32699867216, 32446500291, 32192595953, 31938144439, 31683148322,
  31427603921, 31171507510, 30914855281, 30657636911, 30399854961, 30141505466, 29882584370, 29623087565, 29363010876, 29102350059,
  28841100799, 28579251781, 28316805478, 28053757352, 27790102784, 27525837075, 27260955442, 26995540792, 26729661503, 26463136237,
  26195974606, 25928156331, 25659675912, 25390543136, 25120736915, 24850251455, 24579175873, 24307408977, 24034944586, 23761776424,
  23487898054, 23213302919, 22937984343, 22661952623, 22385183596, 22107670141, 21829404942, 21550398554, 21270625297, 20990077380,
  20708765512, 20426662755, 20143818302, 19860185294, 19575735475, 19290459840, 19004349111, 18717393792, 18429604993, 18140951803,
  17851423941, 17561010865, 17269701696, 16977507744, 16684394996, 16390351596, 16095365355, 15799458014, 15502600424, 15204727202,
  14905878897, 14606029035, 14305140502, 14003239157, 13700264840, 13396252975, 13091129167, 12784914617, 12477580533, 12169106092,
  11859475385, 11548664138, 11236646873, 10923404694, 10608913966, 10293150189, 9976089639, 9657700005, 9337977251, 9016866046,
  8694334561, 8370349238, 8044874343, 7717871681, 7389301472, 7059120162, 6727282324, 6393738621, 6058447605, 5721337414,
  5382346248, 5041407079, 4698446386, 4353383479, 4006129932, 3656587184, 3304649675, 2950186310, 2593056125, 2233097016,
  1870119398, 1503900751, 1134169413, 760593607, 382752866, 0]

private def eVec130 : List Nat :=
[0, 4235616, 8466918, 12693860, 16916398, 21134485, 25348077, 29557128, 33761594, 37961431,
  42156592, 46347033, 50532711, 54713580, 58889596, 63060715, 67226893, 71388086, 75544249, 79695340,
  83841313, 87982126, 92117736, 96248097, 100373169, 104492906, 108607267, 112716207, 116819685, 120917658,
  125010082, 129096915, 133178115, 137253639, 141323446, 145387493, 149445738, 153498138, 157544654, 161585242,
  165619861, 169648470, 173671027, 177687491, 181697821, 185701977, 189699916, 193691599, 197676984, 201656031,
  205628700, 209594951, 213554743, 217508036, 221454789, 225394965, 229328522, 233255420, 237175622, 241089086,
  244995774, 248895647, 252788665, 256674791, 260553984, 264426207, 268291420, 272149586, 276000666, 279844622,
  283681416, 287511009, 291333365, 295148446, 298956213, 302756630, 306549659, 310335263, 314113405, 317884048,
  321647155, 325402689, 329150615, 332890895, 336623493, 340348374, 344065500, 347774837, 351476347, 355169997,
  358855749, 362533569, 366203422, 369865271, 373519083, 377164822, 380802454, 384431944, 388053257, 391666359,
  395271216, 398867794, 402456058, 406035975, 409607512, 413170634, 416725308, 420271501, 423809180, 427338311,
  430858862, 434370800, 437874092, 441368706, 444854610, 448331770, 451800156, 455259735, 458710475, 462152344,
  465585312, 469009346, 472424415, 475830489, 479227535, 482615524, 485994425, 489364206, 492724838, 496076290,
  499418532, 502751533, 506075265, 509389697, 512694800, 515990544, 519276899, 522553837, 525821329, 529079345,
  532327857, 535566836, 538796254, 542016082, 545226292, 548426856, 551617746, 554798934, 557970393, 561132095,
  564284012, 567426118, 570558386, 573680788, 576793297, 579895888, 582988533, 586071206, 589143881, 592206531,
  595259132, 598301657, 601334080, 604356376, 607368520, 610370486, 613362249, 616343785, 619315068, 622276074,
  625226779, 628167158, 631097187, 634016841, 636926098, 639824933, 642713322, 645591243, 648458672, 651315585,
  654161960, 656997773, 659823003, 662637626, 665441620, 668234963, 671017632, 673789606, 676550863, 679301380,
  682041138, 684770113, 687488285, 690195633, 692892136, 695577773, 698252523, 700916366, 703569281, 706211249,
  708842249, 711462261, 714071266, 716669243, 719256174, 721832040, 724396820, 726950496, 729493049, 732024460,
  734544712, 737053784, 739551660, 742038321, 744513749, 746977926, 749430834, 751872457, 754302776, 756721775,
  759129436, 761525743, 763910678, 766284226, 768646369, 770997092, 773336378, 775664211, 777980575, 780285455,
  782578835, 784860700, 787131034, 789389823, 791637051, 793872704, 796096766, 798309224, 800510064, 802699270,
  804876829, 807042727, 809196950, 811339485, 813470319, 815589437, 817696827, 819792476, 821876371, 823948500,
  826008849, 828057407, 830094161, 832119100, 834132210, 836133482, 838122902, 840100459, 842066143, 844019941,
  845961844, 847891839, 849809917, 851716067, 853610278, 855492541, 857362844, 859221179, 861067535, 862901902,
  864724272, 866534634, 868332980, 870119301, 871893587, 873655830, 875406021, 877144153, 878870215, 880584201,
  882286103, 883975912, 885653620, 887319221, 888972707, 890614071, 892243305, 893860402, 895465356, 897058160,
  898638808, 900207293, 901763608, 903307749, 904839709, 906359481, 907867062, 909362444, 910845623, 912316594,
  913775351, 915221890, 916656206, 918078294, 919488151, 920885770, 922271150, 923644284, 925005171, 926353805,
  927690183, 929014303, 930326161, 931625753, 932913076, 934188129, 935450907, 936701410, 937939634, 939165576,
  940379236, 941580611, 942769699, 943946499, 945111010, 946263229, 947403155, 948530789, 949646128, 950749172,
  951839920, 952918372, 953984528, 955038388, 956079951, 957109217, 958126188, 959130862, 960123242, 961103327,
  962071118, 963026617, 963969824, 964900741, 965819370, 966725711, 967619767, 968501540, 969371031, 970228242,
  971073177, 971905837, 972726224, 973534343, 974330195, 975113784, 975885113, 976644185, 977391003, 978125571,
  978847893, 979557973, 980255815, 980941422, 981614800, 982275952, 982924883, 983561599, 984186103, 984798400,
  985398497, 985986397, 986562108, 987125633, 987676978, 988216151, 988743156, 989257999, 989760687, 990251227,
  990729624, 991195885, 991650017, 992092027, 992521922, 992939710, 993345396, 993738990, 994120498, 994489928,
  994847288, 995192585, 995525829, 995847027, 996156187, 996453319, 996738429, 997011529, 997272625, 997521727,
  997758845, 997983987, 998197163, 998398382, 998587654, 998764989, 998930397, 999083886, 999225469, 999355154,
  999472953, 999578875, 999672931, 999755132, 999825489, 999884013, 999930715, 999965606, 999988697, 1000000000,
  999999527, 999987289, 999963298, 999927566, 999880106, 999820929, 999750049, 999667476, 999573225, 999467308,
  999349737, 999220526, 999079689, 998927238, 998763186, 998587548, 998400337, 998201567, 997991251, 997769405,
  997536041, 997291176, 997034822, 996766994, 996487708, 996196978, 995894820, 995581247, 995256276, 994919922,
  994572201, 994213127, 993842717, 993460987, 993067953, 992663630, 992248035, 991821185, 991383095, 990933783,
  990473265, 990001559, 989518680, 989024646, 988519475, 988003184, 987475789, 986937310, 986387763, 985827165,
  985255536, 984672894, 984079255, 983474639, 982859063, 982232547, 981595109, 980946768, 980287541, 979617450,
  978936511, 978244745, 977542170, 976828806, 976104673, 975369789, 974624175, 973867850, 973100834, 972323147,
  971534810, 970735841, 969926261, 969106091, 968275351, 967434062, 966582244, 965719917, 964847103, 963963823,
  963070096, 962165945, 961251391, 960326454, 959391156, 958445519, 957489563, 956523311, 955546783, 954560002,
  953562989, 952555767, 951538357, 950510781, 949473061, 948425219, 947367278, 946299260, 945221187, 944133082,
  943034966, 941926864, 940808797, 939680787, 938542859, 937395034, 936237336, 935069787, 933892411, 932705230,
  931508268, 930301547, 929085092, 927858925, 926623070, 925377550, 924122388, 922857609, 921583235, 920299291,
  919005800, 917702786, 916390275, 915068290, 913736856, 912395998, 911045742, 909686112, 908317134, 906938833,
  905551236, 904154367, 902748254, 901332923, 899908399, 898474709, 897031880, 895579939, 894118912, 892648827,
  891169711, 889681590, 888184493, 886678447, 885163479, 883639617, 882106888, 880565322, 879014945, 877455786,
  875887873, 874311235, 872725899, 871131894, 869529248, 867917991, 866298150, 864669755, 863032834, 861387416,
  859733530, 858071205, 856400469, 854721353, 853033885, 851338095, 849634011, 847921662, 846201079, 844472290,
  842735325, 840990213, 839236984, 837475667, 835706292, 833928887, 832143484, 830350110, 828548797, 826739572,
  824922467, 823097510, 821264732, 819424162, 817575829, 815719763, 813855994, 811984552, 810105466, 808218766,
  806324481, 804422641, 802513276, 800596416, 798672090, 796740327, 794801158, 792854611, 790900717, 788939504,
  786971003, 784995244, 783012254, 781022064, 779024704, 777020203, 775008589, 772989893, 770964144, 768931371,
  766891603, 764844869, 762791199, 760730623, 758663168, 756588864, 754507740, 752419825, 750325148, 748223738,
  746115624, 744000834, 741879397, 739751343, 737616699, 735475495, 733327758, 731173518, 729012802, 726845640,
  724672059, 722492089, 720305756, 718113090, 715914119, 713708869, 711497371, 709279651, 707055737, 704825658,
  702589441, 700347113, 698098703, 695844238, 693583745, 691317252, 689044787, 686766376, 684482066, 682191901,
  679895928, 677594189, 675286731, 672973596, 670654829, 668330473, 666000570, 663665164, 661324297, 658978011,
  656626347, 654269347, 651907052, 649539503, 647166740, 644788802, 642405731, 640017566, 637624345, 635226107,
  632822892, 630414737, 628001681, 625583760, 623161014, 620733478, 618301189, 615864184, 613422500, 610976172,
  608525237, 606069728, 603609683, 601145135, 598676119, 596202670, 593724821, 591242607, 588756062, 586265217,
  583770107, 581270765, 578767222, 576259511, 573747665, 571231715, 568711692, 566187628, 563659555, 561127502,
  558591501, 556051581, 553507774, 550960108, 548408614, 545853321, 543294259, 540731455, 538164940, 535594741,
  533020887, 530443406, 527862326, 525277675, 522689480, 520097768, 517502566, 514903902, 512301802, 509696292,
  507087398, 504475147, 501859565, 499240676, 496618507, 493993083, 491364428, 488732568, 486097527, 483459330,
  480818001, 478173564, 475526043, 472875462, 470221843, 467565212, 464905590, 462243001, 459577468, 456909013,
  454237658, 451563427, 448886341, 446206422, 443523692, 440838172, 438149885, 435458850, 432765091, 430068626,
  427369478, 424667666, 421963212, 419256136, 416546457, 413834196, 411119373, 408402008, 405682119, 402959726,
  400234850, 397507508, 394777719, 392045504, 389310879, 386573864, 383834478, 381092737, 378348662, 375602268,
  372853575, 370102600, 367349360, 364593873, 361836157, 359076228, 356314104, 353551980, 350789856, 348027732,
  345265608, 342503484, 339741360, 336979236, 334217112, 331454988, 328692864, 325930740, 323168616, 320406492,
  317644368, 314882244, 312120120, 309357996, 306595872, 303833748, 301071624, 298309500, 295547375, 292785250,
  290023125, 287261000, 284498875, 281736750, 278974625, 276212500, 273450375, 270688250, 267926125, 265164000,
  262401875, 259639750, 256877625, 254115500, 251353375, 248591250, 245829125, 243067000, 240304875, 237542750,
  234780625, 232018500, 229256375, 226494250, 223732125, 220970000, 218207875, 215445750, 212683625, 209921500,
  207159375, 204397250, 201635125, 198873000, 196110875, 193348750, 190586625, 187824500, 185062375, 182300250,
  179538125, 176776000, 174013875, 171251750, 168489625, 165727500, 162965375, 160203250, 157441125, 154679000,
  151916875, 149154750, 146392625, 143630500, 140868375, 138106250, 135344125, 132582000, 129819875, 127057750,
  124295625, 121533500, 118771375, 116009250, 113247125, 110485000, 107722875, 104960750, 102198625, 99436500,
  96674375, 93912250, 91150125, 88388000, 85625875, 82863750, 80101625, 77339500, 74577375, 71815250,
  69053125, 66291000, 63528875, 60766750, 58004625, 55242500, 52480375, 49718250, 46956125, 44194000,
  41431875, 38669750, 35907625, 33145500, 30383375, 27621250, 24859125, 22097000, 19334875, 16572750,
  13810625, 11048500, 8286375, 5524250, 2762125, 0]

private def u130 : List Nat :=
[0, 333028170, 665336834, 996925993, 1327795646, 1657945794, 1987376436, 2316087573, 2644079204, 2971351330,
  3297903950, 3623737065, 3948850674, 4273244778, 4596919377, 4919874470, 5242110057, 5563626139, 5884422715, 6204499786,
  6523857351, 6842495411, 7160413965, 7477613014, 7794092557, 8109852595, 8424893128, 8739214156, 9052815678, 9365697695,
  9677860206, 9989303212, 10300026713, 10610030709, 10919315199, 11227880184, 11535725664, 11842851639, 12149258109, 12454945074,
  12759912534, 13064160490, 13367688940, 13670497885, 13972587326, 14273957262, 14574607693, 14874538619, 15173750041, 15472241958,
  15770014371, 16067067279, 16363400683, 16659014582, 16953908977, 17248083869, 17541539255, 17834275137, 18126291515, 18417588389,
  18708165758, 18998023623, 19287161984, 19575580841, 19863280194, 20150260043, 20436520388, 20722061229, 21006882566, 21290984400,
  21574366728, 21857029552, 22138972872, 22420196688, 22700701000, 22980485808, 23259551112, 23537896912, 23815523207, 24092429998,
  24368617285, 24644085067, 24918833345, 25192862118, 25466171388, 25738761152, 26010631412, 26281782167, 26552213417, 26821925162,
  27090917402, 27359190137, 27626743367, 27893577092, 28159691312, 28425086026, 28689761235, 28953716938, 29216953136, 29479469829,
  29741267015, 30002344695, 30262702869, 30522341537, 30781260698, 31039460353, 31296940502, 31553701144, 31809742280, 32065063909,
  32319666031, 32573548646, 32826711754, 33079155355, 33330879450, 33581884037, 33832169117, 34081734689, 34330580754, 34578707311,
  34826114361, 35072801904, 35318769939, 35564018466, 35808547486, 36052356998, 36295447003, 36537817500, 36779468490, 37020399973,
  37260611948, 37500104417, 37738877378, 37976930831, 38214264777, 38450879216, 38686774148, 38921949574, 39156405493, 39390141905,
  39623158811, 39855456211, 40087034105, 40317892493, 40548031375, 40777450752, 41006150624, 41234130991, 41461391854, 41687933212,
  41913755065, 42138857414, 42363240260, 42586903602, 42809847441, 43032071777, 43253576610, 43474361941, 43694427769, 43913774096,
  44132400921, 44350308244, 44567496066, 44783964387, 44999713208, 45214742528, 45429052349, 45642642669, 45855513489, 46067664809,
  46279096630, 46489808951, 46699801773, 46909075095, 47117628918, 47325463242, 47532578067, 47738973393, 47944649220, 48149605548,
  48353842377, 48557359706, 48760157536, 48962235867, 49163594698, 49364234030, 49564153861, 49763354192, 49961835023, 50159596353,
  50356638182, 50552960509, 50748563335, 50943446659, 51137610480, 51331054799, 51523779614, 51715784926, 51907070734, 52097637037,
  52287483835, 52476611128, 52665018915, 52852707195, 53039675968, 53225925233, 53411454991, 53596265239, 53780355978, 53963727207,
  54146378926, 54328311134, 54509523830, 54690017014, 54869790686, 55048844845, 55227179490, 55404794621, 55581690237, 55757866338,
  55933322924, 56108059994, 56282077547, 56455375584, 56627954103, 56799813105, 56970952589, 57141372555, 57311073004, 57480053934,
  57648315345, 57815857237, 57982679610, 58148782465, 58314165801, 58478829618, 58642773916, 58805998696, 58968503958, 59130289702,
  59291355928, 59451702637, 59611329829, 59770237504, 59928425663, 60085894307, 60242643436, 60398673051, 60553983153, 60708573743,
  60862444821, 61015596388, 61168028446, 61319740995, 61470734037, 61621007572, 61770561602, 61919396128, 62067511151, 62214906673,
  62361582695, 62507539218, 62652776244, 62797293774, 62941091810, 63084170353, 63226529405, 63368168967, 63509089041, 63649289629,
  63788770732, 63927532351, 64065574488, 64202897145, 64339500323, 64475384023, 64610548247, 64744992996, 64878718271, 65011724073,
  65144010404, 65275577264, 65406424654, 65536552574, 65665961027, 65794650010, 65922619525, 66049869572, 66176400150, 66302211260,
  66427302901, 66551675072, 66675327773, 66798261002, 66920474759, 67041969042, 67162743850, 67282799181, 67402135034, 67520751407,
  67638648297, 67755825703, 67872283622, 67988022051, 68103040988, 68217340431, 68330920377, 68443780822, 68555921764, 68667343200,
  68778045127, 68888027542, 68997290441, 69105833821, 69213657679, 69320762012, 69427146816, 69532812089, 69637757826, 69741984025,
  69845490682, 69948277794, 70050345359, 70151693373, 70252321834, 70352230737, 70451420080, 70549889861, 70647640077, 70744670726,
  70840981805, 70936573312, 71031445246, 71125597604, 71219030385, 71311743588, 71403737211, 71495011253, 71585565714, 71675400593,
  71764515889, 71852911603, 71940587735, 72027544285, 72113781253, 72199298641, 72284096450, 72368174681, 72451533336, 72534172417,
  72616091926, 72697291866, 72777772239, 72857533049, 72936574299, 73014895993, 73092498135, 73169380729, 73245543779, 73320987290,
  73395711267, 73469715716, 73543000642, 73615566051, 73687411949, 73758538342, 73828945237, 73898632640, 73967600559, 74035849000,
  74103377971, 74170187479, 74236277531, 74301648136, 74366299301, 74430231034, 74493443343, 74555936237, 74617709723, 74678763809,
  74739098504, 74798713815, 74857609751, 74915786319, 74973243527, 75029981383, 75085999894, 75141299067, 75195878909, 75249739427,
  75302880627, 75355302514, 75407005094, 75457988372, 75508252353, 75557797040, 75606622436, 75654728544, 75702115365, 75748782900,
  75794731149, 75839960111, 75884469784, 75928260165, 75971331250, 76013683032, 76055315505, 76096228660, 76136422486, 76175896972,
  76214652103, 76252687865, 76290004242, 76326601216, 76362478768, 76397636879, 76432075528, 76465794695, 76498794358, 76531074495,
  76562635084, 76593476103, 76623597529, 76652999340, 76681681513, 76709644026, 76736886858, 76763409987, 76789213391, 76814297050,
  76838660944, 76862305054, 76885229361, 76907433847, 76928918496, 76949683291, 76969728218, 76989053262, 77007658410, 77025543651,
  77042708973, 77059154368, 77074879827, 77089885343, 77104170910, 77117736524, 77130582181, 77142707880, 77154113621, 77164799405,
  77174765234, 77184011113, 77192537047, 77200343043, 77207429110, 77213795258, 77219441499, 77224367846, 77228574313, 77232060917,
  77234827675, 77236874607, 77238201733, 77238809074, 77238696654, 77237864498, 77236312631, 77234041081, 77231049876, 77227339045,
  77222908619, 77217758629, 77211889108, 77205300090, 77197991609, 77189963700, 77181216399, 77171749744, 77161563771, 77150658519,
  77139034027, 77126690333, 77113627477, 77099845498, 77085344437, 77070124333, 77054185226, 77037527156, 77020150163, 77002054286,
  76983239563, 76963706034, 76943453736, 76922482706, 76900792980, 76878384594, 76855257581, 76831411975, 76806847807, 76781565107,
  76755563904, 76728844224, 76701406091, 76673249528, 76644374555, 76614781190, 76584469448, 76553439341, 76521690878, 76489224065,
  76456038905, 76422135397, 76387513536, 76352173313, 76316114714, 76279337722, 76241842314, 76203628462, 76164696134, 76125045289,
  76084675885, 76043587869, 76001781184, 75959255765, 75916011540, 75872048429, 75827366343, 75781965186, 75735844851, 75689005223,
  75641446175, 75593167569, 75544169257, 75494451078, 75444012857, 75392854405, 75340975518, 75288375976, 75235055541, 75181013992,
  75126251127, 75070766762, 75014560728, 74957632873, 74899983060, 74841611174, 74782517109, 74722700774, 74662162093, 74600901003,
  74538917457, 74476211419, 74412782866, 74348631789, 74283758190, 74218162083, 74151843492, 74084802454, 74017039015, 73948553232,
  73879345172, 73809414910, 73738762530, 73667388128, 73595291805, 73522473671, 73448933844, 73374672448, 73299689615, 73223985483,
  73147560197, 73070413907, 72992546770, 72913958946, 72834650601, 72754621905, 72673873032, 72592404160, 72510215471, 72427307155,
  72343679413, 72259332449, 72174266467, 72088481674, 72001978274, 71914756475, 71826816482, 71738158500, 71648782739, 71558689407,
  71467878710, 71376350852, 71284106033, 71191144451, 71097466300, 71003071772, 70907961053, 70812134329, 70715591776, 70618333568,
  70520359872, 70421670851, 70322266662, 70222147454, 70121313373, 70019764558, 69917501140, 69814523242, 69710830977, 69606424450,
  69501303755, 69395468978, 69288920193, 69181657463, 69073680839, 68964990361, 68855586057, 68745467941, 68634636014, 68523090264,
  68410830665, 68297857175, 68184169735, 68069768272, 67954652694, 67838822891, 67722278738, 67605020088, 67487046775, 67368358614,
  67248955397, 67128836895, 67008002856, 66886453005, 66764187042, 66641204641, 66517505450, 66393089090, 66267955152, 66142103199,
  66015532762, 65888243342, 65760234404, 65631505379, 65502055661, 65371884605, 65240991527, 65109375699, 64977036351, 64843972665,
  64710183776, 64575668768, 64440426668, 64304456449, 64167757022, 64030327233, 63892165859, 63753271604, 63613643094, 63473278870,
  63332177380, 63190336974, 63047755890, 62904432247, 62760364027, 62615549062, 62469985007, 62323669307, 62176604085, 62028791510,
  61880233629, 61730932328, 61580889540, 61430107161, 61278587770, 61126332586, 60973343434, 60819622105, 60665170350, 60509989884,
  60354082384, 60197449490, 60040092805, 59882013849, 59723214150, 59563695198, 59403458445, 59242505306, 59080837158, 58918455292,
  58755361008, 58591555570, 58427040201, 58261816087, 58095884325, 57929246023, 57761902250, 57593854036, 57425102371, 57255648205,
  57085492451, 56914635977, 56743079561, 56570823992, 56397870018, 56224218348, 56049869647, 55874824538, 55699084279, 55522650643,
  55345523994, 55167704769, 54989193243, 54809989649, 54630094292, 54449507313, 54268228807, 54086259554, 53903599550, 53720248743,
  53536207034, 53351474273, 53166050262, 52979934756, 52793127586, 52605628402, 52417436801, 52228552326, 52038974605, 51848703073,
  51657737107, 51466076172, 51273719531, 51080666830, 50886917357, 50692470189, 50497324341, 50301478763, 50104932341, 49907684054,
  49709732653, 49511076817, 49311715156, 49111646206, 48910868603, 48709380730, 48507180891, 48304267311, 48100638394, 47896292333,
  47691226833, 47485439926, 47278929458, 47071693005, 46863728361, 46655032873, 46445604182, 46235439375, 46024535724, 45812890300,
  45600500037, 45387361771, 45173472174, 44958827749, 44743424879, 44527259796, 44310328569, 44092627116, 43874151139, 43654896340,
  43434858031, 43214031313, 42992411067, 42769991939, 42546768322, 42322734347, 42097883854, 41872210381, 41645707137, 41418367064,
  41190182606, 40961145788, 40731248183, 40500480862, 40268834344, 40036298540, 39802862684, 39568515277, 39333243901, 39097035149,
  38859874472, 38621745972, 38382632163, 38142513604, 37901368451, 37659171793, 37415893934, 37172140426, 36927919192, 36683216853,
  36438014425, 36192319849, 35946130244, 35699536306, 35452363734, 35204692814, 34956520535, 34707843844, 34458659646, 34208964802,
  33958756131, 33708030406, 33456778452, 33205002857, 32952700253, 32699867222, 32446500297, 32192595959, 31938144445, 31683148328,
  31427603927, 31171507516, 30914855287, 30657636917, 30399854967, 30141505471, 29882584375, 29623087570, 29363010881, 29102350064,
  28841100804, 28579251786, 28316805483, 28053757357, 27790102789, 27525837080, 27260955447, 26995540797, 26729661508, 26463136242,
  26195974611, 25928156336, 25659675917, 25390543141, 25120736920, 24850251459, 24579175877, 24307408981, 24034944590, 23761776428,
  23487898058, 23213302923, 22937984347, 22661952627, 22385183600, 22107670145, 21829404946, 21550398558, 21270625301, 20990077384,
  20708765516, 20426662759, 20143818306, 19860185298, 19575735479, 19290459843, 19004349114, 18717393795, 18429604996, 18140951806,
  17851423944, 17561010868, 17269701699, 16977507747, 16684394999, 16390351599, 16095365358, 15799458017, 15502600427, 15204727205,
  14905878900, 14606029038, 14305140505, 14003239160, 13700264843, 13396252977, 13091129169, 12784914619, 12477580535, 12169106094,
  11859475387, 11548664140, 11236646875, 10923404696, 10608913968, 10293150191, 9976089641, 9657700007, 9337977253, 9016866048,
  8694334563, 8370349240, 8044874345, 7717871683, 7389301474, 7059120163, 6727282325, 6393738622, 6058447606, 5721337415,
  5382346249, 5041407080, 4698446387, 4353383480, 4006129933, 3656587185, 3304649676, 2950186311, 2593056126, 2233097017,
  1870119399, 1503900752, 1134169414, 760593608, 382752867, 0]

private def c169_out : List Nat :=
[0, 322916321, 645172970, 966769594, 1287705840, 1607981359, 1927595803, 2246548826, 2564840085, 2882469237,
  3199435944, 3515739867, 3831380672, 4146358024, 4460671592, 4774321046, 5087306058, 5399626303, 5711281457, 6022271198,
  6332595206, 6642253162, 6951244751, 7259569658, 7567227570, 7874218177, 8180541170, 8486196242, 8791183087, 9095501402,
  9399150886, 9702131239, 10004442162, 10306083360, 10607054538, 10907355403, 11206985663, 11505945030, 11804233216, 12101849935,
  12398794902, 12695067835, 12990668454, 13285596478, 13579851631, 13873433636, 14166342219, 14458577107, 14750138029, 15041024716,
  15331236899, 15620774313, 15909636692, 16197823773, 16485335295, 16772170998, 17058330623, 17343813913, 17628620612, 17912750466,
  18196203223, 18478978632, 18761076444, 19042496410, 19323238284, 19603301820, 19882686775, 20161392907, 20439419975, 20716767739,
  20993435962, 21269424407, 21544732839, 21819361024, 22093308730, 22366575725, 22639161781, 22911066668, 23182290160, 23452832032,
  23722692059, 23991870018, 24260365688, 24528178849, 24795309281, 25061756767, 25327521091, 25592602037, 25856999392, 26120712943,
  26383742479, 26646087791, 26907748669, 27168724906, 27429016295, 27688622632, 27947543713, 28205779335, 28463329297, 28720193398,
  28976371440, 29231863225, 29486668556, 29740787238, 29994219076, 30246963878, 30499021451, 30750391605, 31001074150, 31251068897,
  31500375659, 31748994250, 31996924484, 32244166178, 32490719148, 32736583212, 32981758190, 33226243902, 33470040169, 33713146813,
  33955563658, 34197290528, 34438327249, 34678673647, 34918329550, 35157294786, 35395569185, 35633152577, 35870044794, 36106245669,
  36341755035, 36576572726, 36810698578, 37044132428, 37276874112, 37508923469, 37740280339, 37970944561, 38200915977, 38430194428,
  38658779758, 38886671811, 39113870431, 39340375464, 39566186757, 39791304157, 40015727512, 40239456672, 40462491486, 40684831806,
  40906477483, 41127428371, 41347684322, 41567245191, 41786110834, 42004281106, 42221755864, 42438534967, 42654618272, 42870005639,
  43084696928, 43298692001, 43511990719, 43724592944, 43936498540, 44147707371, 44358219303, 44568034201, 44777151932, 44985572363,
  45193295362, 45400320798, 45606648541, 45812278461, 46017210430, 46221444319, 46424980002, 46627817352, 46829956243, 47031396550,
  47232138149, 47432180917, 47631524730, 47830169467, 48028115007, 48225361229, 48421908013, 48617755240, 48812902792, 49007350552,
  49201098402, 49394146227, 49586493910, 49778141338, 49969088396, 50159334971, 50348880950, 50537726221, 50725870673, 50913314196,
  51100056680, 51286098016, 51471438095, 51656076810, 51840014054, 52023249720, 52205783702, 52387615896, 52568746197, 52749174502,
  52928900707, 53107924710, 53286246410, 53463865705, 53640782495, 53816996680, 53992508161, 54167316840, 54341422618, 54514825399,
  54687525085, 54859521581, 55030814791, 55201404620, 55371290975, 55540473761, 55708952886, 55876728256, 56043799780, 56210167367,
  56375830926, 56540790366, 56705045598, 56868596533, 57031443082, 57193585156, 57355022668, 57515755531, 57675783658, 57835106962,
  57993725358, 58151638761, 58308847085, 58465350246, 58621148160, 58776240743, 58930627912, 59084309583, 59237285674, 59389556103,
  59541120788, 59691979647, 59842132599, 59991579563, 60140320459, 60288355207, 60435683726, 60582305938, 60728221763, 60873431122,
  61017933937, 61161730130, 61304819623, 61447202338, 61588878199, 61729847129, 61870109051, 62009663889, 62148511568, 62286652013,
  62424085148, 62560810899, 62696829192, 62832139953, 62966743109, 63100638586, 63233826313, 63366306216, 63498078224, 63629142266,
  63759498271, 63889146168, 64018085887, 64146317358, 64273840513, 64400655282, 64526761597, 64652159391, 64776848596, 64900829145,
  65024100971, 65146664009, 65268518193, 65389663459, 65510099741, 65629826976, 65748845101, 65867154053, 65984753769, 66101644188,
  66217825248, 66333296889, 66448059050, 66562111672, 66675454695, 66788088061, 66900011712, 67011225590, 67121729639, 67231523802,
  67340608023, 67448982248, 67556646421, 67663600488, 67769844396, 67875378092, 67980201523, 68084314637, 68187717383, 68290409710,
  68392391567, 68493662905, 68594223675, 68694073828, 68793213315, 68891642089, 68989360103, 69086367310, 69182663663, 69278249117,
  69373123627, 69467287147, 69560739633, 69653481042, 69745511329, 69836830451, 69927438366, 70017335030, 70106520402, 70194994440,
  70282757102, 70369808347, 70456148134, 70541776422, 70626693171, 70710898340, 70794391889, 70877173778, 70959243967, 71040602416,
  71121249086, 71201183936, 71280406927, 71358918018, 71436717170, 71513804342, 71590179494, 71665842585, 71740793574, 71815032421,
  71888559083, 71961373518, 72033475684, 72104865538, 72175543036, 72245508134, 72314760786, 72383300946, 72451128567, 72518243602,
  72584646001, 72650335714, 72715312690, 72779576877, 72843128222, 72905966672, 72968092174, 73029504674, 73090204117, 73150190449,
  73209463615, 73268023561, 73325870232, 73383003573, 73439423530, 73495130049, 73550123076, 73604402558, 73657968442, 73710820676,
  73762959207, 73814383985, 73865094959, 73915092080, 73964375298, 74012944566, 74060799836, 74107941063, 74154368200, 74200081204,
  74245080032, 74289364641, 74332934990, 74375791040, 74417932751, 74459360086, 74500073009, 74540071484, 74579355478, 74617924958,
  74655779893, 74692920252, 74729346007, 74765057131, 74800053597, 74834335381, 74867902460, 74900754812, 74932892416, 74964315254,
  74995023307, 75025016559, 75054294995, 75082858600, 75110707363, 75137841272, 75164260316, 75189964487, 75214953777, 75239228179,
  75262787688, 75285632299, 75307762009, 75329176815, 75349876716, 75369861711, 75389131800, 75407686985, 75425527267, 75442652648,
  75459063132, 75474758722, 75489739423, 75504005240, 75517556177, 75530392241, 75542513437, 75553919771, 75564611249, 75574587877,
  75583849662, 75592396609, 75600228724, 75607346013, 75613748482, 75619436134, 75624408974, 75628667006, 75632210232, 75635038654,
  75637152273, 75638551088, 75639235098, 75639204301, 75638458692, 75636998265, 75634823012, 75631932924, 75628327989, 75624008193,
  75618973521, 75613223954, 75606759470, 75599580046, 75591685654, 75583076265, 75573751844, 75563712354, 75552957754, 75541487999,
  75529303039, 75516402821, 75502787285, 75488456367, 75473409999, 75457648105, 75441170604, 75423977409, 75406068426, 75387443554,
  75368102684, 75348045700, 75327272476, 75305782878, 75283576762, 75260653975, 75237014351, 75212657713, 75187583871, 75161792622,
  75135283775, 75108057155, 75080112598, 75051449954, 75022069084, 74991969862, 74961152178, 74929615929, 74897361023, 74864387381,
  74830694934, 74796283623, 74761153399, 74725304225, 74688736071, 74651448919, 74613442757, 74574717585, 74535273409, 74495110245,
  74454228117, 74412627056, 74370307100, 74327268295, 74283510694, 74239034356, 74193839347, 74147925738, 74101293608, 74053943039,
  74005874121, 73957086947, 73907581615, 73857358229, 73806416896, 73754757728, 73702380839, 73649286348, 73595474376, 73540945048,
  73485698496, 73429734861, 73373054285, 73315656912, 73257542887, 73198712356, 73139165465, 73078902360, 73017923188, 72956228098,
  72893817239, 72830690759, 72766848805, 72702291521, 72637019049, 72571031529, 72504329100, 72436911897, 72368780053, 72299933696,
  72230372953, 72160097945, 72089108789, 72017405599, 71944988483, 71871857547, 71798012892, 71723454612, 71648182797, 71572197527,
  71495498878, 71418086917, 71339961705, 71261123294, 71181571728, 71101307041, 71020329260, 70938638402, 70856234473, 70773117469,
  70689287377, 70604744172, 70519487818, 70433518265, 70346835452, 70259439304, 70171329733, 70082506636, 69992969896, 69902719381,
  69811754942, 69720076414, 69627683616, 69534576347, 69440754390, 69346217507, 69250965441, 69154997913, 69058314624, 68960915251,
  68862799448, 68763966847, 68664417052, 68564149642, 68463164168, 68361460152, 68259037085, 68155894427, 68052031604, 67947448008,
  67842142994, 67736115879, 67629365939, 67521892408, 67413694474, 67304771278, 67195121908, 67084745400, 66973640730, 66861806813,
  66749242497, 66635946557, 66521917689, 66407154504, 66291655517, 66175419136, 66058443649, 65940727209, 65822267802, 65703067010,
  65583126452, 65462447658, 65341032038, 65218881040, 65095996085, 64972379125, 64848031066, 64722953286, 64597147136, 64470613942,
  64343355002, 64215371589, 64086664950, 63957236305, 63827086812, 63696217637, 63564629921, 63432324778, 63299303293, 63165566524,
  63031115467, 62895951126, 62760074477, 62623486468, 62486188020, 62348179987, 62209463232, 62070038591, 61929906871, 61789068848,
  61647525271, 61505276858, 61362324298, 61218668209, 61074309219, 60929247927, 60783484899, 60637020672, 60489855750, 60341991126,
  60193428190, 60044167252, 59894208677, 59743552707, 59592199551, 59440149474, 59287402615, 59133959078, 58979819494, 58824983890,
  58669452258, 58513224552, 58356300688, 58198680544, 58040363960, 57881350836, 57721640932, 57561233966, 57400129614, 57238327616,
  57075827564, 56912629004, 56748731548, 56584134653, 56418838068, 56252841267, 56086143561, 55918744210, 55750642425, 55581837365,
  55412328259, 55242114158, 55071194059, 54899566901, 54727231565, 54554187007, 54380431986, 54205965199, 54030785280, 53854890997,
  53678280955, 53500953379, 53322906746, 53144139384, 52964649411, 52784435110, 52603494419, 52421825496, 52239426071, 52056294012,
  51872427030, 51687822725, 51502478619, 51316392104, 51129560437, 50941980779, 50753650167, 50564565513, 50374723605, 50184121060,
  49992754490, 49800620200, 49607714329, 49414032840, 49219571508, 49024325908, 48828291405, 48631463134, 48433835990, 48235404606,
  48036163402, 47836106405, 47635227312, 47433519461, 47230975795, 47027588820, 46823350563, 46618252516, 46412285597, 46205440000,
  45997705145, 45789069555, 45579520699, 45369044803, 45157626567, 44945248818, 44731891999, 44517532836, 44302784132, 44087705726,
  43872324864, 43656547125, 43440370705, 43223789517, 43006805985, 42789418250, 42571624431, 42353422629, 42134806536, 41915778603,
  41696336869, 41476479353, 41256204052, 41035504422, 40814373833, 40592819327, 40370848031, 40148439334, 39925586377, 39702305707,
  39478590433, 39254443094, 39029885379, 38804881513, 38579424352, 38353516388, 38127165048, 37900358127, 37673093195, 37445367784,
  37217179416, 36988525571, 36759408804, 36529826565, 36299771101, 36069239756, 35838235118, 35606754498, 35374805817, 35142375692,
  34909445137, 34676022090, 34442103668, 34207780564, 33972878474, 33737477681, 33501575170, 33265167886, 33028252730, 32790826561,
  32552886194, 32314428400, 32075444000, 31835935579, 31595899765, 31355333137, 31114232224, 30872593504, 30630407210, 30387675912,
  30144395924, 29900563517, 29656174878, 29411219682, 29165700483, 28919613314, 28672954114, 28425718771, 28177903106, 27929502870,
  27680513743, 27430924406, 27180737327, 26929947963, 26678551690, 26426543803, 26173919515, 25920761727, 25667138812, 25412869425,
  25157963174, 24902399773, 24646173716, 24389294784, 24131741883, 23873509213, 23614685884, 23355170697, 23094957464, 22834039902,
  22572411566, 22310065893, 22046996198, 21783212770, 21518691439, 21253425074, 20987406351, 20720645816, 20453117780, 20184814443,
  19915746504, 19645887014, 19375285157, 19103894063, 18831685465, 18558650346, 18284779417, 18010063170, 17734512702, 17458097089,
  17180806036, 16902628988, 16623555051, 16343595520, 16062716367, 15780905719, 15498151370, 15214475045, 14929847575, 14644203559,
  14357583525, 14069960980, 13781298787, 13491622783, 13200872784, 12909084189, 12616182576, 12322189119, 12027074997, 11730819356,
  11433406255, 11134811386, 10835009236, 10533980869, 10231702610, 9928149917, 9623299018, 9317117553, 9009601433, 8700695271,
  8390367176, 8078583523, 7765308508, 7450503857, 7134129706, 6816142407, 6496496432, 6175142330, 5852038528, 5527113022,
  5200303856, 4871543822, 4540759194, 4207869046, 3872784677, 3535407200, 3195630664, 2853323498, 2508344139, 2160529717,
  1809689624, 1455599907, 1097986756, 736514811, 370756444, 0]

private def c170_m0 : List Nat :=
[0, 281742280, 562880987, 843416068, 1123347470, 1402675141, 1681399029, 1959519082, 2237035248, 2513947475,
  2790255712, 3065959907, 3341060009, 3615555967, 3889447730, 4162735248, 4435418470, 4707497346, 4978971826, 5249841859,
  5520107396, 5789768387, 6058824783, 6327276535, 6595123594, 6862365910, 7129003435, 7395036121, 7660463919, 7925286782,
  8189504661, 8453117508, 8716125276, 8978527918, 9240325387, 9501517635, 9762104616, 10022086283, 10281462590, 10540233491,
  10798398940, 11055958890, 11312913297, 11569262115, 11825005298, 12080142802, 12334674582, 12588600593, 12841920791, 13094635131,
  13346743570, 13598246063, 13849142567, 14099433039, 14349117435, 14598195712, 14846667828, 15094533739, 15341793403, 15588446778,
  15834493821, 16079934491, 16324768746, 16568996544, 16812617844, 17055632604, 17298040784, 17539842342, 17781037238, 18021625431,
  18261606881, 18500981547, 18739749390, 18977910369, 19215464445, 19452411578, 19688751729, 19924484858, 20159610926, 20394129894,
  20628041723, 20861346375, 21094043810, 21326133990, 21557616877, 21788492432, 22018760617, 22248421393, 22477474723, 22705920568,
  22933758891, 23160989654, 23387612820, 23613628350, 23839036208, 24063836356, 24288028756, 24511613372, 24734590166, 24956959102,
  25178720142, 25399873250, 25620418389, 25840355523, 26059684615, 26278405629, 26496518528, 26714023277, 26930919839, 27147208178,
  27362888259, 27577960046, 27792423504, 28006278597, 28219525289, 28432163546, 28644193333, 28855614615, 29066427357, 29276631524,
  29486227083, 29695213999, 29903592238, 30111361766, 30318522549, 30525074554, 30731017747, 30936352095, 31141077565, 31345194125,
  31548701741, 31751600381, 31953890013, 32155570605, 32356642126, 32557104543, 32756957825, 32956201941, 33154836861, 33352862553,
  33550278987, 33747086133, 33943283961, 34138872441, 34333851543, 34528221239, 34721981499, 34915132295, 35107673598, 35299605380,
  35490927613, 35681640270, 35871743323, 36061236746, 36250120511, 36438394592, 36626058963, 36813113598, 36999558472, 37185393559,
  37370618834, 37555234273, 37739239851, 37922635544, 38105421329, 38287597182, 38469163080, 38650119000, 38830464919, 39010200816,
  39189326669, 39367842456, 39545748156, 39723043749, 39899729214, 40075804530, 40251269678, 40426124639, 40600369393, 40774003921,
  40947028205, 41119442227, 41291245969, 41462439413, 41633022542, 41802995340, 41972357789, 42141109874, 42309251578, 42476782886,
  42643703783, 42810014254, 42975714284, 43140803859, 43305282964, 43469151586, 43632409711, 43795057326, 43957094419, 44118520976,
  44279336986, 44439542436, 44599137314, 44758121609, 44916495309, 45074258403, 45231410880, 45387952730, 45543883942, 45699204506,
  45853914412, 46008013650, 46161502210, 46314380083, 46466647259, 46618303729, 46769349484, 46919784515, 47069608813, 47218822369,
  47367425175, 47515417222, 47662798501, 47809569004, 47955728722, 48101277647, 48246215770, 48390543082, 48534259575, 48677365240,
  48819860068, 48961744050, 49103017177, 49243679440, 49383730830, 49523171336, 49662000949, 49800219659, 49937827455, 50074824327,
  50211210264, 50346985254, 50482149285, 50616702345, 50750644421, 50883975499, 51016695566, 51148804607, 51280302607, 51411189550,
  51541465420, 51671130199, 51800183869, 51928626413, 52056457811, 52183678045, 52310287096, 52436284944, 52561671569, 52686446951,
  52810611071, 52934163909, 53057105444, 53179435656, 53301154526, 53422262034, 53542758160, 53662642884, 53781916187, 53900578050,
  54018628454, 54136067381, 54252894813, 54369110732, 54484715121, 54599707962, 54714089240, 54827858938, 54941017042, 55053563536,
  55165498406, 55276821639, 55387533221, 55497633140, 55607121385, 55715997944, 55824262807, 55931915965, 56038957409, 56145387130,
  56251205121, 56356411376, 56461005889, 56564988655, 56668359670, 56771118930, 56873266434, 56974802179, 57075726165, 57176038392,
  57275738860, 57374827572, 57473304530, 57571169738, 57668423201, 57765064924, 57861094913, 57956513175, 58051319718, 58145514552,
  58239097686, 58332069131, 58424428898, 58516177000, 58607313450, 58697838263, 58787751453, 58877053037, 58965743031, 59053821453,
  59141288321, 59228143655, 59314387474, 59400019800, 59485040654, 59569450059, 59653248037, 59736434613, 59819009811, 59900973657,
  59982326177, 60063067397, 60143197345, 60222716049, 60301623538, 60379919841, 60457604988, 60534679010, 60611141939, 60686993806,
  60762234643, 60836864483, 60910883359, 60984291304, 61057088353, 61129274540, 61200849900, 61271814468, 61342168279, 61411911368,
  61481043771, 61549565524, 61617476663, 61684777224, 61751467242, 61817546754, 61883015796, 61947874403, 62012122612, 62075760457,
  62138787975, 62201205200, 62263012166, 62324208909, 62384795462, 62444771858, 62504138131, 62562894312, 62621040433, 62678576526,
  62735502620, 62791818745, 62847524929, 62902621199, 62957107582, 63010984104, 63064250788, 63116907658, 63168954735, 63220392039,
  63271219590, 63321437404, 63371045497, 63420043883, 63468432574, 63516211581, 63563380911, 63609940571, 63655890565, 63701230894,
  63745961558, 63790082554, 63833593876, 63876495515, 63918787460, 63960469696, 64001542206, 64042004970, 64081857963, 64121101157,
  64159734522, 64197758021, 64235171616, 64271975263, 64308168914, 64343752517, 64378726014, 64413089343, 64446842436, 64479985219,
  64512517613, 64544439533, 64575750886, 64606451574, 64636541491, 64666020522, 64694888546, 64723145431, 64750791037, 64777825233,
  64804247896, 64830058916, 64855258194, 64879845640, 64903821172, 64927184716, 64949936207, 64972075587, 64993602806, 65014517822,
  65034820601, 65054511115, 65073589343, 65092055273, 65109908898, 65127150218, 65143779240, 65159795977, 65175200448, 65189992679,
  65204172700, 65217740549, 65230696268, 65243039906, 65254771517, 65265891161, 65276398903, 65286294812, 65295578963, 65304251435,
  65312312311, 65319761679, 65326599631, 65332826262, 65338441672, 65343445965, 65347839248, 65351621632, 65354793230, 65357354160,
  65359304544, 65360644505, 65361374169, 65361493665, 65361003125, 65359902686, 65358192484, 65355872658, 65352943348, 65349404698,
  65345256851, 65340499955, 65335134157, 65329159606, 65322576453, 65315384849, 65307584947, 65299176900, 65290160863, 65280536990,
  65270305437, 65259466359, 65248019911, 65235966250, 65223305531, 65210037909, 65196163539, 65181682576, 65166595174, 65150901485,
  65134601662, 65117695856, 65100184217, 65082066893, 65063344031, 65044015776, 65024082272, 65003543661, 64982400082, 64960651676,
  64938298586, 64915340953, 64891778915, 64867612605, 64842842155, 64817467692, 64791489340, 64764907218, 64737721444, 64709932133,
  64681539394, 64652543332, 64622944046, 64592741631, 64561936177, 64530527768, 64498516483, 64465902395, 64432685570, 64398866070,
  64364443950, 64329419259, 64293792038, 64257562323, 64220730143, 64183295521, 64145258473, 64106619006, 64067377119, 64027532803,
  63987086041, 63946036807, 63904385066, 63862130773, 63819273874, 63775814306, 63731751995, 63687086858, 63641818799, 63595947713,
  63549473485, 63502395987, 63454715078, 63406430606, 63357542406, 63308050300, 63257954096, 63207253589, 63155948560, 63104038775,
  63051523984, 62998403922, 62944678309, 62890346847, 62835409221, 62779865098, 62723714128, 62666955940, 62609590146, 62551616335,
  62493034076, 62433842918, 62374042385, 62313631979, 62252611176, 62190979427, 62128736156, 62065880759, 62002412603, 61938331025,
  61873635330, 61808324789, 61742398639, 61675856078, 61608696266, 61540918321, 61472521316, 61403504278, 61333866184, 61263605956,
  61192722458, 61121214491, 61049080786, 60976320000, 60902930705, 60828911376, 60754260382, 60678975959, 60603059551, 60526512585,
  60449336830, 60371534206, 60293106066, 60214053744, 60134378531, 60054081724, 59973164602, 59891628425, 59809474435, 59726703829,
  59643317811, 59559317568, 59474704266, 59389479055, 59303643038, 59217197272, 59130142851, 59042480904, 58954212431, 58865338387,
  58775859818, 58685777723, 58595093111, 58503807113, 58411920641, 58319434561, 58226349749, 58132667118, 58038387505, 57943511728,
  57848040585, 57751974854, 57655315295, 57558062679, 57460217755, 57361781224, 57262753767, 57163136076, 57062928823, 56962132722,
  56860748406, 56758776391, 56656217236, 56553071482, 56449340199, 56345023425, 56240121671, 56134635426, 56028565160, 55921911320,
  55814674333, 55706854605, 55598452520, 55489468406, 55379902604, 55269755433, 55159027191, 55047718153, 54935828572, 54823358642,
  54710308571, 54596678544, 54482468723, 54367679246, 54252310191, 54136361649, 54019833688, 53902726351, 53785039657, 53666773601,
  53547928152, 53428503254, 53308498785, 53187914638, 53066750680, 52945006752, 52822682667, 52699778213, 52576293665, 52452229699,
  52327585921, 52202361996, 52076557470, 51950171861, 51823204746, 51695655582, 51567523793, 51438809333, 51309511559, 51179629796,
  51049163336, 50918111438, 50786473326, 50654248189, 50521435282, 50388033722, 50254042589, 50119460925, 49984287840, 49848522299,
  49712163226, 49575209615, 49437660307, 49299514439, 49160770877, 49021428329, 48881485456, 48740940874, 48599793149, 48458040921,
  48315682658, 48172716775, 48029141634, 47884955544, 47740156889, 47594743862, 47448714598, 47302067171, 47154799794, 47006910519,
  46858397024, 46709257240, 46559488954, 46409089747, 46258057367, 46106389220, 45954082938, 45801135727, 45647544934, 45493307753,
  45338421271, 45182882500, 45026688324, 44869835498, 44712320683, 44554140420, 44395291127, 44235769103, 44075570479, 43914691384,
  43753127643, 43590874920, 43427928706, 43264284307, 43099936832, 42934881185, 42769112042, 42602623843, 42435410770, 42267466795,
  42098785502, 41929360147, 41759183631, 41588248464, 41416546723, 41244070009, 41070809393, 40896755374, 40721897733, 40546225478,
  40369726724, 40192388535, 40014196733, 39835135614, 39655187592, 39474332670, 39292546783, 39110373095, 38927809866, 38744916935,
  38561721547, 38378129282, 38194138337, 38009742623, 37824944566, 37639742306, 37454133962, 37268117635, 37081687016, 36894844557,
  36707588298, 36519916256, 36331826430, 36143312275, 35954367160, 35764998129, 35575212308, 35384989085, 35194321602, 35003226407,
  34811696607, 34619734742, 34427362502, 34234544111, 34041272425, 33847549935, 33653384070, 33458762624, 33263683167, 33068143230,
  32872140337, 32675671967, 32478740674, 32281343910, 32083473921, 31885128051, 31686308888, 31487013743, 31287250537, 31087005887,
  30886260807, 30685023235, 30483290288, 30281152658, 30078436042, 29875220723, 29671503687, 29467281877, 29262552196, 29057311502,
  28851556610, 28645284291, 28438485366, 28231162419, 28023312079, 27814930926, 27606015488, 27396562242, 27186561423, 26976015599,
  26764921085, 26553274152, 26341070988, 26128301266, 25914967542, 25701065847, 25486592122, 25271542254, 25055912063, 24839697302,
  24622893650, 24405489787, 24187488182, 23968884292, 23749673493, 23529851080, 23309412267, 23088439954, 22867002514, 22644918602,
  22422197825, 22198819899, 21974779317, 21750085860, 21524718434, 21298671239, 21072033385, 20844703673, 20616675915, 20387943828,
  20158500967, 19928340769, 19697456548, 19465858595, 19233522738, 19000441848, 18766608600, 18532033540, 18296690978, 18060573116,
  17823690651, 17586016636, 17347600254, 17108394634, 16868371511, 16627521867, 16385836413, 16143305641, 15899940648, 15655710509,
  15410604930, 15164613357, 14917724894, 14669950838, 14421257159, 14171631985, 13921063111, 13669572261, 13417130266, 13163671725,
  12909237166, 12653800095, 12397323377, 12139832848, 11881268323, 11621665202, 11360949063, 11099141080, 10836212432, 10572142266,
  10306914640, 10040505246, 9772888571, 9504045679, 9233952895, 8962585676, 8689920252, 8415924262, 8140593617, 7863872929,
  7585730308, 7306132130, 7025042589, 6742423413, 6458234737, 6172432913, 5884972413, 5595803785, 5304885457, 5012145426,
  4717521734, 4420947175, 4122348021, 3821643348, 3518744453, 3213552451, 2905961390, 2595839699, 2283045815, 1967416868,
  1648762250, 1326858007, 1001430331, 672143861, 338570969, 0]

private def c170_out : List Nat :=
[0, 279208271, 557816356, 835824228, 1113231860, 1390039225, 1666246297, 1941853048, 2216859453, 2491265484,
  2765071115, 3038276320, 3310881073, 3582885348, 3854289118, 4125092358, 4395295042, 4664897144, 4933898638, 5202299499,
  5470099702, 5737299221, 6003898031, 6269896107, 6535293424, 6800089957, 7064285681, 7327880572, 7590874605, 7853267756,
  8115060000, 8376251313, 8636841671, 8896831050, 9156219426, 9415006776, 9673193075, 9930778300, 10187762428, 10444145435,
  10699927299, 10955107996, 11209687503, 11463665797, 11717042855, 11969818655, 12221993174, 12473566390, 12724538280, 12974908823,
  13224677996, 13473845777, 13722412145, 13970377077, 14217740552, 14464502548, 14710663044, 14956222019, 15201179451, 15445535320,
  15689289604, 15932442282, 16174993334, 16416942738, 16658290474, 16899036522, 17139180861, 17378723471, 17617664331, 17856003421,
  18093740721, 18330876211, 18567409871, 18803341681, 19038671622, 19273399673, 19507525815, 19741050028, 19973972292, 20206292588,
  20438010897, 20669127199, 20899641474, 21129553703, 21358863866, 21587571945, 21815677919, 22043181770, 22270083478, 22496383024,
  22722080388, 22947175551, 23171668494, 23395559198, 23618847643, 23841533810, 24063617680, 24285099234, 24505978452, 24726255315,
  24945929804, 25165001900, 25383471583, 25601338835, 25818603636, 26035265967, 26251325809, 26466783143, 26681637950, 26895890210,
  27109539905, 27322587016, 27535031524, 27746873410, 27958112655, 28168749240, 28378783147, 28588214357, 28797042851, 29005268611,
  29212891618, 29419911854, 29626329300, 29832143938, 30037355750, 30241964718, 30445970823, 30649374048, 30852174375, 31054371786,
  31255966263, 31456957789, 31657346346, 31857131917, 32056314485, 32254894033, 32452870544, 32650244001, 32847014387, 33043181686,
  33238745881, 33433706956, 33628064895, 33821819682, 34014971301, 34207519736, 34399464972, 34590806994, 34781545787, 34971681336,
  35161213625, 35350142641, 35538468369, 35726190794, 35913309903, 36099825682, 36285738117, 36471047195, 36655752903, 36839855228,
  37023354157, 37206249677, 37388541776, 37570230442, 37751315663, 37931797427, 38111675723, 38290950539, 38469621865, 38647689690,
  38825154003, 39002014794, 39178272053, 39353925770, 39528975935, 39703422539, 39877265573, 40050505028, 40223140895, 40395173166,
  40566601832, 40737426886, 40907648320, 41077266127, 41246280299, 41414690829, 41582497711, 41749700937, 41916300502, 42082296399,
  42247688623, 42412477168, 42576662028, 42740243198, 42903220673, 43065594448, 43227364519, 43388530881, 43549093529, 43709052460,
  43868407670, 44027159155, 44185306911, 44342850935, 44499791224, 44656127775, 44811860584, 44966989649, 45121514967, 45275436535,
  45428754351, 45581468412, 45733578716, 45885085261, 46035988045, 46186287065, 46335982319, 46485073806, 46633561523, 46781445468,
  46928725638, 47075402032, 47221474648, 47366943483, 47511808535, 47656069802, 47799727281, 47942780970, 48085230866, 48227076965,
  48368319265, 48508957763, 48648992455, 48788423337, 48927250405, 49065473654, 49203093080, 49340108678, 49476520443, 49612328369,
  49747532449, 49882132677, 50016129046, 50149521548, 50282310174, 50414494916, 50546075763, 50677052706, 50807425733, 50937194833,
  51066359993, 51194921200, 51322878439, 51450231697, 51576980958, 51703126207, 51828667428, 51953604605, 52077937721, 52201666760,
  52324791705, 52447312539, 52569229245, 52690541805, 52811250203, 52931354421, 53050854442, 53169750249, 53288041825, 53405729153,
  53522812217, 53639291000, 53755165486, 53870435659, 53985101504, 54099163006, 54212620150, 54325472921, 54437721306, 54549365291,
  54660404863, 54770840010, 54880670720, 54989896981, 55098518783, 55206536116, 55313948970, 55420757336, 55526961205, 55632560570,
  55737555424, 55841945761, 55945731575, 56048912862, 56151489617, 56253461836, 56354829517, 56455592659, 56555751260, 56655305319,
  56754254837, 56852599816, 56950340257, 57047476163, 57144007538, 57239934386, 57335256712, 57429974523, 57524087825, 57617596625,
  57710500932, 57802800755, 57894496105, 57985586992, 58076073427, 58165955423, 58255232993, 58343906151, 58431974912, 58519439291,
  58606299304, 58692554968, 58778206300, 58863253319, 58947696044, 59031534494, 59114768690, 59197398653, 59279424405, 59360845968,
  59441663364, 59521876618, 59601485753, 59680490795, 59758891768, 59836688699, 59913881614, 59990470539, 60066455503, 60141836533,
  60216613657, 60290786904, 60364356303, 60437321884, 60509683676, 60581441710, 60652596015, 60723146622, 60793093562, 60862436866,
  60931176564, 60999312688, 61066845268, 61133774336, 61200099923, 61265822059, 61330940775, 61395456102, 61459368070, 61522676710,
  61585382051, 61647484123, 61708982955, 61769878575, 61830171012, 61889860293, 61948946445, 62007429495, 62065309468, 62122586389,
  62179260282, 62235331171, 62290799077, 62345664021, 62399926024, 62453585104, 62506641279, 62559094566, 62610944979, 62662192532,
  62712837237, 62762879104, 62812318142, 62861154358, 62909387756, 62957018340, 63004046111, 63050471068, 63096293208, 63141512525,
  63186129011, 63230142655, 63273553444, 63316361362, 63358566389, 63400168504, 63441167681, 63481563892, 63521357105, 63560547284,
  63599134390, 63637118380, 63674499206, 63711276816, 63747451155, 63783022161, 63817989769, 63852353908, 63886114502, 63919271468,
  63951824719, 63983774161, 64015119694, 64045861209, 64075998592, 64105531720, 64134460462, 64162784679, 64190504220, 64217618946,
  64244128725, 64270033437, 64295332974, 64320027236, 64344116132, 64367599578, 64390477499, 64412749828, 64434416504, 64455477475,
  64475932696, 64495782129, 64515025744, 64533663517, 64551695430, 64569121473, 64585941642, 64602155938, 64617764371, 64632766954,
  64647163707, 64660954655, 64674139830, 64686719269, 64698693014, 64710061114, 64720823622, 64730980596, 64740532098, 64749478195,
  64757818958, 64765554463, 64772684789, 64779210020, 64785130243, 64790445550, 64795156035, 64799261796, 64802762934, 64805659555,
  64807951766, 64809639679, 64810723407, 64811203066, 64811078774, 64810350655, 64809018833, 64807083433, 64804544582, 64801402411,
  64797657050, 64793308632, 64788357292, 64782803165, 64776646388, 64769887099, 64762525438, 64754561543, 64745995556, 64736827617,
  64727057868, 64716686450, 64705713505, 64694139175, 64681963602, 64669186927, 64655809291, 64641830834, 64627251695, 64612072014,
  64596291929, 64579911577, 64562931093, 64545350611, 64527170264, 64508390184, 64489010499, 64469031336, 64448452821, 64427275080,
  64405498242, 64383122432, 64360147774, 64336574388, 64312402390, 64287631893, 64262263006, 64236295834, 64209730480, 64182567044,
  64154805621, 64126446301, 64097489169, 64067934305, 64037781783, 64007031673, 63975684039, 63943738940, 63911196427, 63878056548,
  63844319342, 63809984843, 63775053078, 63739524067, 63703397825, 63666674361, 63629353675, 63591435759, 63552920598, 63513808168,
  63474098437, 63433791364, 63392886899, 63351384982, 63309285545, 63266588509, 63223293786, 63179401277, 63134910872, 63089822451,
  63044135884, 62997851028, 62950967727, 62903485815, 62855405111, 62806725423, 62757446544, 62707568254, 62657090319, 62606012490,
  62554334503, 62502056078, 62449176919, 62395696714, 62341615133, 62286931829, 62231646436, 62175758570, 62119267826, 62062173779,
  62004475984, 61946173975, 61887267261, 61827755329, 61767637640, 61706913631, 61645582711, 61583644262, 61521097636, 61457942155,
  61394177110, 61329801757, 61264815318, 61199216977, 61133005879, 61066181127, 60998741780, 60930686851, 60862015302, 60792726040,
  60722817915, 60652289713, 60581140152, 60509367874, 60436971436, 60363949299, 60290299817, 60216021212, 60141114903, 60065582292,
  59989425123, 59912645290, 59835244122, 59757222929, 59678582977, 59599325538, 59519451868, 59438963202, 59357860759, 59276145711,
  59193819240, 59110882508, 59027336660, 58943182820, 58858422069, 58773055442, 58687084010, 58600508878, 58513331025, 58425551382,
  58337170974, 58248190778, 58158611781, 58068435091, 57977661600, 57886292151, 57794327599, 57701768836, 57608616677, 57514871919,
  57420535339, 57325607696, 57230089727, 57133982183, 57037285793, 56940001237, 56842129176, 56743670282, 56644625207, 56544994646,
  56444779210, 56343979397, 56242595747, 56140628780, 56038079547, 55934948067, 55831234832, 55726940313, 55622064959, 55516609200,
  55410573444, 55303958078, 55196763468, 55088989924, 54980637768, 54871707302, 54762198805, 54652112535, 54541448727, 54430207556,
  54318389214, 54205993867, 54093021661, 53979472717, 53865347094, 53750644867, 53635366087, 53519510781, 53403078951, 53286070574,
  53168485604, 53050323968, 52931585527, 52812270158, 52692377712, 52571908014, 52450860862, 52329236026, 52207033766, 52084254743,
  51960898547, 51836964827, 51712453114, 51587362910, 51461693778, 51335445159, 51208616463, 51081207627, 50953217995, 50824646876,
  50695493548, 50565757255, 50435437207, 50304532578, 50173042609, 50040966402, 49908303023, 49775051500, 49641210930, 49506780262,
  49371758408, 49236144347, 49099936906, 48963135210, 48825738111, 48687744303, 48549152433, 48409961104, 48270168869, 48129774356,
  47988776018, 47847172258, 47704961425, 47562141815, 47418711799, 47274669558, 47130013214, 46984740829, 46838850602, 46692340574,
  46545208410, 46397452029, 46249069205, 46100057508, 45950414673, 45800138096, 45649225395, 45497673764, 45345480540, 45192642904,
  45039157933, 44885022625, 44730233855, 44574788364, 44418682803, 44261913702, 44104477468, 43946370388, 43787588582, 43628128168,
  43467984961, 43307154613, 43145632604, 42983414230, 42820494589, 42656868574, 42492530851, 42327475850, 42161697742, 41995190488,
  41827947662, 41659962510, 41491227923, 41321736400, 41151480008, 40980450339, 40808638453, 40636034839, 40462629269, 40288410741,
  40113367360, 39937486180, 39760753014, 39583152148, 39404665987, 39225274524, 39044953685, 38864245045, 38683146864, 38501718981,
  38319988641, 38137861424, 37955335527, 37772404861, 37589071852, 37405334640, 37221191344, 37036640064, 36851674493, 36666297082,
  36480505871, 36294298877, 36107674099, 35920624992, 35733144925, 35545240942, 35356920169, 35168161994, 34978959559, 34789329412,
  34599264660, 34408767843, 34217860651, 34026507308, 33834700670, 33642443228, 33449742411, 33256586013, 33062971604, 32868896715,
  32674358869, 32479355547, 32283889302, 32087957586, 31891552645, 31694671823, 31497317708, 31299487611, 31101189453, 30902409851,
  30703129818, 30503357294, 30303089395, 30102416813, 29901165245, 29699414974, 29497162986, 29294406224, 29091141591, 28887365945,
  28683076101, 28478268829, 28272934952, 28067077053, 27860691761, 27653775655, 27446325265, 27238337067, 27029801296, 26820720520,
  26611091054, 26400909169, 26190171053, 25978866379, 25766997703, 25554561056, 25341552379, 25127967559, 24913802416, 24699052703,
  24483714099, 24267775284, 24051238727, 23834099885, 23616354134, 23397996769, 23179023004, 22959515739, 22739543347, 22518924483,
  22297668754, 22075755876, 21853180342, 21629951933, 21406049555, 21181467408, 20956294602, 20730429938, 20503867228, 20276600189,
  20048622376, 19819927225, 19590508052, 19360375146, 19129504337, 18897888495, 18665520295, 18432410283, 18198532769, 17963879954,
  17728462537, 17492253570, 17255302235, 17017561663, 16779003587, 16539618991, 16299398585, 16058332861, 15816432916, 15573667825,
  15330027294, 15085500769, 14840077354, 14593768346, 14346539715, 14098379589, 13849275763, 13599249961, 13348273014, 13096279521,
  12843310010, 12589337987, 12334326317, 12078300835, 11821201358, 11563063285, 11303812194, 11043469259, 10782005659, 10519400541,
  10255637963, 9990693617, 9724541990, 9457164146, 9188536410, 8918634239, 8647433863, 8374902921, 8101037324, 7825781684,
  7549104111, 7270970981, 6991346488, 6710192360, 6427468732, 6143131956, 5857136504, 5569432924, 5279979644, 4988704661,
  4695546017, 4400436505, 4103302399, 3804062773, 3502628926, 3198901972, 2892775959, 2584119315, 2272790479, 1958626580,
  1641437010, 1320997815, 997035187, 669213765, 337105921, 0]

private def c171_out : List Nat :=
[0, 276622319, 552648888, 828079694, 1102914726, 1377153971, 1650797418, 1923845054, 2196296868, 2468152848,
  2739412982, 3010077259, 3280145667, 3549618194, 3818494828, 4086775558, 4354460373, 4621549261, 4888042211, 5153939212,
  5419240252, 5683945321, 5948054407, 6211567499, 6474484586, 6736805657, 6998530702, 7259659709, 7520192668, 7780129569,
  8039470400, 8298215151, 8556363812, 8813916372, 9070872821, 9327233148, 9582997343, 9838165396, 10092737297, 10346713036,
  10600092603, 10852875988, 11105063181, 11356654173, 11607648953, 11858047512, 12107849841, 12357055930, 12605665769, 12853679349,
  13101096660, 13347917693, 13594142439, 13839770888, 14084803032, 14329238861, 14573078366, 14816321538, 15058968369, 15301018849,
  15542472969, 15783330720, 16023592094, 16263257082, 16502325675, 16740797864, 16978673641, 17215952996, 17452635921, 17688722408,
  17924212448, 18159106032, 18393403151, 18627103797, 18860207961, 19092715635, 19324626810, 19555941477, 19786659627, 20016781252,
  20246306343, 20475234891, 20703566887, 20931302322, 21158441188, 21384983475, 21610929175, 21836278278, 22061030775, 22285186658,
  22508745917, 22731708542, 22954074525, 23175843856, 23397016526, 23617592526, 23837571846, 24056954477, 24275740409, 24493929633,
  24711522139, 24928517917, 25144916958, 25360719253, 25575924791, 25790533563, 26004545559, 26217960770, 26430779186, 26643000797,
  26854625593, 27065653565, 27276084702, 27485918995, 27695156435, 27903797011, 28111840714, 28319287534, 28526137461, 28732390486,
  28938046599, 29143105791, 29347568052, 29551433372, 29754701742, 29957373152, 30159447593, 30360925056, 30561805532, 30762089011,
  30961775484, 31160864942, 31359357376, 31557252777, 31754551137, 31951252446, 32147356696, 32342863878, 32537773984, 32732087006,
  32925802935, 33118921763, 33311443482, 33503368085, 33694695563, 33885425909, 34075559115, 34265095174, 34454034078, 34642375821,
  34830120395, 35017267794, 35203818010, 35389771038, 35575126871, 35759885502, 35944046926, 36127611136, 36310578127, 36492947893,
  36674720429, 36855895729, 37036473788, 37216454602, 37395838165, 37574624473, 37752813522, 37930405307, 38107399825, 38283797071,
  38459597042, 38634799734, 38809405143, 38983413267, 39156824103, 39329637647, 39501853898, 39673472852, 39844494508, 40014918863,
  40184745916, 40353975664, 40522608107, 40690643242, 40858081069, 41024921586, 41191164793, 41356810689, 41521859273, 41686310545,
  41850164504, 42013421150, 42176080484, 42338142505, 42499607214, 42660474611, 42820744697, 42980417472, 43139492937, 43297971093,
  43455851941, 43613135482, 43769821717, 43925910647, 44081402273, 44236296597, 44390593620, 44544293344, 44697395770, 44849900899,
  45001808733, 45153119273, 45303832521, 45453948478, 45603467145, 45752388524, 45900712616, 46048439422, 46195568943, 46342101180,
  46488036134, 46633373806, 46778114196, 46922257305, 47065803133, 47208751680, 47351102945, 47492856928, 47634013628, 47774573044,
  47914535175, 48053900019, 48192667574, 48330837837, 48468410806, 48605386476, 48741764845, 48877545907, 49012729658, 49147316092,
  49281305203, 49414696985, 49547491430, 49679688529, 49811288274, 49942290654, 50072695659, 50202503278, 50331713499, 50460326309,
  50588341695, 50715759643, 50842580139, 50968803169, 51094428717, 51219456769, 51343887310, 51467720323, 51590955793, 51713593705,
  51835634042, 51957076788, 52077921928, 52198169445, 52317819324, 52436871549, 52555326104, 52673182974, 52790442144, 52907103598,
  53023167322, 53138633301, 53253501522, 53367771970, 53481444632, 53594519496, 53706996548, 53818875777, 53930157170, 54040840717,
  54150926407, 54260414230, 54369304176, 54477596237, 54585290403, 54692386667, 54798885022, 54904785462, 55010087980, 55114792571,
  55218899230, 55322407954, 55425318739, 55527631582, 55629346482, 55730463438, 55830982449, 55930903515, 56030226638, 56128951819,
  56227079060, 56324608365, 56421539738, 56517873184, 56613608708, 56708746316, 56803286015, 56897227813, 56990571718, 57083317739,
  57175465886, 57267016170, 57357968602, 57448323194, 57538079959, 57627238910, 57715800061, 57803763427, 57891129024, 57977896867,
  58064066974, 58149639362, 58234614048, 58318991052, 58402770393, 58485952090, 58568536164, 58650522636, 58731911527, 58812702859,
  58892896655, 58972492938, 59051491732, 59129893061, 59207696949, 59284903421, 59361512502, 59437524218, 59512938596, 59587755661,
  59661975440, 59735597960, 59808623249, 59881051333, 59952882240, 60024115998, 60094752634, 60164792176, 60234234652, 60303080089,
  60371328516, 60438979959, 60506034447, 60572492006, 60638352664, 60703616447, 60768283382, 60832353495, 60895826811, 60958703356,
  61020983155, 61082666232, 61143752611, 61204242315, 61264135366, 61323431786, 61382131595, 61440234813, 61497741459, 61554651551,
  61610965106, 61666682140, 61721802667, 61776326701, 61830254253, 61883585334, 61936319953, 61988458118, 62039999834, 62090945106,
  62141293936, 62191046324, 62240202269, 62288761767, 62336724813, 62384091399, 62430861514, 62477035146, 62522612279, 62567592895,
  62611976973, 62655764490, 62698955419, 62741549729, 62783547388, 62824948359, 62865752602, 62905960072, 62945570722, 62984584499,
  63023001347, 63060821206, 63098044010, 63134669689, 63170698167, 63206129363, 63240963191, 63275199559, 63308838369, 63341879515,
  63374322886, 63406168363, 63437415819, 63468065119, 63498116119, 63527568665, 63556422614, 63584677830, 63612334186, 63639391567,
  63665849867, 63691708991, 63716968850, 63741629364, 63765690459, 63789152070, 63812014139, 63834276615, 63855939454, 63877002619,
  63897466079, 63917329811, 63936593798, 63955258030, 63973322501, 63990787212, 64007652171, 64023917390, 64039582887, 64054648686,
  64069114816, 64082981312, 64096248213, 64108915565, 64120983418, 64132451826, 64143320848, 64153590547, 64163260991, 64172332250,
  64180804400, 64188677519, 64195951690, 64202626999, 64208703535, 64214181391, 64219060662, 64223341448, 64227023850, 64230107974,
  64232593926, 64234481816, 64235771756, 64236463862, 64236558251, 64236055041, 64234954352, 64233256306, 64230961027, 64228068640,
  64224579271, 64220493048, 64215810100, 64210530556, 64204654547, 64198182204, 64191113658, 64183449042, 64175188488, 64166332129,
  64156880098, 64146832527, 64136189548, 64124951293, 64113117894, 64100689481, 64087666184, 64074048132, 64059835454, 64045028276,
  64029626724, 64013630922, 63997040993, 63979857057, 63962079233, 63943707638, 63924742387, 63905183595, 63885031381, 63864285860,
  63842947144, 63821015343, 63798490561, 63775372901, 63751662461, 63727359335, 63702463616, 63676975392, 63650894748, 63624221762,
  63596956508, 63569099055, 63540649467, 63511607802, 63481974114, 63451748449, 63420930849, 63389521349, 63357519979, 63324926761,
  63291741711, 63257964839, 63223596148, 63188635636, 63153083293, 63116939100, 63080203030, 63042875049, 63004955114, 62966443174,
  62927339168, 62887643026, 62847354668, 62806474006, 62765000941, 62722935363, 62680277153, 62637026180, 62593182304, 62548745372,
  62503715218, 62458091666, 62411874526, 62365063595, 62317658658, 62269659485, 62221065832, 62171877441, 62122094039, 62071715337,
  62020741031, 61969170799, 61917004304, 61864241189, 61810881081, 61756923587, 61702368294, 61647214770, 61591462563, 61535111198,
  61478160179, 61420608984, 61362457069, 61303703864, 61244348772, 61184391169, 61123830401, 61062665785, 61000896607, 60938522118,
  60875541536, 60811954041, 60747758775, 60682954837, 60617541284, 60551517126, 60484881323, 60417632782, 60349770352, 60281292819,
  60212198902, 60142487243, 60072156402, 60001204845, 59929630930, 59857432885, 59784612101, 59711169953, 59637107796, 59562427328,
  59487130396, 59411218285, 59334692260, 59257553544, 59179803368, 59101442943, 59022473464, 58942896106, 58862712002, 58781922291,
  58700528095, 58618530517, 58535930643, 58452729513, 58368928124, 58284527507, 58199528728, 58113932728, 58027740401, 57940952733,
  57853570664, 57765595144, 57677027243, 57587867816, 57498117672, 57407777629, 57316848544, 57225331197, 57133226350, 57040534745,
  56947257107, 56853394141, 56758946562, 56663915068, 56568300305, 56472102902, 56375323498, 56277962713, 56180021210, 56081499569,
  55982398256, 55882717781, 55782458635, 55681621834, 55580207371, 55478215708, 55375647286, 55272502526, 55168781828, 55064485572,
  54959614117, 54854167801, 54748146906, 54641551728, 54534382541, 54426639597, 54318323127, 54209433340, 54099970387, 53989934433,
  53879325619, 53768144065, 53656389868, 53544063063, 53431163701, 53317691808, 53203647387, 53089030417, 52973840853, 52858078625,
  52741743638, 52624835731, 52507354759, 52389300551, 52270672910, 52151471613, 52031696410, 51911347538, 51790425631, 51668930259,
  51546861052, 51424217523, 51300999155, 51177205492, 51052835956, 50927889940, 50802367362, 50676267547, 50549589788, 50422333346,
  50294497449, 50166081291, 50037084031, 49907504893, 49777342965, 49646597298, 49515266906, 49383350870, 49250848127, 49117757574,
  48984078177, 48849808750, 48714948403, 48579495976, 48443450151, 48306809564, 48169572806, 48031738420, 47893305022, 47754271056,
  47614634914, 47474394937, 47333549411, 47192096698, 47050034971, 46907362345, 46764076873, 46620176747, 46475660000, 46330524292,
  46184767536, 46038387501, 45891381752, 45743748020, 45595483696, 45446586394, 45297053307, 45146881768, 44996068957, 44844611948,
  44692507740, 44539753207, 44386345092, 44232280046, 44077554602, 43922165168, 43766108036, 43609379330, 43451975171, 43293891381,
  43135123619, 42975667373, 42815517947, 42654670450, 42493119786, 42330860633, 42167887435, 42004194378, 41839775440, 41674624213,
  41508733963, 41342097603, 41174707658, 41006556220, 40837634912, 40667934826, 40497446486, 40326159703, 40154063519, 39981146089,
  39807394521, 39632794689, 39457330949, 39280985787, 39103739291, 38925567504, 38747009647, 38568063989, 38388728790, 38209063889,
  38029096532, 37848732298, 37667969383, 37486801700, 37305231673, 37123257443, 36940877129, 36758088832, 36574886244, 36391271816,
  36207243587, 36022799576, 35837937781, 35652651656, 35466934572, 35280793571, 35094235780, 34907240588, 34719801136, 34531933971,
  34343632202, 34154898368, 33965754158, 33776163797, 33586120141, 33395625682, 33204687847, 33013294431, 32821443004, 32629131098,
  32436356235, 32243115895, 32049412633, 31855243899, 31660601940, 31465484100, 31269892967, 31073825852, 30877290676, 30680274056,
  30482757006, 30284747464, 30086242547, 29887332948, 29687844363, 29487857075, 29287368069, 29086374290, 28884872639, 28682859975,
  28480333113, 28277288824, 28073717929, 27869623013, 27665000704, 27459847581, 27254160173, 27047934958, 26841162169, 26633844376,
  26425977893, 26217558991, 26008583857, 25799042166, 25588936473, 25378262809, 25167017114, 24955195276, 24742793116, 24529806385,
  24316230763, 24102054931, 23887281357, 23671905498, 23455922730, 23239328348, 23022117565, 22804373282, 22586163872, 22367307991,
  22147815245, 21927665349, 21706852797, 21485387371, 21263247975, 21040428810, 20817018986, 20592917304, 20368117576, 20142613519,
  19916398688, 19689466520, 19461810330, 19233440407, 19004332581, 18774479721, 18543874503, 18312527473, 18080412942, 17847523110,
  17613868676, 17379422691, 17144234339, 16908256750, 16671461657, 16433840043, 16195382619, 15956079877, 15715942914, 15474940806,
  15233063258, 14990299715, 14746639283, 14502093257, 14256627609, 14010230466, 13762889622, 13514626802, 13265412837, 13015182326,
  12763975797, 12511766757, 12258518069, 12004255570, 11748919076, 11492543986, 11235055878, 10976475926, 10716775309, 10455933174,
  10193933578, 9930752214, 9666363569, 9400748707, 9133883953, 8865744765, 8596307371, 8325539411, 8053436796, 7779944139,
  7505029549, 7228659402, 6950797892, 6671406746, 6390446100, 6107872306, 5823639836, 5537699239, 5250008942, 4960496941,
  4669101280, 4375754751, 4080383628, 3782906985, 3483236121, 3181272149, 2876909119, 2570015458, 2260449604, 1948048687,
  1632622099, 1313945887, 991746241, 665687801, 335342939, 0]

private def c172_out : List Nat :=
[0, 276229623, 551864935, 826905919, 1101352557, 1375204832, 1648462727, 1921126226, 2193195311, 2464669966,
  2735550174, 3005835918, 3275527181, 3544623948, 3813126202, 4081033926, 4348347105, 4615065722, 4881189762, 5146719208,
  5411654045, 5675994257, 5939739828, 6202890743, 6465446986, 6727408542, 6988775396, 7249547533, 7509724937, 7769307594,
  8028295489, 8286688607, 8544486933, 8801690452, 9058299151, 9314313014, 9569732028, 9824556178, 10078785450, 10332419830,
  10585459303, 10837903857, 11089753477, 11341008149, 11591667860, 11841732597, 12091202346, 12340077094, 12588356827, 12836041532,
  13083131196, 13329625806, 13575525350, 13820829814, 14065539185, 14309653451, 14553172599, 14796096617, 15038425492, 15280159211,
  15521297762, 15761841133, 16001789311, 16241142285, 16479900042, 16718062570, 16955629857, 17192601891, 17428978660, 17664760152,
  17899946355, 18134537257, 18368532846, 18601933110, 18834738038, 19066947617, 19298561836, 19529580683, 19760004146, 19989832213,
  20219064872, 20447702112, 20675743920, 20903190285, 21130041195, 21356296638, 21581956601, 21807021073, 22031490042, 22255363495,
  22478641421, 22701323808, 22923410643, 23144901914, 23365797610, 23586097718, 23805802225, 24024911120, 24243424390, 24461342023,
  24678664007, 24895390330, 25111520979, 25327055942, 25541995207, 25756338761, 25970086592, 26183238688, 26395795037, 26607755626,
  26819120443, 27029889476, 27240062713, 27449640141, 27658621749, 27867007524, 28074797454, 28281991527, 28488589731, 28694592054,
  28899998484, 29104809009, 29309023617, 29512642296, 29715665035, 29918091822, 30119922646, 30321157495, 30521796357, 30721839222,
  30921286077, 31120136912, 31318391716, 31516050478, 31713113186, 31909579830, 32105450400, 32300724884, 32495403273, 32689485556,
  32882971722, 33075861762, 33268155666, 33459853424, 33650955026, 33841460462, 34031369723, 34220682800, 34409399684, 34597520366,
  34785044837, 34971973088, 35158305111, 35344040898, 35529180440, 35713723729, 35897670758, 36081021518, 36263776003, 36445934204,
  36627496115, 36808461729, 36988831039, 37168604038, 37347780720, 37526361079, 37704345109, 37881732804, 38058524158, 38234719165,
  38410317821, 38585320120, 38759726057, 38933535628, 39106748828, 39279365652, 39451386097, 39622810158, 39793637832, 39963869115,
  40133504004, 40302542495, 40470984585, 40638830271, 40806079551, 40972732422, 41138788882, 41304248928, 41469112558, 41633379771,
  41797050564, 41960124936, 42122602886, 42284484412, 42445769513, 42606458188, 42766550436, 42926046256, 43084945647, 43243248609,
  43400955141, 43558065243, 43714578914, 43870496154, 44025816963, 44180541341, 44334669287, 44488200802, 44641135885, 44793474536,
  44945216756, 45096362544, 45246911900, 45396864824, 45546221316, 45694981375, 45843145002, 45990712195, 46137682955, 46284057281,
  46429835172, 46575016627, 46719601645, 46863590225, 47006982365, 47149778064, 47291977320, 47433580130, 47574586493, 47714996405,
  47854809863, 47994026864, 48132647404, 48270671478, 48408099082, 48544930211, 48681164858, 48816803018, 48951844684, 49086289848,
  49220138502, 49353390638, 49486046245, 49618105314, 49749567833, 49880433791, 50010703175, 50140375972, 50269452167, 50397931747,
  50525814696, 50653100999, 50779790641, 50905883605, 51031379875, 51156279435, 51280582267, 51404288355, 51527397682, 51649910231,
  51771825984, 51893144925, 52013867036, 52133992300, 52253520701, 52372452221, 52490786844, 52608524554, 52725665334, 52842209168,
  52958156041, 53073505937, 53188258842, 53302414741, 53415973619, 53528935463, 53641300260, 53753067997, 53864238661, 53974812241,
  54084788725, 54194168103, 54302950364, 54411135499, 54518723498, 54625714354, 54732108058, 54837904603, 54943103983, 55047706192,
  55151711225, 55255119077, 55357929744, 55460143224, 55561759514, 55662778612, 55763200517, 55863025229, 55962252749, 56060883078,
  56158916217, 56256352170, 56353190940, 56449432531, 56545076948, 56640124196, 56734574282, 56828427213, 56921682997, 57014341643,
  57106403160, 57197867558, 57288734847, 57379005039, 57468678146, 57557754181, 57646233157, 57734115089, 57821399991, 57908087879,
  57994178769, 58079672677, 58164569621, 58248869619, 58332572689, 58415678850, 58498188122, 58580100525, 58661416079, 58742134806,
  58822256728, 58901781867, 58980710245, 59059041886, 59136776813, 59213915050, 59290456622, 59366401553, 59441749868, 59516501593,
  59590656753, 59664215373, 59737177480, 59809543100, 59881312259, 59952484983, 60023061299, 60093041233, 60162424812, 60231212061,
  60299403007, 60366997676, 60433996094, 60500398287, 60566204280, 60631414098, 60696027766, 60760045309, 60823466750, 60886292113,
  60948521421, 61010154696, 61071191959, 61131633232, 61191478535, 61250727887, 61309381307, 61367438813, 61424900421, 61481766147,
  61538036005, 61593710008, 61648788168, 61703270496, 61757157002, 61810447693, 61863142575, 61915241653, 61966744930, 62017652407,
  62067964084, 62117679957, 62166800022, 62215324272, 62263252698, 62310585289, 62357322030, 62403462905, 62449007895, 62493956978,
  62538310129, 62582067320, 62625228521, 62667793697, 62709762810, 62751135819, 62791912679, 62832093341, 62871677752, 62910665855,
  62949057589, 62986852887, 63024051677, 63060653884, 63096659426, 63132068216, 63166880161, 63201095162, 63234713113, 63267733902,
  63300157410, 63331983509, 63363212063, 63393842928, 63423875951, 63453310987, 63482147900, 63510386562, 63538026857, 63565068680,
  63591511934, 63617356529, 63642602384, 63667249425, 63691297585, 63714746805, 63737597033, 63759848225, 63781500342, 63802553352,
  63823007231, 63842861960, 63862117527, 63880773926, 63898831156, 63916289223, 63933148139, 63949407920, 63965068588, 63980130170,
  63994592699, 64008456214, 64021720758, 64034386380, 64046453131, 64057921069, 64068790256, 64079060757, 64088732641, 64097805981,
  64106280854, 64114157341, 64121435525, 64128115495, 64134197340, 64139681155, 64144567036, 64148855084, 64152545401, 64155638092,
  64158133265, 64160031029, 64161331499, 64162034789, 64162141015, 64161650296, 64160562751, 64158878501, 64156597670, 64153720382,
  64150246762, 64146176937, 64141511035, 64136249183, 64130391511, 64123938148, 64116889225, 64109244871, 64101005217, 64092170394,
  64082740532, 64072715761, 64062096210, 64050882009, 64039073287, 64026670171, 64013672789, 64000081266, 63985895727, 63971116296,
  63955743095, 63939776244, 63923215862, 63906062066, 63888314970, 63869974688, 63851041332, 63831515020, 63811395864, 63790683976,
  63769379462, 63747482425, 63724992966, 63701911181, 63678237162, 63653971000, 63629112782, 63603662590, 63577620501, 63550986588,
  63523760918, 63495943552, 63467534548, 63438533957, 63408941825, 63378758192, 63347983091, 63316616550, 63284658591, 63252109228,
  63218968469, 63185236317, 63150912768, 63115997811, 63080491426, 63044393585, 63007704253, 62970423385, 62932550930, 62894086825,
  62855031000, 62815383374, 62775143858, 62734312353, 62692888748, 62650872923, 62608264748, 62565064081, 62521270768, 62476884645,
  62431905534, 62386333245, 62340167575, 62293408308, 62246055215, 62198108053, 62149566563, 62100430472, 62050699492, 62000373319,
  61949451632, 61897934094, 61845820350, 61793110026, 61739802730, 61685898052, 61631395559, 61576294801, 61520595304, 61464296573,
  61407398089, 61349899309, 61291799664, 61233098560, 61173795374, 61113889456, 61053380124, 60992266667, 60930548339, 60868224360,
  60805293914, 60741756145, 60677610157, 60612855010, 60547489718, 60481513246, 60414924504, 60347722347, 60279905566, 60211472885,
  60142422954, 60072754338, 60002465509, 59931554833, 59860020546, 59787864029, 59715086645, 59641689739, 59567674996, 59493044249,
  59417798773, 59341939823, 59265468613, 59188386363, 59110694276, 59032393537, 58953485312, 58873970724, 58793850905, 58713126967,
  58631800005, 58549871097, 58467341275, 58384211527, 58300482876, 58216156381, 58131232975, 58045713546, 57959599072, 57872890486,
  57785588729, 57697694865, 57609209742, 57520134163, 57430468939, 57340214921, 57249372883, 57157943581, 57065927753, 56973326116,
  56880139371, 56786368227, 56692013376, 56597075461, 56501555104, 56405452940, 56308769585, 56211505696, 56113661849, 56015238507,
  55916236175, 55816655340, 55716497012, 55615761183, 55514448310, 55412558832, 55310093166, 55207051709, 55103434838, 54999242909,
  54894476257, 54789135162, 54683219917, 54576730794, 54469668043, 54362031893, 54253822550, 54145040164, 54035684898, 53925756892,
  53815256265, 53704183111, 53592537466, 53480319379, 53367528876, 53254165959, 53140230606, 53025722772, 52910642386, 52794989353,
  52678763513, 52561964721, 52444592807, 52326647574, 52208128799, 52089036234, 51969370112, 51849131064, 51728318662, 51606932537,
  51484972204, 51362437149, 51239326918, 51115640936, 50991378598, 50866539821, 50741123934, 50615130234, 50488557986, 50361406420,
  50233674735, 50105362093, 49976467723, 49846990716, 49716930129, 49586284980, 49455054355, 49323237196, 49190832405, 49057838953,
  48924255661, 48790081642, 48655315741, 48519956647, 48384003004, 48247453409, 48110306412, 47972560636, 47834214532, 47695266501,
  47555714892, 47415557999, 47274794192, 47133421654, 46991438508, 46848842817, 46705632782, 46561806445, 46417361479, 46272295806,
  46126607207, 45980293259, 45833351703, 45685779944, 45537575607, 45388735899, 45239258167, 45089139604, 44938377299, 44786968266,
  44634909394, 44482197442, 44328829077, 44174800850, 44020109187, 43864750397, 43708720624, 43552016009, 43394632393, 43236565458,
  43077810713, 42918363487, 42758218913, 42597371920, 42435817213, 42273549263, 42110562286, 41946850290, 41782406898, 41617225412,
  41451298780, 41284619564, 41117179898, 40948971446, 40779985345, 40610212169, 40439641781, 40268263280, 40096064881, 39923033760,
  39749155865, 39574415635, 39398795648, 39222276097, 39044833155, 38867005848, 38688792471, 38510191293, 38331200574, 38151880153,
  37972257276, 37792237522, 37611819088, 37430995885, 37249770338, 37068140588, 36886104755, 36703660938, 36520802830, 36337532882,
  36153849133, 35969749602, 35785232287, 35600290642, 35414918038, 35229121517, 35042908206, 34856257494, 34669162522, 34481639837,
  34293682548, 34105293194, 33916493465, 33727247585, 33537548409, 33347398430, 33156805075, 32965756139, 32774249193, 32582281767,
  32389851384, 32196955524, 32003596742, 31809772489, 31615475011, 31420701652, 31225454999, 31029732365, 30833541669, 30636869530,
  30439696960, 30242031899, 30043871462, 29845306343, 29646162238, 29446519430, 29246374905, 29045725606, 28844568435, 28642900252,
  28440717871, 28238018062, 28034791648, 27831041212, 27626763383, 27421954740, 27216611813, 27010731078, 26804302770, 26597329457,
  26389807454, 26181733032, 25973102378, 25763905167, 25554143954, 25343814770, 25132913556, 24921436199, 24709378519, 24496736268,
  24283505126, 24069673774, 23855244680, 23640213301, 23424575013, 23208325111, 22991458808, 22774059006, 22556194076, 22337682675,
  22118534409, 21898728994, 21678260923, 21457139977, 21235345062, 21012870378, 20789805035, 20566047833, 20341592586, 20116433009,
  19890562658, 19663974970, 19436663260, 19208637817, 18979874471, 18750366092, 18520105355, 18289102806, 18057332755, 17824787403,
  17591477449, 17357375945, 17122532073, 16886898964, 16650448351, 16413171218, 16175058275, 15936100013, 15696307530, 15455649902,
  15214116834, 14971697771, 14728381819, 14484180274, 14239059106, 13993006443, 13746010080, 13498091741, 13249222257, 12999336227,
  12748474179, 12496609619, 12243705412, 11989787393, 11734795379, 11478764769, 11221621141, 10963385669, 10704029532, 10443531877,
  10181876762, 9919039879, 9654995714, 9389725333, 9123205060, 8855410352, 8586317438, 8315893959, 8044135825, 7770987648,
  7496417538, 7220391871, 6942874841, 6663828176, 6383212011, 6100982698, 5817094709, 5531498592, 5244152775, 4954985254,
  4663934073, 4370932024, 4075905381, 3778773218, 3479446834, 3177827343, 2873808793, 2567259612, 2258038239, 1945981803,
  1630899696, 1312567964, 990712798, 664998839, 334998458, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 925 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 795 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117005580 117912600 1000000 tailC_130_1024 795 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 706400921755 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    706400921755 * 907020 ^ 250 ≤ 18 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 18 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 925, (runPrimalTours 925 130 1024 250 (gsInitList180 925)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 925) (b := 130) (epsP := 1024) (s_sub_b := 795) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117005580) (bp := 117912600) (p := 907020) (q := 1000000)
    (D := 1000000000) (A := 706400921755) (B := 18) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 925 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 756) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 925 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 755) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 925 170 44000 4 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 755) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 925 170 44000 18 c169_out = c170_out := by
  have ha0 : runPrimalTours 925 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 925 170 44000 18 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 925 170 44000 t c169_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 925 170 44000 14 4 c169_out).trans
        ((congrArg (runPrimalTours 925 170 44000 4) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 925 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 754) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 925 172 44000 1 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 753) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 925 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 925 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 275180375 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 925 W14_D_FIN W14_EPS_172 (runCone 925 w14OuterCone c172_out) = 275180375 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 275180375 D24 (36446455 * 36446455) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 925 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 925 925 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 925 925 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 925, (gsSchedUQ24_180 925 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 925 w14OuterStages = (runPrimalTours 925 172 W14_EPS_172 1 (runPrimalTours 925 171 W14_EPS_172 7 (runPrimalTours 925 170 W14_EPS_172 18 (runPrimalTours 925 169 W14_EPS_172 1 (runPrimalTours 925 130 W14_EPS_PRE 250 (gsInitList180 925)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 925 w14OuterStages = (runPrimalTours 925 172 44000 1 (runPrimalTours 925 171 44000 7 (runPrimalTours 925 170 44000 18 (runPrimalTours 925 169 44000 1 (runPrimalTours 925 130 1024 250 (gsInitList180 925)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 925, (runPrimalTours 925 169 44000 1 (runPrimalTours 925 130 1024 250 (gsInitList180 925))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 925, (runPrimalTours 925 170 44000 18 (runPrimalTours 925 169 44000 1 (runPrimalTours 925 130 1024 250 (gsInitList180 925)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h1 r hr
  have h3 : ∀ r ≤ 925, (runPrimalTours 925 171 44000 7 (runPrimalTours 925 170 44000 18 (runPrimalTours 925 169 44000 1 (runPrimalTours 925 130 1024 250 (gsInitList180 925))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 925 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 925) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 925) (le_refl 925)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 925) (le_refl 925)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 275180375 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 925 W14_D_FIN W14_EPS_172
            (runCone 925 w14OuterCone (gsSchedUQ24_180 925 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 925 W14_D_FIN W14_EPS_172 (runCone 925 w14OuterCone c172_out) := hmono_n
      _ = 275180375 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((275180375 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((36446455 * 36446455 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
