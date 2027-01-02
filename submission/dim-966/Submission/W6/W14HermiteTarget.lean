import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 966` Hermite Multiplier (`gamma = 52823121 / 10000 = 5282.312100`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x20 -> 171x7` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `287632590` (`gamma_exact = 5282.312088 <= 5282.312100`).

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
def W14_GAMMA_NUM : Nat := 52823121
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 20 W14_EPS_172
  , .primal 171 7 W14_EPS_172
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
[0, 2437481920, 4869912064, 7297290432, 9719617024, 12136891840, 14549114880, 16956286144, 19358405632, 21755473344,
  24147489280, 26534453440, 28916365824, 31293226432, 33665035264, 36031792320, 38393497600, 40750151104, 43101752832, 45448302784,
  47789800960, 50126247360, 52457641984, 54783984832, 57105275904, 59421515200, 61732702720, 64038838464, 66339922432, 68635954624,
  70926935040, 73212863680, 75493740544, 77769565632, 80040338944, 82306060480, 84566730240, 86822348224, 89072914432, 91318428864,
  93558891520, 95794302400, 98024661504, 100249968832, 102470224384, 104685428160, 106895580160, 109100680384, 111300728832, 113495725504,
  115685670400, 117870563520, 120050404864, 122225194432, 124394932224, 126559618240, 128719252480, 130873834944, 133023365632, 135167844544,
  137307271680, 139441647040, 141570970624, 143695242432, 145814462464, 147928630720, 150037747200, 152141811904, 154240824832, 156334785984,
  158423695360, 160507552960, 162586358784, 164660112832, 166728815104, 168792465600, 170851064320, 172904611264, 174953106432, 176996549824,
  179034941440, 181068281280, 183096569344, 185119805632, 187137990144, 189151122880, 191159203840, 193162233024, 195160210432, 197153136064,
  199141009920, 201123832000, 203101602304, 205074320832, 207041987584, 209004602560, 210962165760, 212914677184, 214862136832, 216804544704,
  218741900800, 220674205120, 222601457664, 224523658432, 226440807424, 228352904640, 230259950080, 232161943744, 234058885632, 235950775744,
  237837614080, 239719400640, 241596135424, 243467818432, 245334449664, 247196029120, 249052556800, 250904032704, 252750456832, 254591829184,
  256428149760, 258259418560, 260085635584, 261906800832, 263722914304, 265533976000, 267339985920, 269140944064, 270936850432, 272727705024,
  274513507840, 276294258880, 278069958144, 279840605632, 281606201344, 283366745280, 285122237440, 286872677824, 288618066432, 290358403264,
  292093688320, 293823921600, 295549103104, 297269232832, 298984310784, 300694336960, 302399311360, 304099233984, 305794104832, 307483923904,
  309168691200, 310848406720, 312523070464, 314192682432, 315857242624, 317516751040, 319171207680, 320820612544, 322464965632, 324104266944,
  325738516480, 327367714240, 328991860224, 330610954432, 332224996864, 333833987520, 335437926400, 337036813504, 338630648832, 340219432384,
  341803164160, 343381844160, 344955472384, 346524048832, 348087573504, 349646046400, 351199467520, 352747836864, 354291154432, 355829420224,
  357362634240, 358890796480, 360413906944, 361931965632, 363444972544, 364952927680, 366455831040, 367953682624, 369446482432, 370934230464,
  372416926720, 373894571200, 375367163904, 376834704832, 378297193984, 379754631360, 381207016960, 382654350784, 384096632832, 385533863104,
  386966041600, 388393168320, 389815243264, 391232266432, 392644237824, 394051157440, 395453025280, 396849841344, 398241605632, 399628318144,
  401009978880, 402386587840, 403758145024, 405124650432, 406486104064, 407842505920, 409193856000, 410540154304, 411881400832, 413217595584,
  414548738560, 415874829760, 417195869184, 418511856832, 419822792704, 421128676800, 422429509120, 423725289664, 425016018432, 426301695424,
  427582320640, 428857894080, 430128415744, 431393885632, 432654303744, 433909670080, 435159984640, 436405247424, 437645458432, 438880617664,
  440110725120, 441335780800, 442555784704, 443770736832, 444980637184, 446185485760, 447385282560, 448580027584, 449769720832, 450954362304,
  452133952000, 453308489920, 454477976064, 455642410432, 456801793024, 457956123840, 459105402880, 460249630144, 461388805632, 462522929344,
  463652001280, 464776021440, 465894989824, 467008906432, 468117771264, 469221584320, 470320345600, 471414055104, 472502712832, 473586318784,
  474664872960, 475738375360, 476806825984, 477870224832, 478928571904, 479981867200, 481030110720, 482073302464, 483111442432, 484144530624,
  485172567040, 486195551680, 487213484544, 488226365632, 489234194944, 490236972480, 491234698240, 492227372224, 493214994432, 494197564864,
  495175083520, 496147550400, 497114965504, 498077328832, 499034640384, 499986900160, 500934108160, 501876264384, 502813368832, 503745421504,
  504672422400, 505594371520, 506511268864, 507423114432, 508329908224, 509231650240, 510128340480, 511019978944, 511906565632, 512788100544,
  513664583680, 514536015040, 515402394624, 516263722432, 517119998464, 517971222720, 518817395200, 519658515904, 520494584832, 521325601984,
  522151567360, 522972480960, 523788342784, 524599152832, 525404911104, 526205617600, 527001272320, 527791875264, 528577426432, 529357925824,
  530133373440, 530903769280, 531669113344, 532429405632, 533184646144, 533934834880, 534679971840, 535420057024, 536155090432, 536885072064,
  537610001920, 538329880000, 539044706304, 539754480832, 540459203584, 541158874560, 541853493760, 542543061184, 543227576832, 543907040704,
  544581452800, 545250813120, 545915121664, 546574378432, 547228583424, 547877736640, 548521838080, 549160887744, 549794885632, 550423831744,
  551047726080, 551666568640, 552280359424, 552889098432, 553492785664, 554091421120, 554685004800, 555273536704, 555857016832, 556435445184,
  557008821760, 557577146560, 558140419584, 558698640832, 559251810304, 559799928000, 560342993920, 560881008064, 561413970432, 561941881024,
  562464739840, 562982546880, 563495302144, 564003005632, 564505657344, 565003257280, 565495805440, 565983301824, 566465746432, 566943139264,
  567415480320, 567882769600, 568345007104, 568802192832, 569254326784, 569701408960, 570143439360, 570580417984, 571012344832, 571439219904,
  571861043200, 572277814720, 572689534464, 573096202432, 573497818624, 573894383040, 574285895680, 574672356544, 575053765632, 575430122944,
  575801428480, 576167682240, 576528884224, 576885034432, 577236132864, 577582179520, 577923174400, 578259117504, 578590008832, 578915848384,
  579236636160, 579552372160, 579863056384, 580168688832, 580469269504, 580764798400, 581055275520, 581340700864, 581621074432, 581896396224,
  582166666240, 582431884480, 582692050944, 582947165632, 583197228544, 583442239680, 583682199040, 583917106624, 584146962432, 584371766464,
  584591518720, 584806219200, 585015867904, 585220464832, 585420009984, 585614503360, 585803944960, 585988334784, 586167672832, 586341959104,
  586511193600, 586675376320, 586834507264, 586988586432, 587137613824, 587281589440, 587420513280, 587554385344, 587683205632, 587806974144,
  587925690880, 588039355840, 588147969024, 588251530432, 588350040064, 588443497920, 588531904000, 588615258304, 588693560832, 588766811584,
  588835010560, 588898157760, 588956253184, 589009296832, 589057288704, 589100228800, 589138117120, 589170953664, 589198738432, 589221471424,
  589239152640, 589251782080, 589259359744, 589261885632, 589259359744, 589251782080, 589239152640, 589221471424, 589198738432, 589170953664,
  589138117120, 589100228800, 589057288704, 589009296832, 588956253184, 588898157760, 588835010560, 588766811584, 588693560832, 588615258304,
  588531904000, 588443497920, 588350040064, 588251530432, 588147969024, 588039355840, 587925690880, 587806974144, 587683205632, 587554385344,
  587420513280, 587281589440, 587137613824, 586988586432, 586834507264, 586675376320, 586511193600, 586341959104, 586167672832, 585988334784,
  585803944960, 585614503360, 585420009984, 585220464832, 585015867904, 584806219200, 584591518720, 584371766464, 584146962432, 583917106624,
  583682199040, 583442239680, 583197228544, 582947165632, 582692050944, 582431884480, 582166666240, 581896396224, 581621074432, 581340700864,
  581055275520, 580764798400, 580469269504, 580168688832, 579863056384, 579552372160, 579236636160, 578915848384, 578590008832, 578259117504,
  577923174400, 577582179520, 577236132864, 576885034432, 576528884224, 576167682240, 575801428480, 575430122944, 575053765632, 574672356544,
  574285895680, 573894383040, 573497818624, 573096202432, 572689534464, 572277814720, 571861043200, 571439219904, 571012344832, 570580417984,
  570143439360, 569701408960, 569254326784, 568802192832, 568345007104, 567882769600, 567415480320, 566943139264, 566465746432, 565983301824,
  565495805440, 565003257280, 564505657344, 564003005632, 563495302144, 562982546880, 562464739840, 561941881024, 561413970432, 560881008064,
  560342993920, 559799928000, 559251810304, 558698640832, 558140419584, 557577146560, 557008821760, 556435445184, 555857016832, 555273536704,
  554685004800, 554091421120, 553492785664, 552889098432, 552280359424, 551666568640, 551047726080, 550423831744, 549794885632, 549160887744,
  548521838080, 547877736640, 547228583424, 546574378432, 545915121664, 545250813120, 544581452800, 543907040704, 543227576832, 542543061184,
  541853493760, 541158874560, 540459203584, 539754480832, 539044706304, 538329880000, 537610001920, 536885072064, 536155090432, 535420057024,
  534679971840, 533934834880, 533184646144, 532429405632, 531669113344, 530903769280, 530133373440, 529357925824, 528577426432, 527791875264,
  527001272320, 526205617600, 525404911104, 524599152832, 523788342784, 522972480960, 522151567360, 521325601984, 520494584832, 519658515904,
  518817395200, 517971222720, 517119998464, 516263722432, 515402394624, 514536015040, 513664583680, 512788100544, 511906565632, 511019978944,
  510128340480, 509231650240, 508329908224, 507423114432, 506511268864, 505594371520, 504672422400, 503745421504, 502813368832, 501876264384,
  500934108160, 499986900160, 499034640384, 498077328832, 497114965504, 496147550400, 495175083520, 494197564864, 493214994432, 492227372224,
  491234698240, 490236972480, 489234194944, 488226365632, 487213484544, 486195551680, 485172567040, 484144530624, 483111442432, 482073302464,
  481030110720, 479981867200, 478928571904, 477870224832, 476806825984, 475738375360, 474664872960, 473586318784, 472502712832, 471414055104,
  470320345600, 469221584320, 468117771264, 467008906432, 465894989824, 464776021440, 463652001280, 462522929344, 461388805632, 460249630144,
  459105402880, 457956123840, 456801793024, 455642410432, 454477976064, 453308489920, 452133952000, 450954362304, 449769720832, 448580027584,
  447385282560, 446185485760, 444980637184, 443770736832, 442555784704, 441335780800, 440110725120, 438880617664, 437645458432, 436405247424,
  435159984640, 433909670080, 432654303744, 431393885632, 430128415744, 428857894080, 427582320640, 426301695424, 425016018432, 423725289664,
  422429509120, 421128676800, 419822792704, 418511856832, 417195869184, 415874829760, 414548738560, 413217595584, 411881400832, 410540154304,
  409193856000, 407842505920, 406486104064, 405124650432, 403758145024, 402386587840, 401009978880, 399628318144, 398241605632, 396849841344,
  395453025280, 394051157440, 392644237824, 391232266432, 389815243264, 388393168320, 386966041600, 385533863104, 384096632832, 382654350784,
  381207016960, 379754631360, 378297193984, 376834704832, 375367163904, 373894571200, 372416926720, 370934230464, 369446482432, 367953682624,
  366455831040, 364952927680, 363444972544, 361931965632, 360413906944, 358890796480, 357362634240, 355829420224, 354291154432, 352747836864,
  351199467520, 349646046400, 348087573504, 346524048832, 344955472384, 343381844160, 341803164160, 340219432384, 338630648832, 337036813504,
  335437926400, 333833987520, 332224996864, 330610954432, 328991860224, 327367714240, 325738516480, 324104266944, 322464965632, 320820612544,
  319171207680, 317516751040, 315857242624, 314192682432, 312523070464, 310848406720, 309168691200, 307483923904, 305794104832, 304099233984,
  302399311360, 300694336960, 298984310784, 297269232832, 295549103104, 293823921600, 292093688320, 290358403264, 288618066432, 286872677824,
  285122237440, 283366745280, 281606201344, 279840605632, 278069958144, 276294258880, 274513507840, 272727705024, 270936850432, 269140944064,
  267339985920, 265533976000, 263722914304, 261906800832, 260085635584, 258259418560, 256428149760, 254591829184, 252750456832, 250904032704,
  249052556800, 247196029120, 245334449664, 243467818432, 241596135424, 239719400640, 237837614080, 235950775744, 234058885632, 232161943744,
  230259950080, 228352904640, 226440807424, 224523658432, 222601457664, 220674205120, 218741900800, 216804544704, 214862136832, 212914677184,
  210962165760, 209004602560, 207041987584, 205074320832, 203101602304, 201123832000, 199141009920, 197153136064, 195160210432, 193162233024,
  191159203840, 189151122880, 187137990144, 185119805632, 183096569344, 181068281280, 179034941440, 176996549824, 174953106432, 172904611264,
  170851064320, 168792465600, 166728815104, 164660112832, 162586358784, 160507552960, 158423695360, 156334785984, 154240824832, 152141811904,
  150037747200, 147928630720, 145814462464, 143695242432, 141570970624, 139441647040, 137307271680, 135167844544, 133023365632, 130873834944,
  128719252480, 126559618240, 124394932224, 122225194432, 120050404864, 117870563520, 115685670400, 113495725504, 111300728832, 109100680384,
  106895580160, 104685428160, 102470224384, 100249968832, 98024661504, 95794302400, 93558891520, 91318428864, 89072914432, 86822348224,
  84566730240, 82306060480, 80040338944, 77769565632, 75493740544, 73212863680, 70926935040, 68635954624, 66339922432, 64038838464,
  61732702720, 59421515200, 57105275904, 54783984832, 52457641984, 50126247360, 47789800960, 45448302784, 43101752832, 40750151104,
  38393497600, 36031792320, 33665035264, 31293226432, 28916365824, 26534453440, 24147489280, 21755473344, 19358405632, 16956286144,
  14549114880, 12136891840, 9719617024, 7297290432, 4869912064, 2437481920, 0]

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
[0, 347751844, 694784183, 1041097017, 1386690346, 1731564170, 2075718489, 2419153303, 2761868612, 3103864417,
  3445140717, 3785697512, 4125534802, 4464652587, 4803050867, 5140729642, 5477688912, 5813928677, 6149448937, 6484249692,
  6818330942, 7151692687, 7484334927, 7816257662, 8147460892, 8477944616, 8807708835, 9136753549, 9465078758, 9792684462,
  10119570661, 10445737355, 10771184543, 11095912226, 11419920404, 11743209077, 12065778244, 12387627906, 12708758063, 13029168714,
  13348859860, 13667831501, 13986083636, 14303616266, 14620429390, 14936523009, 15251897123, 15566551731, 15880486834, 16193702431,
  16506198523, 16817975109, 17129032190, 17439369765, 17748987835, 18057886399, 18366065458, 18673525011, 18980265059, 19286285601,
  19591586638, 19896168169, 20200030195, 20503172715, 20805595730, 21107299239, 21408283243, 21708547742, 22008092735, 22306918223,
  22605024205, 22902410682, 23199077654, 23495025121, 23790253082, 24084761538, 24378550489, 24671619935, 24963969876, 25255600312,
  25546511243, 25836702669, 26126174590, 26414927006, 26702959917, 26990273323, 27276867225, 27562741622, 27847896514, 28132331902,
  28416047785, 28699044164, 28981321038, 29262878408, 29543716273, 29823834634, 30103233491, 30381912843, 30659872691, 30937113035,
  31213633875, 31489435210, 31764517041, 32038879368, 32312522191, 32585445510, 32857649325, 33129133636, 33399898443, 33669943746,
  33939269544, 34207875838, 34475762628, 34742929914, 35009377696, 35275105974, 35540114748, 35804404018, 36067973783, 36330824044,
  36592954801, 36854366054, 37115057802, 37375030046, 37634282785, 37892816020, 38150629750, 38407723976, 38664098697, 38919753913,
  39174689624, 39428905830, 39682402531, 39935179727, 40187237418, 40438575604, 40689194284, 40939093459, 41188273128, 41436733291,
  41684473949, 41931495101, 42177796747, 42423378887, 42668241521, 42912384648, 43155808269, 43398512384, 43640496992, 43881762093,
  44122307688, 44362133776, 44601240357, 44839627431, 45077294998, 45314243058, 45550471611, 45785980656, 46020770194, 46254840225,
  46488190748, 46720821764, 46952733272, 47183925273, 47414397766, 47644150752, 47873184230, 48101498201, 48329092664, 48555967620,
  48782123068, 49007559009, 49232275443, 49456272369, 49679549788, 49902107700, 50123946105, 50345065003, 50565464394, 50785144279,
  51004104657, 51222345529, 51439866895, 51656668755, 51872751109, 52088113957, 52302757300, 52516681138, 52729885471, 52942370299,
  53154135623, 53365181442, 53575507757, 53785114568, 53994001876, 54202169681, 54409617983, 54616346782, 54822356079, 55027645873,
  55232216165, 55436066956, 55639198245, 55841610033, 56043302320, 56244275107, 56444528393, 56644062179, 56842876465, 57040971251,
  57238346537, 57435002323, 57630938610, 57826155398, 58020652686, 58214430475, 58407488765, 58599827556, 58791446848, 58982346641,
  59172526935, 59361987730, 59550729025, 59738750821, 59926053117, 60112635914, 60298499211, 60483643008, 60668067305, 60851772101,
  61034757397, 61217023192, 61398569485, 61579396277, 61759503567, 61938891354, 62117559639, 62295508420, 62472737698, 62649247472,
  62825037741, 63000108505, 63174459764, 63348091516, 63521003762, 63693196501, 63864669732, 64035423455, 64205457669, 64374772374,
  64543367569, 64711243254, 64878399428, 65044836090, 65210553240, 65375550878, 65539829003, 65703387614, 65866226711, 66028346293,
  66189746360, 66350426912, 66510387948, 66669629467, 66828151470, 66985953955, 67143036923, 67299400373, 67455044305, 67609968719,
  67764173614, 67917658991, 68070424849, 68222471188, 68373798009, 68524405311, 68674293094, 68823461358, 68971910104, 69119639332,
  69266649042, 69412939234, 69558509908, 69703361066, 69847492707, 69990904832, 70133597442, 70275570537, 70416824118, 70557358186,
  70697172741, 70836267785, 70974643318, 71112299342, 71249235857, 71385452864, 71520950365, 71655728361, 71789786853, 71923125842,
  72055745330, 72187645318, 72318825807, 72449286799, 72579028295, 72708050297, 72836352806, 72963935824, 73090799352, 73216943392,
  73342367946, 73467073015, 73591058600, 73714324703, 73836871326, 73958698470, 74079806136, 74200194326, 74319863041, 74438812282,
  74557042050, 74674552346, 74791343172, 74907414528, 75022766414, 75137398832, 75251311781, 75364505262, 75476979275, 75588733819,
  75699768895, 75810084502, 75919680639, 76028557306, 76136714501, 76244152224, 76350870473, 76456869247, 76562148544, 76666708363,
  76770548701, 76873669557, 76976070928, 77077752813, 77178715208, 77278958111, 77378481520, 77477285432, 77575369843, 77672734751,
  77769380153, 77865306046, 77960512427, 78054999292, 78148766638, 78241814462, 78334142761, 78425751531, 78516640770, 78606810473,
  78696260638, 78784991261, 78873002339, 78960293869, 79046865848, 79132718273, 79217851142, 79302264451, 79385958198, 79468932380,
  79551186994, 79632722039, 79713537512, 79793633412, 79873009736, 79951666483, 80029603652, 80106821241, 80183319249, 80259097676,
  80334156521, 80408495783, 80482115463, 80555015560, 80627196076, 80698657010, 80769398364, 80839420139, 80908722336, 80977304957,
  81045168004, 81112311479, 81178735385, 81244439724, 81309424500, 81373689716, 81437235376, 81500061484, 81562168044, 81623555060,
  81684222537, 81744170480, 81803398895, 81861907787, 81919697162, 81976767026, 82033117385, 82088748246, 82143659615, 82197851499,
  82251323906, 82304076843, 82356110317, 82407424335, 82458018906, 82507894037, 82557049736, 82605486011, 82653202871, 82700200323,
  82746478375, 82792037036, 82836876313, 82880996215, 82924396749, 82967077923, 83009039745, 83050282222, 83090805361, 83130609169,
  83169693653, 83208058818, 83245704671, 83282631217, 83318838461, 83354326407, 83389095060, 83423144422, 83456474496, 83489085283,
  83520976784, 83552148999, 83582601927, 83612335566, 83641349913, 83669644963, 83697220711, 83724077150, 83750214270, 83775632062,
  83800330514, 83824309611, 83847569339, 83870109682, 83891930622, 83913032140, 83933414216, 83953076831, 83972019964, 83990243593,
  84007747696, 84024532251, 84040597236, 84055942628, 84070568405, 84084474544, 84097661023, 84110127821, 84121874916, 84132902286,
  84143209911, 84152797771, 84161665847, 84169814120, 84177242572, 84183951187, 84189939948, 84195208841, 84199757851, 84203586965,
  84206696172, 84209085460, 84210754821, 84211704246, 84211933728, 84211443261, 84210232841, 84208302464, 84205652129, 84202281836,
  84198191586, 84193381381, 84187851226, 84181601126, 84174631088, 84166941121, 84158531235, 84149401442, 84139551755, 84128982188,
  84117692758, 84105683482, 84092954380, 84079505472, 84065336779, 84050448325, 84034840135, 84018512234, 84001464650, 83983697411,
  83965210546, 83946004086, 83926078062, 83905432507, 83884067455, 83861982940, 83839178997, 83815655662, 83791412973, 83766450966,
  83740769680, 83714369154, 83687249426, 83659410536, 83630852523, 83601575428, 83571579290, 83540864149, 83509430045, 83477277018,
  83444405107, 83410814350, 83376504787, 83341476455, 83305729391, 83269263631, 83232079211, 83194176164, 83155554524, 83116214322,
  83076155588, 83035378351, 82993882637, 82951668470, 82908735873, 82865084866, 82820715467, 82775627691, 82729821550, 82683297053,
  82636054206, 82588093012, 82539413470, 82490015575, 82439899317, 82389064684, 82337511658, 82285240216, 82232250330, 82178541968,
  82124115090, 82068969652, 82013105602, 81956522883, 81899221430, 81841201171, 81782462026, 81723003906, 81662826715, 81601930346,
  81540314684, 81477979602, 81414924962, 81351150616, 81286656403, 81221442148, 81155507662, 81088852741, 81021477165, 80953380696,
  80884563113, 80815024214, 80744763815, 80673781747, 80602077858, 80529652011, 80456504091, 80382633992, 80308041623, 80232726908,
  80156689784, 80079930204, 80002448132, 79924243545, 79845316434, 79765666801, 79685294660, 79604200035, 79522382963, 79439843490,
  79356581673, 79272597579, 79187891283, 79102462870, 79016312434, 78929440077, 78841845909, 78753530048, 78664492618, 78574733751,
  78484253585, 78393052265, 78301129941, 78208486770, 78115122912, 78021038533, 77926233803, 77830708896, 77734463990, 77637499267,
  77539814917, 77441411141, 77342288143, 77242446127, 77141885300, 77040605866, 76938608033, 76835892006, 76732457990, 76628306195,
  76523436829, 76417850098, 76311546206, 76204525353, 76096787737, 75988333552, 75879162990, 75769276238, 75658673480, 75547354893,
  75435320651, 75322570921, 75209105866, 75094925643, 74980030401, 74864420286, 74748095437, 74631055985, 74513302053, 74394833754,
  74275651193, 74155754464, 74035143653, 73913818834, 73791780070, 73669027412, 73545560900, 73421380562, 73296486412, 73170878451,
  73044556667, 72917521034, 72789771510, 72661308036, 72532130539, 72402238927, 72271633091, 72140312904, 72008278220, 71875528873,
  71742064678, 71607885427, 71472990891, 71337380818, 71201054933, 71064012936, 70926254501, 70787779276, 70648586882, 70508676910,
  70368048923, 70226702452, 70084636998, 69941852026, 69798346967, 69654121215, 69509174125, 69363505013, 69217113151, 69069997769,
  68922158049, 68773593126, 68624302084, 68474283951, 68323537698, 68172062237, 68019856414, 67866919006, 67713248717, 67558844173,
  67403703915, 67247826391, 67091209951, 66933852833, 66775753156, 66616908902, 66457317903, 66296977814, 66135886080, 65974044824,
  65811456214, 65648122299, 65484044964, 65319226142, 65153667729, 64987372304, 64820341086, 64652575900, 64484078537, 64314850748,
  64144894248, 63974210714, 63802801786, 63630669067, 63457814077, 63284238344, 63109943358, 62934930571, 62759201398, 62582757216,
  62405599316, 62227728998, 62049147525, 61869856122, 61689855974, 61509148178, 61327733842, 61145614035, 60962789787, 60779262088,
  60595031889, 60410100101, 60224467593, 60038135143, 59851103540, 59663373532, 59474945828, 59285821093, 59095999950, 58905483657,
  58714273987, 58522371304, 58329776045, 58136488485, 57942508857, 57747837466, 57552474453, 57356419913, 57159674626, 56962238588,
  56764111747, 56565294003, 56365785208, 56165585164, 55964693624, 55763110420, 55560835202, 55357867567, 55154207058, 54949853303,
  54744805736, 54539063736, 54332626767, 54125494092, 53917665357, 53709139850, 53499916648, 53289994766, 53079373154, 52868050698,
  52656026377, 52443298942, 52229867072, 52015729377, 51800884394, 51585330757, 51369066850, 51152090977, 50934401363, 50715996412,
  50496874317, 50277032783, 50056469842, 49835183340, 49613170853, 49390430175, 49166958653, 48942753928, 48717813087, 48492133402,
  48265711944, 48038545647, 47810631347, 47581965716, 47352545257, 47122366354, 46891425237, 46659717976, 46427240489, 46193988478,
  45959957645, 45725143302, 45489540550, 45253144270, 45015949108, 44777949457, 44539139448, 44299512921, 44059063414, 43817784136,
  43575668029, 43332707537, 43088894685, 42844221046, 42598677691, 42352255139, 42104943302, 41856731412, 41607607971, 41357560561,
  41106575775, 40854639064, 40601734530, 40347844687, 40092950094, 39837028907, 39580056215, 39322002322, 39063472780, 38804475512,
  38544997139, 38285018677, 38024548067, 37763582428, 37502212456, 37240263850, 36977816897, 36714868584, 36451415859, 36187455627,
  35922984749, 35658000043, 35392498284, 35126470296, 34859918667, 34592840029, 34325230964, 34057088005, 33788407633, 33519180085,
  33249407934, 32979087499, 32708215054, 32436786791, 32164792387, 31892234403, 31619108873, 31345411743, 31071138904, 30796286181,
  30520849330, 30244824036, 29968198984, 29690976647, 29413152487, 29134721885, 28855680142, 28576022475, 28295831791, 28015176468,
  27733875168, 27451937503, 27169343194, 26886086741, 26602177931, 26317595675, 26032334181, 25746482565, 25459939635, 25172699210,
  24884755014, 24596100609, 24306729440, 24016634830, 23725827076, 23434282015, 23141992526, 22848951293, 22555168871, 22260619580,
  21965295629, 21669207727, 21372328936, 21074708449, 20776299407, 20477073554, 20177021885, 19876135122, 19574403769, 19271838936,
  18968409712, 18664105815, 18358916705, 18052831501, 17745861515, 17437972733, 17129153298, 16819391023, 16508707648, 16197074024,
  15884424768, 15570800429, 15256174533, 14940509966, 14623832587, 14306082236, 13987294337, 13667394495, 13346403911, 13024293793,
  12701043318, 12376636577, 12051049296, 11724255997, 11396237784, 11066971022, 10736431211, 10404594627, 10071428959, 9736930171,
  9401042932, 9063735413, 8724974056, 8384723127, 8042944431, 7699598188, 7354640844, 7008026972, 6659707235, 6309640185,
  5957753959, 5603986759, 5248271556, 4890534829, 4530695888, 4168666307, 3804347525, 3437633982, 3068394583, 2696488363,
  2321753220, 1943999568, 1563004887, 1178497515, 790145675, 397528900, 0]

private def eVec130 : List Nat :=
[0, 4019316, 8034882, 12046657, 16054603, 20058678, 24058845, 28055063, 32047293, 36035496,
  40019632, 43999662, 47975548, 51947249, 55914728, 59877946, 63836863, 67791441, 71741642, 75687426,
  79628756, 83565594, 87497900, 91425637, 95348766, 99267250, 103181051, 107090131, 110994453, 114893977,
  118788668, 122678487, 126563397, 130443361, 134318341, 138188301, 142053203, 145913010, 149767686, 153617194,
  157461497, 161300558, 165134341, 168962810, 172785928, 176603659, 180415966, 184222815, 188024168, 191819990,
  195610245, 199394898, 203173913, 206947254, 210714885, 214476773, 218232881, 221983174, 225727618, 229466177,
  233198816, 236925502, 240646198, 244360871, 248069486, 251772009, 255468406, 259158642, 262842683, 266520495,
  270192045, 273857299, 277516223, 281168783, 284814947, 288454680, 292087950, 295714722, 299334965, 302948645,
  306555730, 310156186, 313749981, 317337082, 320917457, 324491074, 328057900, 331617904, 335171052, 338717313,
  342256656, 345789049, 349314459, 352832856, 356344207, 359848483, 363345651, 366835680, 370318540, 373794199,
  377262627, 380723792, 384177666, 387624216, 391063413, 394495226, 397919625, 401336580, 404746062, 408148040,
  411542485, 414929366, 418308656, 421680323, 425044339, 428400675, 431749302, 435090190, 438423312, 441748637,
  445066138, 448375786, 451677552, 454971409, 458257328, 461535281, 464805240, 468067177, 471321065, 474566875,
  477804581, 481034156, 484255570, 487468799, 490673814, 493870588, 497059095, 500239308, 503411201, 506574747,
  509729919, 512876691, 516015038, 519144932, 522266349, 525379263, 528483647, 531579476, 534666725, 537745369,
  540815381, 543876738, 546929414, 549973384, 553008623, 556035107, 559052812, 562061712, 565061785, 568053004,
  571035347, 574008790, 576973308, 579928878, 582875476, 585813080, 588741665, 591661208, 594571687, 597473078,
  600365358, 603248506, 606122497, 608987309, 611842921, 614689310, 617526454, 620354330, 623172917, 625982193,
  628782137, 631572726, 634353940, 637125756, 639888155, 642641115, 645384614, 648118633, 650843150, 653558145,
  656263597, 658959486, 661645792, 664322495, 666989574, 669647011, 672294784, 674932876, 677561265, 680179933,
  682788861, 685388029, 687977418, 690557010, 693126786, 695686727, 698236815, 700777031, 703307357, 705827775,
  708338267, 710838815, 713329401, 715810008, 718280618, 720741214, 723191778, 725632294, 728062744, 730483111,
  732893380, 735293532, 737683552, 740063422, 742433128, 744792653, 747141980, 749481094, 751809979, 754128619,
  756436999, 758735104, 761022917, 763300425, 765567612, 767824463, 770070963, 772307098, 774532853, 776748214,
  778953166, 781147695, 783331788, 785505431, 787668608, 789821308, 791963517, 794095220, 796216405, 798327059,
  800427169, 802516721, 804595703, 806664103, 808721907, 810769104, 812805680, 814831625, 816846926, 818851571,
  820845549, 822828847, 824801454, 826763359, 828714551, 830655018, 832584749, 834503734, 836411962, 838309422,
  840196104, 842071996, 843937090, 845791375, 847634841, 849467478, 851289276, 853100226, 854900317, 856689542,
  858467890, 860235353, 861991921, 863737586, 865472339, 867196171, 868909073, 870611038, 872302057, 873982123,
  875651226, 877309359, 878956515, 880592686, 882217864, 883832043, 885435214, 887027370, 888608506, 890178613,
  891737685, 893285716, 894822699, 896348628, 897863496, 899367297, 900860026, 902341676, 903812242, 905271718,
  906720099, 908157379, 909583554, 910998617, 912402564, 913795391, 915177091, 916547662, 917907098, 919255395,
  920592548, 921918554, 923233409, 924537108, 925829648, 927111025, 928381236, 929640278, 930888147, 932124840,
  933350353, 934564685, 935767832, 936959792, 938140562, 939310140, 940468523, 941615709, 942751697, 943876484,
  944990068, 946092448, 947183623, 948263590, 949332349, 950389899, 951436238, 952471365, 953495279, 954507981,
  955509468, 956499742, 957478801, 958446645, 959403275, 960348689, 961282889, 962205874, 963117646, 964018204,
  964907549, 965785682, 966652603, 967508315, 968352817, 969186111, 970008199, 970819081, 971618761, 972407238,
  973184515, 973950595, 974705478, 975449168, 976181667, 976902976, 977613099, 978312039, 978999797, 979676377,
  980341783, 980996016, 981639081, 982270981, 982891719, 983501299, 984099725, 984687000, 985263129, 985828115,
  986381963, 986924678, 987456262, 987976723, 988486063, 988984287, 989471401, 989947410, 990412318, 990866132,
  991308856, 991740495, 992161056, 992570545, 992968966, 993356326, 993732632, 994097888, 994452102, 994795280,
  995127429, 995448554, 995758664, 996057764, 996345861, 996622963, 996889078, 997144211, 997388371, 997621565,
  997843801, 998055086, 998255429, 998444837, 998623318, 998790881, 998947534, 999093285, 999228143, 999352116,
  999465213, 999567443, 999658815, 999739338, 999809020, 999867872, 999915902, 999953121, 999979537, 999995160,
  1000000000, 999994067, 999977371, 999949921, 999911729, 999862804, 999803156, 999732797, 999651737, 999559985,
  999457554, 999344454, 999220696, 999086291, 998941250, 998785585, 998619306, 998442425, 998254955, 998056906,
  997848290, 997629120, 997399407, 997159163, 996908401, 996647132, 996375370, 996093126, 995800414, 995497246,
  995183635, 994859593, 994525135, 994180273, 993825020, 993459390, 993083396, 992697052, 992300371, 991893367,
  991476055, 991048448, 990610560, 990162406, 989703999, 989235354, 988756487, 988267410, 987768140, 987258691,
  986739077, 986209315, 985669418, 985119403, 984559284, 983989078, 983408799, 982818464, 982218087, 981607686,
  980987275, 980356871, 979716490, 979066149, 978405863, 977735649, 977055524, 976365503, 975665605, 974955845,
  974236241, 973506810, 972767568, 972018533, 971259722, 970491152, 969712842, 968924808, 968127068, 967319639,
  966502541, 965675789, 964839403, 963993401, 963137800, 962272619, 961397876, 960513589, 959619777, 958716459,
  957803653, 956881377, 955949651, 955008493, 954057923, 953097959, 952128620, 951149926, 950161895, 949164547,
  948157902, 947141978, 946116796, 945082374, 944038733, 942985892, 941923871, 940852690, 939772369, 938682927,
  937584384, 936476761, 935360079, 934234356, 933099613, 931955871, 930803150, 929641471, 928470853, 927291318,
  926102887, 924905578, 923699415, 922484416, 921260603, 920027998, 918786620, 917536491, 916277631, 915010063,
  913733806, 912448882, 911155313, 909853119, 908542322, 907222943, 905895003, 904558524, 903213527, 901860034,
  900498066, 899127646, 897748795, 896361535, 894965888, 893561878, 892149526, 890728856, 889299891, 887862652,
  886417164, 884963450, 883501534, 882031438, 880553187, 879066804, 877572313, 876069739, 874559106, 873040437,
  871513757, 869979091, 868436462, 866885897, 865327419, 863761054, 862186825, 860604759, 859014880, 857417214,
  855811786, 854198620, 852577743, 850949180, 849312956, 847669097, 846017629, 844358577, 842691967, 841017825,
  839336176, 837647047, 835950464, 834246452, 832535037, 830816247, 829090105, 827356640, 825615876, 823867841,
  822112560, 820350060, 818580367, 816803507, 815019506, 813228392, 811430189, 809624926, 807812627, 805993320,
  804167031, 802333786, 800493612, 798646535, 796792581, 794931778, 793064151, 791189727, 789308532, 787420593,
  785525936, 783624587, 781716574, 779801922, 777880658, 775952808, 774018398, 772077456, 770130006, 768176076,
  766215692, 764248880, 762275666, 760296076, 758310137, 756317875, 754319316, 752314487, 750303412, 748286118,
  746262632, 744232979, 742197186, 740155277, 738107280, 736053219, 733993121, 731927011, 729854916, 727776861,
  725692871, 723602972, 721507190, 719405551, 717298079, 715184800, 713065740, 710940924, 708810377, 706674124,
  704532191, 702384603, 700231385, 698072561, 695908158, 693738200, 691562711, 689381717, 687195242, 685003311,
  682805949, 680603181, 678395030, 676181522, 673962680, 671738530, 669509096, 667274401, 665034470, 662789343,
  660539061, 658283663, 656023188, 653757675, 651487163, 649211691, 646931296, 644646017, 642355891, 640060956,
  637761247, 635456803, 633147660, 630833853, 628515419, 626192392, 623864810, 621532706, 619196115, 616855072,
  614509611, 612159766, 609805570, 607447058, 605084263, 602717217, 600345953, 597970503, 595590900, 593207176,
  590819363, 588427491, 586031592, 583631697, 581227837, 578820042, 576408343, 573992769, 571573351, 569150117,
  566723098, 564292323, 561857819, 559419617, 556977744, 554532229, 552083099, 549630383, 547174108, 544714302,
  542250991, 539784203, 537313964, 534840301, 532363240, 529882807, 527399029, 524911931, 522421538, 519927876,
  517430971, 514930846, 512427527, 509921038, 507411404, 504898649, 502382797, 499863872, 497341897, 494816896,
  492288892, 489757909, 487223968, 484687093, 482147307, 479604632, 477059089, 474510702, 471959492, 469405481,
  466848689, 464289140, 461726853, 459161851, 456594153, 454023781, 451450754, 448875095, 446296822, 443715956,
  441132517, 438546525, 435957999, 433366958, 430773423, 428177412, 425578945, 422978039, 420374715, 417768990,
  415160884, 412550413, 409937598, 407322455, 404705002, 402085258, 399463240, 396838965, 394212451, 391583714,
  388952773, 386319644, 383684344, 381046890, 378407297, 375765584, 373121765, 370475857, 367827876, 365177839,
  362525760, 359871656, 357215543, 354557435, 351897348, 349235297, 346571297, 343905364, 341239431, 338573498,
  335907565, 333241632, 330575699, 327909766, 325243833, 322577900, 319911967, 317246034, 314580101, 311914168,
  309248235, 306582302, 303916369, 301250436, 298584503, 295918570, 293252637, 290586704, 287920771, 285254838,
  282588905, 279922972, 277257039, 274591106, 271925173, 269259240, 266593307, 263927374, 261261441, 258595508,
  255929575, 253263642, 250597709, 247931776, 245265843, 242599910, 239933977, 237268044, 234602111, 231936178,
  229270245, 226604312, 223938379, 221272446, 218606513, 215940580, 213274647, 210608714, 207942781, 205276848,
  202610915, 199944982, 197279049, 194613116, 191947183, 189281250, 186615317, 183949384, 181283451, 178617518,
  175951585, 173285652, 170619719, 167953786, 165287853, 162621920, 159955987, 157290054, 154624121, 151958188,
  149292255, 146626322, 143960389, 141294456, 138628523, 135962590, 133296657, 130630724, 127964791, 125298858,
  122632925, 119966992, 117301059, 114635126, 111969193, 109303260, 106637327, 103971394, 101305461, 98639528,
  95973595, 93307662, 90641729, 87975796, 85309863, 82643930, 79977997, 77312064, 74646131, 71980198,
  69314265, 66648332, 63982399, 61316466, 58650533, 55984600, 53318667, 50652734, 47986801, 45320868,
  42654935, 39989002, 37323069, 34657136, 31991203, 29325270, 26659337, 23993404, 21327471, 18661538,
  15995604, 13329670, 10663736, 7997802, 5331868, 2665934, 0]

private def u130 : List Nat :=
[0, 347751845, 694784184, 1041097018, 1386690347, 1731564171, 2075718490, 2419153304, 2761868613, 3103864418,
  3445140718, 3785697513, 4125534803, 4464652588, 4803050868, 5140729643, 5477688913, 5813928678, 6149448938, 6484249693,
  6818330943, 7151692688, 7484334928, 7816257663, 8147460893, 8477944617, 8807708836, 9136753550, 9465078759, 9792684463,
  10119570662, 10445737356, 10771184544, 11095912227, 11419920405, 11743209078, 12065778245, 12387627907, 12708758064, 13029168715,
  13348859861, 13667831502, 13986083637, 14303616267, 14620429391, 14936523010, 15251897124, 15566551732, 15880486835, 16193702432,
  16506198524, 16817975110, 17129032191, 17439369766, 17748987836, 18057886400, 18366065459, 18673525012, 18980265060, 19286285602,
  19591586639, 19896168170, 20200030196, 20503172716, 20805595731, 21107299240, 21408283244, 21708547743, 22008092736, 22306918224,
  22605024206, 22902410683, 23199077655, 23495025122, 23790253083, 24084761539, 24378550490, 24671619936, 24963969877, 25255600313,
  25546511244, 25836702670, 26126174591, 26414927007, 26702959918, 26990273324, 27276867226, 27562741623, 27847896515, 28132331903,
  28416047786, 28699044165, 28981321039, 29262878409, 29543716274, 29823834635, 30103233492, 30381912844, 30659872692, 30937113036,
  31213633876, 31489435211, 31764517042, 32038879369, 32312522192, 32585445511, 32857649326, 33129133637, 33399898444, 33669943747,
  33939269545, 34207875839, 34475762629, 34742929915, 35009377697, 35275105975, 35540114749, 35804404019, 36067973784, 36330824045,
  36592954802, 36854366055, 37115057803, 37375030047, 37634282786, 37892816021, 38150629751, 38407723977, 38664098698, 38919753914,
  39174689625, 39428905831, 39682402532, 39935179728, 40187237419, 40438575605, 40689194285, 40939093461, 41188273130, 41436733293,
  41684473951, 41931495103, 42177796749, 42423378889, 42668241523, 42912384650, 43155808271, 43398512386, 43640496994, 43881762095,
  44122307690, 44362133778, 44601240359, 44839627433, 45077295000, 45314243060, 45550471613, 45785980658, 46020770196, 46254840227,
  46488190750, 46720821766, 46952733274, 47183925275, 47414397768, 47644150754, 47873184232, 48101498203, 48329092666, 48555967622,
  48782123070, 49007559011, 49232275445, 49456272371, 49679549790, 49902107702, 50123946107, 50345065005, 50565464396, 50785144281,
  51004104659, 51222345531, 51439866897, 51656668757, 51872751111, 52088113959, 52302757302, 52516681140, 52729885473, 52942370301,
  53154135625, 53365181444, 53575507759, 53785114570, 53994001878, 54202169683, 54409617985, 54616346784, 54822356081, 55027645875,
  55232216167, 55436066958, 55639198247, 55841610035, 56043302322, 56244275109, 56444528395, 56644062181, 56842876467, 57040971253,
  57238346539, 57435002325, 57630938612, 57826155400, 58020652688, 58214430477, 58407488767, 58599827558, 58791446850, 58982346643,
  59172526937, 59361987732, 59550729027, 59738750823, 59926053119, 60112635916, 60298499213, 60483643010, 60668067307, 60851772103,
  61034757399, 61217023194, 61398569487, 61579396279, 61759503569, 61938891356, 62117559641, 62295508422, 62472737700, 62649247474,
  62825037743, 63000108507, 63174459766, 63348091518, 63521003764, 63693196503, 63864669734, 64035423457, 64205457671, 64374772376,
  64543367571, 64711243256, 64878399430, 65044836092, 65210553242, 65375550880, 65539829005, 65703387616, 65866226713, 66028346295,
  66189746362, 66350426914, 66510387950, 66669629469, 66828151472, 66985953957, 67143036925, 67299400375, 67455044307, 67609968721,
  67764173616, 67917658993, 68070424851, 68222471190, 68373798011, 68524405313, 68674293096, 68823461360, 68971910106, 69119639334,
  69266649044, 69412939236, 69558509910, 69703361068, 69847492709, 69990904834, 70133597444, 70275570539, 70416824120, 70557358188,
  70697172743, 70836267787, 70974643320, 71112299344, 71249235859, 71385452866, 71520950367, 71655728363, 71789786855, 71923125844,
  72055745332, 72187645320, 72318825809, 72449286801, 72579028297, 72708050299, 72836352808, 72963935826, 73090799354, 73216943394,
  73342367948, 73467073017, 73591058602, 73714324705, 73836871328, 73958698472, 74079806138, 74200194328, 74319863043, 74438812284,
  74557042052, 74674552348, 74791343174, 74907414530, 75022766416, 75137398834, 75251311783, 75364505264, 75476979277, 75588733821,
  75699768897, 75810084504, 75919680641, 76028557308, 76136714503, 76244152226, 76350870475, 76456869249, 76562148546, 76666708365,
  76770548703, 76873669559, 76976070930, 77077752815, 77178715210, 77278958113, 77378481522, 77477285434, 77575369845, 77672734753,
  77769380155, 77865306048, 77960512429, 78054999294, 78148766640, 78241814464, 78334142763, 78425751533, 78516640772, 78606810475,
  78696260640, 78784991263, 78873002341, 78960293871, 79046865850, 79132718275, 79217851144, 79302264453, 79385958200, 79468932382,
  79551186996, 79632722041, 79713537514, 79793633414, 79873009738, 79951666485, 80029603654, 80106821243, 80183319251, 80259097678,
  80334156523, 80408495785, 80482115465, 80555015562, 80627196078, 80698657012, 80769398366, 80839420141, 80908722338, 80977304959,
  81045168006, 81112311481, 81178735387, 81244439726, 81309424502, 81373689718, 81437235378, 81500061486, 81562168046, 81623555062,
  81684222539, 81744170482, 81803398897, 81861907789, 81919697164, 81976767028, 82033117387, 82088748248, 82143659617, 82197851501,
  82251323908, 82304076845, 82356110319, 82407424337, 82458018908, 82507894039, 82557049738, 82605486013, 82653202873, 82700200325,
  82746478377, 82792037038, 82836876315, 82880996217, 82924396751, 82967077925, 83009039747, 83050282224, 83090805363, 83130609171,
  83169693655, 83208058820, 83245704673, 83282631219, 83318838463, 83354326409, 83389095062, 83423144424, 83456474498, 83489085285,
  83520976786, 83552149001, 83582601929, 83612335568, 83641349915, 83669644965, 83697220713, 83724077152, 83750214272, 83775632064,
  83800330516, 83824309613, 83847569341, 83870109684, 83891930624, 83913032142, 83933414218, 83953076833, 83972019966, 83990243595,
  84007747698, 84024532253, 84040597238, 84055942630, 84070568407, 84084474546, 84097661025, 84110127823, 84121874918, 84132902288,
  84143209913, 84152797773, 84161665849, 84169814122, 84177242574, 84183951189, 84189939950, 84195208843, 84199757853, 84203586967,
  84206696174, 84209085462, 84210754823, 84211704248, 84211933730, 84211443263, 84210232843, 84208302466, 84205652131, 84202281838,
  84198191588, 84193381383, 84187851228, 84181601128, 84174631090, 84166941123, 84158531237, 84149401444, 84139551757, 84128982190,
  84117692760, 84105683484, 84092954382, 84079505474, 84065336781, 84050448327, 84034840137, 84018512236, 84001464652, 83983697413,
  83965210548, 83946004088, 83926078064, 83905432509, 83884067457, 83861982942, 83839178999, 83815655664, 83791412975, 83766450968,
  83740769682, 83714369156, 83687249428, 83659410538, 83630852525, 83601575430, 83571579292, 83540864151, 83509430047, 83477277020,
  83444405109, 83410814352, 83376504789, 83341476457, 83305729393, 83269263633, 83232079213, 83194176166, 83155554526, 83116214324,
  83076155590, 83035378353, 82993882639, 82951668472, 82908735875, 82865084868, 82820715469, 82775627693, 82729821552, 82683297055,
  82636054208, 82588093014, 82539413472, 82490015577, 82439899319, 82389064686, 82337511660, 82285240218, 82232250332, 82178541970,
  82124115092, 82068969654, 82013105604, 81956522885, 81899221432, 81841201173, 81782462028, 81723003908, 81662826717, 81601930348,
  81540314686, 81477979604, 81414924964, 81351150618, 81286656405, 81221442150, 81155507664, 81088852743, 81021477167, 80953380698,
  80884563115, 80815024216, 80744763817, 80673781749, 80602077860, 80529652013, 80456504093, 80382633994, 80308041625, 80232726910,
  80156689786, 80079930206, 80002448134, 79924243547, 79845316436, 79765666803, 79685294662, 79604200037, 79522382965, 79439843492,
  79356581675, 79272597581, 79187891285, 79102462872, 79016312436, 78929440079, 78841845911, 78753530050, 78664492620, 78574733753,
  78484253587, 78393052267, 78301129943, 78208486772, 78115122914, 78021038535, 77926233805, 77830708898, 77734463992, 77637499269,
  77539814919, 77441411143, 77342288145, 77242446129, 77141885302, 77040605868, 76938608035, 76835892008, 76732457992, 76628306197,
  76523436831, 76417850100, 76311546208, 76204525355, 76096787739, 75988333554, 75879162992, 75769276240, 75658673482, 75547354895,
  75435320653, 75322570923, 75209105868, 75094925645, 74980030403, 74864420288, 74748095439, 74631055987, 74513302055, 74394833756,
  74275651195, 74155754466, 74035143655, 73913818836, 73791780072, 73669027414, 73545560902, 73421380564, 73296486414, 73170878453,
  73044556669, 72917521036, 72789771512, 72661308038, 72532130541, 72402238929, 72271633093, 72140312906, 72008278222, 71875528875,
  71742064680, 71607885429, 71472990893, 71337380820, 71201054935, 71064012938, 70926254503, 70787779278, 70648586884, 70508676912,
  70368048925, 70226702454, 70084637000, 69941852028, 69798346969, 69654121217, 69509174127, 69363505015, 69217113153, 69069997771,
  68922158051, 68773593128, 68624302086, 68474283953, 68323537700, 68172062239, 68019856416, 67866919008, 67713248719, 67558844175,
  67403703917, 67247826393, 67091209953, 66933852835, 66775753158, 66616908904, 66457317905, 66296977816, 66135886082, 65974044826,
  65811456216, 65648122301, 65484044966, 65319226144, 65153667731, 64987372306, 64820341088, 64652575902, 64484078539, 64314850750,
  64144894250, 63974210716, 63802801788, 63630669069, 63457814079, 63284238346, 63109943360, 62934930573, 62759201400, 62582757218,
  62405599318, 62227729000, 62049147527, 61869856124, 61689855976, 61509148180, 61327733844, 61145614037, 60962789789, 60779262090,
  60595031891, 60410100103, 60224467595, 60038135145, 59851103542, 59663373534, 59474945830, 59285821095, 59095999952, 58905483659,
  58714273989, 58522371306, 58329776047, 58136488487, 57942508859, 57747837468, 57552474455, 57356419915, 57159674628, 56962238590,
  56764111749, 56565294005, 56365785210, 56165585166, 55964693626, 55763110422, 55560835204, 55357867569, 55154207060, 54949853305,
  54744805738, 54539063738, 54332626769, 54125494094, 53917665359, 53709139852, 53499916650, 53289994767, 53079373155, 52868050699,
  52656026378, 52443298943, 52229867073, 52015729378, 51800884395, 51585330758, 51369066851, 51152090978, 50934401364, 50715996413,
  50496874318, 50277032784, 50056469843, 49835183341, 49613170854, 49390430176, 49166958654, 48942753929, 48717813088, 48492133403,
  48265711945, 48038545648, 47810631348, 47581965717, 47352545258, 47122366355, 46891425238, 46659717977, 46427240490, 46193988479,
  45959957646, 45725143303, 45489540551, 45253144271, 45015949109, 44777949458, 44539139449, 44299512922, 44059063415, 43817784137,
  43575668030, 43332707538, 43088894686, 42844221047, 42598677692, 42352255140, 42104943303, 41856731413, 41607607972, 41357560562,
  41106575776, 40854639065, 40601734531, 40347844688, 40092950095, 39837028908, 39580056216, 39322002323, 39063472781, 38804475513,
  38544997140, 38285018678, 38024548068, 37763582429, 37502212457, 37240263851, 36977816898, 36714868585, 36451415860, 36187455628,
  35922984750, 35658000044, 35392498285, 35126470297, 34859918668, 34592840030, 34325230965, 34057088006, 33788407634, 33519180086,
  33249407935, 32979087500, 32708215055, 32436786792, 32164792388, 31892234404, 31619108874, 31345411744, 31071138905, 30796286182,
  30520849331, 30244824037, 29968198985, 29690976648, 29413152488, 29134721886, 28855680143, 28576022476, 28295831792, 28015176469,
  27733875169, 27451937504, 27169343195, 26886086742, 26602177932, 26317595676, 26032334182, 25746482566, 25459939636, 25172699211,
  24884755015, 24596100610, 24306729441, 24016634831, 23725827077, 23434282016, 23141992527, 22848951294, 22555168872, 22260619581,
  21965295630, 21669207728, 21372328937, 21074708450, 20776299408, 20477073555, 20177021886, 19876135123, 19574403770, 19271838937,
  18968409713, 18664105816, 18358916706, 18052831502, 17745861516, 17437972734, 17129153299, 16819391024, 16508707649, 16197074025,
  15884424769, 15570800430, 15256174534, 14940509967, 14623832588, 14306082237, 13987294338, 13667394496, 13346403912, 13024293794,
  12701043319, 12376636578, 12051049297, 11724255998, 11396237785, 11066971023, 10736431212, 10404594628, 10071428960, 9736930172,
  9401042933, 9063735414, 8724974057, 8384723128, 8042944432, 7699598189, 7354640845, 7008026973, 6659707236, 6309640186,
  5957753960, 5603986760, 5248271557, 4890534830, 4530695889, 4168666308, 3804347526, 3437633983, 3068394584, 2696488364,
  2321753221, 1943999569, 1563004888, 1178497516, 790145676, 397528901, 0]

private def c170_m0 : List Nat :=
[0, 296390369, 592174771, 887353134, 1181925386, 1475891456, 1769251273, 2062004765, 2354151861, 2645692491,
  2936626584, 3226954070, 3516674878, 3805788939, 4094296182, 4382196538, 4669489937, 4956176310, 5242255588, 5527727702,
  5812592583, 6096850163, 6380500373, 6663543146, 6945978413, 7227806106, 7509026158, 7789638501, 8069643069, 8349039794,
  8627828610, 8906009450, 9183582247, 9460546936, 9736903450, 10012651724, 10287791692, 10562323289, 10836246449, 11109561108,
  11382267201, 11654364664, 11925853432, 12196733442, 12467004629, 12736666930, 13005720282, 13274164621, 13541999884, 13809226009,
  14075842933, 14341850594, 14607248930, 14872037879, 15136217379, 15399787369, 15662747788, 15925098575, 16186839670, 16447971012,
  16708492541, 16968404197, 17227705920, 17486397651, 17744479330, 18001950899, 18258812298, 18515063470, 18770704356, 19025734898,
  19280155038, 19533964719, 19787163883, 20039752474, 20291730435, 20543097709, 20793854240, 21043999971, 21293534848, 21542458814,
  21790771814, 22038473794, 22285564698, 22532044472, 22777913062, 23023170414, 23267816473, 23511851187, 23755274502, 23998086365,
  24240286723, 24481875524, 24722852716, 24963218246, 25202972063, 25442114116, 25680644353, 25918562723, 26155869175, 26392563658,
  26628646123, 26864116519, 27098974797, 27333220907, 27566854799, 27799876425, 28032285735, 28264082681, 28495267215, 28725839288,
  28955798853, 29185145861, 29413880265, 29642002018, 29869511073, 30096407383, 30322690901, 30548361581, 30773419376, 30997864241,
  31221696129, 31444914995, 31667520793, 31889513478, 32110893004, 32331659327, 32551812401, 32771352182, 32990278626, 33208591688,
  33426291324, 33643377490, 33859850141, 34075709235, 34290954727, 34505586574, 34719604733, 34933009160, 35145799813, 35357976649,
  35569539625, 35780488698, 35990823826, 36200544967, 36409652079, 36618145120, 36826024048, 37033288822, 37239939400, 37445975741,
  37651397804, 37856205549, 38060398934, 38263977919, 38466942464, 38669292528, 38871028072, 39072149056, 39272655440, 39472547185,
  39671824252, 39870486601, 40068534195, 40265966994, 40462784961, 40658988057, 40854576245, 41049549487, 41243907745, 41437650983,
  41630779163, 41823292249, 42015190205, 42206472995, 42397140582, 42587192932, 42776630009, 42965451778, 43153658204, 43341249252,
  43528224889, 43714585081, 43900329794, 44085458995, 44269972650, 44453870728, 44637153195, 44819820020, 45001871171, 45183306617,
  45364126327, 45544330269, 45723918414, 45902890731, 46081247191, 46258987764, 46436112421, 46612621134, 46788513874, 46963790613,
  47138451323, 47312495978, 47485924550, 47658737013, 47830933340, 48002513506, 48173477485, 48343825253, 48513556784, 48682672054,
  48851171040, 49019053717, 49186320063, 49352970055, 49519003670, 49684420886, 49849221682, 50013406036, 50176973928, 50339925337,
  50502260243, 50663978626, 50825080467, 50985565747, 51145434447, 51304686549, 51463322036, 51621340889, 51778743092, 51935528628,
  52091697481, 52247249635, 52402185074, 52556503783, 52710205747, 52863290951, 53015759382, 53167611025, 53318845867, 53469463895,
  53619465096, 53768849457, 53917616966, 54065767612, 54213301382, 54360218266, 54506518252, 54652201330, 54797267489, 54941716719,
  55085549010, 55228764352, 55371362736, 55513344153, 55654708594, 55795456049, 55935586511, 56075099970, 56213996419, 56352275849,
  56489938253, 56626983623, 56763411950, 56899223228, 57034417448, 57168994604, 57302954687, 57436297691, 57569023608, 57701132430,
  57832624151, 57963498763, 58093756258, 58223396628, 58352419866, 58480825964, 58608614915, 58735786709, 58862341339, 58988278796,
  59113599071, 59238302154, 59362388036, 59485856708, 59608708159, 59730942378, 59852559353, 59973559073, 60093941526, 60213706699,
  60332854578, 60451385149, 60569298397, 60686594307, 60803272863, 60919334049, 61034777848, 61149604244, 61263813221, 61377404761,
  61490378847, 61602735462, 61714474589, 61825596211, 61936100311, 62045986872, 62155255877, 62263907309, 62371941152, 62479357390,
  62586156007, 62692336988, 62797900318, 62902845982, 63007173966, 63110884256, 63213976838, 63316451700, 63418308830, 63519548216,
  63620169847, 63720173712, 63819559802, 63918328108, 64016478621, 64114011334, 64210926240, 64307223332, 64402902605, 64497964055,
  64592407677, 64686233469, 64779441429, 64872031555, 64964003846, 65055358303, 65146094927, 65236213721, 65325714687, 65414597829,
  65502863153, 65590510664, 65677540368, 65763952274, 65849746389, 65934922724, 66019481289, 66103422095, 66186745154, 66269450480,
  66351538087, 66433007990, 66513860205, 66594094749, 66673711640, 66752710896, 66831092538, 66908856586, 66986003062, 67062531988,
  67138443387, 67213737283, 67288413702, 67362472670, 67435914213, 67508738359, 67580945136, 67652534573, 67723506701, 67793861550,
  67863599151, 67932719537, 68001222741, 68069108796, 68136377737, 68203029600, 68269064420, 68334482233, 68399283077, 68463466989,
  68527034008, 68589984172, 68652317521, 68714034095, 68775133934, 68835617079, 68895483571, 68954733452, 69013366764, 69071383548,
  69128783848, 69185567705, 69241735163, 69297286265, 69352221053, 69406539571, 69460241862, 69513327970, 69565797937, 69617651807,
  69668889622, 69719511425, 69769517259, 69818907165, 69867681186, 69915839363, 69963381737, 70010308348, 70056619236, 70102314441,
  70147394001, 70191857955, 70235706339, 70278939189, 70321556541, 70363558429, 70404944887, 70445715946, 70485871638, 70525411992,
  70564337037, 70602646799, 70640341304, 70677420575, 70713884635, 70749733503, 70784967199, 70819585739, 70853589137, 70886977405,
  70919750554, 70951908591, 70983451522, 71014379349, 71044692072, 71074389688, 71103472191, 71131939573, 71159791821, 71187028919,
  71213650849, 71239657588, 71265049109, 71289825382, 71313986372, 71337532040, 71360462342, 71382777229, 71404476648, 71425560539,
  71446028839, 71465881476, 71485118374, 71503739450, 71521744615, 71539133771, 71555906813, 71572063628, 71587604094, 71602528079,
  71616835461, 71630526128, 71643599978, 71656056921, 71667896877, 71679119774, 71689725547, 71699714140, 71709085506, 71717839604,
  71725976402, 71733495876, 71740398007, 71746682786, 71752350209, 71757400280, 71761833010, 71765648415, 71768846518, 71771427350,
  71773390946, 71774737347, 71775466601, 71775578761, 71775073886, 71773952041, 71772213297, 71769857730, 71766885419, 71763296450,
  71759090913, 71754268902, 71748830515, 71742775856, 71736105031, 71728818151, 71720915330, 71712396687, 71703262344, 71693512426,
  71683147062, 71672166384, 71660570527, 71648359629, 71635533830, 71622093273, 71608038106, 71593368478, 71578084538, 71562186439,
  71545674335, 71528548382, 71510808738, 71492455562, 71473489016, 71453909261, 71433716461, 71412910780, 71391492383, 71369461436,
  71346818106, 71323562559, 71299694963, 71275215486, 71250124295, 71224421557, 71198107440, 71171182110, 71143645734, 71115498477,
  71086740505, 71057371981, 71027393069, 70996803931, 70965604727, 70933795616, 70901376755, 70868348300, 70834710404, 70800463219,
  70765606898, 70730141596, 70694067466, 70657384658, 70620093317, 70582193587, 70543685607, 70504569513, 70464845437, 70424513509,
  70383573855, 70342026597, 70299871852, 70257109731, 70213740341, 70169763784, 70125180156, 70079989549, 70034192047, 69987787729,
  69940776669, 69893158934, 69844934584, 69796103673, 69746666249, 69696622353, 69645972021, 69594715280, 69542852149, 69490382640,
  69437306756, 69383624492, 69329335833, 69274440757, 69218939231, 69162831213, 69106116652, 69048795486, 68990867643, 68932333041,
  68873191586, 68813443175, 68753087691, 68692125007, 68630554982, 68568377463, 68505592283, 68442199264, 68378198212, 68313588919,
  68248371163, 68182544707, 68116109298, 68049064667, 67981410528, 67913146578, 67844272496, 67774787943, 67704692561, 67633985973,
  67562667780, 67490737564, 67418194884, 67345039276, 67271270254, 67196887306, 67121889894, 67046277454, 66970049394, 66893205093,
  66815743899, 66737665128, 66658968064, 66579651955, 66499716010, 66419159401, 66337981257, 66256180664, 66173756659, 66090708231,
  66007034313, 65922733781, 65837805448, 65752248056, 65666060273, 65579240682, 65491787771, 65403699918, 65314975372, 65225615596,
  65135622035, 65044996478, 64953740864, 64861856564, 64769344931, 64676207275, 64582444911, 64488059136, 64393051229, 64297422449,
  64201174012, 64104307139, 64006823035, 63908722885, 63810007855, 63710679066, 63610737593, 63510184546, 63409021072, 63307248188,
  63204866865, 63101878167, 62998283110, 62894082719, 62789278141, 62683870306, 62577860096, 62471248402, 62364036155, 62256224207,
  62147813392, 62038804523, 61929198396, 61818995785, 61708197477, 61596804237, 61484816781, 61372235806, 61259062018, 61145296105,
  61030938796, 60915990739, 60800452464, 60684324547, 60567607542, 60450302534, 60332409575, 60213929191, 60094861886, 59975208143,
  59854968424, 59734143171, 59612732803, 59490737718, 59368158258, 59244994777, 59121247609, 58996917065, 58872003434, 58746506982,
  58620427917, 58493766460, 58366522808, 58238697138, 58110289600, 57981300285, 57851729298, 57721576719, 57590842604, 57459526985,
  57327629869, 57195151238, 57062091048, 56928449190, 56794225569, 56659420065, 56524032530, 56388062790, 56251510644, 56114376380,
  55976660686, 55838363179, 55699483536, 55560021315, 55419976045, 55279347316, 55138134595, 54996337318, 54853955450, 54710988360,
  54567435384, 54423295825, 54278568953, 54133254003, 53987350176, 53840856737, 53693772813, 53546097496, 53397829838, 53248968961,
  53099513839, 52949463407, 52798816669, 52647572477, 52495729979, 52343288051, 52190245410, 52036600729, 51882352632, 51727499696,
  51572040572, 51415973736, 51259297614, 51102010578, 50944110946, 50785597112, 50626467279, 50466719591, 50306352132, 50145363124,
  49983750628, 49821512332, 49658646177, 49495149958, 49331021266, 49166257857, 49000857148, 48834816778, 48668133963, 48500806059,
  48332830269, 48164203689, 47994923338, 47824986111, 47654388770, 47483127985, 47311200306, 47138602160, 46965329854, 46791379526,
  46616747315, 46441429054, 46265420415, 46088716897, 45911313814, 45733206284, 45554389218, 45374857301, 45194604981, 45013626448,
  44831915681, 44649466272, 44466271485, 44282324229, 44097617021, 43912141946, 43725890614, 43538854102, 43351022917, 43162386847,
  42972934908, 42782655222, 42591534860, 42399559652, 42206713901, 42012980028, 41818338044, 41622763890, 41426801935, 41230450439,
  41033769241, 40836785587, 40639405055, 40441625843, 40243441862, 40044855538, 39845865011, 39646468400, 39446663806, 39246444920,
  39045814194, 38844769668, 38643309359, 38441431266, 38239128844, 38036395462, 37833238164, 37629664076, 37425652586, 37221196837,
  37016313375, 36810995309, 36605245177, 36399084670, 36192478012, 35985418059, 35777907303, 35569953171, 35361543458, 35152675734,
  34943347531, 34733556371, 34523299734, 34312580174, 34101395143, 33889736887, 33677602750, 33464995320, 33251911908, 33038360435,
  32824327518, 32609794171, 32394768332, 32179247118, 31963321221, 31746816338, 31529812753, 31312307450, 31094297373, 30875779425,
  30656750464, 30437207305, 30217146719, 29996559527, 29775448313, 29553809706, 29331640286, 29108936581, 28885695068, 28661905982,
  28437571891, 28212689110, 27987253910, 27761262479, 27534704490, 27307582499, 27079892538, 26851630546, 26622792411, 26393373953,
  26163370925, 25932779006, 25701586876, 25469797005, 25237404848, 25004405783, 24770795104, 24536568024, 24301807444, 24066581737,
  23830709558, 23594200515, 23357034322, 23119205473, 22880723749, 22641568056, 22401732594, 22161306473, 21920188494, 21678372469,
  21435852115, 21192620987, 20948672522, 20704000034, 20458613814, 20212489690, 19965620533, 19717999018, 19469635691, 19220504863,
  18970598734, 18719928002, 18468465720, 18216261071, 17963267184, 17709455794, 17454817883, 17199344162, 16943025123, 16685871863,
  16427853457, 16168959611, 15909179771, 15648503041, 15386940718, 15124458772, 14861045331, 14596688190, 14331409073, 14065178811,
  13797932003, 13529709177, 13260483840, 12990218855, 12718940059, 12446587267, 12173195879, 11898691474, 11623095224, 11346378310,
  11068519877, 10789503984, 10509306323, 10227901381, 9945270222, 9661389171, 9376233685, 9089779994, 8801995737, 8512876825,
  8222367870, 7930436982, 7637050537, 7342172729, 7045765286, 6747788343, 6448198252, 6146949485, 5843992590, 5539285995,
  5232757697, 4924345738, 4613982912, 4301595491, 3987102551, 3670415390, 3351435121, 3030055793, 2706145835, 2379563684,
  2050146470, 1717703585, 1382011075, 1042795132, 699720395, 352359236, 0]

private def c170_out : List Nat :=
[0, 291789470, 582978589, 873567327, 1163555656, 1452943548, 1741730974, 2029917905, 2317504313, 2604490170,
  2890875448, 3176660118, 3461844153, 3746427524, 4030410204, 4313792165, 4596573379, 4878753818, 5160333454, 5441312260,
  5721690208, 6001467271, 6280643422, 6559218633, 6837192877, 7114566127, 7391338356, 7667509537, 7943079643, 8218048647,
  8492416522, 8766183242, 9039348780, 9311913110, 9583876205, 9855238039, 10125998586, 10396157820, 10665715714, 10934672243,
  11203027380, 11470781100, 11737933377, 12004484186, 12270433501, 12535781297, 12800527548, 13064672229, 13328215315, 13591156781,
  13853496602, 14115234753, 14376371209, 14636905946, 14896838939, 15156170164, 15414899596, 15673027212, 15930552987, 16187476897,
  16443798918, 16699519027, 16954637199, 17209153412, 17463067641, 17716379864, 17969090057, 18221198197, 18472704261, 18723608226,
  18973910069, 19223609768, 19472707300, 19721202643, 19969095774, 20216386671, 20463075312, 20709161675, 20954645739, 21199527481,
  21443806880, 21687483914, 21930558562, 22173030803, 22414900615, 22656167978, 22896832870, 23136895271, 23376355160, 23615212517,
  23853467321, 24091119551, 24328169188, 24564616211, 24800460601, 25035702337, 25270341400, 25504377770, 25737811427, 25970642352,
  26202870526, 26434495929, 26665518542, 26895938346, 27125755323, 27354969453, 27583580718, 27811589099, 28038994577, 28265797134,
  28491996751, 28717593410, 28942587093, 29166977782, 29390765459, 29613950105, 29836531703, 30058510235, 30279885683, 30500658029,
  30720827255, 30940393344, 31159356278, 31377716040, 31595472612, 31812625976, 32029176115, 32245123011, 32460466647, 32675207005,
  32889344068, 33102877818, 33315808238, 33528135311, 33739859019, 33950979344, 34161496270, 34371409778, 34580719852, 34789426474,
  34997529627, 35205029294, 35411925457, 35618218099, 35823907202, 36028992750, 36233474725, 36437353110, 36640627887, 36843299040,
  37045366551, 37246830404, 37447690581, 37647947065, 37847599840, 38046648888, 38245094192, 38442935736, 38640173503, 38836807476,
  39032837638, 39228263973, 39423086464, 39617305095, 39810919850, 40003930712, 40196337665, 40388140692, 40579339778, 40769934907,
  40959926063, 41149313230, 41338096393, 41526275536, 41713850644, 41900821701, 42087188692, 42272951602, 42458110417, 42642665121,
  42826615700, 43009962140, 43192704426, 43374842544, 43556376480, 43737306220, 43917631750, 44097353057, 44276470127, 44454982948,
  44632891506, 44810195789, 44986895783, 45162991477, 45338482858, 45513369914, 45687652633, 45861331004, 46034405015, 46206874655,
  46378739913, 46550000777, 46720657238, 46890709285, 47060156907, 47229000095, 47397238839, 47564873130, 47731902958, 47898328314,
  48064149189, 48229365575, 48393977464, 48557984847, 48721387716, 48884186064, 49046379883, 49207969166, 49368953906, 49529334097,
  49689109731, 49848280803, 50006847307, 50164809237, 50322166587, 50478919352, 50635067527, 50790611107, 50945550088, 51099884465,
  51253614233, 51406739389, 51559259930, 51711175851, 51862487150, 52013193823, 52163295867, 52312793280, 52461686059, 52609974202,
  52757657706, 52904736570, 53051210792, 53197080370, 53342345303, 53487005589, 53631061227, 53774512216, 53917358555, 54059600244,
  54201237281, 54342269666, 54482697399, 54622520479, 54761738906, 54900352680, 55038361800, 55175766266, 55312566078, 55448761236,
  55584351739, 55719337588, 55853718782, 55987495321, 56120667205, 56253234433, 56385197005, 56516554920, 56647308178, 56777456777,
  56907000717, 57035939996, 57164274614, 57292004568, 57419129857, 57545650478, 57671566429, 57796877707, 57921584309, 58045686232,
  58169183472, 58292076024, 58414363884, 58536047046, 58657125504, 58777599252, 58897468283, 59016732589, 59135392162, 59253446992,
  59370897070, 59487742384, 59603982924, 59719618677, 59834649631, 59949075772, 60062897087, 60176113562, 60288725183, 60400731936,
  60512133805, 60622930776, 60733122833, 60842709961, 60951692145, 61060069370, 61167841620, 61275008879, 61381571133, 61487528367,
  61592880565, 61697627713, 61801769796, 61905306800, 62008238712, 62110565517, 62212287202, 62313403755, 62413915162, 62513821412,
  62613122493, 62711818394, 62809909105, 62907394615, 63004274915, 63100549996, 63196219849, 63291284467, 63385743843, 63479597970,
  63572846842, 63665490454, 63757528802, 63848961882, 63939789691, 64030012226, 64119629486, 64208641470, 64297048178, 64384849611,
  64472045770, 64558636658, 64644622277, 64730002632, 64814777726, 64898947566, 64982512157, 65065471507, 65147825623, 65229574514,
  65310718189, 65391256658, 65471189932, 65550518024, 65629240945, 65707358709, 65784871331, 65861778825, 65938081206, 66013778492,
  66088870699, 66163357845, 66237239949, 66310517031, 66383189110, 66455256207, 66526718344, 66597575542, 66667827825, 66737475216,
  66806517739, 66874955418, 66942788279, 67010016348, 67076639651, 67142658216, 67208072070, 67272881241, 67337085758, 67400685650,
  67463680947, 67526071678, 67587857874, 67649039566, 67709616785, 67769589563, 67828957931, 67887721922, 67945881567, 68003436899,
  68060387950, 68116734754, 68172477342, 68227615748, 68282150004, 68336080143, 68389406197, 68442128199, 68494246182, 68545760177,
  68596670216, 68646976331, 68696678553, 68745776913, 68794271441, 68842162167, 68889449120, 68936132329, 68982211822, 69027687627,
  69072559769, 69116828275, 69160493169, 69203554475, 69246012216, 69287866413, 69329117087, 69369764258, 69409807943, 69449248159,
  69488084921, 69526318243, 69563948137, 69600974613, 69637397679, 69673217343, 69708433609, 69743046479, 69777055955, 69810462034,
  69843264713, 69875463985, 69907059841, 69938052269, 69968441255, 69998226782, 70027408829, 70055987372, 70083962384, 70111333835,
  70138101691, 70164265915, 70189826464, 70214783293, 70239136351, 70262885584, 70286030933, 70308572334, 70330509717, 70351843008,
  70372572126, 70392696985, 70412217493, 70431133550, 70449445051, 70467151882, 70484253922, 70500751042, 70516643103, 70531929957,
  70546611466, 70560687500, 70574157940, 70587022680, 70599281621, 70610934674, 70621981757, 70632422796, 70642257725, 70651486485,
  70660109026, 70668125304, 70675535283, 70682338934, 70688536235, 70694127169, 70699111728, 70703489910, 70707261717, 70710427160,
  70712986254, 70714939021, 70716285488, 70717025687, 70717159657, 70716687443, 70715609094, 70713924665, 70711634214, 70708737806,
  70705235510, 70701127398, 70696413548, 70691094040, 70685168959, 70678638395, 70671502440, 70663761190, 70655414745, 70646463208,
  70636906685, 70626745285, 70615979122, 70604608310, 70592632967, 70580053212, 70566869171, 70553080969, 70538688733, 70523692592,
  70508092677, 70491889121, 70475082058, 70457671624, 70439657956, 70421041192, 70401821472, 70381998937, 70361573727, 70340545985,
  70318915853, 70296683474, 70273848991, 70250412547, 70226374286, 70201734350, 70176492883, 70150650027, 70124205923, 70097160713,
  70069514537, 70041267535, 70012419845, 69982971604, 69952922947, 69922274009, 69891024922, 69859175817, 69826726823, 69793678066,
  69760029673, 69725781775, 69690934500, 69655487972, 69619442312, 69582797638, 69545554065, 69507711702, 69469270656, 69430231032,
  69390592931, 69350356450, 69309521679, 69268088705, 69226057610, 69183428469, 69140201354, 69096376330, 69051953456, 69006932786,
  68961314368, 68915098244, 68868284448, 68820873009, 68772863949, 68724257284, 68675053024, 68625251170, 68574851716, 68523854648,
  68472259944, 68420067572, 68367277493, 68313889659, 68259904011, 68205320482, 68150138995, 68094359463, 68037981788, 67981005861,
  67923431564, 67865258768, 67806487331, 67747117100, 67687147908, 67626579577, 67565411915, 67503644717, 67441277765, 67378310825,
  67314743650, 67250575977, 67185807527, 67120438006, 67054467103, 66987894489, 66920719818, 66852942726, 66784562829, 66715579725,
  66645992989, 66575802178, 66505006826, 66433606445, 66361600522, 66288988520, 66215769877, 66141944003, 66067510281, 65992468064,
  65916816676, 65840555409, 65763683520, 65686200232, 65608104731, 65529396163, 65450073632, 65370136199, 65289582876, 65208412627,
  65126624362, 65044216931, 64961189121, 64877539651, 64793267164, 64708370218, 64622847277, 64536696695, 64449916695, 64362508698,
  64274474107, 64185814668, 64096532277, 64006628265, 63916103943, 63824960578, 63733199446, 63640821803, 63547828886, 63454221915,
  63360002065, 63265170519, 63169728440, 63073676975, 62977017250, 62879750347, 62781877303, 62683399190, 62584317115, 62484632058,
  62384344953, 62283456825, 62181968653, 62079881425, 61977196251, 61873914024, 61770035590, 61665561804, 61560493560, 61454831675,
  61348576947, 61241730154, 61134292056, 61026263393, 60917644915, 60808437355, 60698641393, 60588257692, 60477286925, 60365729745,
  60253586848, 60140858848, 60027546243, 59913649575, 59799169365, 59684106666, 59568461498, 59452234354, 59335425706, 59218036005,
  59100065682, 58981515146, 58862384786, 58742674969, 58622386005, 58501518219, 58380071913, 58258047368, 58135444843, 58012264574,
  57888506738, 57764171527, 57639259110, 57513769632, 57387703216, 57261059923, 57133839829, 57006042985, 56877669420, 56748719136,
  56619192113, 56489088305, 56358407640, 56227149981, 56095315206, 55962903167, 55829913689, 55696346572, 55562201587, 55427478996,
  55292179460, 55156302570, 55019847976, 54882815210, 54745203776, 54607013237, 54468243036, 54328892583, 54188961817, 54048450082,
  53907356689, 53765680917, 53623422011, 53480579181, 53337151602, 53193138517, 53048539028, 52903352203, 52757577071, 52611212729,
  52464258128, 52316712180, 52168573865, 52019842012, 51870515745, 51720593919, 51570075227, 51418958319, 51267241798, 51114924217,
  50962004206, 50808480219, 50654350659, 50499613877, 50344268168, 50188311906, 50031743272, 49874560389, 49716761319, 49558344263,
  49399307262, 49239647983, 49079364344, 48918454122, 48756914886, 48594744373, 48431939979, 48268499323, 48104419601, 47939698149,
  47774332150, 47608318681, 47441654742, 47274337207, 47106362820, 46937728231, 46768429971, 46598464448, 46427827951, 46256516599,
  46084526511, 45911853503, 45738493228, 45564441167, 45389692616, 45214242674, 45038086235, 44861217966, 44683632297, 44505323400,
  44326285237, 44146511382, 43965995082, 43784729229, 43602706322, 43419918430, 43236357145, 43052013527, 42866878067, 42680940536,
  42494189934, 42306614366, 42118200887, 41928935311, 41738801924, 41547783132, 41355858929, 41163005240, 40969763750, 40776132719,
  40582171986, 40387908797, 40193248731, 39998189985, 39802726470, 39606860611, 39410590549, 39213914404, 39016830275, 38819331855,
  38621421595, 38423097534, 38224357691, 38025200064, 37825618107, 37625605191, 37425168358, 37224314735, 37023023711, 36821288427,
  36619125430, 36416527829, 36213498163, 36010058121, 35806171928, 35601832440, 35397042149, 35191808482, 34986119234, 34779971975,
  34573364237, 34366293542, 34158757370, 33950758276, 33742293710, 33533355919, 33323942247, 33114055282, 32903692336, 32692861328,
  32481548877, 32269735995, 32057430622, 31844629873, 31631424442, 31417640025, 31203356905, 30988572067, 30773282456, 30557484973,
  30341176477, 30124353783, 29907013662, 29689146935, 29470756187, 29251838046, 29032389091, 28812405852, 28591884805, 28370816184,
  28149202559, 27927040244, 27704325510, 27481054544, 27257217021, 27032815496, 26807846000, 26582304473, 26356186804, 26129488812,
  25902206249, 25674334795, 25445863131, 25216793725, 24987122034, 24756843434, 24525953220, 24294446605, 24062406490, 23829901248,
  23596749535, 23362960957, 23128515229, 22893406845, 22657645587, 22421210359, 22184095362, 21946389706, 21707992192, 21468896632,
  21229096743, 20988586080, 20747358080, 20505406058, 20262740303, 20019336645, 19775187954, 19530286904, 19284644042, 19038233679,
  18791048015, 18543097749, 18294355933, 18044871749, 17794598328, 17543507403, 17291589957, 17038836702, 16785238128, 16530805333,
  16275507393, 16019334013, 15762274638, 15504318374, 15245476517, 14985715037, 14725022062, 14463385386, 14200826734, 13937316938,
  13672790595, 13407288234, 13140783362, 12873238842, 12604680511, 12335048185, 12064377263, 11792593323, 11519717539, 11245721090,
  10970583123, 10694287695, 10416810499, 10138126022, 9858215328, 9577054742, 9294619722, 9010886496, 8725822704, 8439424257,
  8151635768, 7862425346, 7571759367, 7279602025, 6985915048, 6690658570, 6393788944, 6095260642, 5795024213, 5493038084,
  5189230251, 4883538758, 4575896397, 4266229442, 3954456967, 3640490271, 3324230467, 3005571605, 2684382112, 2360520426,
  2033823678, 1704101258, 1371129214, 1034633736, 694279464, 349638770, 0]

private def c171_out : List Nat :=
[0, 289029435, 577462949, 865300528, 1152542159, 1439187828, 1725237522, 2010691227, 2295548929, 2579810615,
  2863476271, 3146545884, 3429019440, 3710896925, 3992178327, 4272863631, 4552952825, 4832445895, 5111342828, 5389643610,
  5667348228, 5944456669, 6220968920, 6496884968, 6772204799, 7046928401, 7321055760, 7594586864, 7867521699, 8139860253,
  8411602512, 8682748464, 8953298096, 9223251395, 9492608348, 9761368943, 10029533167, 10297101007, 10564072451, 10830447487,
  11096226101, 11361408282, 11625994017, 11889983294, 12153376100, 12416172424, 12678372253, 12939975575, 13200982378, 13461392650,
  13721206379, 13980423553, 14239044160, 14497068189, 14754495628, 15011326465, 15267560688, 15523198286, 15778239248, 16032683562,
  16286531217, 16539782202, 16792436505, 17044494115, 17295955021, 17546819212, 17797086677, 18046757405, 18295831385, 18544308607,
  18792189060, 19039472733, 19286159616, 19532249698, 19777742968, 20022639417, 20266939034, 20510641809, 20753747731, 20996256791,
  21238168978, 21479484283, 21720202696, 21960324206, 22199848804, 22438776481, 22677107226, 22914841031, 23151977885, 23388517779,
  23624460704, 23859806651, 24094555610, 24328707572, 24562262528, 24795220468, 25027581384, 25259345267, 25490512107, 25721081896,
  25951054625, 26180430285, 26409208868, 26637390365, 26864974767, 27091962065, 27318352251, 27544145316, 27769341251, 27993940048,
  28217941699, 28441346195, 28664153527, 28886363687, 29107976666, 29328992456, 29549411049, 29769232436, 29988456608, 30207083557,
  30425113274, 30642545751, 30859380979, 31075618950, 31291259654, 31506303083, 31720749229, 31934598082, 32147849634, 32360503876,
  32572560799, 32784020394, 32994882652, 33205147563, 33414815119, 33623885311, 33832358130, 34040233566, 34247511611, 34454192255,
  34660275489, 34865761303, 35070649688, 35274940635, 35478634135, 35681730178, 35884228754, 36086129855, 36287433470, 36488139591,
  36688248208, 36887759311, 37086672891, 37284988939, 37482707445, 37679828400, 37876351794, 38072277618, 38267605862, 38462336517,
  38656469574, 38850005024, 39042942857, 39235283064, 39427025636, 39618170563, 39808717837, 39998667449, 40188019389, 40376773649,
  40564930220, 40752489093, 40939450259, 41125813710, 41311579437, 41496747432, 41681317687, 41865290193, 42048664942, 42231441926,
  42413621137, 42595202567, 42776186208, 42956572053, 43136360095, 43315550325, 43494142737, 43672137324, 43849534078, 44026332993,
  44202534062, 44378137279, 44553142637, 44727550130, 44901359752, 45074571496, 45247185357, 45419201330, 45590619408, 45761439587,
  45931661861, 46101286226, 46270312676, 46438741207, 46606571815, 46773804495, 46940439243, 47106476056, 47271914929, 47436755859,
  47600998842, 47764643876, 47927690957, 48090140082, 48251991249, 48413244455, 48573899699, 48733956977, 48893416288, 49052277631,
  49210541003, 49368206404, 49525273832, 49681743286, 49837614765, 49992888269, 50147563797, 50301641349, 50455120924, 50608002523,
  50760286145, 50911971791, 51063059462, 51213549157, 51363440878, 51512734626, 51661430401, 51809528205, 51957028038, 52103929902,
  52250233799, 52395939730, 52541047697, 52685557701, 52829469744, 52972783829, 53115499957, 53257618129, 53399138348, 53540060616,
  53680384936, 53820111309, 53959239737, 54097770222, 54235702766, 54373037372, 54509774041, 54645912775, 54781453576, 54916396446,
  55050741386, 55184488398, 55317637483, 55450188642, 55582141877, 55713497188, 55844254576, 55974414041, 56103975584, 56232939204,
  56361304901, 56489072674, 56616242522, 56742814444, 56868788437, 56994164500, 57118942630, 57243122823, 57366705076, 57489689385,
  57612075745, 57733864150, 57855054595, 57975647072, 58095641574, 58215038093, 58333836620, 58452037144, 58569639655, 58686644142,
  58803050593, 58918858995, 59034069335, 59148681601, 59262695778, 59376111852, 59488929809, 59601149634, 59712771313, 59823794830,
  59934220170, 60044047319, 60153276261, 60261906980, 60369939462, 60477373692, 60584209654, 60690447334, 60796086717, 60901127789,
  61005570535, 61109414941, 61212660994, 61315308680, 61417357987, 61518808902, 61619661412, 61719915506, 61819571172, 61918628400,
  62017087179, 62114947500, 62212209353, 62308872729, 62404937620, 62500404019, 62595271918, 62689541311, 62783212193, 62876284558,
  62968758402, 63060633720, 63151910510, 63242588770, 63332668497, 63422149691, 63511032351, 63599316478, 63687002072, 63774089136,
  63860577672, 63946467684, 64031759175, 64116452151, 64200546617, 64284042579, 64366940044, 64449239021, 64530939517, 64612041542,
  64692545106, 64772450220, 64851756895, 64930465143, 65008574977, 65086086411, 65162999459, 65239314136, 65315030458, 65390148441,
  65464668102, 65538589459, 65611912530, 65684637334, 65756763890, 65828292219, 65899222341, 65969554278, 66039288051, 66108423683,
  66176961197, 66244900616, 66312241964, 66378985266, 66445130547, 66510677832, 66575627147, 66639978518, 66703731972, 66766887536,
  66829445237, 66891405103, 66952767162, 67013531441, 67073697969, 67133266775, 67192237886, 67250611332, 67308387141, 67365565342,
  67422145963, 67478129034, 67533514582, 67588302636, 67642493225, 67696086376, 67749082117, 67801480475, 67853281478, 67904485152,
  67955091524, 68005100619, 68054512463, 68103327080, 68151544494, 68199164729, 68246187807, 68292613749, 68338442577, 68383674310,
  68428308968, 68472346568, 68515787127, 68558630660, 68600877182, 68642526705, 68683579241, 68724034800, 68763893391, 68803155021,
  68841819694, 68879887414, 68917358183, 68954232000, 68990508862, 69026188765, 69061271701, 69095757662, 69129646635, 69162938606,
  69195633558, 69227731472, 69259232324, 69290136089, 69320442738, 69350152238, 69379264554, 69407779647, 69435697473, 69463017986,
  69489741134, 69515866863, 69541395112, 69566325817, 69590658909, 69614394313, 69637531949, 69660071733, 69682013573, 69703357371,
  69724103024, 69744250421, 69763799443, 69782749965, 69801101853, 69818854964, 69836009146, 69852564256, 69868520159, 69883876730,
  69898633853, 69912791425, 69926349351, 69939307544, 69951665923, 69963424417, 69974582962, 69985141500, 69995099982, 70004458364,
  70013216611, 70021374694, 70028932590, 70035890283, 70042247763, 70048005026, 70053162075, 70057718918, 70061675569, 70065032046,
  70067788375, 70069944586, 70071500714, 70072456801, 70072812893, 70072569041, 70071725300, 70070281730, 70068238396, 70065595366,
  70062352712, 70058510510, 70054068841, 70049027788, 70043387438, 70037147881, 70030309212, 70022871527, 70014834926, 70006199512,
  69996965392, 69987132674, 69976701468, 69965671887, 69954044049, 69941818071, 69928994073, 69915572177, 69901552505, 69886935182,
  69871720334, 69855908089, 69839498576, 69822491925, 69804888266, 69786687731, 69767890452, 69748496563, 69728506196, 69707919485,
  69686736564, 69664957567, 69642582627, 69619611878, 69596045453, 69571883484, 69547126104, 69521773443, 69495825632, 69469282799,
  69442145073, 69414412581, 69386085448, 69357163798, 69327647752, 69297537431, 69266832952, 69235534432, 69203641987, 69171155736,
  69138075796, 69104402281, 69070135301, 69035274963, 68999821369, 68963774619, 68927134808, 68889902030, 68852076375, 68813657928,
  68774646769, 68735042973, 68694846610, 68654057745, 68612676437, 68570702741, 68528136706, 68484978373, 68441227779, 68396884955,
  68351949924, 68306422703, 68260303303, 68213591729, 68166287980, 68118392046, 68069903910, 68020823547, 67971150923, 67920885997,
  67870028718, 67818579026, 67766536853, 67713902120, 67660674740, 67606854615, 67552441637, 67497435687, 67441836636, 67385644344,
  67328858659, 67271479418, 67213506445, 67154939550, 67095778533, 67036023179, 66975673259, 66914728531, 66853188738, 66791053607,
  66728322851, 66664996167, 66601073234, 66536553716, 66471437257, 66405723485, 66339412008, 66272502415, 66204994275, 66136887136,
  66068180525, 65998873946, 65928966880, 65858458783, 65787349086, 65715637193, 65643322480, 65570404296, 65496881958, 65422754753,
  65348021934, 65272682720, 65196736291, 65120181790, 65043018318, 64965244933, 64886860646, 64807864417, 64728255155, 64648031710,
  64567192869, 64485737351, 64403663801, 64320970779, 64237656752, 64153720079, 64069158989, 63983974875, 63898169113, 63811743061,
  63724698418, 63637037032, 63548760189, 63459869157, 63370365161, 63280249432, 63189523184, 63098187613, 63006243896, 62913693167,
  62820536566, 62726775218, 62632410227, 62537442680, 62441873619, 62345704042, 62248934982, 62151567507, 62053602558, 61955041032,
  61855883916, 61756132151, 61655786688, 61554848600, 61453318742, 61351197925, 61248486968, 61145186730, 61041297992, 60936821518,
  60831758052, 60726108319, 60619873025, 60513052888, 60405648605, 60297660826, 60189090179, 60079937306, 59970202828, 59859887408,
  59748991629, 59637515958, 59525460906, 59412826965, 59299615153, 59185825464, 59071458360, 58956514285, 58840993660, 58724896887,
  58608224347, 58490976401, 58373153387, 58254755588, 58135783302, 58016236804, 57896116347, 57775422164, 57654154465, 57532313401,
  57409899139, 57286911821, 57163351568, 57039218478, 56914512588, 56789233949, 56663382589, 56536958513, 56409961700, 56282392105,
  56154249660, 56025534271, 55896245779, 55766384039, 55635948882, 55504940112, 55373357506, 55241200816, 55108470279, 54975166530,
  54841289142, 54706837744, 54571811851, 54436210947, 54300034576, 54163282163, 54025953100, 53888047306, 53749564108, 53610502800,
  53470862644, 53330642869, 53189842669, 53048461204, 52906497700, 52763951245, 52620820892, 52477105655, 52332804617, 52187916715,
  52042440847, 51896375980, 51749720929, 51602474805, 51454636449, 51306204543, 51157177725, 51007554586, 50857333670, 50706513595,
  50555092805, 50403069693, 50250442600, 50097209814, 49943369698, 49788920425, 49633860110, 49478186808, 49321898712, 49164993855,
  49007469900, 48849324758, 48690556200, 48531161792, 48371139265, 48210486012, 48049199647, 47887277364, 47724716497, 47561514226,
  47397667627, 47233173699, 47068029317, 46902231224, 46735776073, 46568660396, 46400880604, 46232432988, 46063313673, 45893518781,
  45723044135, 45551885394, 45380038047, 45207497399, 45034258560, 44860316434, 44685665700, 44510300802, 44334215928, 44157405056,
  43979861778, 43801579362, 43622550722, 43442768382, 43262224436, 43080910507, 42898817687, 42715936502, 42532256763, 42347767513,
  42162456907, 41976312054, 41789318829, 41601461588, 41412722818, 41223082608, 41032517000, 40841565322, 40650225844, 40458496824,
  40266438102, 40074076924, 39881318869, 39688162134, 39494600630, 39300636782, 39106268731, 38911494597, 38716312479, 38520716070,
  38324707821, 38128285772, 37931447940, 37734192324, 37536512378, 37338401473, 37139866652, 36940915040, 36741526027, 36541692754,
  36341431769, 36140736179, 35939608524, 35738070494, 35536086313, 35333648837, 35130760557, 34927428902, 34723641666, 34519396419,
  34314690692, 34109522008, 33903887848, 33697790765, 33491228211, 33284192432, 33076680772, 32868695819, 32660234884, 32451305887,
  32241895447, 32031984576, 31821581214, 31610682477, 31399379057, 31187496651, 30975115542, 30762232716, 30548845116, 30334949645,
  30120543161, 29905622479, 29690184369, 29474219654, 29257730917, 29040714787, 28823167843, 28605086615, 28386467579, 28167300970,
  27947589356, 27727329052, 27506516329, 27285147375, 27063211863, 26840712349, 26617644864, 26394005349, 26169789691, 25944993710,
  25719613159, 25493643716, 25267074063, 25039906668, 24812136988, 24583760399, 24354772196, 24125167593, 23895029490, 23664426259,
  23433176557, 23201289990, 22968746274, 22735539902, 22501680655, 22267147439, 22031934454, 21796130810, 21559635307, 21322441759,
  21084543881, 20845935230, 20606609241, 20366559230, 20125795486, 19884293839, 19642047159, 19399048121, 19155307271, 18910798919,
  18665515266, 18419467011, 18172627206, 17925045033, 17676673623, 17427484709, 17177469275, 16926618031, 16674921468, 16422390684,
  16168994755, 15914723386, 15659566022, 15403511769, 15146571923, 14888712454, 14629921490, 14370186826, 14109530186, 13847922401,
  13585298070, 13321697721, 13057094860, 12791452352, 12524796032, 12257065717, 11988296806, 11718414877, 11447441104, 11175346666,
  10902110710, 10627717294, 10352142110, 10075359645, 9797350963, 9518092389, 9237559380, 8955728165, 8672566385, 8388069950,
  8102183472, 7814875061, 7526111093, 7235855762, 6944070796, 6650716330, 6355748716, 6059122426, 5760788008, 5460703890,
  5158798069, 4855008587, 4549268237, 4241503293, 3931632829, 3619568144, 3305210352, 2988453501, 2669166019, 2347206345,
  2022411608, 1694591200, 1363521167, 1028927701, 690475441, 347736759, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 966 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 836 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117965985 118880450 1000000 tailC_130_1024 836 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 765192619173 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    765192619173 * 914465 ^ 300 ≤ 2 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 966, (runPrimalTours 966 130 1024 300 (gsInitList180 966)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 966) (b := 130) (epsP := 1024) (s_sub_b := 836) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117965985) (bp := 118880450) (p := 914465) (q := 1000000)
    (D := 1000000000) (A := 765192619173) (B := 2) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 966 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 796) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 966 170 44000 6 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 796) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 966 170 44000 20 u130 = c170_out := by
  have ha0 : runPrimalTours 966 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 966 170 44000 20 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 966 170 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 966 170 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 966 170 44000 6) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 966 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 795) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 966 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 966 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 287632590 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 966 W14_D_FIN W14_EPS_172 (runCone 966 w14OuterCone c171_out) = 287632590 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 287632590 D24 (52823121 * 52823121) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 966 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 966 966 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 966 966 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 966, (gsSchedUQ24_180 966 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 966 w14OuterStages = (runPrimalTours 966 171 W14_EPS_172 7 (runPrimalTours 966 170 W14_EPS_172 20 (runPrimalTours 966 130 W14_EPS_PRE 300 (gsInitList180 966)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 966 w14OuterStages = (runPrimalTours 966 171 44000 7 (runPrimalTours 966 170 44000 20 (runPrimalTours 966 130 1024 300 (gsInitList180 966)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 966, (runPrimalTours 966 170 44000 20 (runPrimalTours 966 130 1024 300 (gsInitList180 966))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 966 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 966) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 966) (le_refl 966)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 966) (le_refl 966)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 287632590 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 966 W14_D_FIN W14_EPS_172
            (runCone 966 w14OuterCone (gsSchedUQ24_180 966 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 966 W14_D_FIN W14_EPS_172 (runCone 966 w14OuterCone c171_out) := hmono_n
      _ = 287632590 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((287632590 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((52823121 * 52823121 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
