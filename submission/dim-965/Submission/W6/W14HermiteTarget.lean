import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 965` Hermite Multiplier (`gamma = 52349498 / 10000 = 5234.949800`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x20 -> 171x7` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `287330377` (`gamma_exact = 5234.949764 <= 5234.949800`).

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
def W14_GAMMA_NUM : Nat := 52349498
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
[0, 2434956032, 4864860288, 7289712768, 9709513472, 12124262400, 14533959552, 16938604928, 19338198528, 21732740352,
  24122230400, 26506668672, 28886055168, 31260389888, 33629672832, 35993904000, 38353083392, 40707211008, 43056286848, 45400310912,
  47739283200, 50073203712, 52402072448, 54725889408, 57044654592, 59358368000, 61667029632, 63970639488, 66269197568, 68562703872,
  70851158400, 73134561152, 75412912128, 77686211328, 79954458752, 82217654400, 84475798272, 86728890368, 88976930688, 91219919232,
  93457856000, 95690740992, 97918574208, 100141355648, 102359085312, 104571763200, 106779389312, 108981963648, 111179486208, 113371956992,
  115559376000, 117741743232, 119919058688, 122091322368, 124258534272, 126420694400, 128577802752, 130729859328, 132876864128, 135018817152,
  137155718400, 139287567872, 141414365568, 143536111488, 145652805632, 147764448000, 149871038592, 151972577408, 154069064448, 156160499712,
  158246883200, 160328214912, 162404494848, 164475723008, 166541899392, 168603024000, 170659096832, 172710117888, 174756087168, 176797004672,
  178832870400, 180863684352, 182889446528, 184910156928, 186925815552, 188936422400, 190941977472, 192942480768, 194937932288, 196928332032,
  198913680000, 200893976192, 202869220608, 204839413248, 206804554112, 208764643200, 210719680512, 212669666048, 214614599808, 216554481792,
  218489312000, 220419090432, 222343817088, 224263491968, 226178115072, 228087686400, 229992205952, 231891673728, 233786089728, 235675453952,
  237559766400, 239439027072, 241313235968, 243182393088, 245046498432, 246905552000, 248759553792, 250608503808, 252452402048, 254291248512,
  256125043200, 257953786112, 259777477248, 261596116608, 263409704192, 265218240000, 267021724032, 268820156288, 270613536768, 272401865472,
  274185142400, 275963367552, 277736540928, 279504662528, 281267732352, 283025750400, 284778716672, 286526631168, 288269493888, 290007304832,
  291740064000, 293467771392, 295190427008, 296908030848, 298620582912, 300328083200, 302030531712, 303727928448, 305420273408, 307107566592,
  308789808000, 310466997632, 312139135488, 313806221568, 315468255872, 317125238400, 318777169152, 320424048128, 322065875328, 323702650752,
  325334374400, 326961046272, 328582666368, 330199234688, 331810751232, 333417216000, 335018628992, 336614990208, 338206299648, 339792557312,
  341373763200, 342949917312, 344521019648, 346087070208, 347648068992, 349204016000, 350754911232, 352300754688, 353841546368, 355377286272,
  356907974400, 358433610752, 359954195328, 361469728128, 362980209152, 364485638400, 365986015872, 367481341568, 368971615488, 370456837632,
  371937008000, 373412126592, 374882193408, 376347208448, 377807171712, 379262083200, 380711942912, 382156750848, 383596507008, 385031211392,
  386460864000, 387885464832, 389305013888, 390719511168, 392128956672, 393533350400, 394932692352, 396326982528, 397716220928, 399100407552,
  400479542400, 401853625472, 403222656768, 404586636288, 405945564032, 407299440000, 408648264192, 409992036608, 411330757248, 412664426112,
  413993043200, 415316608512, 416635122048, 417948583808, 419256993792, 420560352000, 421858658432, 423151913088, 424440115968, 425723267072,
  427001366400, 428274413952, 429542409728, 430805353728, 432063245952, 433316086400, 434563875072, 435806611968, 437044297088, 438276930432,
  439504512000, 440727041792, 441944519808, 443156946048, 444364320512, 445566643200, 446763914112, 447956133248, 449143300608, 450325416192,
  451502480000, 452674492032, 453841452288, 455003360768, 456160217472, 457312022400, 458458775552, 459600476928, 460737126528, 461868724352,
  462995270400, 464116764672, 465233207168, 466344597888, 467450936832, 468552224000, 469648459392, 470739643008, 471825774848, 472906854912,
  473982883200, 475053859712, 476119784448, 477180657408, 478236478592, 479287248000, 480332965632, 481373631488, 482409245568, 483439807872,
  484465318400, 485485777152, 486501184128, 487511539328, 488516842752, 489517094400, 490512294272, 491502442368, 492487538688, 493467583232,
  494442576000, 495412516992, 496377406208, 497337243648, 498292029312, 499241763200, 500186445312, 501126075648, 502060654208, 502990180992,
  503914656000, 504834079232, 505748450688, 506657770368, 507562038272, 508461254400, 509355418752, 510244531328, 511128592128, 512007601152,
  512881558400, 513750463872, 514614317568, 515473119488, 516326869632, 517175568000, 518019214592, 518857809408, 519691352448, 520519843712,
  521343283200, 522161670912, 522975006848, 523783291008, 524586523392, 525384704000, 526177832832, 526965909888, 527748935168, 528526908672,
  529299830400, 530067700352, 530830518528, 531588284928, 532340999552, 533088662400, 533831273472, 534568832768, 535301340288, 536028796032,
  536751200000, 537468552192, 538180852608, 538888101248, 539590298112, 540287443200, 540979536512, 541666578048, 542348567808, 543025505792,
  543697392000, 544364226432, 545026009088, 545682739968, 546334419072, 546981046400, 547622621952, 548259145728, 548890617728, 549517037952,
  550138406400, 550754723072, 551365987968, 551972201088, 552573362432, 553169472000, 553760529792, 554346535808, 554927490048, 555503392512,
  556074243200, 556640042112, 557200789248, 557756484608, 558307128192, 558852720000, 559393260032, 559928748288, 560459184768, 560984569472,
  561504902400, 562020183552, 562530412928, 563035590528, 563535716352, 564030790400, 564520812672, 565005783168, 565485701888, 565960568832,
  566430384000, 566895147392, 567354859008, 567809518848, 568259126912, 568703683200, 569143187712, 569577640448, 570007041408, 570431390592,
  570850688000, 571264933632, 571674127488, 572078269568, 572477359872, 572871398400, 573260385152, 573644320128, 574023203328, 574397034752,
  574765814400, 575129542272, 575488218368, 575841842688, 576190415232, 576533936000, 576872404992, 577205822208, 577534187648, 577857501312,
  578175763200, 578488973312, 578797131648, 579100238208, 579398292992, 579691296000, 579979247232, 580262146688, 580539994368, 580812790272,
  581080534400, 581343226752, 581600867328, 581853456128, 582100993152, 582343478400, 582580911872, 582813293568, 583040623488, 583262901632,
  583480128000, 583692302592, 583899425408, 584101496448, 584298515712, 584490483200, 584677398912, 584859262848, 585036075008, 585207835392,
  585374544000, 585536200832, 585692805888, 585844359168, 585990860672, 586132310400, 586268708352, 586400054528, 586526348928, 586647591552,
  586763782400, 586874921472, 586981008768, 587082044288, 587178028032, 587268960000, 587354840192, 587435668608, 587511445248, 587582170112,
  587647843200, 587708464512, 587764034048, 587814551808, 587860017792, 587900432000, 587935794432, 587966105088, 587991363968, 588011571072,
  588026726400, 588036829952, 588041881728, 588041881728, 588036829952, 588026726400, 588011571072, 587991363968, 587966105088, 587935794432,
  587900432000, 587860017792, 587814551808, 587764034048, 587708464512, 587647843200, 587582170112, 587511445248, 587435668608, 587354840192,
  587268960000, 587178028032, 587082044288, 586981008768, 586874921472, 586763782400, 586647591552, 586526348928, 586400054528, 586268708352,
  586132310400, 585990860672, 585844359168, 585692805888, 585536200832, 585374544000, 585207835392, 585036075008, 584859262848, 584677398912,
  584490483200, 584298515712, 584101496448, 583899425408, 583692302592, 583480128000, 583262901632, 583040623488, 582813293568, 582580911872,
  582343478400, 582100993152, 581853456128, 581600867328, 581343226752, 581080534400, 580812790272, 580539994368, 580262146688, 579979247232,
  579691296000, 579398292992, 579100238208, 578797131648, 578488973312, 578175763200, 577857501312, 577534187648, 577205822208, 576872404992,
  576533936000, 576190415232, 575841842688, 575488218368, 575129542272, 574765814400, 574397034752, 574023203328, 573644320128, 573260385152,
  572871398400, 572477359872, 572078269568, 571674127488, 571264933632, 570850688000, 570431390592, 570007041408, 569577640448, 569143187712,
  568703683200, 568259126912, 567809518848, 567354859008, 566895147392, 566430384000, 565960568832, 565485701888, 565005783168, 564520812672,
  564030790400, 563535716352, 563035590528, 562530412928, 562020183552, 561504902400, 560984569472, 560459184768, 559928748288, 559393260032,
  558852720000, 558307128192, 557756484608, 557200789248, 556640042112, 556074243200, 555503392512, 554927490048, 554346535808, 553760529792,
  553169472000, 552573362432, 551972201088, 551365987968, 550754723072, 550138406400, 549517037952, 548890617728, 548259145728, 547622621952,
  546981046400, 546334419072, 545682739968, 545026009088, 544364226432, 543697392000, 543025505792, 542348567808, 541666578048, 540979536512,
  540287443200, 539590298112, 538888101248, 538180852608, 537468552192, 536751200000, 536028796032, 535301340288, 534568832768, 533831273472,
  533088662400, 532340999552, 531588284928, 530830518528, 530067700352, 529299830400, 528526908672, 527748935168, 526965909888, 526177832832,
  525384704000, 524586523392, 523783291008, 522975006848, 522161670912, 521343283200, 520519843712, 519691352448, 518857809408, 518019214592,
  517175568000, 516326869632, 515473119488, 514614317568, 513750463872, 512881558400, 512007601152, 511128592128, 510244531328, 509355418752,
  508461254400, 507562038272, 506657770368, 505748450688, 504834079232, 503914656000, 502990180992, 502060654208, 501126075648, 500186445312,
  499241763200, 498292029312, 497337243648, 496377406208, 495412516992, 494442576000, 493467583232, 492487538688, 491502442368, 490512294272,
  489517094400, 488516842752, 487511539328, 486501184128, 485485777152, 484465318400, 483439807872, 482409245568, 481373631488, 480332965632,
  479287248000, 478236478592, 477180657408, 476119784448, 475053859712, 473982883200, 472906854912, 471825774848, 470739643008, 469648459392,
  468552224000, 467450936832, 466344597888, 465233207168, 464116764672, 462995270400, 461868724352, 460737126528, 459600476928, 458458775552,
  457312022400, 456160217472, 455003360768, 453841452288, 452674492032, 451502480000, 450325416192, 449143300608, 447956133248, 446763914112,
  445566643200, 444364320512, 443156946048, 441944519808, 440727041792, 439504512000, 438276930432, 437044297088, 435806611968, 434563875072,
  433316086400, 432063245952, 430805353728, 429542409728, 428274413952, 427001366400, 425723267072, 424440115968, 423151913088, 421858658432,
  420560352000, 419256993792, 417948583808, 416635122048, 415316608512, 413993043200, 412664426112, 411330757248, 409992036608, 408648264192,
  407299440000, 405945564032, 404586636288, 403222656768, 401853625472, 400479542400, 399100407552, 397716220928, 396326982528, 394932692352,
  393533350400, 392128956672, 390719511168, 389305013888, 387885464832, 386460864000, 385031211392, 383596507008, 382156750848, 380711942912,
  379262083200, 377807171712, 376347208448, 374882193408, 373412126592, 371937008000, 370456837632, 368971615488, 367481341568, 365986015872,
  364485638400, 362980209152, 361469728128, 359954195328, 358433610752, 356907974400, 355377286272, 353841546368, 352300754688, 350754911232,
  349204016000, 347648068992, 346087070208, 344521019648, 342949917312, 341373763200, 339792557312, 338206299648, 336614990208, 335018628992,
  333417216000, 331810751232, 330199234688, 328582666368, 326961046272, 325334374400, 323702650752, 322065875328, 320424048128, 318777169152,
  317125238400, 315468255872, 313806221568, 312139135488, 310466997632, 308789808000, 307107566592, 305420273408, 303727928448, 302030531712,
  300328083200, 298620582912, 296908030848, 295190427008, 293467771392, 291740064000, 290007304832, 288269493888, 286526631168, 284778716672,
  283025750400, 281267732352, 279504662528, 277736540928, 275963367552, 274185142400, 272401865472, 270613536768, 268820156288, 267021724032,
  265218240000, 263409704192, 261596116608, 259777477248, 257953786112, 256125043200, 254291248512, 252452402048, 250608503808, 248759553792,
  246905552000, 245046498432, 243182393088, 241313235968, 239439027072, 237559766400, 235675453952, 233786089728, 231891673728, 229992205952,
  228087686400, 226178115072, 224263491968, 222343817088, 220419090432, 218489312000, 216554481792, 214614599808, 212669666048, 210719680512,
  208764643200, 206804554112, 204839413248, 202869220608, 200893976192, 198913680000, 196928332032, 194937932288, 192942480768, 190941977472,
  188936422400, 186925815552, 184910156928, 182889446528, 180863684352, 178832870400, 176797004672, 174756087168, 172710117888, 170659096832,
  168603024000, 166541899392, 164475723008, 162404494848, 160328214912, 158246883200, 156160499712, 154069064448, 151972577408, 149871038592,
  147764448000, 145652805632, 143536111488, 141414365568, 139287567872, 137155718400, 135018817152, 132876864128, 130729859328, 128577802752,
  126420694400, 124258534272, 122091322368, 119919058688, 117741743232, 115559376000, 113371956992, 111179486208, 108981963648, 106779389312,
  104571763200, 102359085312, 100141355648, 97918574208, 95690740992, 93457856000, 91219919232, 88976930688, 86728890368, 84475798272,
  82217654400, 79954458752, 77686211328, 75412912128, 73134561152, 70851158400, 68562703872, 66269197568, 63970639488, 61667029632,
  59358368000, 57044654592, 54725889408, 52402072448, 50073203712, 47739283200, 45400310912, 43056286848, 40707211008, 38353083392,
  35993904000, 33629672832, 31260389888, 28886055168, 26506668672, 24122230400, 21732740352, 19338198528, 16938604928, 14533959552,
  12124262400, 9709513472, 7289712768, 4864860288, 2434956032, 0]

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
[0, 347392703, 694065902, 1040019596, 1385253785, 1729768469, 2073563648, 2416639322, 2758995491, 3100632155,
  3441549314, 3781746968, 4121225117, 4459983761, 4798022900, 5135342534, 5471942663, 5807823287, 6142984406, 6477426020,
  6811148129, 7144150733, 7476433832, 7807997426, 8138841515, 8468966099, 8798371178, 9127056752, 9455022820, 9782269383,
  10108796441, 10434603994, 10759692042, 11084060584, 11407709621, 11730639153, 12052849180, 12374339701, 12695110717, 13015162228,
  13334494233, 13653106733, 13970999727, 14288173216, 14604627200, 14920361678, 15235376651, 15549672118, 15863248080, 16176104536,
  16488241487, 16799658932, 17110356872, 17420335306, 17729594235, 18038133658, 18345953576, 18653053988, 18959434895, 19265096296,
  19570038192, 19874260582, 20177763467, 20480546846, 20782610720, 21083955089, 21384579952, 21684485310, 21983671162, 22282137509,
  22579884351, 22876911687, 23173219518, 23468807844, 23763676665, 24057825981, 24351255792, 24643966097, 24935956897, 25227228192,
  25517779982, 25807612268, 26096725049, 26385118325, 26672792096, 26959746362, 27245981124, 27531496381, 27816292133, 28100368381,
  28383725124, 28666362363, 28948280097, 29229478327, 29509957052, 29789716273, 30068755990, 30347076203, 30624676911, 30901558115,
  31177719815, 31453162011, 31727884703, 32001887890, 32275171573, 32547735752, 32819580427, 33090705598, 33361111265, 33630797428,
  33899764087, 34168011242, 34435538893, 34702347040, 34968435683, 35233804821, 35498454455, 35762384585, 36025595211, 36288086333,
  36549857950, 36810910063, 37071242671, 37330855775, 37589749374, 37847923469, 38105378059, 38362113144, 38618128725, 38873424801,
  39128001372, 39381858438, 39634995999, 39887414054, 40139112604, 40390091649, 40640351188, 40889891222, 41138711750, 41386812772,
  41634194288, 41880856298, 42126798802, 42372021800, 42616525292, 42860309278, 43103373757, 43345718730, 43587344196, 43828250155,
  44068436607, 44307903553, 44546650992, 44784678924, 45021987348, 45258576265, 45494445675, 45729595578, 45964025973, 46197736861,
  46430728241, 46663000114, 46894552479, 47125385337, 47355498687, 47584892530, 47813566865, 48041521693, 48268757013, 48495272826,
  48721069132, 48946145930, 49170503221, 49394141005, 49617059282, 49839258052, 50060737315, 50281497071, 50501537320, 50720858063,
  50939459300, 51157341030, 51374503254, 51590945973, 51806669186, 52021672894, 52235957096, 52449521793, 52662366986, 52874492674,
  53085898858, 53296585538, 53506552714, 53715800386, 53924328555, 54132137221, 54339226385, 54545596046, 54751246205, 54956176862,
  55160388017, 55363879671, 55566651824, 55768704476, 55970037627, 56170651278, 56370545428, 56569720078, 56768175228, 56965910879,
  57162927030, 57359223682, 57554800834, 57749658487, 57943796641, 58137215296, 58329914452, 58521894108, 58713154265, 58903694923,
  59093516082, 59282617742, 59470999903, 59658662564, 59845605725, 60031829387, 60217333549, 60402118210, 60586183371, 60769529031,
  60952155190, 61134061848, 61315249004, 61495716658, 61675464810, 61854493459, 62032802605, 62210392247, 62387262385, 62563413019,
  62738844148, 62913555771, 63087547888, 63260820498, 63433373601, 63605207197, 63776321285, 63946715864, 64116390934, 64285346494,
  64453582543, 64621099081, 64787896108, 64953973623, 65119331625, 65283970114, 65447889090, 65611088551, 65773568498, 65935328930,
  66096369846, 66256691246, 66416293130, 66575175497, 66733338347, 66890781680, 67047505495, 67203509792, 67358794570, 67513359830,
  67667205571, 67820331794, 67972738498, 68124425683, 68275393349, 68425641497, 68575170126, 68723979236, 68872068828, 69019438902,
  69166089458, 69312020497, 69457232019, 69601724025, 69745496515, 69888549489, 70030882949, 70172496895, 70313391327, 70453566247,
  70593021655, 70731757553, 70869773941, 71007070821, 71143648193, 71279506059, 71414644419, 71549063275, 71682762629, 71815742481,
  71948002833, 72079543687, 72210365043, 72340466904, 72469849270, 72598512144, 72726455527, 72853679420, 72980183825, 73105968743,
  73231034176, 73355380126, 73479006594, 73601913581, 73724101089, 73845569120, 73966317674, 74086346753, 74205656358, 74324246491,
  74442117152, 74559268342, 74675700062, 74791412313, 74906405095, 75020678409, 75134232254, 75247066631, 75359181540, 75470576980,
  75581252951, 75691209453, 75800446484, 75908964044, 76016762132, 76123840746, 76230199885, 76335839547, 76440759730, 76544960433,
  76648441654, 76751203390, 76853245639, 76954568399, 77055171667, 77155055440, 77254219716, 77352664492, 77450389765, 77547395532,
  77643681790, 77739248535, 77834095765, 77928223476, 78021631665, 78114320329, 78206289464, 78297539067, 78388069135, 78477879664,
  78566970652, 78655342095, 78742993990, 78829926334, 78916139124, 79001632357, 79086406031, 79170460142, 79253794688, 79336409667,
  79418305076, 79499480914, 79579937178, 79659673867, 79738690979, 79816988512, 79894566465, 79971424838, 80047563629, 80122982838,
  80197682465, 80271662509, 80344922971, 80417463851, 80489285150, 80560386868, 80630769007, 80700431569, 80769374554, 80837597965,
  80905101805, 80971886075, 81037950779, 81103295920, 81167921501, 81231827526, 81295013998, 81357480922, 81419228303, 81480256145,
  81540564453, 81600153233, 81659022490, 81717172230, 81774602458, 81831313182, 81887304407, 81942576141, 81997128390, 82050961162,
  82104074463, 82156468301, 82208142684, 82259097619, 82309333115, 82358849179, 82407645819, 82455723043, 82503080860, 82549719277,
  82595638302, 82640837944, 82685318210, 82729079109, 82772120648, 82814442834, 82856045675, 82896929179, 82937093352, 82976538200,
  83015263730, 83053269948, 83090556859, 83127124468, 83162972779, 83198101796, 83232511522, 83266201960, 83299173112, 83331424978,
  83362957558, 83393770851, 83423864855, 83453239567, 83481894982, 83509831095, 83537047898, 83563545383, 83589323540, 83614382356,
  83638721818, 83662341911, 83685242618, 83707423922, 83728885804, 83749628245, 83769651225, 83788954722, 83807538715, 83825403183,
  83842548103, 83858973452, 83874679209, 83889665350, 83903931854, 83917478698, 83930305860, 83942413319, 83953801054, 83964469044,
  83974417269, 83983645710, 83992154348, 83999943165, 84007012144, 84013361270, 84018990527, 84023899901, 84028089380, 84031558951,
  84034308604, 84036338329, 84037648118, 84038237964, 84038107861, 84037257805, 84035687793, 84033397823, 84030387895, 84026658010,
  84022208170, 84017038379, 84011148644, 84004538971, 83997209369, 83989159848, 83980390419, 83970901096, 83960691894, 83949762828,
  83938113917, 83925745179, 83912656635, 83898848307, 83884320218, 83869072393, 83853104857, 83836417638, 83819010763, 83800884263,
  83782038167, 83762472508, 83742187318, 83721182630, 83699458479, 83677014901, 83653851931, 83629969606, 83605367964, 83580047043,
  83554006881, 83527247518, 83499768993, 83471571345, 83442654614, 83413018841, 83382664065, 83351590326, 83319797663, 83287286116,
  83254055724, 83220106525, 83185438557, 83150051857, 83113946462, 83077122406, 83039579724, 83001318449, 82962338612, 82922640243,
  82882223370, 82841088020, 82799234218, 82756661986, 82713371344, 82669362310, 82624634898, 82579189122, 82533024990, 82486142508,
  82438541679, 82390222501, 82341184970, 82291429077, 82240954809, 82189762147, 82137851070, 82085221549, 82031873551, 81977807038,
  81923021964, 81867518279, 81811295925, 81754354837, 81696694943, 81638316163, 81579218408, 81519401582, 81458865578, 81397610280,
  81335635562, 81272941287, 81209527306, 81145393457, 81080539566, 81014965445, 80948670889, 80881655678, 80813919573, 80745462355,
  80676283821, 80606383787, 80535762084, 80464418560, 80392353078, 80319565522, 80246055787, 80171823782, 80096869431, 80021192672,
  79944793456, 79867671748, 79789827526, 79711260780, 79631971512, 79551959735, 79471225475, 79389768767, 79307589659, 79224688207,
  79141064477, 79056718545, 78971650497, 78885860426, 78799348434, 78712114631, 78624159134, 78535482068, 78446083565, 78355963764,
  78265122808, 78173560849, 78081278042, 77988274549, 77894550534, 77800106168, 77704941626, 77609057085, 77512452727, 77415128741,
  77317085330, 77218322696, 77118841045, 77018640582, 76917721513, 76816084044, 76713728382, 76610654731, 76506863301, 76402354300,
  76297127934, 76191184406, 76084523917, 75977146665, 75869052845, 75760242648, 75650716261, 75540473867, 75429515644, 75317841766,
  75205452401, 75092347711, 74978527852, 74863992975, 74748743224, 74632778740, 74516099653, 74398706086, 74280598152, 74161775955,
  74042239591, 73921989145, 73801024690, 73679346290, 73556953996, 73433847849, 73310027875, 73185494090, 73060246493, 72934285073,
  72807609805, 72680220645, 72552117536, 72423300404, 72293769156, 72163523685, 72032563862, 71900889543, 71768500561, 71635396730,
  71501577843, 71367043671, 71231793963, 71095828443, 70959146811, 70821748741, 70683633881, 70544801852, 70405252245, 70264984622,
  70123998516, 69982293426, 69839868819, 69696724125, 69552858737, 69408272012, 69262963264, 69116931767, 68970176750, 68822697395,
  68674492837, 68525562159, 68375904390, 68225518502, 68074403406, 67922557947, 67769980904, 67616670980, 67462626801, 67307846908,
  67152329749, 66996073673, 66839076920, 66681337607, 66522853718, 66363623083, 66203643358, 66042911989, 65881431098, 65719202853,
  65556229302, 65392512332, 65228053875, 65062855827, 64896920767, 64730249913, 64562845092, 64394708093, 64225840668, 64056244532,
  63885921363, 63714872800, 63543100446, 63370605821, 63197390452, 63023455830, 62848803408, 62673434600, 62497350783, 62320553247,
  62143043294, 61964822186, 61785891148, 61606251365, 61425903933, 61244849962, 61063090520, 60880626637, 60697459303, 60513589469,
  60329018045, 60143745902, 59957773816, 59771102577, 59583732934, 59395665594, 59206901223, 59017440445, 58827284517, 58636435212,
  58444892894, 58252657999, 58059730804, 57866111540, 57671800514, 57476797866, 57281103691, 57084718769, 56887643096, 56689876620,
  56491419241, 56292270811, 56092431132, 55891899956, 55690677117, 55488762264, 55286154993, 55082854848, 54878861458, 54674174256,
  54468792620, 54262716016, 54055943706, 53848475336, 53640310194, 53431447357, 53221885839, 53011624592, 52800662500, 52588998544,
  52376631473, 52163559968, 51949782638, 51735298020, 51520104748, 51304201205, 51087585697, 50870256447, 50652211861, 50433450131,
  50213968961, 49993766385, 49772840248, 49551188126, 49328807812, 49105696655, 48881852295, 48657271819, 48431952498, 48205891405,
  47979085473, 47751531538, 47523226272, 47294166178, 47064347640, 46833766887, 46602419991, 46370302869, 46137411223, 45903740755,
  45669286776, 45434044388, 45198008473, 44961173676, 44723534390, 44485084746, 44245818584, 44005729442, 43764810529, 43523054787,
  43280454659, 43037002172, 42792688898, 42547505908, 42301443721, 42054492249, 41806640724, 41557877647, 41308190602, 41057566181,
  40805989834, 40553445665, 40299916187, 40045381959, 39789821136, 39533208809, 39275515280, 39017346103, 38758709200, 38499591192,
  38239973094, 37979862849, 37719257575, 37458247968, 37196659727, 36934573139, 36671985191, 36408892831, 36145292963, 35881182450,
  35616558109, 35351416715, 35085749092, 34819557828, 34552839554, 34285590854, 34017808260, 33749488252, 33480621069, 33211209283,
  32941249212, 32670737132, 32399669233, 32128035194, 31855837574, 31583072409, 31309735643, 31035823168, 30761330809, 30486254323,
  30210589393, 29934324705, 29657462733, 29379998938, 29101928701, 28823247322, 28543950020, 28264119701, 27983824743, 27702883808,
  27421306508, 27139072564, 26856176475, 26572628029, 26288406138, 26003505009, 25718013758, 25431831193, 25144951133, 24857367302,
  24569073262, 24280062458, 23990328212, 23699880822, 23408696126, 23116767002, 22824086134, 22530664076, 22236475149, 21941511563,
  21645784026, 21349265600, 21052005477, 20753956799, 20455091311, 20155400007, 19854873609, 19553502621, 19251298153, 18948229294,
  18644285762, 18339457017, 18033732178, 17727122557, 17419594139, 17111135069, 16801733158, 16491410148, 16180136889, 15867847998,
  15554584023, 15240318492, 14925014290, 14608697276, 14291307290, 13972879756, 13653340279, 13332710059, 13010960305, 12688070195,
  12364023818, 12038796901, 11712363967, 11384706118, 11055799720, 10725620274, 10394144055, 10061338752, 9727200329, 9391673455,
  9054726301, 8716325308, 8376434743, 8035016412, 7692030534, 7347433554, 7001180047, 6653220674, 6303513989, 5951988128,
  5598581292, 5243226454, 4885850091, 4526371514, 4164702297, 3800743880, 3434390701, 3065511667, 2693965812, 2319591033,
  1942197746, 1561563429, 1177416422, 789424946, 397168536, 0]

private def eVec130 : List Nat :=
[0, 4024338, 8044912, 12061684, 16074613, 20083659, 24088784, 28089946, 32087107, 36080227,
  40069268, 44054188, 48034951, 52011515, 55983843, 59951895, 63915632, 67875016, 71830008, 75780570,
  79726662, 83668246, 87605284, 91537738, 95465569, 99388740, 103307212, 107220947, 111129908, 115034056,
  118933355, 122827766, 126717251, 130601775, 134481298, 138355785, 142225197, 146089497, 149948650, 153802617,
  157651362, 161494849, 165333040, 169165899, 172993391, 176815477, 180632123, 184443291, 188248946, 192049053,
  195843574, 199632475, 203415719, 207193271, 210965095, 214731156, 218491420, 222245849, 225994410, 229737067,
  233473786, 237204531, 240929268, 244647962, 248360579, 252067084, 255767443, 259461621, 263149585, 266831300,
  270506732, 274175848, 277838614, 281494996, 285144960, 288788474, 292425503, 296056014, 299679975, 303297353,
  306908113, 310512224, 314109653, 317700366, 321284333, 324861519, 328431893, 331995422, 335552075, 339101819,
  342644623, 346180454, 349709281, 353231073, 356745797, 360253422, 363753918, 367247252, 370733394, 374212313,
  377683978, 381148358, 384605423, 388055141, 391497484, 394932419, 398359917, 401779948, 405192483, 408597490,
  411994940, 415384804, 418767051, 422141653, 425508580, 428867803, 432219293, 435563021, 438898957, 442227073,
  445547341, 448859731, 452164216, 455460766, 458749354, 462029952, 465302531, 468567063, 471823522, 475071878,
  478312105, 481544176, 484768062, 487983736, 491191172, 494390342, 497581220, 500763779, 503937991, 507103831,
  510261273, 513410289, 516550853, 519682941, 522806524, 525921579, 529028078, 532125997, 535215309, 538295990,
  541368015, 544431357, 547485992, 550531895, 553569042, 556597407, 559616966, 562627695, 565629569, 568622564,
  571606656, 574581821, 577548035, 580505275, 583453516, 586392736, 589322910, 592244016, 595156030, 598058930,
  600952692, 603837294, 606712714, 609578927, 612435913, 615283649, 618122112, 620951281, 623771133, 626581648,
  629382802, 632174575, 634956945, 637729891, 640493391, 643247425, 645991971, 648727009, 651452517, 654168476,
  656874865, 659571663, 662258850, 664936407, 667604312, 670262547, 672911091, 675549925, 678179030, 680798385,
  683407972, 686007772, 688597765, 691177932, 693748256, 696308717, 698859297, 701399977, 703930739, 706451565,
  708962437, 711463337, 713954247, 716435150, 718906028, 721366864, 723817640, 726258339, 728688945, 731109439,
  733519807, 735920030, 738310092, 740689978, 743059670, 745419153, 747768410, 750107426, 752436184, 754754670,
  757062867, 759360760, 761648335, 763925575, 766192466, 768448993, 770695141, 772930895, 775156241, 777371165,
  779575652, 781769688, 783953259, 786126351, 788288950, 790441044, 792582617, 794713658, 796834152, 798944086,
  801043448, 803132224, 805210402, 807277969, 809334913, 811381221, 813416881, 815441881, 817456209, 819459853,
  821452801, 823435041, 825406563, 827367355, 829317405, 831256702, 833185236, 835102995, 837009969, 838906147,
  840791519, 842666074, 844529802, 846382693, 848224738, 850055925, 851876246, 853685691, 855484250, 857271914,
  859048674, 860814520, 862569445, 864313438, 866046492, 867768597, 869479745, 871179928, 872869137, 874547365,
  876214604, 877870846, 879516082, 881150306, 882773510, 884385686, 885986828, 887576929, 889155981, 890723977,
  892280912, 893826777, 895361568, 896885277, 898397899, 899899427, 901389855, 902869178, 904337390, 905794485,
  907240458, 908675304, 910099017, 911511592, 912913025, 914303310, 915682442, 917050418, 918407233, 919752883,
  921087362, 922410668, 923722796, 925023742, 926313503, 927592075, 928859455, 930115639, 931360624, 932594407,
  933816985, 935028356, 936228516, 937417462, 938595193, 939761706, 940916999, 942061070, 943193916, 944315536,
  945425928, 946525091, 947613022, 948689721, 949755187, 950809417, 951852412, 952884170, 953904691, 954913973,
  955912017, 956898822, 957874388, 958838714, 959791801, 960733648, 961664256, 962583625, 963491756, 964388649,
  965274304, 966148724, 967011908, 967863857, 968704574, 969534058, 970352313, 971159338, 971955136, 972739709,
  973513058, 974275185, 975026093, 975765784, 976494261, 977211525, 977917579, 978612427, 979296071, 979968514,
  980629758, 981279809, 981918667, 982546338, 983162825, 983768131, 984362261, 984945217, 985517005, 986077628,
  986627091, 987165398, 987692554, 988208562, 988713429, 989207159, 989689757, 990161227, 990621576, 991070809,
  991508930, 991935946, 992351863, 992756685, 993150420, 993533072, 993904649, 994265156, 994614600, 994952988,
  995280325, 995596619, 995901876, 996196104, 996479309, 996751499, 997012681, 997262862, 997502050, 997730252,
  997947477, 998153731, 998349023, 998533361, 998706753, 998869208, 999020733, 999161337, 999291029, 999409818,
  999517712, 999614720, 999700852, 999776115, 999840520, 999894077, 999936793, 999968679, 999989745, 1000000000,
  999999454, 999988117, 999966000, 999933111, 999889462, 999835063, 999769924, 999694056, 999607470, 999510176,
  999402185, 999283509, 999154157, 999014142, 998863474, 998702165, 998530227, 998347671, 998154508, 997950751,
  997736412, 997511501, 997276032, 997030017, 996773468, 996506397, 996228816, 995940740, 995642179, 995333148,
  995013659, 994683724, 994343358, 993992574, 993631384, 993259803, 992877844, 992485520, 992082846, 991669835,
  991246501, 990812859, 990368923, 989914706, 989450224, 988975491, 988490522, 987995331, 987489933, 986974344,
  986448577, 985912649, 985366575, 984810370, 984244049, 983667628, 983081123, 982484550, 981877923, 981261260,
  980634577, 979997889, 979351212, 978694564, 978027960, 977351418, 976664953, 975968583, 975262324, 974546194,
  973820208, 973084385, 972338742, 971583296, 970818063, 970043063, 969258312, 968463827, 967659628, 966845731,
  966022154, 965188915, 964346033, 963493526, 962631412, 961759708, 960878435, 959987609, 959087250, 958177376,
  957258006, 956329159, 955390854, 954443109, 953485945, 952519378, 951543430, 950558119, 949563464, 948559486,
  947546203, 946523634, 945491800, 944450721, 943400415, 942340903, 941272204, 940194339, 939107328, 938011190,
  936905946, 935791616, 934668220, 933535778, 932394311, 931243839, 930084383, 928915963, 927738600, 926552315,
  925357127, 924153059, 922940130, 921718362, 920487775, 919248391, 918000230, 916743314, 915477663, 914203299,
  912920243, 911628516, 910328139, 909019134, 907701522, 906375325, 905040564, 903697260, 902345435, 900985111,
  899616309, 898239052, 896853362, 895459261, 894056771, 892645916, 891226718, 889799200, 888363385, 886919297,
  885466958, 884006392, 882537624, 881060676, 879575573, 878082338, 876580995, 875071570, 873554085, 872028566,
  870495037, 868953523, 867404048, 865846637, 864281316, 862708108, 861127040, 859538135, 857941421, 856336921,
  854724661, 853104667, 851476964, 849841577, 848198533, 846547857, 844889575, 843223712, 841550295, 839869349,
  838180901, 836484976, 834781600, 833070800, 831352601, 829627031, 827894114, 826153877, 824406348, 822651550,
  820889513, 819120260, 817343820, 815560217, 813769480, 811971633, 810166705, 808354720, 806535705, 804709688,
  802876694, 801036751, 799189883, 797336119, 795475484, 793608006, 791733709, 789852622, 787964771, 786070181,
  784168880, 782260894, 780346249, 778424973, 776497090, 774562629, 772621615, 770674074, 768720034, 766759519,
  764792558, 762819175, 760839398, 758853253, 756860765, 754861961, 752856867, 750845510, 748827916, 746804110,
  744774118, 742737968, 740695684, 738647292, 736592820, 734532292, 732465734, 730393172, 728314632, 726230140,
  724139721, 722043401, 719941206, 717833160, 715719291, 713599622, 711474180, 709342990, 707206077, 705063466,
  702915183, 700761253, 698601701, 696436552, 694265831, 692089563, 689907773, 687720486, 685527726, 683329519,
  681125888, 678916859, 676702456, 674482704, 672257627, 670027249, 667791596, 665550690, 663304573, 661053284,
  658796864, 656535352, 654268786, 651997207, 649720652, 647439159, 645152768, 642861514, 640565437, 638264572,
  635958957, 633648629, 631333623, 629013975, 626689722, 624360898, 622027539, 619689679, 617347354, 615000598,
  612649444, 610293927, 607934080, 605569936, 603201529, 600828891, 598452055, 596071053, 593685918, 591296680,
  588903371, 586506024, 584104668, 581699335, 579290056, 576876860, 574459778, 572038839, 569614074, 567185512,
  564753181, 562317112, 559877333, 557433871, 554986757, 552536017, 550081679, 547623772, 545162323, 542697359,
  540228906, 537756993, 535281645, 532802889, 530320751, 527835257, 525346433, 522854304, 520358897, 517860236,
  515358346, 512853252, 510344979, 507833550, 505318992, 502801327, 500280579, 497756772, 495229930, 492700076,
  490167234, 487631425, 485092673, 482551001, 480006431, 477458986, 474908687, 472355556, 469799616, 467240887,
  464679392, 462115151, 459548186, 456978517, 454406166, 451831153, 449253499, 446673223, 444090347, 441504889,
  438916871, 436326311, 433733229, 431137645, 428539577, 425939045, 423336069, 420730665, 418122855, 415512655,
  412900084, 410285161, 407667903, 405048328, 402426456, 399802302, 397175884, 394547221, 391916329, 389283225,
  386647926, 384010450, 381370813, 378729032, 376085122, 373439102, 370790986, 368140791, 365488532, 362834227,
  360177890, 357519537, 354859183, 352196845, 349532537, 346866275, 344198073, 341529871, 338861669, 336193467,
  333525265, 330857063, 328188861, 325520659, 322852457, 320184255, 317516053, 314847851, 312179649, 309511447,
  306843245, 304175043, 301506841, 298838639, 296170437, 293502235, 290834033, 288165831, 285497629, 282829427,
  280161225, 277493023, 274824821, 272156619, 269488417, 266820215, 264152013, 261483811, 258815609, 256147407,
  253479205, 250811003, 248142801, 245474599, 242806397, 240138195, 237469993, 234801791, 232133589, 229465387,
  226797185, 224128983, 221460781, 218792579, 216124377, 213456175, 210787973, 208119771, 205451569, 202783367,
  200115165, 197446963, 194778761, 192110559, 189442357, 186774155, 184105953, 181437751, 178769549, 176101347,
  173433145, 170764943, 168096741, 165428539, 162760337, 160092135, 157423933, 154755731, 152087529, 149419327,
  146751125, 144082923, 141414721, 138746519, 136078317, 133410115, 130741913, 128073711, 125405509, 122737307,
  120069105, 117400903, 114732701, 112064499, 109396297, 106728095, 104059893, 101391691, 98723489, 96055287,
  93387085, 90718883, 88050681, 85382479, 82714277, 80046075, 77377873, 74709671, 72041469, 69373267,
  66705065, 64036863, 61368661, 58700459, 56032257, 53364055, 50695853, 48027651, 45359449, 42691247,
  40023045, 37354842, 34686639, 32018436, 29350233, 26682030, 24013827, 21345624, 18677421, 16009218,
  13341015, 10672812, 8004609, 5336406, 2668203, 0]

private def u130 : List Nat :=
[0, 347392704, 694065903, 1040019597, 1385253786, 1729768470, 2073563649, 2416639323, 2758995492, 3100632156,
  3441549315, 3781746969, 4121225118, 4459983762, 4798022901, 5135342535, 5471942664, 5807823288, 6142984407, 6477426021,
  6811148130, 7144150734, 7476433833, 7807997427, 8138841516, 8468966100, 8798371179, 9127056753, 9455022821, 9782269384,
  10108796442, 10434603995, 10759692043, 11084060585, 11407709622, 11730639154, 12052849181, 12374339702, 12695110718, 13015162229,
  13334494234, 13653106734, 13970999728, 14288173217, 14604627201, 14920361679, 15235376652, 15549672119, 15863248081, 16176104537,
  16488241488, 16799658933, 17110356873, 17420335307, 17729594236, 18038133659, 18345953577, 18653053989, 18959434896, 19265096297,
  19570038193, 19874260583, 20177763468, 20480546847, 20782610721, 21083955090, 21384579953, 21684485311, 21983671163, 22282137510,
  22579884352, 22876911688, 23173219519, 23468807845, 23763676666, 24057825982, 24351255793, 24643966098, 24935956898, 25227228193,
  25517779983, 25807612269, 26096725050, 26385118326, 26672792097, 26959746363, 27245981125, 27531496382, 27816292134, 28100368382,
  28383725125, 28666362364, 28948280098, 29229478328, 29509957053, 29789716274, 30068755991, 30347076204, 30624676912, 30901558116,
  31177719816, 31453162012, 31727884704, 32001887891, 32275171574, 32547735753, 32819580428, 33090705599, 33361111266, 33630797429,
  33899764088, 34168011243, 34435538894, 34702347041, 34968435684, 35233804822, 35498454456, 35762384586, 36025595212, 36288086334,
  36549857951, 36810910064, 37071242672, 37330855776, 37589749375, 37847923470, 38105378060, 38362113145, 38618128726, 38873424802,
  39128001373, 39381858439, 39634996000, 39887414055, 40139112605, 40390091650, 40640351189, 40889891224, 41138711752, 41386812774,
  41634194290, 41880856300, 42126798804, 42372021802, 42616525294, 42860309280, 43103373759, 43345718732, 43587344198, 43828250157,
  44068436609, 44307903555, 44546650994, 44784678926, 45021987350, 45258576267, 45494445677, 45729595580, 45964025975, 46197736863,
  46430728243, 46663000116, 46894552481, 47125385339, 47355498689, 47584892532, 47813566867, 48041521695, 48268757015, 48495272828,
  48721069134, 48946145932, 49170503223, 49394141007, 49617059284, 49839258054, 50060737317, 50281497073, 50501537322, 50720858065,
  50939459302, 51157341032, 51374503256, 51590945975, 51806669188, 52021672896, 52235957098, 52449521795, 52662366988, 52874492676,
  53085898860, 53296585540, 53506552716, 53715800388, 53924328557, 54132137223, 54339226387, 54545596048, 54751246207, 54956176864,
  55160388019, 55363879673, 55566651826, 55768704478, 55970037629, 56170651280, 56370545430, 56569720080, 56768175230, 56965910881,
  57162927032, 57359223684, 57554800836, 57749658489, 57943796643, 58137215298, 58329914454, 58521894110, 58713154267, 58903694925,
  59093516084, 59282617744, 59470999905, 59658662566, 59845605727, 60031829389, 60217333551, 60402118212, 60586183373, 60769529033,
  60952155192, 61134061850, 61315249006, 61495716660, 61675464812, 61854493461, 62032802607, 62210392249, 62387262387, 62563413021,
  62738844150, 62913555773, 63087547890, 63260820500, 63433373603, 63605207199, 63776321287, 63946715866, 64116390936, 64285346496,
  64453582545, 64621099083, 64787896110, 64953973625, 65119331627, 65283970116, 65447889092, 65611088553, 65773568500, 65935328932,
  66096369848, 66256691248, 66416293132, 66575175499, 66733338349, 66890781682, 67047505497, 67203509794, 67358794572, 67513359832,
  67667205573, 67820331796, 67972738500, 68124425685, 68275393351, 68425641499, 68575170128, 68723979238, 68872068830, 69019438904,
  69166089460, 69312020499, 69457232021, 69601724027, 69745496517, 69888549491, 70030882951, 70172496897, 70313391329, 70453566249,
  70593021657, 70731757555, 70869773943, 71007070823, 71143648195, 71279506061, 71414644421, 71549063277, 71682762631, 71815742483,
  71948002835, 72079543689, 72210365045, 72340466906, 72469849272, 72598512146, 72726455529, 72853679422, 72980183827, 73105968745,
  73231034178, 73355380128, 73479006596, 73601913583, 73724101091, 73845569122, 73966317676, 74086346755, 74205656360, 74324246493,
  74442117154, 74559268344, 74675700064, 74791412315, 74906405097, 75020678411, 75134232256, 75247066633, 75359181542, 75470576982,
  75581252953, 75691209455, 75800446486, 75908964046, 76016762134, 76123840748, 76230199887, 76335839549, 76440759732, 76544960435,
  76648441656, 76751203392, 76853245641, 76954568401, 77055171669, 77155055442, 77254219718, 77352664494, 77450389767, 77547395534,
  77643681792, 77739248537, 77834095767, 77928223478, 78021631667, 78114320331, 78206289466, 78297539069, 78388069137, 78477879666,
  78566970654, 78655342097, 78742993992, 78829926336, 78916139126, 79001632359, 79086406033, 79170460144, 79253794690, 79336409669,
  79418305078, 79499480916, 79579937180, 79659673869, 79738690981, 79816988514, 79894566467, 79971424840, 80047563631, 80122982840,
  80197682467, 80271662511, 80344922973, 80417463853, 80489285152, 80560386870, 80630769009, 80700431571, 80769374556, 80837597967,
  80905101807, 80971886077, 81037950781, 81103295922, 81167921503, 81231827528, 81295014000, 81357480924, 81419228305, 81480256147,
  81540564455, 81600153235, 81659022492, 81717172232, 81774602460, 81831313184, 81887304409, 81942576143, 81997128392, 82050961164,
  82104074465, 82156468303, 82208142686, 82259097621, 82309333117, 82358849181, 82407645821, 82455723045, 82503080862, 82549719279,
  82595638304, 82640837946, 82685318212, 82729079111, 82772120650, 82814442836, 82856045677, 82896929181, 82937093354, 82976538202,
  83015263732, 83053269950, 83090556861, 83127124470, 83162972781, 83198101798, 83232511524, 83266201962, 83299173114, 83331424980,
  83362957560, 83393770853, 83423864857, 83453239569, 83481894984, 83509831097, 83537047900, 83563545385, 83589323542, 83614382358,
  83638721820, 83662341913, 83685242620, 83707423924, 83728885806, 83749628247, 83769651227, 83788954724, 83807538717, 83825403185,
  83842548105, 83858973454, 83874679211, 83889665352, 83903931856, 83917478700, 83930305862, 83942413321, 83953801056, 83964469046,
  83974417271, 83983645712, 83992154350, 83999943167, 84007012146, 84013361272, 84018990529, 84023899903, 84028089382, 84031558953,
  84034308606, 84036338331, 84037648120, 84038237966, 84038107863, 84037257807, 84035687795, 84033397825, 84030387897, 84026658012,
  84022208172, 84017038381, 84011148646, 84004538973, 83997209371, 83989159850, 83980390421, 83970901098, 83960691896, 83949762830,
  83938113919, 83925745181, 83912656637, 83898848309, 83884320220, 83869072395, 83853104859, 83836417640, 83819010765, 83800884265,
  83782038169, 83762472510, 83742187320, 83721182632, 83699458481, 83677014903, 83653851933, 83629969608, 83605367966, 83580047045,
  83554006883, 83527247520, 83499768995, 83471571347, 83442654616, 83413018843, 83382664067, 83351590328, 83319797665, 83287286118,
  83254055726, 83220106527, 83185438559, 83150051859, 83113946464, 83077122408, 83039579726, 83001318451, 82962338614, 82922640245,
  82882223372, 82841088022, 82799234220, 82756661988, 82713371346, 82669362312, 82624634900, 82579189124, 82533024992, 82486142510,
  82438541681, 82390222503, 82341184972, 82291429079, 82240954811, 82189762149, 82137851072, 82085221551, 82031873553, 81977807040,
  81923021966, 81867518281, 81811295927, 81754354839, 81696694945, 81638316165, 81579218410, 81519401584, 81458865580, 81397610282,
  81335635564, 81272941289, 81209527308, 81145393459, 81080539568, 81014965447, 80948670891, 80881655680, 80813919575, 80745462357,
  80676283823, 80606383789, 80535762086, 80464418562, 80392353080, 80319565524, 80246055789, 80171823784, 80096869433, 80021192674,
  79944793458, 79867671750, 79789827528, 79711260782, 79631971514, 79551959737, 79471225477, 79389768769, 79307589661, 79224688209,
  79141064479, 79056718547, 78971650499, 78885860428, 78799348436, 78712114633, 78624159136, 78535482070, 78446083567, 78355963766,
  78265122810, 78173560851, 78081278044, 77988274551, 77894550536, 77800106170, 77704941628, 77609057087, 77512452729, 77415128743,
  77317085332, 77218322698, 77118841047, 77018640584, 76917721515, 76816084046, 76713728384, 76610654733, 76506863303, 76402354302,
  76297127936, 76191184408, 76084523919, 75977146667, 75869052847, 75760242650, 75650716263, 75540473869, 75429515646, 75317841768,
  75205452403, 75092347713, 74978527854, 74863992977, 74748743226, 74632778742, 74516099655, 74398706088, 74280598154, 74161775957,
  74042239593, 73921989147, 73801024692, 73679346292, 73556953998, 73433847851, 73310027877, 73185494092, 73060246495, 72934285075,
  72807609807, 72680220647, 72552117538, 72423300406, 72293769158, 72163523687, 72032563864, 71900889545, 71768500563, 71635396732,
  71501577845, 71367043673, 71231793965, 71095828445, 70959146813, 70821748743, 70683633883, 70544801854, 70405252247, 70264984624,
  70123998518, 69982293428, 69839868821, 69696724127, 69552858739, 69408272014, 69262963266, 69116931769, 68970176752, 68822697397,
  68674492839, 68525562161, 68375904392, 68225518504, 68074403408, 67922557949, 67769980906, 67616670982, 67462626803, 67307846910,
  67152329751, 66996073675, 66839076922, 66681337609, 66522853720, 66363623085, 66203643360, 66042911991, 65881431100, 65719202855,
  65556229304, 65392512334, 65228053877, 65062855829, 64896920769, 64730249915, 64562845094, 64394708095, 64225840670, 64056244534,
  63885921365, 63714872802, 63543100448, 63370605823, 63197390454, 63023455832, 62848803410, 62673434602, 62497350785, 62320553249,
  62143043296, 61964822188, 61785891150, 61606251367, 61425903935, 61244849964, 61063090522, 60880626639, 60697459305, 60513589471,
  60329018047, 60143745904, 59957773818, 59771102579, 59583732936, 59395665596, 59206901225, 59017440447, 58827284519, 58636435214,
  58444892896, 58252658001, 58059730806, 57866111542, 57671800516, 57476797868, 57281103693, 57084718771, 56887643098, 56689876622,
  56491419243, 56292270813, 56092431134, 55891899958, 55690677119, 55488762266, 55286154995, 55082854850, 54878861460, 54674174258,
  54468792622, 54262716018, 54055943708, 53848475338, 53640310196, 53431447359, 53221885841, 53011624593, 52800662501, 52588998545,
  52376631474, 52163559969, 51949782639, 51735298021, 51520104749, 51304201206, 51087585698, 50870256448, 50652211862, 50433450132,
  50213968962, 49993766386, 49772840249, 49551188127, 49328807813, 49105696656, 48881852296, 48657271820, 48431952499, 48205891406,
  47979085474, 47751531539, 47523226273, 47294166179, 47064347641, 46833766888, 46602419992, 46370302870, 46137411224, 45903740756,
  45669286777, 45434044389, 45198008474, 44961173677, 44723534391, 44485084747, 44245818585, 44005729443, 43764810530, 43523054788,
  43280454660, 43037002173, 42792688899, 42547505909, 42301443722, 42054492250, 41806640725, 41557877648, 41308190603, 41057566182,
  40805989835, 40553445666, 40299916188, 40045381960, 39789821137, 39533208810, 39275515281, 39017346104, 38758709201, 38499591193,
  38239973095, 37979862850, 37719257576, 37458247969, 37196659728, 36934573140, 36671985192, 36408892832, 36145292964, 35881182451,
  35616558110, 35351416716, 35085749093, 34819557829, 34552839555, 34285590855, 34017808261, 33749488253, 33480621070, 33211209284,
  32941249213, 32670737133, 32399669234, 32128035195, 31855837575, 31583072410, 31309735644, 31035823169, 30761330810, 30486254324,
  30210589394, 29934324706, 29657462734, 29379998939, 29101928702, 28823247323, 28543950021, 28264119702, 27983824744, 27702883809,
  27421306509, 27139072565, 26856176476, 26572628030, 26288406139, 26003505010, 25718013759, 25431831194, 25144951134, 24857367303,
  24569073263, 24280062459, 23990328213, 23699880823, 23408696127, 23116767003, 22824086135, 22530664077, 22236475150, 21941511564,
  21645784027, 21349265601, 21052005478, 20753956800, 20455091312, 20155400008, 19854873610, 19553502622, 19251298154, 18948229295,
  18644285763, 18339457018, 18033732179, 17727122558, 17419594140, 17111135070, 16801733159, 16491410149, 16180136890, 15867847999,
  15554584024, 15240318493, 14925014291, 14608697277, 14291307291, 13972879757, 13653340280, 13332710060, 13010960306, 12688070196,
  12364023819, 12038796902, 11712363968, 11384706119, 11055799721, 10725620275, 10394144056, 10061338753, 9727200330, 9391673456,
  9054726302, 8716325309, 8376434744, 8035016413, 7692030535, 7347433555, 7001180048, 6653220675, 6303513990, 5951988129,
  5598581293, 5243226455, 4885850092, 4526371515, 4164702298, 3800743881, 3434390702, 3065511668, 2693965813, 2319591034,
  1942197747, 1561563430, 1177416423, 789424947, 397168537, 0]

private def c170_m0 : List Nat :=
[0, 296053395, 591500851, 886342297, 1180577661, 1474206872, 1767229859, 2059646551, 2351456877, 2642660766,
  2933258149, 3223248955, 3512633114, 3801410556, 4089581211, 4377145011, 4664101885, 4950451765, 5236194582, 5521330267,
  5805858752, 6089779968, 6373093848, 6655800323, 6937899326, 7219390789, 7500274644, 7780550825, 8060219265, 8339279897,
  8617732654, 8895577470, 9172814279, 9449443015, 9725463612, 10000876005, 10275680128, 10549875917, 10823463306, 11096442231,
  11368812627, 11640574430, 11911727576, 12182272002, 12452207643, 12721534437, 12990252320, 13258361229, 13525861102, 13792751876,
  14059033489, 14324705878, 14589768982, 14854222740, 15118067090, 15381301971, 15643927322, 15905943083, 16167349193, 16428145592,
  16688332220, 16947909017, 17206875924, 17465232882, 17722979831, 17980116713, 18236643470, 18492560043, 18747866374, 19002562406,
  19256648081, 19510123342, 19762988131, 20015242392, 20266886069, 20517919105, 20768341444, 21018153030, 21267353808, 21515943723,
  21763922719, 22011290742, 22258047737, 22504193650, 22749728427, 22994652014, 23238964358, 23482665406, 23725755104, 23968233400,
  24210100241, 24451355574, 24691999348, 24932031511, 25171452012, 25410260799, 25648457821, 25886043028, 26123016369, 26359377793,
  26595127251, 26830264692, 27064790067, 27298703327, 27532004423, 27764693305, 27996769926, 28228234236, 28459086188, 28689325733,
  28918952824, 29147967413, 29376369453, 29604158897, 29831335697, 30057899808, 30283851182, 30509189773, 30733915536, 30958028424,
  31181528391, 31404415392, 31626689382, 31848350315, 32069398147, 32289832832, 32509654326, 32728862584, 32947457562, 33165439215,
  33382807499, 33599562371, 33815703786, 34031231701, 34246146073, 34460446858, 34674134013, 34887207495, 35099667261, 35311513268,
  35522745474, 35733363836, 35943368313, 36152758862, 36361535441, 36569698008, 36777246522, 36984180941, 37190501224, 37396207330,
  37601299218, 37805776847, 38009640177, 38212889168, 38415523779, 38617543970, 38818949702, 39019740934, 39219917628, 39419479744,
  39618427244, 39816760088, 40014478238, 40211581656, 40408070304, 40603944143, 40799203137, 40993847247, 41187876437, 41381290670,
  41574089909, 41766274117, 41957843259, 42148797298, 42339136199, 42528859927, 42717968447, 42906461724, 43094339723, 43281602410,
  43468249751, 43654281713, 43839698262, 44024499365, 44208684989, 44392255102, 44575209672, 44757548667, 44939272056, 45120379808,
  45300871891, 45480748276, 45660008932, 45838653829, 46016682938, 46194096230, 46370893676, 46547075247, 46722640916, 46897590655,
  47071924436, 47245642233, 47418744019, 47591229767, 47763099452, 47934353048, 48104990531, 48275011875, 48444417056, 48613206050,
  48781378833, 48948935382, 49115875674, 49282199687, 49447907399, 49612998788, 49777473832, 49941332511, 50104574804, 50267200691,
  50429210152, 50590603168, 50751379719, 50911539787, 51071083354, 51230010402, 51388320913, 51546014870, 51703092256, 51859553055,
  52015397251, 52170624828, 52325235771, 52479230065, 52632607695, 52785368648, 52937512909, 53089040464, 53239951300, 53390245405,
  53539922765, 53688983369, 53837427204, 53985254259, 54132464522, 54279057983, 54425034630, 54570394453, 54715137442, 54859263586,
  55002772876, 55145665302, 55287940855, 55429599526, 55570641306, 55711066186, 55850874158, 55990065213, 56128639344, 56266596542,
  56403936799, 56540660107, 56676766459, 56812255847, 56947128263, 57081383700, 57215022151, 57348043608, 57480448063, 57612235509,
  57743405938, 57873959343, 58003895716, 58133215050, 58261917336, 58390002566, 58517470732, 58644321826, 58770555838, 58896172760,
  59021172582, 59145555295, 59269320889, 59392469353, 59515000676, 59636914847, 59758211854, 59878891685, 59998954327, 60118399766,
  60237227987, 60355438976, 60473032717, 60590009194, 60706368391, 60822110292, 60937234880, 61051742139, 61165632051, 61278904599,
  61391559765, 61503597533, 61615017885, 61725820804, 61836006273, 61945574275, 62054524794, 62162857813, 62270573315, 62377671285,
  62484151708, 62590014568, 62695259850, 62799887540, 62903897624, 63007290089, 63110064921, 63212222109, 63313761640, 63414683504,
  63514987690, 63614674188, 63713742989, 63812194085, 63910027467, 64007243129, 64103841064, 64199821267, 64295183733, 64389928458,
  64484055439, 64577564673, 64670456159, 64762729897, 64854385887, 64945424130, 65035844628, 65125647383, 65214832400, 65303399684,
  65391349240, 65478681074, 65565395194, 65651491609, 65736970328, 65821831361, 65906074720, 65989700416, 66072708463, 66155098875,
  66236871667, 66318026855, 66398564455, 66478484486, 66557786966, 66636471914, 66714539352, 66791989300, 66868821781, 66945036818,
  67020634435, 67095614658, 67169977511, 67243723022, 67316851218, 67389362127, 67461255778, 67532532201, 67603191427, 67673233487,
  67742658413, 67811466238, 67879656996, 67947230721, 68014187448, 68080527212, 68146250050, 68211356000, 68275845098, 68339717383,
  68402972894, 68465611669, 68527633749, 68589039174, 68649827984, 68710000221, 68769555925, 68828495139, 68886817905, 68944524265,
  69001614261, 69058087936, 69113945333, 69169186495, 69223811465, 69277820286, 69331213002, 69383989655, 69436150288, 69487694943,
  69538623664, 69588936493, 69638633471, 69687714641, 69736180043, 69784029719, 69831263709, 69877882052, 69923884788, 69969271956,
  70014043593, 70058199736, 70101740421, 70144665683, 70186975557, 70228670075, 70269749270, 70310213172, 70350061811, 70389295215,
  70427913411, 70465916424, 70503304278, 70540076995, 70576234594, 70611777094, 70646704512, 70681016861, 70714714154, 70747796401,
  70780263609, 70812115784, 70843352928, 70873975040, 70903982118, 70933374156, 70962151144, 70990313070, 71017859919, 71044791671,
  71071108304, 71096809791, 71121896101, 71146367199, 71170223046, 71193463598, 71216088806, 71238098616, 71259492969, 71280271800,
  71300435039, 71319982609, 71338914427, 71357230403, 71374930440, 71392014432, 71408482267, 71424333822, 71439568965, 71454187574,
  71468189536, 71481574750, 71494343126, 71506494583, 71518029048, 71528946458, 71539246756, 71548929894, 71557995832, 71566444537,
  71574275985, 71581490158, 71588087045, 71594066643, 71599428956, 71604173993, 71608301772, 71611812315, 71614705653, 71616981820,
  71618640859, 71619682816, 71620107744, 71619915702, 71619106756, 71617680975, 71615638435, 71612979216, 71609703403, 71605811086,
  71601302359, 71596177321, 71590436074, 71584078724, 71577105383, 71569516165, 71561311188, 71552490573, 71543054446, 71533002935,
  71522336172, 71511054293, 71499157435, 71486645738, 71473519344, 71459778402, 71445423060, 71430453467, 71414869776, 71398672141,
  71381860718, 71364435664, 71346397139, 71327745304, 71308480320, 71288602351, 71268111561, 71247008114, 71225292177, 71202963916,
  71180023497, 71156471088, 71132306856, 71107530968, 71082143592, 71056144895, 71029535043, 71002314203, 70974482540, 70946040219,
  70916987404, 70887324258, 70857050943, 70826167619, 70794674444, 70762571576, 70729859170, 70696537380, 70662606357, 70628066253,
  70592917224, 70557159422, 70520792997, 70483818095, 70446234859, 70408043428, 70369243938, 70329836520, 70289821304, 70249198417,
  70207967979, 70166130108, 70123684915, 70080632507, 70036972985, 69992706445, 69947832978, 69902352669, 69856265597, 69809571836,
  69762271452, 69714364505, 69665851049, 69616731132, 69567004795, 69516672073, 69465732993, 69414187575, 69362035830, 69309277760,
  69255913360, 69201942617, 69147365507, 69092181997, 69036392045, 68979995600, 68922992600, 68865382972, 68807166634, 68748343493,
  68688913445, 68628876373, 68568232149, 68506980632, 68445121669, 68382655095, 68319580729, 68255898378, 68191607834, 68126708875,
  68061201263, 67995084745, 67928359052, 67861023898, 67793078980, 67724523977, 67655358549, 67585582339, 67515194968, 67444196038,
  67372585131, 67300361805, 67227525597, 67154076020, 67080012562, 67005334686, 66930041827, 66854133392, 66777608761, 66700467281,
  66622708269, 66544331008, 66465334745, 66385718691, 66305482016, 66224623850, 66143143277, 66061039336, 65978311015, 65894957247,
  65810976908, 65726368810, 65641131696, 65555264233, 65468765004, 65381632496, 65293865089, 65205461030, 65116421782, 65026748791,
  64936443845, 64845508882, 64753945274, 64661754373, 64568937489, 64475495936, 64381431012, 64286743995, 64191436145, 64095508676,
  63998962810, 63901799751, 63804020684, 63705626775, 63606619145, 63506998868, 63406767055, 63305924851, 63204473274, 63102413295,
  62999745978, 62896472338, 62792593400, 62688110311, 62583024000, 62477335349, 62371045249, 62264154631, 62156664347, 62048575230,
  61939888094, 61830603733, 61720722923, 61610246449, 61499175077, 61387509522, 61275250481, 61162398660, 61048954747, 60934919471,
  60820293478, 60705077300, 60589271511, 60472876666, 60355893849, 60238323114, 60120164985, 60001419966, 59882088539, 59762171167,
  59641668291, 59520580330, 59398907682, 59276650689, 59153809706, 59030385066, 58906377079, 58781786034, 58656612197, 58530855776,
  58404516991, 58277596041, 58150093100, 58022008320, 57893341791, 57764093617, 57634263879, 57503852633, 57372859910, 57241285717,
  57109130036, 56976392824, 56843073970, 56709173380, 56574690933, 56439626481, 56303979851, 56167750841, 56030939738, 55893547231,
  55755572937, 55617016532, 55477877574, 55338155593, 55197850177, 55056960794, 54915486880, 54773428399, 54630784721, 54487555181,
  54343739082, 54199335694, 54054344252, 53908763956, 53762594071, 53615833725, 53468482009, 53320537976, 53172000746, 53022869294,
  52873142555, 52722819533, 52571899079, 52420380341, 52268262195, 52115543359, 51962222504, 51808298255, 51653769188, 51498633955,
  51342891032, 51186538844, 51029575763, 50872000107, 50713810269, 50555004453, 50395580804, 50235537404, 50074872475, 49913584079,
  49751669903, 49589127887, 49425955827, 49262151314, 49097712104, 48932635614, 48766919482, 48600560924, 48433557297, 48265905802,
  48097603536, 47928647519, 47759034644, 47588761674, 47417825279, 47246222008, 47073948288, 46901000426, 46727374561, 46553066830,
  46378073068, 46202388946, 46026009962, 45848931431, 45671148470, 45492655991, 45313448678, 45133520979, 44952867084, 44771480973,
  44589356236, 44406486138, 44222863588, 44038481103, 43853330767, 43667404190, 43480692450, 43293186052, 43104874786, 42915747666,
  42725792816, 42534997306, 42343346966, 42150826098, 41957417124, 41763100054, 41567850829, 41372213803, 41176187236, 40979830967,
  40783172242, 40586116640, 40388662358, 40190803307, 39992541912, 39793876314, 39594804633, 39395324968, 39195431012, 38995125216,
  38794405619, 38593270240, 38391717077, 38189739584, 37987331132, 37784498763, 37581249604, 37377563044, 37173432224, 36968873691,
  36763880554, 36558455352, 36352619774, 36146338045, 35939603021, 35732417194, 35524787991, 35316703207, 35108160412, 34899157138,
  34689690907, 34479759199, 34269364569, 34058504467, 33847171140, 33635361932, 33423079431, 33210320948, 32997094404, 32783386417,
  32569177999, 32354477090, 32139280805, 31923679838, 31707499885, 31490821229, 31273640855, 31055955708, 30837762689, 30619058657,
  30399840427, 30180104770, 29959842507, 29739056223, 29517742546, 29295898055, 29073519280, 28850602697, 28627138540, 28403129379,
  28178571528, 27953461258, 27727794756, 27501561697, 27274764636, 27047399604, 26819462541, 26590949335, 26361855807, 26132177708,
  25901910718, 25671043518, 25439578576, 25207511349, 24974837213, 24741551463, 24507649312, 24273213661, 24038312883, 23802765634,
  23566581520, 23329740256, 23092236336, 22854079542, 22615248778, 22375738245, 22135637053, 21894844003, 21653352907, 21411157482,
  21168251283, 20924627747, 20680280189, 20435218898, 20189419704, 19942875476, 19695578890, 19447540492, 19198734593, 18949153393,
  18698807591, 18447670239, 18195790519, 17943121562, 17689635101, 17435322119, 17180173328, 16924179218, 16667350887, 16409657411,
  16151088495, 15891633584, 15631281784, 15370044391, 15107887375, 14844798864, 14580766652, 14315812464, 14049907131, 13782985252,
  13515087355, 13246186947, 12976246891, 12705293024, 12433265162, 12160198704, 11886019228, 11610747908, 11334355923, 11056822420,
  10778131456, 10498258724, 10217178711, 9934872481, 9651316359, 9366485803, 9080357041, 8792897713, 8504103730, 8213919705,
  7922313747, 7629252232, 7334699354, 7038616841, 6740964827, 6441699665, 6140775827, 5838143862, 5533762197, 5227558828,
  4919471799, 4609433902, 4297371411, 3983203400, 3666841168, 3348185828, 3027131430, 2703546401, 2377289179, 2048196895,
  1716078939, 1380711359, 1041820345, 699070537, 352034307, 0]

private def c170_out : List Nat :=
[0, 291470475, 582340617, 872610397, 1162279787, 1451348759, 1739817284, 2027685333, 2314952879, 2601619893,
  2887686348, 3173152215, 3458017466, 3742282074, 4025946011, 4309009249, 4591471760, 4873333517, 5154594492, 5435254658,
  5715313987, 5994772452, 6273630026, 6551886682, 6829542393, 7106597131, 7383050870, 7658903583, 7934155243, 8208805824,
  8482855299, 8756303641, 9029150824, 9301396822, 9573041608, 9844085156, 10114527441, 10384368436, 10653608115, 10922246452,
  11190283422, 11457718999, 11724553157, 11990785871, 12256417116, 12521446866, 12785875096, 13049701782, 13312926898, 13575550419,
  13837572320, 14098992577, 14359811165, 14620028060, 14879643238, 15138656674, 15397068344, 15654878223, 15912086288, 16168692515,
  16424696881, 16680099362, 16934899934, 17189098573, 17442695257, 17695689962, 17948082665, 18199873344, 18451061975, 18701648536,
  18951633004, 19201015356, 19449795570, 19697973624, 19945549496, 20192523164, 20438894605, 20684663798, 20929830721, 21174395353,
  21418357672, 21661717657, 21904475287, 22146630540, 22388183396, 22629133833, 22869481831, 23109227369, 23348370427, 23586910984,
  23824849020, 24062184515, 24298917448, 24535047800, 24770575551, 25005500681, 25239823170, 25473542999, 25706660149, 25939174600,
  26171086333, 26402395329, 26633101568, 26863205032, 27092705702, 27321603560, 27549898587, 27777590764, 28004680072, 28231166494,
  28457050011, 28682330605, 28907008257, 29131082950, 29354554666, 29577423387, 29799689094, 30021351770, 30242411398, 30462867959,
  30682721436, 30901971812, 31120619068, 31338663187, 31556104152, 31772941945, 31989176549, 32204807946, 32419836118, 32634261049,
  32848082720, 33061301115, 33273916216, 33485928005, 33697336465, 33908141579, 34118343330, 34327941700, 34536936672, 34745328228,
  34953116351, 35160301024, 35366882230, 35572859951, 35778234170, 35983004870, 36187172033, 36390735643, 36593695682, 36796052133,
  36997804979, 37198954203, 37399499789, 37599441719, 37798779976, 37997514543, 38195645403, 38393172540, 38590095937, 38786415577,
  38982131444, 39177243521, 39371751792, 39565656240, 39758956849, 39951653603, 40143746486, 40335235482, 40526120574, 40716401747,
  40906078985, 41095152273, 41283621595, 41471486936, 41658748280, 41845405612, 42031458918, 42216908182, 42401753389, 42585994525,
  42769631576, 42952664527, 43135093364, 43316918073, 43498138640, 43678755051, 43858767293, 44038175353, 44216979217, 44395178872,
  44572774306, 44749765506, 44926152459, 45101935153, 45277113576, 45451687716, 45625657562, 45799023102, 45971784325, 46143941219,
  46315493774, 46486441980, 46656785825, 46826525300, 46995660395, 47164191100, 47332117405, 47499439301, 47666156779, 47832269831,
  47997778447, 48162682619, 48326982339, 48490677600, 48653768393, 48816254711, 48978136547, 49139413894, 49300086745, 49460155094,
  49619618934, 49778478260, 49936733065, 50094383344, 50251429092, 50407870304, 50563706974, 50718939099, 50873566673, 51027589693,
  51181008154, 51333822053, 51486031386, 51637636150, 51788636342, 51939031959, 52088822998, 52238009457, 52386591333, 52534568624,
  52681941328, 52828709443, 52974872968, 53120431901, 53265386240, 53409735985, 53553481134, 53696621687, 53839157642, 53981088999,
  54122415757, 54263137916, 54403255475, 54542768434, 54681676793, 54819980551, 54957679708, 55094774264, 55231264219, 55367149573,
  55502430325, 55637106475, 55771178023, 55904644968, 56037507311, 56169765050, 56301418185, 56432466716, 56562910641, 56692749959,
  56821984669, 56950614770, 57078640260, 57206061137, 57332877399, 57459089044, 57584696069, 57709698470, 57834096244, 57957889387,
  58081077895, 58203661763, 58325640985, 58447015556, 58567785469, 58687950717, 58807511292, 58926467185, 59044818388, 59162564890,
  59279706681, 59396243749, 59512176082, 59627503668, 59742226493, 59856344544, 59969857807, 60082766268, 60195069912, 60306768724,
  60417862689, 60528351792, 60638236018, 60747515351, 60856189776, 60964259277, 61071723839, 61178583447, 61284838086, 61390487741,
  61495532397, 61599972039, 61703806653, 61807036225, 61909660742, 62011680190, 62113094556, 62213903828, 62314107993, 62413707040,
  62512700958, 62611089736, 62708873364, 62806051832, 62902625132, 62998593255, 63093956193, 63188713939, 63282866486, 63376413829,
  63469355962, 63561692881, 63653424582, 63744551062, 63835072319, 63924988350, 64014299155, 64103004734, 64191105088, 64278600218,
  64365490126, 64451774815, 64537454289, 64622528552, 64706997610, 64790861469, 64874120136, 64956773618, 65038821924, 65120265064,
  65201103047, 65281335885, 65360963589, 65439986172, 65518403647, 65596216028, 65673423330, 65750025568, 65826022759, 65901414920,
  65976202069, 66050384224, 66123961405, 66196933632, 66269300925, 66341063306, 66412220797, 66482773420, 66552721199, 66622064158,
  66690802322, 66758935716, 66826464365, 66893388297, 66959707538, 67025422115, 67090532057, 67155037393, 67218938151, 67282234361,
  67344926053, 67407013258, 67468496006, 67529374328, 67589648255, 67649317820, 67708383054, 67766843989, 67824700658, 67881953093,
  67938601327, 67994645392, 68050085321, 68104921147, 68159152902, 68212780619, 68265804331, 68318224069, 68370039866, 68421251753,
  68471859762, 68521863924, 68571264269, 68620060828, 68668253631, 68715842707, 68762828084, 68809209791, 68854987854, 68900162300,
  68944733155, 68988700444, 69032064190, 69074824416, 69116981143, 69158534392, 69199484182, 69239830531, 69279573456, 69318712971,
  69357249091, 69395181827, 69432511189, 69469237186, 69505359825, 69540879110, 69575795044, 69610107628, 69643816859, 69676922734,
  69709425245, 69741324384, 69772620139, 69803312496, 69833401436, 69862886940, 69891768983, 69920047539, 69947722577, 69974794063,
  70001261960, 70027126225, 70052386813, 70077043673, 70101096751, 70124545987, 70147391317, 70169632672, 70191269977, 70212303152,
  70232732110, 70252556759, 70271777000, 70290392726, 70308403824, 70325810173, 70342611644, 70358808098, 70374399387, 70389385372,
  70403765923, 70417540922, 70430710262, 70443273845, 70455231580, 70466583386, 70477329189, 70487468923, 70497002529, 70505929957,
  70514251163, 70521966110, 70529074769, 70535577118, 70541473142, 70546762831, 70551446182, 70555523199, 70558993891, 70561858274,
  70564116370, 70565768205, 70566813812, 70567253230, 70567086503, 70566313680, 70564934816, 70562949970, 70560359206, 70557162593,
  70553360203, 70548952113, 70543938404, 70538319161, 70532094473, 70525264432, 70517829135, 70509788681, 70501143173, 70491892717,
  70482037422, 70471577401, 70460512769, 70448843644, 70436570145, 70423692398, 70410210527, 70396124659, 70381434923, 70366141450,
  70350244372, 70333743824, 70316639942, 70298932863, 70280622725, 70261709668, 70242193831, 70222075356, 70201354385, 70180031060,
  70158105524, 70135577920, 70112448391, 70088717080, 70064384131, 70039449686, 70013913887, 69987776876, 69961038794, 69933699781,
  69905759977, 69877219519, 69848078545, 69818337191, 69787995590, 69757053875, 69725512176, 69693370622, 69660629339, 69627288455,
  69593348100, 69558808402, 69523669485, 69487931470, 69451594474, 69414658612, 69377123994, 69338990726, 69300258914, 69260928658,
  69221000054, 69180473194, 69139348164, 69097625045, 69055303913, 69012384839, 68968867889, 68924753122, 68880040591, 68834730344,
  68788822423, 68742316862, 68695213690, 68647512928, 68599214593, 68550318694, 68500825233, 68450734204, 68400045592, 68348759375,
  68296875521, 68244393991, 68191314737, 68137637700, 68083362812, 68028489997, 67973019167, 67916950224, 67860283060, 67803017557,
  67745153585, 67686691002, 67627629654, 67567969375, 67507709987, 67446851298, 67385393102, 67323335181, 67260677302, 67197419217,
  67133560663, 67069101361, 67004041017, 66938379320, 66872115941, 66805250534, 66737782734, 66669712158, 66601038403, 66531761045,
  66461879640, 66391393722, 66320302802, 66248606368, 66176303883, 66103394785, 66029878484, 65955754362, 65881021773, 65805680040,
  65729728455, 65653166276, 65575992725, 65498206987, 65419808209, 65340795495, 65261167905, 65180924453, 65100064101, 65018585759,
  64936488277, 64853770443, 64770430975, 64686468516, 64601881624, 64516668763, 64430828287, 64344358418, 64257260578, 64169536169,
  64081186937, 63992214779, 63902621024, 63812406984, 63721573927, 63630123127, 63538055840, 63445373303, 63352076736, 63258167314,
  63163646220, 63068514617, 62972773651, 62876424448, 62779468091, 62681905616, 62583738095, 62484966635, 62385592215, 62285615770,
  62185038324, 62083860857, 61982084356, 61879709931, 61776738475, 61673170834, 61569007862, 61464250454, 61358899426, 61252955576,
  61146419683, 61039292505, 60931574783, 60823267268, 60714370691, 60604885733, 60494813056, 60384153333, 60272907217, 60161075405,
  60048658510, 59935657029, 59822071505, 59707902459, 59593150943, 59477816977, 59361901055, 59245403648, 59128325207, 59010666163,
  58892426925, 58773607881, 58654209398, 58534231787, 58413675373, 58292540457, 58170827320, 58048536221, 57925667396, 57802221022,
  57678197290, 57553596370, 57428418406, 57302663522, 57176331778, 57049423250, 56921937990, 56793876025, 56665237359, 56536021970,
  56406229813, 56275860816, 56144914841, 56013391766, 55881291444, 55748613699, 55615358331, 55481525111, 55347114301, 55212126562,
  55076561484, 54940418718, 54803697796, 54666398222, 54528519558, 54390061247, 54251022699, 54111403854, 53971204055, 53830422613,
  53689058806, 53547111879, 53404581043, 53261465474, 53117764412, 52973476961, 52828602188, 52683139122, 52537086861, 52390444355,
  52243210515, 52095384323, 51946964606, 51797950490, 51648340828, 51498134314, 51347329597, 51195925280, 51043919917, 50891312137,
  50738100394, 50584283092, 50429858580, 50274825155, 50119181189, 49962924864, 49806054303, 49648567568, 49490462860, 49331738219,
  49172391312, 49012420058, 48851822232, 48690595405, 48528737313, 48366245352, 48203117141, 48039349876, 47874940893, 47709887375,
  47544186398, 47377834963, 47210829944, 47043168084, 46874846034, 46705860325, 46536207364, 46365883439, 46194884671, 46023207178,
  45850846776, 45677799118, 45504059685, 45329623773, 45154486481, 44978642703, 44802087105, 44624814117, 44446817912, 44268092451,
  44088631309, 43908427732, 43727474612, 43545764449, 43363289311, 43180040790, 42996009947, 42811187271, 42625562534, 42439124736,
  42251861982, 42063761327, 41874808584, 41684988040, 41494282100, 41302670759, 41110129942, 40917201324, 40723883165, 40530235304,
  40336284986, 40141937791, 39947191916, 39752041272, 39556488285, 39360531095, 39164167821, 38967396564, 38770211015, 38572613626,
  38374602437, 38176175465, 37977330709, 37778061624, 37578361579, 37378237618, 37177696867, 36976718714, 36775296301, 36573446176,
  36371161446, 36168444651, 35965317481, 35761744160, 35557717544, 35353240125, 35148319330, 34942942954, 34737108567, 34530813701,
  34324055878, 34116832578, 33909146355, 33700994661, 33492369742, 33283268942, 33073694849, 32863644774, 32653126638, 32442127058,
  32230627048, 32018634546, 31806146669, 31593254109, 31379782563, 31165812315, 30951340349, 30736363609, 30520878998, 30304883374,
  30088373552, 29871346303, 29653792448, 29435714571, 29217109301, 28997973218, 28778302850, 28558094674, 28337338925, 28116038171,
  27894188727, 27671786864, 27448828770, 27225304118, 27001215464, 26776558840, 26551330185, 26325525387, 26099140266, 25872170575,
  25644611993, 25416453200, 25187696665, 24958337845, 24728372117, 24497794775, 24266601032, 24034873789, 23802681419, 23569842577,
  23336366871, 23102234015, 22867438503, 22631990116, 22395867760, 22159065635, 21921672851, 21683588209, 21444805521, 21205318504,
  20965120713, 20724205585, 20482566434, 20240213551, 19997122764, 19753286944, 19508698766, 19263368776, 19017271285, 18770398493,
  18522761098, 18274332153, 18025160841, 17775200291, 17524422238, 17272817664, 17020377280, 16767091578, 16512971655, 16257986586,
  16002126077, 15745379574, 15487736181, 15229207195, 14969758586, 14709378482, 14448054678, 14185808898, 13922611973, 13658398502,
  13393209013, 13127017013, 12859785365, 12591539906, 12322220451, 12051862400, 11780391331, 11507828418, 11234144841, 10959319745,
  10683337189, 10406172865, 10127801260, 9848203438, 9567355724, 9285233575, 9001813221, 8717062301, 8430976726, 8143501108,
  7854603557, 7564250449, 7272405978, 6979031872, 6684088266, 6387531512, 6089316082, 5789392524, 5487719266, 5184224305,
  4878845683, 4571516194, 4262162110, 3950702507, 3637048683, 3321101751, 3002755760, 2681879139, 2358330325, 2031946448,
  1702536900, 1369877727, 1033695121, 693653721, 349325899, 0]

private def c171_out : List Nat :=
[0, 288722462, 576849013, 864379638, 1151314325, 1437653059, 1723395827, 2008542615, 2293093410, 2577048198,
  2860406966, 3143169700, 3425336387, 3706907014, 3987881567, 4268260033, 4548042398, 4827228650, 5105818775, 5383812759,
  5661210590, 5938012254, 6214217739, 6489827031, 6764840117, 7039256984, 7313077619, 7586302010, 7858930143, 8130962005,
  8402397584, 8673236867, 8943479841, 9213126493, 9482176811, 9750630782, 10018488394, 10285749634, 10552414490, 10818482949,
  11083954999, 11348830627, 11613109821, 11876792569, 12139878859, 12402368678, 12664262015, 12925558858, 13186259194, 13446363012,
  13705870300, 13964781046, 14223095238, 14480812864, 14737933913, 14994458374, 15250386235, 15505717484, 15760452110, 16014590102,
  16268131448, 16521076137, 16773424159, 17025175502, 17276330155, 17526888107, 17776849347, 18026213865, 18274981649, 18523152689,
  18770726975, 19017704496, 19264085241, 19509869200, 19755056363, 19999646719, 20243640259, 20487036972, 20729836848, 20972039877,
  21213646049, 21454655354, 21695067782, 21934883324, 22174101970, 22412723710, 22650748535, 22888176435, 23125007401, 23361241424,
  23596878494, 23831918602, 24066361739, 24300207895, 24533457062, 24766109231, 24998164392, 25229622537, 25460483657, 25690747743,
  25920414786, 26149484777, 26377957708, 26605833570, 26833112354, 27059794052, 27285878655, 27511366155, 27736256543, 27960549811,
  28184245950, 28407344952, 28629846808, 28851751509, 29073059048, 29293769415, 29513882603, 29733398602, 29952317405, 30170639002,
  30388363385, 30605490546, 30822020476, 31037953166, 31253288607, 31468026791, 31682167709, 31895711352, 32108657712, 32321006779,
  32532758545, 32743913000, 32954470136, 33164429943, 33373792412, 33582557535, 33790725302, 33998295704, 34205268732, 34411644376,
  34617422627, 34822603476, 35027186914, 35231172931, 35434561518, 35637352665, 35839546363, 36041142603, 36242141375, 36442542670,
  36642346478, 36841552790, 37040161596, 37238172887, 37435586654, 37632402887, 37828621577, 38024242714, 38219266289, 38413692293,
  38607520716, 38800751549, 38993384783, 39185420409, 39376858417, 39567698799, 39757941545, 39947586647, 40136634096, 40325083882,
  40512935998, 40700190434, 40886847182, 41072906233, 41258367579, 41443231211, 41627497121, 41811165301, 41994235743, 42176708439,
  42358583382, 42539860563, 42720539975, 42900621610, 43080105461, 43258991521, 43437279783, 43614970239, 43792062883, 43968557708,
  44144454708, 44319753876, 44494455206, 44668558692, 44842064328, 45014972108, 45187282026, 45358994077, 45530108256, 45700624557,
  45870542976, 46039863508, 46208586148, 46376710891, 46544237734, 46711166672, 46877497701, 47043230818, 47208366019, 47372903300,
  47536842659, 47700184092, 47862927596, 48025073169, 48186620809, 48347570513, 48507922279, 48667676105, 48826831989, 48985389930,
  49143349926, 49300711977, 49457476081, 49613642237, 49769210445, 49924180704, 50078553013, 50232327373, 50385503784, 50538082245,
  50690062757, 50841445320, 50992229935, 51142416603, 51292005324, 51440996100, 51589388931, 51737183819, 51884380765, 52030979771,
  52176980838, 52322383967, 52467189161, 52611396421, 52755005749, 52898017147, 53040430617, 53182246160, 53323463779, 53464083476,
  53604105253, 53743529112, 53882355056, 54020583086, 54158213204, 54295245412, 54431679712, 54567516106, 54702754595, 54837395181,
  54971437866, 55104882651, 55237729537, 55369978525, 55501629616, 55632682810, 55763138108, 55892995510, 56022255016, 56150916626,
  56278980339, 56406446153, 56533314068, 56659584081, 56785256190, 56910330392, 57034806685, 57158685064, 57281965525, 57404648064,
  57526732675, 57648219352, 57769108088, 57889398875, 58009091705, 58128186569, 58246683457, 58364582359, 58481883263, 58598586157,
  58714691029, 58830197865, 58945106653, 59059417378, 59173130027, 59286244585, 59398761038, 59510679370, 59621999567, 59732721614,
  59842845495, 59952371195, 60061298699, 60169627992, 60277359059, 60384491884, 60491026453, 60596962751, 60702300764, 60807040477,
  60911181876, 61014724948, 61117669679, 61220016057, 61321764068, 61422913701, 61523464944, 61623417785, 61722772213, 61821528218,
  61919685791, 62017244921, 62114205600, 62210567820, 62306331573, 62401496853, 62496063652, 62590031965, 62683401787, 62776173113,
  62868345940, 62959920264, 63050896083, 63141273395, 63231052199, 63320232495, 63408814283, 63496797564, 63584182340, 63670968614,
  63757156389, 63842745668, 63927736457, 64012128761, 64095922587, 64179117941, 64261714832, 64343713267, 64425113256, 64505914809,
  64586117937, 64665722651, 64744728964, 64823136888, 64900946436, 64978157623, 65054770464, 65130784975, 65206201172, 65281019072,
  65355238692, 65428860051, 65501883168, 65574308062, 65646134753, 65717363262, 65787993610, 65858025819, 65927459912, 65996295911,
  66064533840, 66132173722, 66199215583, 66265659447, 66331505339, 66396753286, 66461403313, 66525455448, 66588909717, 66651766147,
  66714024766, 66775685602, 66836748683, 66897214037, 66957081692, 67016351677, 67075024020, 67133098750, 67190575896, 67247455487,
  67303737551, 67359422116, 67414509211, 67468998864, 67522891103, 67576185956, 67628883450, 67680983612, 67732486469, 67783392047,
  67833700372, 67883411469, 67932525363, 67981042077, 68028961635, 68076284060, 68123009373, 68169137594, 68214668744, 68259602842,
  68303939905, 68347679950, 68390822992, 68433369046, 68475318125, 68516670240, 68557425401, 68597583616, 68637144893, 68676109236,
  68714476649, 68752247133, 68789420688, 68825997311, 68861976997, 68897359740, 68932145530, 68966334355, 68999926200, 69032921049,
  69065318882, 69097119676, 69128323405, 69158930040, 69188939549, 69218351896, 69247167042, 69275384943, 69303005553, 69330028821,
  69356454691, 69382283103, 69407513993, 69432147292, 69456182925, 69479620813, 69502460870, 69524703004, 69546347119, 69567393110,
  69587840866, 69607690270, 69626941196, 69645593509, 69663647067, 69681101717, 69697957316, 69714213730, 69729870833, 69744928510,
  69759386657, 69773245179, 69786503989, 69799163007, 69811222161, 69822681386, 69833540626, 69843799830, 69853458956, 69862517967,
  69870976835, 69878835537, 69886094056, 69892752383, 69898810514, 69904268452, 69909126204, 69913383784, 69917041212, 69920098512,
  69922555714, 69924412853, 69925669972, 69926327116, 69926384336, 69925841688, 69924699231, 69922957030, 69920615153, 69917673672,
  69914132663, 69909992207, 69905252386, 69899913288, 69893975004, 69887437627, 69880301254, 69872565984, 69864231921, 69855299171,
  69845767843, 69835638046, 69824909894, 69813583504, 69801658994, 69789136483, 69776016093, 69762297946, 69747982167, 69733068883,
  69717558221, 69701450309, 69684745278, 69667443258, 69649544381, 69631048779, 69611956585, 69592267932, 69571982954, 69551101784,
  69529624557, 69507551405, 69484882463, 69461617863, 69437757737, 69413302218, 69388251436, 69362605522, 69336364605, 69309528813,
  69282098273, 69254073110, 69225453448, 69196239408, 69166431110, 69136028672, 69105032211, 69073441842, 69041257686, 69008479858,
  68975108473, 68941143640, 68906585466, 68871434054, 68835689503, 68799351908, 68762421364, 68724897960, 68686781780, 68648072905,
  68608771410, 68568877365, 68528390835, 68487311880, 68445640554, 68403376905, 68360520975, 68317072801, 68273032413, 68228399834,
  68183175082, 68137358168, 68090949096, 68043947865, 67996354466, 67948168881, 67899391085, 67850021044, 67800058717, 67749504053,
  67698356993, 67646617467, 67594285398, 67541360697, 67487843267, 67433732999, 67379029775, 67323733466, 67267843932, 67211361021,
  67154284569, 67096614400, 67038350325, 66979492143, 66920039639, 66859992585, 66799350738, 66738113840, 66676281620, 66613853790,
  66550830047, 66487210070, 66422993523, 66358180050, 66292769279, 66226760818, 66160154256, 66092949161, 66025145082, 65956741545,
  65887738055, 65818134092, 65747929112, 65677122546, 65605713799, 65533702247, 65461087238, 65387868089, 65314044087, 65239614486,
  65164578503, 65088935319, 65012684077, 64935823878, 64858353780, 64780272793, 64701579879, 64622273945, 64542353842, 64461818356,
  64380666208, 64298896041, 64216506415, 64133495798, 64049862548, 63965604894, 63880724230, 63795221931, 63709099355, 63622358201,
  63535000317, 63447026989, 63358439485, 63269239029, 63179426854, 63089004172, 62997972179, 62906332052, 62814084925, 62721231940,
  62627774219, 62533712867, 62439048972, 62343783575, 62247917674, 62151452301, 62054388525, 61956727287, 61858469483, 61759616101,
  61660168082, 61560126377, 61459492057, 61358265979, 61256448953, 61154041799, 61051045374, 60947460461, 60843287822, 60738528202,
  60633182326, 60527250900, 60420734642, 60313634249, 60205950370, 60097683634, 59988834682, 59879404135, 59769392658, 59658800832,
  59547629124, 59435878045, 59323548087, 59210640268, 59097154582, 58983091491, 58868451439, 58753234847, 58637442117, 58521073630,
  58404129746, 58286610803, 58168517086, 58049848891, 57930606493, 57810790146, 57690400082, 57569436511, 57447899585, 57325789469,
  57203106307, 57079850219, 56956021303, 56831619596, 56706645149, 56581097990, 56454978123, 56328285528, 56201020160, 56073181950,
  55944770805, 55815786565, 55686229086, 55556098198, 55425393705, 55294115385, 55162262989, 55029836754, 54896837316, 54763264247,
  54629117176, 54494395618, 54359099057, 54223227037, 54086778983, 53949754287, 53812152868, 53673974053, 53535217135, 53395881377,
  53255966007, 53115470220, 52974393176, 52832734100, 52690492081, 52547666171, 52404255385, 52260258805, 52115675368, 51970503972,
  51824743585, 51678393021, 51531451391, 51383917536, 51235790138, 51087067835, 50937749218, 50787832831, 50637317292, 50486201044,
  50334482481, 50182159945, 50029231722, 49875696175, 49721551478, 49566795746, 49411427034, 49255443534, 49098843280, 48941623933,
  48783783407, 48625319471, 48466229691, 48306511799, 48146163186, 47985181468, 47823563838, 47661307630, 47498410025, 47334868097,
  47170678847, 47005839148, 46840345745, 46674195289, 46507384313, 46339909228, 46171766325, 46002951728, 45833461561, 45663291645,
  45492437640, 45320895035, 45148659135, 44975725049, 44802087681, 44627741711, 44452681583, 44276901484, 44100395393, 43923156901,
  43745179276, 43566455432, 43386977893, 43206738754, 43025729637, 42843941635, 42661365273, 42477990362, 42293805945, 42108800177,
  41922960167, 41736271790, 41548719402, 41360285490, 41170950143, 40980689403, 40790042594, 40599007984, 40407583833, 40215829980,
  40023773670, 39831320483, 39638468616, 39445211980, 39251553001, 39057489819, 38863020553, 38668143304, 38472851763, 38277148382,
  38081031201, 37884498237, 37687547489, 37490172412, 37292366375, 37094136422, 36895489679, 36696405534, 36496877129, 36296921012,
  36096530290, 35895707503, 35694474341, 35492795028, 35290662420, 35088079009, 34885052222, 34681569854, 34477629475, 34273228616,
  34068364801, 33863035509, 33657243294, 33450985608, 33244254697, 33037047905, 32829367820, 32621211753, 32412587625, 32203482053,
  31993876051, 31783777557, 31573183688, 31362185136, 31150607598, 30938531357, 30725953399, 30512870667, 30299280064, 30085178448,
  29870562634, 29655429393, 29439769546, 29223585677, 29006874415, 28789632340, 28571855980, 28353541812, 28134680071, 27915273325,
  27695317889, 27474810034, 27253745948, 27032115304, 26809920658, 26587158042, 26363823395, 26139912605, 25915421492, 25690345809,
  25464681235, 25238416450, 25011553923, 24784089111, 24556017391, 24327334057, 24098034322, 23868201087, 23637902725, 23406957891,
  23175376193, 22943137345, 22710235841, 22476681462, 22242453114, 22007544997, 21772046221, 21535855587, 21298966907, 21061373898,
  20823070115, 20584048995, 20344303852, 20103844977, 19862648198, 19620706386, 19378012216, 19134576234, 18890372751, 18645393967,
  18399650580, 18153115643, 17905838339, 17657771797, 17408887752, 17159177186, 16908630810, 16657239116, 16405013201, 16151922140,
  15897955639, 15643103144, 15387353759, 15130718781, 14873164180, 14614678084, 14355248288, 14094896516, 13833593599, 13571274136,
  13307978655, 13043680662, 12778343022, 12511991571, 12244566124, 11976102081, 11706525020, 11435856115, 11164066546, 10891135458,
  10617046910, 10341776594, 10065298997, 9787595183, 9508641477, 9228413336, 8946886990, 8664030078, 8379838511, 8094256901,
  7807253358, 7518794258, 7228843795, 6937363697, 6644314099, 6349651353, 6053329931, 5755300381, 5455521131, 5153920178,
  4850435564, 4545000083, 4237540007, 3927974412, 3616214595, 3302161671, 2985709688, 2666727075, 2345072269, 2020582400,
  1693066860, 1362301695, 1028013097, 689865705, 347431891, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 965 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 835 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117943926 118858220 1000000 tailC_130_1024 835 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 763730306877 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    763730306877 * 914294 ^ 300 ≤ 2 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 965, (runPrimalTours 965 130 1024 300 (gsInitList180 965)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 965) (b := 130) (epsP := 1024) (s_sub_b := 835) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117943926) (bp := 118858220) (p := 914294) (q := 1000000)
    (D := 1000000000) (A := 763730306877) (B := 2) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 965 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 795) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 965 170 44000 6 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 795) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 965 170 44000 20 u130 = c170_out := by
  have ha0 : runPrimalTours 965 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 965 170 44000 20 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 965 170 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 965 170 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 965 170 44000 6) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 965 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 794) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 965 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 965 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 287330377 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 965 W14_D_FIN W14_EPS_172 (runCone 965 w14OuterCone c171_out) = 287330377 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 287330377 D24 (52349498 * 52349498) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 965 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 965 965 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 965 965 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 965, (gsSchedUQ24_180 965 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 965 w14OuterStages = (runPrimalTours 965 171 W14_EPS_172 7 (runPrimalTours 965 170 W14_EPS_172 20 (runPrimalTours 965 130 W14_EPS_PRE 300 (gsInitList180 965)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 965 w14OuterStages = (runPrimalTours 965 171 44000 7 (runPrimalTours 965 170 44000 20 (runPrimalTours 965 130 1024 300 (gsInitList180 965)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 965, (runPrimalTours 965 170 44000 20 (runPrimalTours 965 130 1024 300 (gsInitList180 965))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 965 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 965) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 965) (le_refl 965)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 965) (le_refl 965)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 287330377 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 965 W14_D_FIN W14_EPS_172
            (runCone 965 w14OuterCone (gsSchedUQ24_180 965 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 965 W14_D_FIN W14_EPS_172 (runCone 965 w14OuterCone c171_out) := hmono_n
      _ = 287330377 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((287330377 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((52349498 * 52349498 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
