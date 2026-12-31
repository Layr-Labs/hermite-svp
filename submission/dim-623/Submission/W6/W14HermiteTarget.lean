import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 623` Hermite Multiplier (`gamma = 2510574 / 10000 = 251.057400`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x7 -> 171x3 -> 172x18` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `185411105` (`gamma_exact = 251.057382 <= 251.057400`).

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
def W14_GAMMA_NUM : Nat := 2510574
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 7 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 18 W14_EPS_172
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
[0, 1571102336, 3137152896, 4698151680, 6254098688, 7804993920, 9350837376, 10891629056, 12427368960, 13958057088,
  15483693440, 17004278016, 18519810816, 20030291840, 21535721088, 23036098560, 24531424256, 26021698176, 27506920320, 28987090688,
  30462209280, 31932276096, 33397291136, 34857254400, 36312165888, 37762025600, 39206833536, 40646589696, 42081294080, 43510946688,
  44935547520, 46355096576, 47769593856, 49179039360, 50583433088, 51982775040, 53377065216, 54766303616, 56150490240, 57529625088,
  58903708160, 60272739456, 61636718976, 62995646720, 64349522688, 65698346880, 67042119296, 68380839936, 69714508800, 71043125888,
  72366691200, 73685204736, 74998666496, 76307076480, 77610434688, 78908741120, 80201995776, 81490198656, 82773349760, 84051449088,
  85324496640, 86592492416, 87855436416, 89113328640, 90366169088, 91613957760, 92856694656, 94094379776, 95327013120, 96554594688,
  97777124480, 98994602496, 100207028736, 101414403200, 102616725888, 103813996800, 105006215936, 106193383296, 107375498880, 108552562688,
  109724574720, 110891534976, 112053443456, 113210300160, 114362105088, 115508858240, 116650559616, 117787209216, 118918807040, 120045353088,
  121166847360, 122283289856, 123394680576, 124501019520, 125602306688, 126698542080, 127789725696, 128875857536, 129956937600, 131032965888,
  132103942400, 133169867136, 134230740096, 135286561280, 136337330688, 137383048320, 138423714176, 139459328256, 140489890560, 141515401088,
  142535859840, 143551266816, 144561622016, 145566925440, 146567177088, 147562376960, 148552525056, 149537621376, 150517665920, 151492658688,
  152462599680, 153427488896, 154387326336, 155342112000, 156291845888, 157236528000, 158176158336, 159110736896, 160040263680, 160964738688,
  161884161920, 162798533376, 163707853056, 164612120960, 165511337088, 166405501440, 167294614016, 168178674816, 169057683840, 169931641088,
  170800546560, 171664400256, 172523202176, 173376952320, 174225650688, 175069297280, 175907892096, 176741435136, 177569926400, 178393365888,
  179211753600, 180025089536, 180833373696, 181636606080, 182434786688, 183227915520, 184015992576, 184799017856, 185576991360, 186349913088,
  187117783040, 187880601216, 188638367616, 189391082240, 190138745088, 190881356160, 191618915456, 192351422976, 193078878720, 193801282688,
  194518634880, 195230935296, 195938183936, 196640380800, 197337525888, 198029619200, 198716660736, 199398650496, 200075588480, 200747474688,
  201414309120, 202076091776, 202732822656, 203384501760, 204031129088, 204672704640, 205309228416, 205940700416, 206567120640, 207188489088,
  207804805760, 208416070656, 209022283776, 209623445120, 210219554688, 210810612480, 211396618496, 211977572736, 212553475200, 213124325888,
  213690124800, 214250871936, 214806567296, 215357210880, 215902802688, 216443342720, 216978830976, 217509267456, 218034652160, 218554985088,
  219070266240, 219580495616, 220085673216, 220585799040, 221080873088, 221570895360, 222055865856, 222535784576, 223010651520, 223480466688,
  223945230080, 224404941696, 224859601536, 225309209600, 225753765888, 226193270400, 226627723136, 227057124096, 227481473280, 227900770688,
  228315016320, 228724210176, 229128352256, 229527442560, 229921481088, 230310467840, 230694402816, 231073286016, 231447117440, 231815897088,
  232179624960, 232538301056, 232891925376, 233240497920, 233584018688, 233922487680, 234255904896, 234584270336, 234907584000, 235225845888,
  235539056000, 235847214336, 236150320896, 236448375680, 236741378688, 237029329920, 237312229376, 237590077056, 237862872960, 238130617088,
  238393309440, 238650950016, 238903538816, 239151075840, 239393561088, 239630994560, 239863376256, 240090706176, 240312984320, 240530210688,
  240742385280, 240949508096, 241151579136, 241348598400, 241540565888, 241727481600, 241909345536, 242086157696, 242257918080, 242424626688,
  242586283520, 242742888576, 242894441856, 243040943360, 243182393088, 243318791040, 243450137216, 243576431616, 243697674240, 243813865088,
  243925004160, 244031091456, 244132126976, 244228110720, 244319042688, 244404922880, 244485751296, 244561527936, 244632252800, 244697925888,
  244758547200, 244814116736, 244864634496, 244910100480, 244950514688, 244985877120, 245016187776, 245041446656, 245061653760, 245076809088,
  245086912640, 245091964416, 245091964416, 245086912640, 245076809088, 245061653760, 245041446656, 245016187776, 244985877120, 244950514688,
  244910100480, 244864634496, 244814116736, 244758547200, 244697925888, 244632252800, 244561527936, 244485751296, 244404922880, 244319042688,
  244228110720, 244132126976, 244031091456, 243925004160, 243813865088, 243697674240, 243576431616, 243450137216, 243318791040, 243182393088,
  243040943360, 242894441856, 242742888576, 242586283520, 242424626688, 242257918080, 242086157696, 241909345536, 241727481600, 241540565888,
  241348598400, 241151579136, 240949508096, 240742385280, 240530210688, 240312984320, 240090706176, 239863376256, 239630994560, 239393561088,
  239151075840, 238903538816, 238650950016, 238393309440, 238130617088, 237862872960, 237590077056, 237312229376, 237029329920, 236741378688,
  236448375680, 236150320896, 235847214336, 235539056000, 235225845888, 234907584000, 234584270336, 234255904896, 233922487680, 233584018688,
  233240497920, 232891925376, 232538301056, 232179624960, 231815897088, 231447117440, 231073286016, 230694402816, 230310467840, 229921481088,
  229527442560, 229128352256, 228724210176, 228315016320, 227900770688, 227481473280, 227057124096, 226627723136, 226193270400, 225753765888,
  225309209600, 224859601536, 224404941696, 223945230080, 223480466688, 223010651520, 222535784576, 222055865856, 221570895360, 221080873088,
  220585799040, 220085673216, 219580495616, 219070266240, 218554985088, 218034652160, 217509267456, 216978830976, 216443342720, 215902802688,
  215357210880, 214806567296, 214250871936, 213690124800, 213124325888, 212553475200, 211977572736, 211396618496, 210810612480, 210219554688,
  209623445120, 209022283776, 208416070656, 207804805760, 207188489088, 206567120640, 205940700416, 205309228416, 204672704640, 204031129088,
  203384501760, 202732822656, 202076091776, 201414309120, 200747474688, 200075588480, 199398650496, 198716660736, 198029619200, 197337525888,
  196640380800, 195938183936, 195230935296, 194518634880, 193801282688, 193078878720, 192351422976, 191618915456, 190881356160, 190138745088,
  189391082240, 188638367616, 187880601216, 187117783040, 186349913088, 185576991360, 184799017856, 184015992576, 183227915520, 182434786688,
  181636606080, 180833373696, 180025089536, 179211753600, 178393365888, 177569926400, 176741435136, 175907892096, 175069297280, 174225650688,
  173376952320, 172523202176, 171664400256, 170800546560, 169931641088, 169057683840, 168178674816, 167294614016, 166405501440, 165511337088,
  164612120960, 163707853056, 162798533376, 161884161920, 160964738688, 160040263680, 159110736896, 158176158336, 157236528000, 156291845888,
  155342112000, 154387326336, 153427488896, 152462599680, 151492658688, 150517665920, 149537621376, 148552525056, 147562376960, 146567177088,
  145566925440, 144561622016, 143551266816, 142535859840, 141515401088, 140489890560, 139459328256, 138423714176, 137383048320, 136337330688,
  135286561280, 134230740096, 133169867136, 132103942400, 131032965888, 129956937600, 128875857536, 127789725696, 126698542080, 125602306688,
  124501019520, 123394680576, 122283289856, 121166847360, 120045353088, 118918807040, 117787209216, 116650559616, 115508858240, 114362105088,
  113210300160, 112053443456, 110891534976, 109724574720, 108552562688, 107375498880, 106193383296, 105006215936, 103813996800, 102616725888,
  101414403200, 100207028736, 98994602496, 97777124480, 96554594688, 95327013120, 94094379776, 92856694656, 91613957760, 90366169088,
  89113328640, 87855436416, 86592492416, 85324496640, 84051449088, 82773349760, 81490198656, 80201995776, 78908741120, 77610434688,
  76307076480, 74998666496, 73685204736, 72366691200, 71043125888, 69714508800, 68380839936, 67042119296, 65698346880, 64349522688,
  62995646720, 61636718976, 60272739456, 58903708160, 57529625088, 56150490240, 54766303616, 53377065216, 51982775040, 50583433088,
  49179039360, 47769593856, 46355096576, 44935547520, 43510946688, 42081294080, 40646589696, 39206833536, 37762025600, 36312165888,
  34857254400, 33397291136, 31932276096, 30462209280, 28987090688, 27506920320, 26021698176, 24531424256, 23036098560, 21535721088,
  20030291840, 18519810816, 17004278016, 15483693440, 13958057088, 12427368960, 10891629056, 9350837376, 7804993920, 6254098688,
  4698151680, 3137152896, 1571102336, 0]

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
[0, 224682705, 448645918, 671889636, 894413857, 1116218578, 1337303796, 1557669508, 1777315711, 1996242401,
  2214449576, 2431937232, 2648705366, 2864753975, 3080083055, 3294692603, 3508582616, 3721753090, 3934204023, 4145935411,
  4356947251, 4567239540, 4776812275, 4985665453, 5193799071, 5401213127, 5607907618, 5813882542, 6019137896, 6223673679,
  6427489888, 6630586522, 6832963579, 7034621057, 7235558955, 7435777273, 7635276009, 7834055163, 8032114735, 8229454724,
  8426075131, 8621975956, 8817157200, 9011618863, 9205360947, 9398383453, 9590686383, 9782269739, 9973133524, 10163277739,
  10352702388, 10541407474, 10729393000, 10916658969, 11103205386, 11289032255, 11474139580, 11658527367, 11842195620, 12025144344,
  12207373546, 12388883230, 12569673403, 12749744072, 12929095242, 13107726921, 13285639115, 13462831831, 13639305077, 13815058860,
  13990093188, 14164408068, 14338003509, 14510879518, 14683036103, 14854473272, 15025191033, 15195189395, 15364468365, 15533027952,
  15700868163, 15867989007, 16034390491, 16200072622, 16365035408, 16529278857, 16692802975, 16855607768, 17017693243, 17179059406,
  17339706262, 17499633816, 17658842072, 17817331034, 17975100705, 18132151088, 18288482184, 18444093995, 18598986520, 18753159758,
  18906613707, 19059348364, 19211363724, 19362659782, 19513236530, 19663093960, 19812232062, 19960650823, 20108350230, 20255330268,
  20401590920, 20547132169, 20691953996, 20836056382, 20979439307, 21122102749, 21264046687, 21405271100, 21545775965, 21685561259,
  21824626961, 21962973047, 22100599496, 22237506285, 22373693392, 22509160796, 22643908476, 22777936411, 22911244581, 23043832967,
  23175701550, 23306850312, 23437279236, 23566988307, 23695977509, 23824246828, 23951796252, 24078625768, 24204735366, 24330125036,
  24454794770, 24578744561, 24701974403, 24824484292, 24946274225, 25067344200, 25187694217, 25307324277, 25426234382, 25544424536,
  25661894745, 25778645017, 25894675359, 26009985782, 26124576298, 26238446920, 26351597663, 26464028542, 26575739576, 26686730783,
  26797002184, 26906553801, 27015385657, 27123497776, 27230890185, 27337562910, 27443515980, 27548749425, 27653263274, 27757057560,
  27860132315, 27962487572, 28064123366, 28165039733, 28265236708, 28364714328, 28463472631, 28561511655, 28658831438, 28755432020,
  28851313439, 28946475736, 29040918950, 29134643121, 29227648290, 29319934496, 29411501778, 29502350176, 29592479729, 29681890475,
  29770582452, 29858555697, 29945810247, 30032346136, 30118163399, 30203262069, 30287642177, 30371303753, 30454246825, 30536471420,
  30617977563, 30698765276, 30778834579, 30858185490, 30936818023, 31014732191, 31091928004, 31168405467, 31244164583, 31319205350,
  31393527764, 31467131816, 31540017493, 31612184776, 31683633643, 31754364067, 31824376014, 31893669446, 31962244317, 32030100577,
  32097238168, 32163657025, 32229357076, 32294338240, 32358600430, 32422143548, 32484967489, 32547072136, 32608457363, 32669123033,
  32729068997, 32788295093, 32846801147, 32904586970, 32961652359, 33017997093, 33073620933, 33128523659, 33182705070, 33236164981,
  33288903223, 33340919644, 33392214107, 33442786496, 33492636706, 33541764646, 33590170240, 33637853426, 33684814155, 33731052392,
  33776568115, 33821361314, 33865431990, 33908780158, 33951405843, 33993309080, 34034489916, 34074948409, 34114684624, 34153698637,
  34191990533, 34229560406, 34266408359, 34302534501, 34337938949, 34372621828, 34406583270, 34439823413, 34472342402, 34504140388,
  34535217526, 34565573977, 34595209907, 34624125486, 34652320889, 34679796293, 34706551880, 34732587839, 34757904373, 34782501684,
  34806379978, 34829539460, 34851980336, 34873702812, 34894707094, 34914993388, 34934561903, 34953412847, 34971546426, 34988962843,
  35005662299, 35021644992, 35036911117, 35051460864, 35065294422, 35078411973, 35090813695, 35102499762, 35113470342, 35123725597,
  35133265683, 35142090750, 35150200944, 35157596405, 35164277263, 35170243641, 35175495652, 35180033400, 35183856981, 35186966479,
  35189361969, 35191043514, 35192011165, 35192264962, 35191804933, 35190631092, 35188743440, 35186141965, 35182826642, 35178797427,
  35174054263, 35168597075, 35162425772, 35155540246, 35147940368, 35139625994, 35130596957, 35120853071, 35110394129, 35099219902,
  35087330139, 35074724564, 35061402877, 35047364752, 35032609837, 35017137752, 35000948090, 34984040412, 34966414251, 34948069106,
  34929004443, 34909219693, 34888714250, 34867487470, 34845538667, 34822867115, 34799472042, 34775352632, 34750508019, 34724937286,
  34698639462, 34671613519, 34643858367, 34615372853, 34586155755, 34556205776, 34525521542, 34494101594, 34461944380, 34429048249,
  34395411440, 34361032072, 34325908128, 34290037438, 34253417658, 34216046234, 34177925288, 34139056988, 34099443382, 34059086357,
  34017987845, 33976149742, 33933574627, 33890263718, 33846218842, 33801441788, 33755934308, 33709698117, 33662734892, 33615046274,
  33566633865, 33517499185, 33467643761, 33417069084, 33365776606, 33313767742, 33261043869, 33207606278, 33153456270, 33098595107,
  33043024013, 32986744174, 32929756687, 32872062660, 32813663163, 32754559225, 32694751836, 32634241947, 32573030468, 32511118270,
  32448506129, 32385194835, 32321185137, 32256477742, 32191073316, 32124972483, 32058176500, 31990687139, 31922504766, 31853629816,
  31784062566, 31713803247, 31642852165, 31571209461, 31498875231, 31425850254, 31352134526, 31277727995, 31202630561, 31126842076,
  31050362342, 30973191111, 30895328217, 30816773309, 30737525983, 30657585783, 30576952338, 30495625081, 30413603390, 30330886731,
  30247474365, 30163365939, 30078560742, 29993057850, 29906856277, 29819954974, 29732352827, 29644048816, 29555041690, 29465330130,
  29374912745, 29283788071, 29191954744, 29099411146, 29006155583, 28912186278, 28817501636, 28722099851, 28625978626, 28529135995,
  28431569803, 28333277626, 28234257257, 28134506044, 28034021629, 27932801097, 27830841721, 27728140573, 27624694586, 27520500596,
  27415555275, 27309855126, 27203396532, 27096175724, 26988188772, 26879431595, 26769899893, 26659589370, 26548495336, 26436612893,
  26323936922, 26210462069, 26096182728, 25981093028, 25865186810, 25748457613, 25630898645, 25512502848, 25393262665, 25273170123,
  25152216794, 25030393749, 24907691507, 24784099980, 24659608399, 24534205267, 24407878166, 24280613690, 24152397288, 24023213063,
  23893043530, 23761869246, 23629668368, 23496415986, 23362082402, 23227273170, 23091996212, 22956238149, 22819979996, 22683229696,
  22545984367, 22408334705, 22270106409, 22131379765, 21992151762, 21852419346, 21712179423, 21571428854, 21430164458, 21288383008,
  21146075330, 21003244010, 20859885681, 20715996925, 20571574276, 20426614213, 20281106975, 20135055134, 19988455008, 19841302872,
  19693594918, 19545320824, 19396483149, 19247077929, 19097101108, 18946548578, 18795416164, 18643699623, 18491394638, 18338489895,
  18184987867, 18030884017, 17876173725, 17720852291, 17564914934, 17408444560, 17251509547, 17093928556, 16935711200, 16776837200,
  16617301056, 16457112555, 16296250609, 16134709424, 15972578118, 15809755497, 15646235381, 15482011494, 15317077399, 15151426540,
  14985052239, 14817964794, 14650140043, 14481570864, 14312249941, 14142187828, 13971358846, 13799755205, 13627387612, 13454229130,
  13280328952, 13105640219, 12930134676, 12753803317, 12576636864, 12398625821, 12219781298, 12040072383, 11859488796, 11678019995,
  11495655101, 11312405425, 11128236952, 10943137827, 10757095861, 10570132796, 10382219482, 10193290536, 10003386506, 9812480920,
  9620536662, 9427579593, 9233549552, 9038481963, 8842302430, 8645032155, 8446642346, 8247112180, 8046425748, 7844558776,
  7641485787, 7437187883, 7231641430, 7024821929, 6816705654, 6607260296, 6396481817, 6184314887, 5970727678, 5755686630,
  5539156010, 5321097623, 5101471690, 4880234655, 4657341093, 4432741665, 4206394925, 3978229009, 3748182118, 3516187225,
  3282170807, 3046052175, 2807742903, 2567144431, 2324151197, 2078632107, 1830446197, 1579431363, 1325398021, 1068123649,
  807336587, 542705056, 273808591, 0]

private def eVec130 : List Nat :=
[0, 6961924, 13908030, 20838170, 27752194, 34649957, 41531311, 48396110, 55244210, 62075466,
  68889735, 75686874, 82466741, 89229195, 95974095, 102701303, 109410678, 116102084, 122775383, 129430438,
  136067113, 142685275, 149284789, 155865521, 162427340, 168970113, 175493709, 181998000, 188482855, 194948146,
  201393745, 207819526, 214225363, 220611131, 226976704, 233321961, 239646777, 245951032, 252234604, 258497373,
  264739220, 270960026, 277159673, 283338045, 289495026, 295630499, 301744352, 307836470, 313906741, 319955053,
  325981294, 331985356, 337967128, 343926501, 349863370, 355777625, 361669162, 367537876, 373383662, 379206416,
  385006037, 390782423, 396535472, 402265084, 407971162, 413653605, 419312317, 424947201, 430558162, 436145104,
  441707933, 447246556, 452760881, 458250816, 463716271, 469157156, 474573381, 479964859, 485331502, 490673224,
  495989939, 501281563, 506548011, 511789201, 517005051, 522195478, 527360403, 532499746, 537613428, 542701371,
  547763498, 552799733, 557810000, 562794224, 567752332, 572684251, 577589908, 582469233, 587322154, 592148603,
  596948510, 601721808, 606468429, 611188308, 615881377, 620547574, 625186834, 629799094, 634384291, 638942366,
  643473256, 647976902, 652453246, 656902229, 661323795, 665717886, 670084448, 674423426, 678734766, 683018415,
  687274321, 691502434, 695702702, 699875077, 704019510, 708135953, 712224360, 716284684, 720316881, 724320906,
  728296716, 732244269, 736163523, 740054438, 743916973, 747751090, 751556751, 755333919, 759082557, 762802630,
  766494104, 770156945, 773791120, 777396597, 780973345, 784521334, 788040535, 791530920, 794992460, 798425130,
  801828903, 805203754, 808549659, 811866595, 815154540, 818413472, 821643370, 824844215, 828015986, 831158667,
  834272240, 837356688, 840411996, 843438149, 846435132, 849402933, 852341539, 855250939, 858131121, 860982076,
  863803795, 866596270, 869359492, 872093455, 874798153, 877473581, 880119735, 882736610, 885324205, 887882517,
  890411544, 892911286, 895381744, 897822918, 900234810, 902617423, 904970759, 907294823, 909589620, 911855154,
  914091433, 916298462, 918476250, 920624804, 922744134, 924834250, 926895161, 928926879, 930929416, 932902785,
  934846997, 936762068, 938648012, 940504843, 942332578, 944131233, 945900826, 947641374, 949352895, 951035409,
  952688936, 954313495, 955909107, 957475795, 959013580, 960522486, 962002535, 963453752, 964876161, 966269787,
  967634656, 968970795, 970278231, 971556990, 972807101, 974028593, 975221495, 976385837, 977521648, 978628960,
  979707804, 980758211, 981780216, 982773849, 983739145, 984676138, 985584862, 986465353, 987317647, 988141782,
  988937798, 989705734, 990445632, 991157533, 991841480, 992497518, 993125692, 993726047, 994298632, 994843492,
  995360678, 995850239, 996312225, 996746689, 997153682, 997533256, 997885468, 998210370, 998508018, 998778469,
  999021779, 999238007, 999427210, 999589448, 999724780, 999833267, 999914971, 999969953, 999998275, 1000000000,
  999975193, 999923917, 999846237, 999742218, 999611928, 999455431, 999272795, 999064089, 998829378, 998568734,
  998282223, 997969916, 997631883, 997268194, 996878921, 996464133, 996023904, 995558305, 995067409, 994551288,
  994010016, 993443667, 992852314, 992236032, 991594896, 990928980, 990238359, 989523111, 988783309, 988019032,
  987230354, 986417353, 985580106, 984718690, 983833183, 982923662, 981990206, 981032892, 980051800, 979047007,
  978018592, 976966636, 975891215, 974792411, 973670303, 972524970, 971356493, 970164950, 968950423, 967712991,
  966452736, 965169737, 963864075, 962535831, 961185086, 959811921, 958416416, 956998653, 955558713, 954096677,
  952612627, 951106643, 949578808, 948029202, 946457907, 944865005, 943250577, 941614706, 939957471, 938278955,
  936579241, 934858408, 933116539, 931353716, 929570020, 927765532, 925940335, 924094509, 922228137, 920341299,
  918434078, 916506554, 914558810, 912590925, 910602982, 908595062, 906567246, 904519614, 902452249, 900365230,
  898258639, 896132556, 893987063, 891822239, 889638165, 887434922, 885212657, 882971516, 880711645, 878433188,
  876136287, 873821084, 871487721, 869136337, 866767070, 864380059, 861975439, 859553347, 857113915, 854657279,
  852183570, 849692920, 847185458, 844661314, 842120618, 839563494, 836990071, 834400474, 831794827, 829173253,
  826535875, 823882815, 821214193, 818530128, 815830741, 813116148, 810386466, 807641812, 804882301, 802108046,
  799319163, 796515762, 793697956, 790865855, 788019570, 785159209, 782284881, 779396693, 776494752, 773579164,
  770650033, 767707464, 764751561, 761782425, 758800158, 755804862, 752796637, 749775582, 746741796, 743695377,
  740636422, 737565027, 734481289, 731385301, 728277159, 725156955, 722024784, 718880736, 715724902, 712557375,
  709378243, 706187596, 702985523, 699772110, 696547447, 693311618, 690064711, 686806810, 683537999, 680258363,
  676967986, 673666949, 670355334, 667033224, 663700698, 660357837, 657004720, 653641427, 650268035, 646884622,
  643491266, 640088042, 636675027, 633252296, 629819924, 626377984, 622926551, 619465698, 615995496, 612516019,
  609027336, 605529520, 602022640, 598506766, 594981967, 591448312, 587905869, 584354706, 580794889, 577226486,
  573649561, 570064182, 566470412, 562868317, 559257961, 555639406, 552012716, 548377954, 544735182, 541084461,
  537425853, 533759417, 530085215, 526403307, 522713750, 519016605, 515311929, 511599781, 507880218, 504153297,
  500419075, 496677607, 492928950, 489173159, 485410289, 481647419, 477884549, 474121679, 470358809, 466595939,
  462833069, 459070199, 455307329, 451544459, 447781589, 444018719, 440255849, 436492979, 432730109, 428967239,
  425204369, 421441499, 417678629, 413915759, 410152889, 406390019, 402627149, 398864279, 395101409, 391338539,
  387575669, 383812799, 380049929, 376287059, 372524189, 368761319, 364998449, 361235579, 357472709, 353709839,
  349946969, 346184099, 342421229, 338658359, 334895489, 331132619, 327369749, 323606879, 319844009, 316081139,
  312318269, 308555399, 304792529, 301029659, 297266789, 293503919, 289741049, 285978179, 282215309, 278452439,
  274689569, 270926699, 267163829, 263400959, 259638089, 255875219, 252112349, 248349479, 244586609, 240823739,
  237060869, 233297999, 229535129, 225772259, 222009389, 218246518, 214483647, 210720776, 206957905, 203195034,
  199432163, 195669292, 191906421, 188143550, 184380679, 180617808, 176854937, 173092066, 169329195, 165566324,
  161803453, 158040582, 154277711, 150514840, 146751969, 142989098, 139226227, 135463356, 131700485, 127937614,
  124174743, 120411872, 116649001, 112886130, 109123259, 105360388, 101597517, 97834646, 94071775, 90308904,
  86546033, 82783162, 79020291, 75257420, 71494549, 67731678, 63968807, 60205936, 56443065, 52680194,
  48917323, 45154452, 41391581, 37628710, 33865839, 30102968, 26340097, 22577226, 18814355, 15051484,
  11288613, 7525742, 3762871, 0]

private def u130 : List Nat :=
[0, 224682706, 448645919, 671889637, 894413858, 1116218579, 1337303797, 1557669509, 1777315712, 1996242402,
  2214449577, 2431937233, 2648705367, 2864753976, 3080083056, 3294692604, 3508582617, 3721753091, 3934204024, 4145935412,
  4356947252, 4567239541, 4776812276, 4985665454, 5193799072, 5401213128, 5607907619, 5813882543, 6019137897, 6223673680,
  6427489889, 6630586523, 6832963580, 7034621058, 7235558956, 7435777274, 7635276010, 7834055164, 8032114736, 8229454725,
  8426075132, 8621975957, 8817157201, 9011618864, 9205360948, 9398383454, 9590686384, 9782269740, 9973133525, 10163277740,
  10352702389, 10541407475, 10729393001, 10916658970, 11103205387, 11289032256, 11474139581, 11658527368, 11842195621, 12025144345,
  12207373547, 12388883231, 12569673404, 12749744073, 12929095243, 13107726922, 13285639116, 13462831832, 13639305078, 13815058861,
  13990093189, 14164408069, 14338003510, 14510879519, 14683036104, 14854473273, 15025191034, 15195189396, 15364468366, 15533027953,
  15700868164, 15867989009, 16034390493, 16200072624, 16365035410, 16529278859, 16692802977, 16855607770, 17017693245, 17179059408,
  17339706264, 17499633818, 17658842074, 17817331036, 17975100707, 18132151090, 18288482186, 18444093997, 18598986522, 18753159760,
  18906613709, 19059348366, 19211363726, 19362659784, 19513236532, 19663093962, 19812232064, 19960650825, 20108350232, 20255330270,
  20401590922, 20547132171, 20691953998, 20836056384, 20979439309, 21122102751, 21264046689, 21405271102, 21545775967, 21685561261,
  21824626963, 21962973049, 22100599498, 22237506287, 22373693394, 22509160798, 22643908478, 22777936413, 22911244583, 23043832969,
  23175701552, 23306850314, 23437279238, 23566988309, 23695977511, 23824246830, 23951796254, 24078625770, 24204735368, 24330125038,
  24454794772, 24578744563, 24701974405, 24824484294, 24946274227, 25067344202, 25187694219, 25307324279, 25426234384, 25544424538,
  25661894747, 25778645019, 25894675361, 26009985784, 26124576300, 26238446922, 26351597665, 26464028544, 26575739578, 26686730785,
  26797002186, 26906553803, 27015385659, 27123497778, 27230890187, 27337562912, 27443515982, 27548749427, 27653263276, 27757057562,
  27860132317, 27962487574, 28064123368, 28165039735, 28265236710, 28364714330, 28463472633, 28561511657, 28658831440, 28755432022,
  28851313441, 28946475738, 29040918952, 29134643123, 29227648292, 29319934498, 29411501780, 29502350178, 29592479731, 29681890477,
  29770582454, 29858555699, 29945810249, 30032346138, 30118163401, 30203262071, 30287642179, 30371303755, 30454246827, 30536471422,
  30617977565, 30698765278, 30778834581, 30858185492, 30936818025, 31014732193, 31091928006, 31168405469, 31244164585, 31319205352,
  31393527766, 31467131818, 31540017495, 31612184778, 31683633645, 31754364069, 31824376016, 31893669448, 31962244319, 32030100579,
  32097238170, 32163657027, 32229357078, 32294338242, 32358600432, 32422143550, 32484967491, 32547072138, 32608457365, 32669123035,
  32729068999, 32788295095, 32846801149, 32904586972, 32961652361, 33017997095, 33073620935, 33128523661, 33182705072, 33236164983,
  33288903225, 33340919646, 33392214109, 33442786498, 33492636708, 33541764648, 33590170242, 33637853428, 33684814157, 33731052394,
  33776568117, 33821361316, 33865431992, 33908780160, 33951405845, 33993309082, 34034489918, 34074948411, 34114684626, 34153698639,
  34191990535, 34229560408, 34266408361, 34302534503, 34337938951, 34372621830, 34406583272, 34439823415, 34472342404, 34504140390,
  34535217528, 34565573979, 34595209909, 34624125488, 34652320891, 34679796295, 34706551882, 34732587841, 34757904375, 34782501686,
  34806379980, 34829539462, 34851980338, 34873702814, 34894707096, 34914993390, 34934561905, 34953412849, 34971546428, 34988962845,
  35005662301, 35021644994, 35036911119, 35051460866, 35065294424, 35078411975, 35090813697, 35102499764, 35113470344, 35123725599,
  35133265685, 35142090752, 35150200946, 35157596407, 35164277265, 35170243643, 35175495654, 35180033402, 35183856983, 35186966481,
  35189361971, 35191043516, 35192011167, 35192264964, 35191804935, 35190631094, 35188743442, 35186141967, 35182826644, 35178797429,
  35174054265, 35168597077, 35162425774, 35155540248, 35147940370, 35139625996, 35130596959, 35120853073, 35110394131, 35099219904,
  35087330141, 35074724566, 35061402879, 35047364754, 35032609839, 35017137754, 35000948092, 34984040414, 34966414253, 34948069108,
  34929004445, 34909219695, 34888714252, 34867487472, 34845538669, 34822867117, 34799472044, 34775352634, 34750508021, 34724937288,
  34698639464, 34671613521, 34643858369, 34615372855, 34586155757, 34556205778, 34525521544, 34494101596, 34461944382, 34429048251,
  34395411442, 34361032074, 34325908130, 34290037440, 34253417660, 34216046236, 34177925290, 34139056990, 34099443384, 34059086359,
  34017987847, 33976149744, 33933574629, 33890263720, 33846218844, 33801441790, 33755934310, 33709698119, 33662734894, 33615046276,
  33566633867, 33517499187, 33467643763, 33417069086, 33365776608, 33313767744, 33261043871, 33207606280, 33153456272, 33098595109,
  33043024015, 32986744176, 32929756689, 32872062662, 32813663165, 32754559227, 32694751838, 32634241949, 32573030470, 32511118272,
  32448506131, 32385194837, 32321185139, 32256477744, 32191073318, 32124972485, 32058176502, 31990687141, 31922504768, 31853629818,
  31784062568, 31713803249, 31642852167, 31571209463, 31498875233, 31425850256, 31352134528, 31277727997, 31202630563, 31126842078,
  31050362344, 30973191113, 30895328219, 30816773311, 30737525985, 30657585785, 30576952340, 30495625083, 30413603392, 30330886733,
  30247474367, 30163365941, 30078560744, 29993057852, 29906856279, 29819954976, 29732352829, 29644048818, 29555041692, 29465330132,
  29374912747, 29283788073, 29191954746, 29099411148, 29006155585, 28912186280, 28817501638, 28722099853, 28625978628, 28529135997,
  28431569805, 28333277628, 28234257259, 28134506046, 28034021631, 27932801099, 27830841723, 27728140575, 27624694588, 27520500598,
  27415555277, 27309855128, 27203396534, 27096175726, 26988188774, 26879431597, 26769899895, 26659589372, 26548495338, 26436612895,
  26323936924, 26210462071, 26096182730, 25981093030, 25865186812, 25748457615, 25630898647, 25512502850, 25393262667, 25273170125,
  25152216796, 25030393751, 24907691509, 24784099982, 24659608401, 24534205269, 24407878168, 24280613692, 24152397290, 24023213065,
  23893043532, 23761869247, 23629668369, 23496415987, 23362082403, 23227273171, 23091996213, 22956238150, 22819979997, 22683229697,
  22545984368, 22408334706, 22270106410, 22131379766, 21992151763, 21852419347, 21712179424, 21571428855, 21430164459, 21288383009,
  21146075331, 21003244011, 20859885682, 20715996926, 20571574277, 20426614214, 20281106976, 20135055135, 19988455009, 19841302873,
  19693594919, 19545320825, 19396483150, 19247077930, 19097101109, 18946548579, 18795416165, 18643699624, 18491394639, 18338489896,
  18184987868, 18030884018, 17876173726, 17720852292, 17564914935, 17408444561, 17251509548, 17093928557, 16935711201, 16776837201,
  16617301057, 16457112556, 16296250610, 16134709425, 15972578119, 15809755498, 15646235382, 15482011495, 15317077400, 15151426541,
  14985052240, 14817964795, 14650140044, 14481570865, 14312249942, 14142187829, 13971358847, 13799755206, 13627387613, 13454229131,
  13280328953, 13105640220, 12930134677, 12753803318, 12576636865, 12398625822, 12219781299, 12040072384, 11859488797, 11678019996,
  11495655102, 11312405426, 11128236953, 10943137828, 10757095862, 10570132797, 10382219483, 10193290537, 10003386507, 9812480921,
  9620536663, 9427579594, 9233549553, 9038481964, 8842302431, 8645032156, 8446642347, 8247112181, 8046425749, 7844558777,
  7641485788, 7437187884, 7231641431, 7024821930, 6816705655, 6607260297, 6396481818, 6184314888, 5970727679, 5755686631,
  5539156011, 5321097624, 5101471691, 4880234656, 4657341094, 4432741666, 4206394926, 3978229010, 3748182119, 3516187226,
  3282170808, 3046052176, 2807742904, 2567144432, 2324151198, 2078632108, 1830446198, 1579431364, 1325398022, 1068123650,
  807336588, 542705057, 273808592, 0]

private def c170_out : List Nat :=
[0, 190619998, 380631839, 570035460, 758830797, 947017789, 1134596375, 1321566496, 1507928094, 1693681112,
  1878825495, 2063361188, 2247288139, 2430606296, 2613315608, 2795416025, 2976907499, 3157789984, 3338063433, 3517727802,
  3696783047, 3875229126, 4053065997, 4230293621, 4406911958, 4582920970, 4758320620, 4933110873, 5107291694, 5280863049,
  5453824905, 5626177231, 5797919996, 5969053171, 6139576726, 6309490634, 6478794868, 6647489402, 6815574211, 6983049271,
  7149914558, 7316170050, 7481815724, 7646851560, 7811277536, 7975093633, 8138299831, 8300896112, 8462882457, 8624258848,
  8785025268, 8945181700, 9104728127, 9263664533, 9421990902, 9579707219, 9736813468, 9893309633, 10049195700, 10204471653,
  10359137476, 10513193155, 10666638674, 10819474018, 10971699171, 11123314117, 11274318840, 11424713323, 11574497549, 11723671501,
  11872235160, 12020188507, 12167531523, 12314264188, 12460386480, 12605898377, 12750799857, 12895090895, 13038771466, 13181841543,
  13324301099, 13466150105, 13607388530, 13748016341, 13888033505, 14027439986, 14166235747, 14304420748, 14441994947, 14578958301,
  14715310763, 14851052285, 14986182816, 15120702302, 15254610687, 15387907911, 15520593911, 15652668622, 15784131975, 15914983896,
  16045224309, 16174853134, 16303870286, 16432275676, 16560069210, 16687250790, 16813820313, 16939777670, 17065122747, 17189855424,
  17313975575, 17437483066, 17560377757, 17682659502, 17804328144, 17925383520, 18045825456, 18165653789, 18284868366, 18403469044,
  18521455693, 18638828193, 18755586432, 18871730307, 18987259723, 19102174594, 19216474841, 19330160395, 19443231194, 19555687183,
  19667528315, 19778754550, 19889365857, 19999362210, 20108743591, 20217509988, 20325661396, 20433197817, 20540119258, 20646425733,
  20752117262, 20857193871, 20961655592, 21065502464, 21168734530, 21271351839, 21373354444, 21474742404, 21575515782, 21675674647,
  21775219071, 21874149131, 21972464908, 22070166487, 22167253957, 22263727412, 22359586948, 22454832665, 22549464668, 22643483064,
  22736887963, 22829679479, 22921857728, 23013422831, 23104374909, 23194714087, 23284440491, 23373554250, 23462055495, 23549944358,
  23637220974, 23723885479, 23809938011, 23895378709, 23980207714, 24064425167, 24148031210, 24231025987, 24313409642, 24395182319,
  24476344164, 24556895322, 24636835938, 24716166157, 24794886125, 24872995987, 24950495887, 25027385970, 25103666379, 25179337256,
  25254398743, 25328850981, 25402694108, 25475928262, 25548553579, 25620570194, 25691978239, 25762777847, 25832969156, 25902552300,
  25971527410, 26039894615, 26107654039, 26174805805, 26241350030, 26307286829, 26372616315, 26437338597, 26501453780, 26564961964,
  26627863245, 26690157713, 26751845454, 26812926548, 26873401071, 26933269091, 26992530673, 27051185875, 27109234749, 27166677340,
  27223513688, 27279743825, 27335367779, 27390385571, 27444797214, 27498602713, 27551802066, 27604395263, 27656382285, 27707763104,
  27758537684, 27808705980, 27858267937, 27907223491, 27955572568, 28003315083, 28050450941, 28096980037, 28142902255, 28188217467,
  28232925534, 28277026303, 28320519610, 28363405277, 28405683113, 28447352915, 28488414463, 28528867525, 28568711852, 28607947181,
  28646573233, 28684589711, 28721996302, 28758792676, 28794978483, 28830553355, 28865516905, 28899868726, 28933608389, 28966735444,
  28999249418, 29031149816, 29062436116, 29093107773, 29123164213, 29152604835, 29181429010, 29209636077, 29237225345, 29264196088,
  29290547546, 29316278921, 29341389376, 29365878033, 29389743970, 29412986217, 29435603754, 29457595508, 29478960347, 29499697076,
  29519804431, 29539281072, 29558125576, 29576336423, 29593911986, 29610850505, 29627153446, 29642822257, 29657858728, 29672264800,
  29686041847, 29699191223, 29711714240, 29723612216, 29734886449, 29745538220, 29755568790, 29764979377, 29773771205, 29781945480,
  29789503388, 29796446098, 29802774732, 29808490368, 29813594118, 29818087129, 29821970421, 29825244967, 29827911833, 29829972036,
  29831426603, 29832276683, 29832523208, 29832167061, 29831209136, 29829650364, 29827491600, 29824733679, 29821377417, 29817423610,
  29812873035, 29807726479, 29801984711, 29795648447, 29788718386, 29781195236, 29773079686, 29764372467, 29755074228, 29745185502,
  29734706865, 29723638874, 29711982614, 29699738141, 29686905980, 29673486638, 29659480599, 29644888327, 29629710264, 29613946832,
  29597598430, 29580665401, 29563148102, 29545046868, 29526362011, 29507093821, 29487242566, 29466808455, 29445791711, 29424192533,
  29402011097, 29379247557, 29355902004, 29331974545, 29307465261, 29282374210, 29256701424, 29230446913, 29203610659, 29176192620,
  29148192688, 29119610770, 29090446747, 29060700472, 29030371773, 28999460450, 28967966792, 28935891488, 28903234157, 28869994476,
  28836172006, 28801766276, 28766776877, 28731203278, 28695044917, 28658301759, 28620973174, 28583058500, 28544557042, 28505468069,
  28465790819, 28425524493, 28384668357, 28343221540, 28301183135, 28258552196, 28215327844, 28171509056, 28127094767, 28082083983,
  28036475557, 27990268637, 27943462101, 27896054668, 27848045010, 27799431753, 27750213476, 27700388830, 27649956293, 27598914291,
  27547261198, 27494995332, 27442115088, 27388618671, 27334504226, 27279769838, 27224413729, 27168433962, 27111828226, 27054594462,
  26996730467, 26938233832, 26879102316, 26819333335, 26758924530, 26697873117, 26636176454, 26573831744, 26510836084, 26447186495,
  26382879872, 26317912978, 26252282484, 26185984942, 26119016778, 26051374301, 25983053650, 25914050964, 25844362078, 25773982664,
  25702908222, 25631134068, 25558655320, 25485466890, 25411563464, 25336939490, 25261589160, 25185506453, 25108684962, 25031117952,
  24952798333, 24873718623, 24793870908, 24713246797, 24631837370, 24549633133, 24466623876, 24382798615, 24298145474, 24212651524,
  24126302596, 24039082993, 23950975138, 23861959042, 23772010647, 23681674451, 23590948714, 23499893275, 23408535379, 23316780606,
  23224627153, 23132068931, 23039108366, 22945743598, 22851972746, 22757793910, 22663200783, 22568195816, 22472777049, 22376942499,
  22280690165, 22184013502, 22086905879, 21989374340, 21891426011, 21793040280, 21694210289, 21594952586, 21495260278, 21395135905,
  21294601157, 21193620258, 21092186064, 20990301066, 20887972693, 20785188739, 20681946774, 20578244329, 20474078927, 20369448049,
  20264354248, 20158794976, 20052762479, 19946254101, 19839272430, 19731814777, 19623889063, 19515481905, 19406574316, 19297174236,
  19187278781, 19076978643, 18966099519, 18854721692, 18742842148, 18630457830, 18517565641, 18404162439, 18290245039, 18175810211,
  18060848778, 17945363323, 17829350475, 17712806813, 17595728867, 17478113113, 17359949786, 17241241454, 17121984432, 17002174991,
  16881809319, 16760877089, 16639380857, 16517316654, 16394680421, 16271468045, 16147675346, 16023298077, 15898331917, 15772765546,
  15646601433, 15519835035, 15392461728, 15264476807, 15135875486, 15006740665, 14877140717, 14746894297, 14616011012, 14484470578,
  14352267488, 14219411523, 14085881589, 13951671886, 13816871524, 13681379304, 13545189038, 13408294443, 13270689074, 13132366368,
  12993319639, 12853559178, 12713060813, 12571817415, 12429821659, 12287084091, 12143579021, 11999298650, 11854253677, 11708417154,
  11561838263, 11414470135, 11266284503, 11117272351, 10967424389, 10816731109, 10665203608, 10512810961, 10359542874, 10205388793,
  10050337822, 9894401258, 9737545071, 9579757389, 9421026007, 9261372649, 9100768146, 8939147097, 8776550030, 8612950451,
  8448311225, 8282658187, 8115931154, 7948165525, 7779286878, 7609316387, 7438225231, 7265992557, 7092602423, 6918030521,
  6742251338, 6565245938, 6386990646, 6207460919, 6026632987, 5844474489, 5660981336, 5476098140, 5289793011, 5102032325,
  4912780276, 4721998592, 4529647408, 4335683076, 4140060068, 3942728932, 3743648096, 3542745557, 3339959357, 3135222289,
  2928460627, 2719593445, 2508532042, 2295177532, 2079423963, 1861139763, 1640183371, 1416391916, 1189574790, 959508039,
  725917855, 488468877, 246733477, 0]

private def c171_out : List Nat :=
[0, 187653259, 374707644, 561163132, 747019703, 932277337, 1116936014, 1300995716, 1484456426, 1667318127,
  1849580804, 2031244441, 2212309025, 2392774542, 2572640980, 2751908328, 2930576575, 3108645711, 3286115726, 3462986613,
  3639258364, 3814930972, 3990004431, 4164478736, 4338353882, 4511629866, 4684306684, 4856384334, 5027862814, 5198742122,
  5369022259, 5538703224, 5707785018, 5876267643, 6044151100, 6211435392, 6378120521, 6544206491, 6709693306, 6874580970,
  7038869487, 7202558863, 7365649102, 7528140210, 7690032193, 7851325057, 8012018808, 8172113452, 8331608995, 8490505444,
  8648802805, 8806501084, 8963600288, 9120100423, 9276001495, 9431303510, 9586006474, 9740110391, 9893615267, 10046521107,
  10198827914, 10350535692, 10501644444, 10652154173, 10802064880, 10951376567, 11100089234, 11248202880, 11395717503, 11542633102,
  11688949672, 11834667209, 11979785708, 12124305161, 12268225560, 12411546895, 12554269154, 12696392325, 12837916394, 12978841344,
  13119167157, 13258893813, 13398021290, 13536549564, 13674478608, 13811808394, 13948538891, 14084670065, 14220201880, 14355134297,
  14489467274, 14623200766, 14756334725, 14888869100, 15020803835, 15152138873, 15282874151, 15413009602, 15542545157, 15671480740,
  15799816273, 15927551671, 16054686846, 16181221704, 16307156145, 16432490064, 16557223349, 16681355883, 16804887541, 16927818192,
  17050147696, 17171875906, 17293002667, 17413527813, 17533451188, 17652772645, 17771492046, 17889609264, 18007124184, 18124036699,
  18240346710, 18356054127, 18471158867, 18585660854, 18699560021, 18812856308, 18925549663, 19037640039, 19149127398, 19260011708,
  19370292943, 19479971085, 19589046121, 19697518045, 19805386857, 19912652562, 20019315172, 20125374703, 20230831178, 20335684626,
  20439935080, 20543582580, 20646627170, 20749068898, 20850907819, 20952143990, 21052777473, 21152808335, 21252236646, 21351062480,
  21449285915, 21546907034, 21643925922, 21740342667, 21836157362, 21931370102, 22025980985, 22119990114, 22213397592, 22306203526,
  22398408025, 22490011204, 22581013176, 22671414057, 22761213965, 22850413021, 22939011346, 23027009063, 23114406297, 23201203175,
  23287399824, 23372996372, 23457992949, 23542389685, 23626186712, 23709384160, 23791982162, 23873980850, 23955380356, 24036180813,
  24116382353, 24195985108, 24274989210, 24353394789, 24431201976, 24508410901, 24585021693, 24661034479, 24736449386, 24811266539,
  24885486062, 24959108076, 25032132702, 25104560058, 25176390260, 25247623426, 25318259675, 25388299125, 25457741891, 25526588083,
  25594837809, 25662491173, 25729548276, 25796009214, 25861874082, 25927142972, 25991815970, 26055893158, 26119374613, 26182260406,
  26244550605, 26306245271, 26367344460, 26427848223, 26487756604, 26547069643, 26605787371, 26663909815, 26721436995, 26778368925,
  26834705612, 26890447057, 26945593253, 27000144187, 27054099836, 27107460169, 27160225148, 27212394725, 27263968845, 27314947441,
  27365330439, 27415117755, 27464309294, 27512904952, 27560904613, 27608308153, 27655115435, 27701326311, 27746940622, 27791958195,
  27836378845, 27880202376, 27923428576, 27966057222, 28008088074, 28049520880, 28090355373, 28130591269, 28170228268, 28209266056,
  28247704300, 28285542650, 28322780737, 28359418174, 28395454555, 28430889454, 28465722424, 28499952996, 28533580679, 28566604959,
  28599025297, 28630841129, 28662051864, 28692656884, 28722655542, 28752047161, 28780831032, 28809006414, 28836572531, 28863528569,
  28889873676, 28915606959, 28940727480, 28965234256, 28989126253, 29012402385, 29035061507, 29057102413, 29078523827, 29099324400,
  29119502697, 29139057191, 29157986247, 29176288099, 29193964157, 29211015814, 29227444442, 29243251757, 29258439624, 29273009344,
  29286962200, 29300299433, 29313022290, 29325132001, 29336629776, 29347516807, 29357794244, 29367463243, 29376524943, 29384980463,
  29392830905, 29400077326, 29406720738, 29412762189, 29418202761, 29423043410, 29427285047, 29430928673, 29433975244, 29436425725,
  29438281202, 29439542546, 29440210580, 29440286137, 29439770089, 29438663232, 29436966342, 29434680177, 29431805476, 29428342958,
  29424293354, 29419657375, 29414435683, 29408628920, 29402237739, 29395262775, 29387704704, 29379564121, 29370841506, 29361537383,
  29351652255, 29341187153, 29330142084, 29318517522, 29306313922, 29293531719, 29280171326, 29266233136, 29251717521, 29236624832,
  29220955364, 29204709425, 29187887303, 29170489263, 29152515548, 29133966380, 29114841921, 29095142349, 29074867819, 29054018462,
  29032594387, 29010595641, 28988022287, 28964874364, 28941151887, 28916854846, 28891983208, 28866536915, 28840515883, 28813919963,
  28786749022, 28759002900, 28730681411, 28701784344, 28672311460, 28642263006, 28611639628, 28580440908, 28548666486, 28516315886,
  28483388602, 28449884188, 28415802079, 28381141677, 28345902910, 28310085114, 28273687593, 28236709619, 28199150429, 28161009227,
  28122285183, 28082977532, 28043085371, 28002607761, 27961543727, 27919892359, 27877652604, 27834823369, 27791403630, 27747392211,
  27702788231, 27657590540, 27611797829, 27565408744, 27518421885, 27470835805, 27422649129, 27373860310, 27324467750, 27274469798,
  27223864749, 27172650975, 27120826658, 27068389921, 27015338827, 26961671576, 26907386210, 26852480399, 26796952063, 26740798980,
  26684018724, 26626609034, 26568567310, 26509891174, 26450577828, 26390624612, 26330028716, 26268787222, 26206897136, 26144355341,
  26081158588, 26017303536, 25952786725, 25887604573, 25821753379, 25755229274, 25688028388, 25620146550, 25551579427, 25482322514,
  25412371124, 25341720372, 25270365171, 25198300206, 25125519928, 25052018531, 24977790000, 24902827934, 24827125607, 24750675940,
  24673471463, 24595504278, 24516766012, 24437247766, 24356940071, 24275832744, 24193914835, 24111174505, 24027598869, 23943173809,
  23857883687, 23771710996, 23684635830, 23596634238, 23508246577, 23419471115, 23330306112, 23240811407, 23151014246, 23060820207,
  22970227488, 22879230000, 22787830169, 22696026135, 22603816017, 22511197916, 22418165523, 22324721290, 22230863257, 22136589441,
  22041897841, 21946781912, 21851235023, 21755264218, 21658876623, 21562051626, 21464782369, 21367085400, 21268953826, 21170390187,
  21071416173, 20971996008, 20872122548, 20771798285, 20671030646, 20569807426, 20468126195, 20365984485, 20263379818, 20160309674,
  20056776607, 19952778069, 19848306306, 19743358662, 19637937725, 19532040806, 19425675826, 19318829402, 19211482548, 19103643202,
  18995308481, 18886569077, 18777250687, 18667433595, 18557114785, 18446291201, 18334959746, 18223117278, 18110760612, 17997886519,
  17884485820, 17770561099, 17656108985, 17541126058, 17425608846, 17309553826, 17192951233, 17075803635, 16958107347, 16839858640,
  16721053702, 16601682206, 16481746708, 16361243240, 16240167741, 16118516099, 15996284134, 15873467599, 15750062173, 15626056536,
  15501453157, 15376247493, 15250434921, 15124010735, 14996970148, 14869396061, 14741356847, 14612671161, 14483348611, 14353368911,
  14222726555, 14091431324, 13959462124, 13826813155, 13693573527, 13559642041, 13425012509, 13289678648, 13153634013, 13016872041,
  12879386046, 12741186319, 12602248688, 12462566024, 12322131002, 12180954168, 12039009833, 11896290197, 11752805958, 11608530169,
  11463512013, 11317704619, 11171079722, 11023628304, 10875341076, 10726208530, 10576241763, 10425409850, 10273702497, 10121109150,
  9967618913, 9813243083, 9657947630, 9501720682, 9344550034, 9186457410, 9027413641, 8867353326, 8706316993, 8544278149,
  8381199657, 8217107354, 8051941055, 7885736160, 7718418247, 7550008490, 7380478069, 7209806129, 7037976729, 6864965561,
  6690747112, 6515302446, 6338607888, 6160638895, 5981371697, 5800773933, 5618841514, 5435519052, 5250774657, 5064574705,
  4876883390, 4687662440, 4496871990, 4304468392, 4110406118, 3914635716, 3717115614, 3517773809, 3316548343, 3113372010,
  2908171082, 2700864635, 2491363967, 2279570191, 2065377356, 1848653891, 1629258233, 1407027512, 1181771120, 953265103,
  721235653, 485347409, 245172743, 0]

private def c172_m0 : List Nat :=
[0, 185421821, 370251537, 554489157, 738134690, 921188145, 1103649532, 1285518862, 1466796146, 1647481397,
  1827574627, 2007075849, 2185985078, 2364302328, 2542027615, 2719160954, 2895702362, 3071651855, 3247009451, 3421775168,
  3595949025, 3769531041, 3942521235, 4114919628, 4286726240, 4457941092, 4628564206, 4798595604, 4968035308, 5136883341,
  5305139726, 5472804486, 5639877646, 5806359229, 5972249260, 6137547764, 6302254765, 6466370288, 6629894359, 6792827002,
  6955168243, 7116918108, 7278076622, 7438643810, 7598619697, 7758004308, 7916797669, 8074999804, 8232610738, 8389630496,
  8546059101, 8701896577, 8857142947, 9011798235, 9165862462, 9319335651, 9472217823, 9624508998, 9776209196, 9927318437,
  10077836739, 10227764120, 10377100596, 10525846183, 10674000895, 10821564746, 10968537749, 11114919915, 11260711253, 11405911773,
  11550521481, 11694540383, 11837968483, 11980805783, 12123052284, 12264707985, 12405772882, 12546246971, 12686130245, 12825422694,
  12964124306, 13102235068, 13239754963, 13376683973, 13513022075, 13648769246, 13783925457, 13918490679, 14052464878, 14185848017,
  14318640055, 14450840949, 14582450651, 14713469110, 14843896270, 14973732071, 15102976449, 15231629335, 15359690655, 15487160330,
  15614038277, 15740324405, 15866018619, 15991120818, 16115630893, 16239548730, 16362874206, 16485607192, 16607747549, 16729295132,
  16850249784, 16970611358, 17090379715, 17209554726, 17328136269, 17446124233, 17563518518, 17680319032, 17796525690, 17912138415,
  18027157137, 18141581794, 18255412330, 18368648696, 18481290851, 18593338759, 18704792391, 18815651725, 18925916745, 19035587441,
  19144663808, 19253145847, 19361033565, 19468326975, 19575026094, 19681130945, 19786641556, 19891557960, 19995880195, 20099608305,
  20202742338, 20305282346, 20407228385, 20508580516, 20609338804, 20709503316, 20809074124, 20908051304, 21006434934, 21104225096,
  21201421876, 21298025363, 21394035647, 21489452823, 21584276988, 21678508243, 21772146689, 21865192431, 21957645575, 22049506232,
  22140774513, 22231450530, 22321534398, 22411026232, 22499926150, 22588234271, 22675950715, 22763075602, 22849609055, 22935551196,
  23020902149, 23105662038, 23189830987, 23273409122, 23356396567, 23438793448, 23520599889, 23601816016, 23682441952, 23762477822,
  23841923749, 23920779856, 23999046265, 24076723096, 24153810470, 24230308505, 24306217318, 24381537024, 24456267738, 24530409571,
  24603962634, 24676927035, 24749302880, 24821090275, 24892289330, 24962900151, 25032922841, 25102357501, 25171204226, 25239463110,
  25307134241, 25374217704, 25440713583, 25506621957, 25571942900, 25636676482, 25700822768, 25764381817, 25827353684, 25889738418,
  25951536062, 26012746655, 26073370228, 26133406808, 26192856414, 26251719059, 26309994751, 26367683489, 26424785269, 26481300078,
  26537227897, 26592568698, 26647322446, 26701489096, 26755068597, 26808060889, 26860465901, 26912283555, 26963513763, 27014156427,
  27064211439, 27113678682, 27162558027, 27210849335, 27258552457, 27305667232, 27352193486, 27398131035, 27443479680, 27488239211,
  27532409404, 27575990022, 27618980813, 27661381512, 27703191838, 27744411495, 27785040171, 27825077539, 27864523253, 27903376950,
  27941638250, 27979306754, 28016382044, 28052863681, 28088751206, 28124044139, 28158741978, 28192844198, 28226350248, 28259259553,
  28291571512, 28323285496, 28354400849, 28384916883, 28414832880, 28444148089, 28472861724, 28500972963, 28528480946, 28555384771,
  28581683493, 28607376121, 28632461616, 28656938884, 28680806776, 28704064079, 28726709514, 28748741727, 28770159281, 28790960647,
  28811144189, 28830708142, 28849653874, 28867982734, 28885696054, 28902795149, 28919281672, 28935157426, 28950423655, 28965081585,
  28979132399, 28992577287, 29005417423, 29017653961, 29029288039, 29040320751, 29050753198, 29060586465, 29069821618, 29078459705,
  29086501731, 29093948656, 29100801475, 29107061218, 29112728791, 29117805054, 29122290958, 29126187408, 29129495320, 29132215729,
  29134349457, 29135897280, 29136859983, 29137238390, 29137033250, 29136245292, 29134875228, 29132923751, 29130391534, 29127279263,
  29123587603, 29119317172, 29114468568, 29109042401, 29103039262, 29096459783, 29089304517, 29081573901, 29073268417, 29064388528,
  29054935220, 29044908461, 29034308685, 29023136307, 29011391721, 28999075301, 28986187401, 28972728354, 28958698472, 28944098013,
  28928927247, 28913186424, 28896875771, 28879995496, 28862545783, 28844526760, 28825938567, 28806781324, 28787055128, 28766760052,
  28745896110, 28724463331, 28702461719, 28679891256, 28656751899, 28633043582, 28608766214, 28583919680, 28558503799, 28532518406,
  28505963311, 28478838297, 28451143122, 28422877518, 28394041698, 28364636274, 28334660799, 28304114884, 28272998026, 28241309691,
  28209049406, 28176216577, 28142810582, 28108831318, 28074278097, 28039150196, 28003446862, 27967167308, 27930310714, 27892876225,
  27854863051, 27816270267, 27777096911, 27737341984, 27697004554, 27656083546, 27614577845, 27572486406, 27529808031, 27486541817,
  27442686593, 27398241031, 27353203757, 27307573353, 27261348352, 27214527361, 27167108815, 27119091098, 27070472543, 27021251429,
  26971426110, 26920994752, 26869955463, 26818306291, 26766045422, 26713170882, 26659680328, 26605571668, 26550842666, 26495490885,
  26439514052, 26382909556, 26325675008, 26267807600, 26209304664, 26150163379, 26090380819, 26029953984, 25968879749, 25907154858,
  25844775965, 25781739606, 25718042194, 25653680024, 25588649226, 25522945927, 25456565955, 25389504978, 25321758492, 25253321812,
  25184190058, 25114358145, 25043820766, 24972572379, 24900607186, 24827919183, 24754501980, 24680348865, 24605452775, 24529806259,
  24453401438, 24376229963, 24298282960, 24219550990, 24140023904, 24059690788, 23978539845, 23896558240, 23813731908, 23730045276,
  23645480911, 23560018994, 23473635686, 23386868013, 23299714271, 23212172728, 23124241644, 23035980858, 22947417615, 22858457495,
  22769098695, 22679335126, 22589169214, 22498599099, 22407622900, 22316238718, 22224440244, 22132229930, 22039605816, 21946565919,
  21853108238, 21759226228, 21664913258, 21570176372, 21475022696, 21379431618, 21283396280, 21186933230, 21090035575, 20992705855,
  20894965760, 20796779514, 20698139973, 20599049629, 20499515909, 20399526608, 20299079296, 20198171504, 20096800756, 19994964531,
  19892665383, 19789900764, 19686662920, 19582949195, 19478762177, 19374099177, 19268968116, 19163355611, 19057242676, 18950637249,
  18843536447, 18736030962, 18627946491, 18519363317, 18410278426, 18300688761, 18190591225, 18079982676, 17968859929, 17857219755,
  17745052975, 17632362173, 17519143978, 17405394970, 17291111677, 17176290576, 17060921902, 16945008223, 16828545854, 16711531066,
  16593960047, 16475822470, 16357120891, 16237851342, 16118009762, 15997592039, 15876593993, 15755011377, 15632839870, 15510068152,
  15386698692, 15262726947, 15138148294, 15012958027, 14887151359, 14760811191, 14634005896, 14506554129, 14378465498, 14249719717,
  14120311280, 13990249968, 13859514687, 13728099637, 13596093928, 13463396361, 13330000748, 13195900806, 13061090090, 12925562037,
  12789309961, 12652344153, 12514640441, 12376191696, 12236990593, 12097047678, 11956337262, 11814851545, 11672601225, 11529559355,
  11385775118, 11241201643, 11095810665, 10949593166, 10802539857, 10654641230, 10505908382, 10356310388, 10205836954, 10054477526,
  9902221208, 9749079297, 9595017763, 9440024734, 9284088005, 9127229300, 8969419450, 8810593054, 8650790640, 8489985714,
  8328141141, 8165282757, 8001350377, 7836379401, 7670295407, 7503119569, 7334823067, 7165385046, 6994789565, 6823012316,
  6650027786, 6475817039, 6300356400, 6123621326, 5945588047, 5766224202, 5585525702, 5403437159, 5219926683, 5034960650,
  4848503254, 4660516223, 4470959692, 4279790013, 4086961658, 3892425175, 3696138992, 3498031106, 3298039559, 3096097145,
  2892130136, 2686057608, 2477790858, 2267231001, 2054272085, 1838782539, 1620620800, 1399623998, 1175601525, 948329427,
  717533896, 482879571, 243938824, 0]

private def c172_out : List Nat :=
[0, 185412790, 370233503, 554462148, 738098733, 921143268, 1103595763, 1285456230, 1466724680, 1647401125,
  1827485578, 2006978052, 2185878562, 2364187122, 2541903748, 2719028456, 2895561262, 3071502184, 3246851239, 3421608445,
  3595773821, 3769347386, 3942329160, 4114719163, 4286517416, 4457723940, 4628338757, 4798361889, 4967793358, 5136633188,
  5304881401, 5472538022, 5639603074, 5806076581, 5971958568, 6137249060, 6301948082, 6466055659, 6629571816, 6792496578,
  6954829971, 7116572020, 7277722751, 7438282189, 7598250360, 7757627289, 7916413001, 8074607520, 8232210872, 8389223081,
  8545644171, 8701474166, 8856713090, 9011360965, 9165417814, 9318883659, 9471758521, 9624042421, 9775735379, 9926837415,
  10077348547, 10227268792, 10376598167, 10525336689, 10673484371, 10821041228, 10968007272, 11114382514, 11260166964, 11405360631,
  11549963522, 11693975643, 11837396997, 11980227588, 12122467416, 12264116480, 12405174776, 12545642300, 12685519045, 12824805002,
  12963500159, 13101604502, 13239118015, 13376040679, 13512372472, 13648113370, 13783263346, 13917822369, 14051790406, 14185167420,
  14317953371, 14450148215, 14581751904, 14712764387, 14843185608, 14973015508, 15102254022, 15230901082, 15358956613, 15486420537,
  15613292770, 15739573222, 15865261798, 15990358397, 16114862910, 16238775222, 16362095211, 16484822748, 16606957695, 16728499905,
  16849449222, 16969805499, 17089568598, 17208738389, 17327314750, 17445297570, 17562686749, 17679482195, 17795683824, 17911291558,
  18026305328, 18140725071, 18254550731, 18367782260, 18480419616, 18592462764, 18703911675, 18814766326, 18925026701, 19034692791,
  19143764590, 19252242100, 19360125328, 19467414286, 19574108992, 19680209468, 19785715742, 19890627848, 19994945824, 20098669714,
  20201799565, 20304335429, 20406277363, 20507625428, 20608379687, 20708540209, 20808107066, 20907080333, 21005460088, 21103246414,
  21200439397, 21297039124, 21393045687, 21488459181, 21583279702, 21677507351, 21771142230, 21864184442, 21956634095, 22048491299,
  22139756165, 22230428806, 22320509336, 22409997870, 22498894526, 22587199423, 22674912680, 22762034419, 22848564761, 22934503830,
  23019851748, 23104608640, 23188774630, 23272349844, 23355334406, 23437728441, 23519532074, 23600745430, 23681368633, 23761401808,
  23840845077, 23919698563, 23997962388, 24075636673, 24152721538, 24229217101, 24305123479, 24380440788, 24455169141, 24529308651,
  24602859427, 24675821578, 24748195210, 24819980429, 24891177345, 24961786063, 25031806688, 25101239319, 25170084052, 25238340979,
  25306010190, 25373091770, 25439585802, 25505492365, 25570811533, 25635543376, 25699687959, 25763245341, 25826215577, 25888598716,
  25950394801, 26011603870, 26072225955, 26132261082, 26191709271, 26250570535, 26308844881, 26366532309, 26423632814, 26480146383,
  26536072997, 26591412628, 26646165241, 26700330792, 26753909228, 26806900490, 26859304507, 26911121201, 26962350483, 27012992255,
  27063046410, 27112512830, 27161391386, 27209681940, 27257384342, 27304498431, 27351024033, 27396960964, 27442309025, 27487068006,
  27531237682, 27574817817, 27617808159, 27660208442, 27702018385, 27743237693, 27783866053, 27823903138, 27863348602, 27902202083,
  27940463200, 27978131553, 28015206725, 28051688276, 28087575748, 28122868661, 28157566513, 28191668777, 28225174904, 28258084319,
  28290396420, 28322110578, 28353226136, 28383742407, 28413658673, 28442974183, 28471688151, 28499799755, 28527308134, 28554212387,
  28580511568, 28606204687, 28631290703, 28655768524, 28679636999, 28702894917, 28725540998, 28747573887, 28768992149, 28789794253,
  28809978564, 28829543316, 28848489877, 28866819597, 28884533807, 28901633821, 28918121293, 28933998025, 28949265262, 28963924228,
  28977976107, 28991422090, 29004263349, 29016501039, 29028136297, 29039170216, 29049603899, 29059438429, 29068674873, 29077314279,
  29085357651, 29092805949, 29099660167, 29105921337, 29111590363, 29116668106, 29121155516, 29125053499, 29128362969, 29131084963,
  29133220301, 29134769760, 29135734124, 29136114218, 29135910790, 29135124569, 29133756267, 29131806576, 29129276170, 29126165734,
  29122475934, 29118207387, 29113360691, 29107936456, 29101935272, 29095357772, 29088204508, 29080475918, 29072172483, 29063294665,
  29053843451, 29043818809, 29033221173, 29022050957, 29010308556, 28997994344, 28985108674, 28971651879, 28957624271, 28943026107,
  28927857658, 28912119173, 28895810880, 28878932985, 28861485674, 28843469073, 28824883324, 28805728546, 28786004835, 28765712265,
  28744850849, 28723420616, 28701421570, 28678853693, 28655716942, 28632011251, 28607736529, 28582892660, 28557479464, 28531496776,
  28504944405, 28477822134, 28450129721, 28421866897, 28393033877, 28363631271, 28333658633, 28303115574, 28272001589, 28240316146,
  28208058771, 28175228870, 28141825821, 28107849521, 28073299281, 28038174379, 28002474062, 27966197542, 27929343999, 27891912578,
  27853902490, 27815312808, 27776142571, 27736390780, 27696056503, 27655138665, 27613636151, 27571547914, 27528872758, 27485609780,
  27441757808, 27397315513, 27352281523, 27306654418, 27260432732, 27213615072, 27166199872, 27118185517, 27069570339, 27020352617,
  26970530706, 26920102771, 26869066920, 26817421201, 26765163799, 26712292741, 26658805685, 26604700537, 26549975062, 26494626822,
  26438653544, 26382052617, 26324821653, 26266957843, 26208458519, 26149320860, 26089541940, 26029118759, 25968048191, 25906326981,
  25843951783, 25780919132, 25717225441, 25652867006, 25587839956, 25522140418, 25455764220, 25388707030, 25320964344, 25252531477,
  25183403548, 25113575474, 25043041946, 24971797423, 24899836107, 24827151992, 24753738690, 24679589489, 24604697325, 24529054746,
  24452653874, 24375486361, 24297543332, 24218815347, 24139292258, 24058963151, 23977816229, 23895838656, 23813016368, 23729333791,
  23644773492, 23559315653, 23472936434, 23386172850, 23299023197, 23211485743, 23123558748, 23035302051, 22946742898, 22857786867,
  22768432156, 22678672677, 22588510854, 22497944828, 22406972718, 22315592625, 22223798240, 22131592015, 22038971990, 21945936182,
  21852482590, 21758604669, 21664295789, 21569562992, 21474413405, 21378826417, 21282795169, 21186336208, 21089442643, 20992117012,
  20894381006, 20796198849, 20697563397, 20598477142, 20498947511, 20398962299, 20298519076, 20197615374, 20096248715, 19994416579,
  19892121520, 19789360990, 19686127235, 19582417599, 19478234670, 19373575759, 19268448787, 19162840371, 19056731525, 18950130187,
  18843033474, 18735532078, 18627451696, 18518872612, 18409791810, 18300206235, 18190112788, 18079508328, 17968389670, 17856753585,
  17744590894, 17631904182, 17518690077, 17404945158, 17290665954, 17175848943, 17060484358, 16944574768, 16828116489, 16711105790,
  16593538860, 16475405372, 16356707882, 16237442422, 16117604931, 15997191297, 15876197341, 15754618814, 15632451396, 15509683768,
  15386318398, 15262350743, 15137776179, 15012590001, 14886787422, 14760451343, 14633650137, 14506202459, 14378117917, 14249376225,
  14119971877, 13989914654, 13859183462, 13727772501, 13595770881, 13463077403, 13329685879, 13195590026, 13060783399, 12925259435,
  12789011448, 12652049729, 12514350107, 12375905451, 12236708437, 12096769611, 11956063284, 11814581656, 11672335426, 11529297645,
  11385517497, 11240948112, 11095561223, 10949347813, 10802298593, 10654404055, 10505675296, 10356081392, 10205612048, 10054256709,
  9902004480, 9748866658, 9594809214, 9439820274, 9283887634, 9127033018, 8969227257, 8810404950, 8650606625, 8489805789,
  8327965305, 8165111010, 8001182719, 7836215832, 7670135928, 7502964179, 7334671766, 7165237834, 6994646442, 6822873282,
  6649892841, 6475686183, 6300229633, 6123498649, 5945469459, 5766109703, 5585415292, 5403330838, 5219824452, 5034862508,
  4848409202, 4660426260, 4470873818, 4279708228, 4086883962, 3892351569, 3696069476, 3497965679, 3297978222, 3096039897,
  2892076978, 2686008539, 2477745879, 2267190111, 2054235284, 1838749827, 1620592177, 1399599464, 1175581080, 948313071,
  717521629, 482871393, 243934735, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 623 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 493 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 103810041 104614770 1000000 tailC_130_1024 493 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 344761684629 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    344761684629 * 804729 ^ 120 ≤ 2 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 623, (runPrimalTours 623 130 1024 120 (gsInitList180 623)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 623) (b := 130) (epsP := 1024) (s_sub_b := 493) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 103810041) (bp := 104614770) (p := 804729) (q := 1000000)
    (D := 1000000000) (A := 344761684629) (B := 2) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 623 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 453) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 623 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 452) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 623 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 451) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 623 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 451) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 623 172 44000 18 c171_out = c172_out := by
  have ha0 : runPrimalTours 623 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 623 172 44000 18 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 623 172 44000 t c171_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 623 172 44000 14 4 c171_out).trans
        ((congrArg (runPrimalTours 623 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 623 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 623 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 185411105 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 623 W14_D_FIN W14_EPS_172 (runCone 623 w14OuterCone c172_out) = 185411105 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 185411105 D24 (2510574 * 2510574) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 623 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 623 623 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 623 623 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 623, (gsSchedUQ24_180 623 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 623 w14OuterStages = (runPrimalTours 623 172 W14_EPS_172 18 (runPrimalTours 623 171 W14_EPS_172 3 (runPrimalTours 623 170 W14_EPS_172 7 (runPrimalTours 623 130 W14_EPS_PRE 120 (gsInitList180 623))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 623 w14OuterStages = (runPrimalTours 623 172 44000 18 (runPrimalTours 623 171 44000 3 (runPrimalTours 623 170 44000 7 (runPrimalTours 623 130 1024 120 (gsInitList180 623))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 623, (runPrimalTours 623 170 44000 7 (runPrimalTours 623 130 1024 120 (gsInitList180 623))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  have h2 : ∀ r ≤ 623, (runPrimalTours 623 171 44000 3 (runPrimalTours 623 170 44000 7 (runPrimalTours 623 130 1024 120 (gsInitList180 623)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 623 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 623) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 623) (le_refl 623)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 623) (le_refl 623)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 185411105 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 623 W14_D_FIN W14_EPS_172
            (runCone 623 w14OuterCone (gsSchedUQ24_180 623 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 623 W14_D_FIN W14_EPS_172 (runCone 623 w14OuterCone c172_out) := hmono_n
      _ = 185411105 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((185411105 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2510574 * 2510574 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
