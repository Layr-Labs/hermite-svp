import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 391` Hermite Multiplier (`gamma = 33428292 / 1000000 = 33.428292`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x16` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `117756011` (`gamma_exact = 33.428292 <= 33.428292`).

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
def W14_GAMMA_NUM : Nat := 33428292
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 16 W14_EPS_172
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
[0, 985096320, 1965140864, 2940133632, 3910074624, 4874963840, 5834801280, 6789586944, 7739320832, 8684002944,
  9623633280, 10558211840, 11487738624, 12412213632, 13331636864, 14246008320, 15155328000, 16059595904, 16958812032, 17852976384,
  18742088960, 19626149760, 20505158784, 21379116032, 22248021504, 23111875200, 23970677120, 24824427264, 25673125632, 26516772224,
  27355367040, 28188910080, 29017401344, 29840840832, 30659228544, 31472564480, 32280848640, 33084081024, 33882261632, 34675390464,
  35463467520, 36246492800, 37024466304, 37797388032, 38565257984, 39328076160, 40085842560, 40838557184, 41586220032, 42328831104,
  43066390400, 43798897920, 44526353664, 45248757632, 45966109824, 46678410240, 47385658880, 48087855744, 48785000832, 49477094144,
  50164135680, 50846125440, 51523063424, 52194949632, 52861784064, 53523566720, 54180297600, 54831976704, 55478604032, 56120179584,
  56756703360, 57388175360, 58014595584, 58635964032, 59252280704, 59863545600, 60469758720, 61070920064, 61667029632, 62258087424,
  62844093440, 63425047680, 64000950144, 64571800832, 65137599744, 65698346880, 66254042240, 66804685824, 67350277632, 67890817664,
  68426305920, 68956742400, 69482127104, 70002460032, 70517741184, 71027970560, 71533148160, 72033273984, 72528348032, 73018370304,
  73503340800, 73983259520, 74458126464, 74927941632, 75392705024, 75852416640, 76307076480, 76756684544, 77201240832, 77640745344,
  78075198080, 78504599040, 78928948224, 79348245632, 79762491264, 80171685120, 80575827200, 80974917504, 81368956032, 81757942784,
  82141877760, 82520760960, 82894592384, 83263372032, 83627099904, 83985776000, 84339400320, 84687972864, 85031493632, 85369962624,
  85703379840, 86031745280, 86355058944, 86673320832, 86986530944, 87294689280, 87597795840, 87895850624, 88188853632, 88476804864,
  88759704320, 89037552000, 89310347904, 89578092032, 89840784384, 90098424960, 90351013760, 90598550784, 90841036032, 91078469504,
  91310851200, 91538181120, 91760459264, 91977685632, 92189860224, 92396983040, 92599054080, 92796073344, 92988040832, 93174956544,
  93356820480, 93533632640, 93705393024, 93872101632, 94033758464, 94190363520, 94341916800, 94488418304, 94629868032, 94766265984,
  94897612160, 95023906560, 95145149184, 95261340032, 95372479104, 95478566400, 95579601920, 95675585664, 95766517632, 95852397824,
  95933226240, 96009002880, 96079727744, 96145400832, 96206022144, 96261591680, 96312109440, 96357575424, 96397989632, 96433352064,
  96463662720, 96488921600, 96509128704, 96524284032, 96534387584, 96539439360, 96539439360, 96534387584, 96524284032, 96509128704,
  96488921600, 96463662720, 96433352064, 96397989632, 96357575424, 96312109440, 96261591680, 96206022144, 96145400832, 96079727744,
  96009002880, 95933226240, 95852397824, 95766517632, 95675585664, 95579601920, 95478566400, 95372479104, 95261340032, 95145149184,
  95023906560, 94897612160, 94766265984, 94629868032, 94488418304, 94341916800, 94190363520, 94033758464, 93872101632, 93705393024,
  93533632640, 93356820480, 93174956544, 92988040832, 92796073344, 92599054080, 92396983040, 92189860224, 91977685632, 91760459264,
  91538181120, 91310851200, 91078469504, 90841036032, 90598550784, 90351013760, 90098424960, 89840784384, 89578092032, 89310347904,
  89037552000, 88759704320, 88476804864, 88188853632, 87895850624, 87597795840, 87294689280, 86986530944, 86673320832, 86355058944,
  86031745280, 85703379840, 85369962624, 85031493632, 84687972864, 84339400320, 83985776000, 83627099904, 83263372032, 82894592384,
  82520760960, 82141877760, 81757942784, 81368956032, 80974917504, 80575827200, 80171685120, 79762491264, 79348245632, 78928948224,
  78504599040, 78075198080, 77640745344, 77201240832, 76756684544, 76307076480, 75852416640, 75392705024, 74927941632, 74458126464,
  73983259520, 73503340800, 73018370304, 72528348032, 72033273984, 71533148160, 71027970560, 70517741184, 70002460032, 69482127104,
  68956742400, 68426305920, 67890817664, 67350277632, 66804685824, 66254042240, 65698346880, 65137599744, 64571800832, 64000950144,
  63425047680, 62844093440, 62258087424, 61667029632, 61070920064, 60469758720, 59863545600, 59252280704, 58635964032, 58014595584,
  57388175360, 56756703360, 56120179584, 55478604032, 54831976704, 54180297600, 53523566720, 52861784064, 52194949632, 51523063424,
  50846125440, 50164135680, 49477094144, 48785000832, 48087855744, 47385658880, 46678410240, 45966109824, 45248757632, 44526353664,
  43798897920, 43066390400, 42328831104, 41586220032, 40838557184, 40085842560, 39328076160, 38565257984, 37797388032, 37024466304,
  36246492800, 35463467520, 34675390464, 33882261632, 33084081024, 32280848640, 31472564480, 30659228544, 29840840832, 29017401344,
  28188910080, 27355367040, 26516772224, 25673125632, 24824427264, 23970677120, 23111875200, 22248021504, 21379116032, 20505158784,
  19626149760, 18742088960, 17852976384, 16958812032, 16059595904, 15155328000, 14246008320, 13331636864, 12412213632, 11487738624,
  10558211840, 9623633280, 8684002944, 7739320832, 6789586944, 5834801280, 4874963840, 3910074624, 2940133632, 1965140864,
  985096320, 0]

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
[0, 141792988, 282865541, 423217439, 562848443, 701758333, 839946908, 977413983, 1114159389, 1250182974,
  1385484601, 1520064154, 1653921528, 1787056632, 1919469390, 2051159740, 2182127633, 2312373034, 2441895921, 2570696284,
  2698774125, 2826129457, 2952762306, 3078672707, 3203860707, 3328326364, 3452069743, 3575090920, 3697389981, 3818967019,
  3939822136, 4059955442, 4179367054, 4298057097, 4416025703, 4533273010, 4649799163, 4765604313, 4880688615, 4995052230,
  5108695324, 5221618067, 5333820634, 5445303202, 5556065953, 5666109076, 5775432774, 5884037249, 5991922707, 6099089353,
  6205537393, 6311267033, 6416278480, 6520571938, 6624147617, 6727005725, 6829146468, 6930570049, 7031276669, 7131266526,
  7230539815, 7329096727, 7426937449, 7524062164, 7620471050, 7716164281, 7811142025, 7905404444, 7998951694, 8091783925,
  8183901283, 8275303908, 8365991930, 8455965472, 8545224647, 8633769559, 8721600304, 8808716966, 8895119620, 8980808329,
  9065783144, 9150044105, 9233591240, 9316424563, 9398544075, 9479949764, 9560641605, 9640619554, 9719883554, 9798433530,
  9876269391, 9953391029, 10029798315, 10105491105, 10180469232, 10254732510, 10328280732, 10401113669, 10473231070, 10544632659,
  10615318136, 10685287175, 10754539424, 10823074503, 10890892005, 10957991491, 11024372494, 11090034513, 11154977014, 11219199428,
  11282701149, 11345481533, 11407539894, 11468875506, 11529487598, 11589375352, 11648537903, 11706974334, 11764683674, 11821664895,
  11877916908, 11933438558, 11988228624, 12042285809, 12095608739, 12148195955, 12200045905, 12251156938, 12301527293, 12351155089,
  12400038309, 12448174783, 12495562167, 12542197907, 12588084125, 12633222989, 12677616547, 12721266686, 12764175338, 12806344399,
  12847776448, 12888472703, 12928434991, 12967665101, 13006164785, 13043935758, 13080979698, 13117298244, 13152892999, 13187765483,
  13221917223, 13255349710, 13288064396, 13320062697, 13351345988, 13381915561, 13411772717, 13440918718, 13469354788, 13497082113,
  13524101790, 13550414927, 13576022594, 13600925820, 13625125595, 13648622870, 13671418555, 13693513521, 13714908544, 13735604414,
  13755601880, 13774901649, 13793504387, 13811410718, 13828621899, 13845139702, 13860964493, 13876096707, 13890536621, 13904284466,
  13917340548, 13929705008, 13941377942, 13952360129, 13962651565, 13972252198, 13981161928, 13989380607, 13996908037, 14003743970,
  14009888240, 14015340496, 14020100334, 14024167298, 14027541017, 14030220924, 14032206397, 14033496902, 14034091700, 14033990438,
  14033192405, 14031696677, 14029502268, 14026608129, 14023013146, 14018716299, 14013716337, 14008011941, 14001601720, 13994484210,
  13986658047, 13978121613, 13968873214, 13958911073, 13948233595, 13936838974, 13924724913, 13911889446, 13898330418, 13884045405,
  13869032200, 13853288152, 13836810901, 13819597533, 13801645321, 13782951337, 13763512514, 13743325688, 13722387531, 13700694546,
  13678243116, 13655029472, 13631049684, 13606299671, 13580775133, 13554471774, 13527384904, 13499509625, 13470840818, 13441373129,
  13411100952, 13380018416, 13348119362, 13315397329, 13281845525, 13247456892, 13212223873, 13176138495, 13139192330, 13101376449,
  13062681371, 13023097008, 12982612592, 12941216624, 12898896687, 12855639375, 12811430137, 12766253077, 12720090708, 12672923588,
  12624729874, 12575484656, 12525158236, 12474356168, 12423086374, 12371335475, 12319084486, 12266341350, 12213103185, 12159460687,
  12105239555, 12050520075, 11995299236, 11939573985, 11883341226, 11826597821, 11769340589, 11711566303, 11653265789, 11594441634,
  11535090469, 11475208878, 11414793393, 11353840494, 11292340420, 11230295743, 11167702781, 11104557809, 11040857019, 10976590089,
  10911759578, 10846361522, 10780391865, 10713846499, 10646721249, 10579011872, 10510714051, 10441816472, 10372321609, 10302224923,
  10231521795, 10160207525, 10088277332, 10015814122, 9942886273, 9869312446, 9795102254, 9720235418, 9644706438, 9568525101,
  9491670319, 9414136298, 9336012156, 9257196699, 9177683748, 9097467025, 9016540094, 8934896399, 8852529262, 8769448981,
  8685631394, 8601069379, 8515755620, 8429700671, 8342878853, 8255282376, 8166921947, 8077770629, 7987877615, 7897196046,
  7805697667, 7713373472, 7620214183, 7526210304, 7431372945, 7335671195, 7239094772, 7141633136, 7043275406, 6944032894,
  6843871585, 6742779624, 6640744822, 6537788921, 6433882771, 6328960989, 6223064123, 6116165701, 6008228608, 5899278703,
  5789255826, 5678195401, 5566023032, 5452759921, 5338377276, 5222854275, 5106175007, 4988315199, 4869249374, 4748958634,
  4627419345, 4504607008, 4380497898, 4255059704, 4128288389, 4000128623, 3870548578, 3739514694, 3606991238, 3472940015,
  3337321246, 3200091375, 3061204977, 2920612713, 2778273137, 2634114385, 2488074658, 2340086929, 2190077675, 2037966207,
  1883664099, 1727072791, 1568086721, 1406574795, 1242396049, 1075388379, 905362201, 732094993, 555315095, 374690728,
  189801427, 0]

private def eVec130 : List Nat :=
[0, 13264002, 26449006, 39554494, 52579953, 65524885, 78388803, 91171233, 103871712, 116489791,
  129025031, 141477004, 153845296, 166129502, 178329230, 190444097, 202473732, 214417775, 226275877, 238047697,
  249732908, 261331190, 272842234, 284265741, 295601423, 306849000, 318008202, 329078768, 340060447, 350952996,
  361756182, 372469781, 383093577, 393627363, 404070941, 414424119, 424686717, 434858561, 444939484, 454929328,
  464827945, 474635191, 484350932, 493975041, 503507397, 512947887, 522296408, 531552859, 540717151, 549789197,
  558768920, 567656250, 576451121, 585153475, 593763261, 602280432, 610704951, 619036782, 627275900, 635422282,
  643475913, 651436784, 659304889, 667080232, 674762817, 682352658, 689849773, 697254183, 704565916, 711785006,
  718911491, 725945413, 732886820, 739735765, 746492304, 753156498, 759728415, 766208125, 772595703, 778891227,
  785094782, 791206456, 797226339, 803154528, 808991122, 814736226, 820389946, 825952394, 831423685, 836803937,
  842093273, 847291818, 852399701, 857417054, 862344014, 867180720, 871927313, 876583939, 881150747, 885627888,
  890015517, 894313791, 898522871, 902642919, 906674103, 910616589, 914470550, 918236160, 921913594, 925503033,
  929004657, 932418650, 935745199, 938984493, 942136721, 945202077, 948180756, 951072956, 953878877, 956598719,
  959232686, 961780983, 964243819, 966621402, 968913944, 971121657, 973244756, 975283458, 977237980, 979108542,
  980895366, 982598675, 984218692, 985755644, 987210170, 988582903, 989874473, 991085505, 992216617, 993268425,
  994241539, 995136563, 995954099, 996694742, 997359085, 997947714, 998461211, 998900155, 999265118, 999556671,
  999775377, 999921797, 999996488, 1000000000, 999932882, 999795676, 999588922, 999313155, 998968906, 998556701,
  998077063, 997530511, 996917560, 996238720, 995494499, 994685398, 993811918, 992874554, 991873796, 990810133,
  989684048, 988496022, 987246531, 985936047, 984565041, 983133977, 981643318, 980093522, 978485044, 976818335,
  975093844, 973312014, 971473287, 969578100, 967626888, 965620082, 963558109, 961441394, 959270358, 957045418,
  954766990, 952435484, 950051310, 947614871, 945126571, 942586808, 939995979, 937354475, 934662686, 931921000,
  929129801, 926289468, 923400381, 920462914, 917477439, 914444326, 911363940, 908236647, 905062806, 901842775,
  898576910, 895265564, 891909086, 888507824, 885062121, 881572320, 878038761, 874461779, 870841708, 867178881,
  863473625, 859726268, 855937134, 852106542, 848234814, 844322264, 840369207, 836375955, 832342816, 828270098,
  824158105, 820007139, 815817500, 811589485, 807323390, 803019507, 798678128, 794299540, 789884030, 785431882,
  780943378, 776418797, 771858416, 767262512, 762631358, 757965224, 753264380, 748529093, 743759627, 738956246,
  734119211, 729248779, 724345209, 719408756, 714439671, 709438206, 704404611, 699339132, 694242015, 689113502,
  683953836, 678763257, 673542002, 668320747, 663099492, 657878237, 652656982, 647435727, 642214472, 636993217,
  631771962, 626550707, 621329452, 616108197, 610886942, 605665687, 600444432, 595223177, 590001922, 584780667,
  579559412, 574338157, 569116902, 563895647, 558674392, 553453136, 548231880, 543010624, 537789368, 532568112,
  527346856, 522125600, 516904344, 511683088, 506461832, 501240576, 496019320, 490798064, 485576808, 480355552,
  475134296, 469913040, 464691784, 459470528, 454249272, 449028016, 443806760, 438585504, 433364248, 428142992,
  422921736, 417700480, 412479224, 407257968, 402036712, 396815456, 391594200, 386372944, 381151688, 375930432,
  370709176, 365487920, 360266664, 355045408, 349824152, 344602896, 339381640, 334160384, 328939128, 323717872,
  318496616, 313275360, 308054104, 302832848, 297611592, 292390336, 287169080, 281947824, 276726568, 271505312,
  266284056, 261062800, 255841544, 250620288, 245399032, 240177776, 234956520, 229735264, 224514008, 219292752,
  214071496, 208850240, 203628984, 198407728, 193186472, 187965216, 182743960, 177522704, 172301448, 167080192,
  161858936, 156637680, 151416424, 146195168, 140973912, 135752656, 130531400, 125310144, 120088888, 114867632,
  109646376, 104425120, 99203864, 93982608, 88761352, 83540096, 78318840, 73097584, 67876328, 62655072,
  57433816, 52212560, 46991304, 41770048, 36548792, 31327536, 26106280, 20885024, 15663768, 10442512,
  5221256, 0]

private def u130 : List Nat :=
[0, 141792989, 282865542, 423217440, 562848445, 701758335, 839946910, 977413986, 1114159392, 1250182977,
  1385484605, 1520064158, 1653921532, 1787056637, 1919469395, 2051159745, 2182127639, 2312373040, 2441895927, 2570696290,
  2698774132, 2826129464, 2952762313, 3078672715, 3203860715, 3328326372, 3452069751, 3575090929, 3697389990, 3818967028,
  3939822146, 4059955452, 4179367064, 4298057107, 4416025714, 4533273021, 4649799174, 4765604324, 4880688627, 4995052242,
  5108695336, 5221618079, 5333820647, 5445303215, 5556065966, 5666109089, 5775432788, 5884037263, 5991922721, 6099089367,
  6205537407, 6311267048, 6416278495, 6520571953, 6624147632, 6727005741, 6829146484, 6930570065, 7031276685, 7131266542,
  7230539832, 7329096744, 7426937466, 7524062181, 7620471067, 7716164299, 7811142043, 7905404462, 7998951712, 8091783943,
  8183901301, 8275303927, 8365991949, 8455965491, 8545224666, 8633769578, 8721600323, 8808716986, 8895119640, 8980808349,
  9065783164, 9150044125, 9233591260, 9316424584, 9398544096, 9479949785, 9560641626, 9640619575, 9719883575, 9798433551,
  9876269413, 9953391051, 10029798337, 10105491127, 10180469254, 10254732532, 10328280754, 10401113691, 10473231093, 10544632682,
  10615318159, 10685287198, 10754539447, 10823074526, 10890892028, 10957991514, 11024372517, 11090034536, 11154977038, 11219199452,
  11282701173, 11345481557, 11407539918, 11468875530, 11529487622, 11589375376, 11648537927, 11706974358, 11764683698, 11821664919,
  11877916932, 11933438583, 11988228649, 12042285834, 12095608764, 12148195980, 12200045930, 12251156963, 12301527318, 12351155114,
  12400038334, 12448174808, 12495562192, 12542197932, 12588084150, 12633223014, 12677616572, 12721266711, 12764175363, 12806344424,
  12847776473, 12888472728, 12928435016, 12967665126, 13006164810, 13043935783, 13080979723, 13117298269, 13152893024, 13187765508,
  13221917248, 13255349735, 13288064421, 13320062722, 13351346013, 13381915586, 13411772742, 13440918743, 13469354813, 13497082138,
  13524101815, 13550414952, 13576022619, 13600925845, 13625125620, 13648622895, 13671418580, 13693513546, 13714908569, 13735604439,
  13755601905, 13774901674, 13793504412, 13811410743, 13828621924, 13845139727, 13860964518, 13876096732, 13890536646, 13904284491,
  13917340573, 13929705033, 13941377967, 13952360154, 13962651590, 13972252223, 13981161953, 13989380632, 13996908061, 14003743994,
  14009888264, 14015340520, 14020100358, 14024167322, 14027541041, 14030220948, 14032206421, 14033496926, 14034091724, 14033990462,
  14033192429, 14031696701, 14029502292, 14026608153, 14023013169, 14018716322, 14013716360, 14008011964, 14001601743, 13994484233,
  13986658070, 13978121636, 13968873237, 13958911096, 13948233618, 13936838997, 13924724935, 13911889468, 13898330440, 13884045427,
  13869032222, 13853288174, 13836810923, 13819597555, 13801645343, 13782951359, 13763512536, 13743325709, 13722387552, 13700694567,
  13678243137, 13655029493, 13631049705, 13606299692, 13580775154, 13554471795, 13527384924, 13499509645, 13470840838, 13441373149,
  13411100972, 13380018436, 13348119382, 13315397349, 13281845545, 13247456911, 13212223892, 13176138514, 13139192349, 13101376468,
  13062681390, 13023097027, 12982612611, 12941216642, 12898896705, 12855639393, 12811430155, 12766253095, 12720090726, 12672923606,
  12624729892, 12575484673, 12525158253, 12474356185, 12423086391, 12371335492, 12319084503, 12266341367, 12213103202, 12159460703,
  12105239571, 12050520091, 11995299252, 11939574001, 11883341242, 11826597837, 11769340605, 11711566318, 11653265804, 11594441649,
  11535090484, 11475208893, 11414793408, 11353840509, 11292340434, 11230295757, 11167702795, 11104557823, 11040857033, 10976590103,
  10911759592, 10846361536, 10780391878, 10713846512, 10646721262, 10579011885, 10510714064, 10441816485, 10372321622, 10302224936,
  10231521807, 10160207537, 10088277344, 10015814134, 9942886285, 9869312458, 9795102266, 9720235429, 9644706449, 9568525112,
  9491670330, 9414136309, 9336012167, 9257196710, 9177683759, 9097467035, 9016540104, 8934896409, 8852529272, 8769448991,
  8685631404, 8601069389, 8515755630, 8429700680, 8342878862, 8255282385, 8166921956, 8077770638, 7987877624, 7897196055,
  7805697675, 7713373480, 7620214191, 7526210312, 7431372953, 7335671203, 7239094780, 7141633144, 7043275413, 6944032901,
  6843871592, 6742779631, 6640744829, 6537788928, 6433882778, 6328960996, 6223064129, 6116165707, 6008228614, 5899278709,
  5789255832, 5678195407, 5566023038, 5452759926, 5338377281, 5222854280, 5106175012, 4988315204, 4869249379, 4748958639,
  4627419350, 4504607012, 4380497902, 4255059708, 4128288393, 4000128627, 3870548582, 3739514698, 3606991242, 3472940018,
  3337321249, 3200091378, 3061204980, 2920612716, 2778273140, 2634114388, 2488074660, 2340086931, 2190077677, 2037966209,
  1883664101, 1727072793, 1568086723, 1406574797, 1242396050, 1075388380, 905362202, 732094994, 555315096, 374690729,
  189801428, 0]

private def c172_m0 : List Nat :=
[0, 117756045, 234923947, 351503545, 467494665, 582897122, 697710719, 811935244, 925570474, 1038616171,
  1151072084, 1262937947, 1374213479, 1484898384, 1594992351, 1704495051, 1813406139, 1921725252, 2029452010, 2136586014,
  2243126844, 2349074063, 2454427211, 2559185809, 2663349354, 2766917320, 2869889157, 2972264290, 3074042118, 3175222012,
  3275803314, 3375785338, 3475167365, 3573948644, 3672128390, 3769705780, 3866679953, 3963050008, 4058815000, 4153973938,
  4248525782, 4342469438, 4435803757, 4528527526, 4620639466, 4712138223, 4803022360, 4893290348, 4982940551, 5071971203,
  5160383672, 5248179308, 5335359442, 5421925387, 5507878798, 5593221478, 5677954669, 5762079598, 5845597447, 5928509407,
  6010816651, 6092520333, 6173621591, 6254121518, 6334021216, 6413321768, 6492024241, 6570129683, 6647639099, 6724553447,
  6800873723, 6876600958, 6951736056, 7026279878, 7100233374, 7173597450, 7246373020, 7318561120, 7390162572, 7461178151,
  7531608642, 7601454869, 7670717580, 7739397506, 7807495357, 7875011825, 7941947585, 8008303321, 8074079699, 8139277337,
  8203896832, 8267938794, 8331403814, 8394292524, 8456605476, 8518343108, 8579505901, 8640094318, 8700109345, 8759550950,
  8818419567, 8876715610, 8934439473, 8991591531, 9048172137, 9104181623, 9159620302, 9214488431, 9268786281, 9322514100,
  9375672117, 9428260538, 9480279548, 9531729274, 9582609857, 9632921416, 9682664048, 9731837826, 9780442764, 9828478890,
  9875946209, 9922844702, 9969174326, 10014935015, 10060126678, 10104749200, 10148802400, 10192286112, 10235200146, 10277544286,
  10319318289, 10360521886, 10401155291, 10441219116, 10480712913, 10519636294, 10557988754, 10595769761, 10632978840, 10669615399,
  10705678814, 10741168983, 10776085217, 10810426794, 10844192960, 10877382928, 10909995877, 10942030953, 10973487366, 11004364190,
  11034660463, 11064375187, 11093507429, 11122056114, 11150020127, 11177398422, 11204189802, 11230393364, 11256007936, 11281032190,
  11305464753, 11329304205, 11352549080, 11375197985, 11397249355, 11418701574, 11439552974, 11459801834, 11479446508, 11498485163,
  11516915906, 11534736785, 11551945985, 11568541533, 11584521086, 11599882551, 11614623693, 11628742074, 11642235420, 11655101122,
  11667336790, 11678939616, 11689906931, 11700235915, 11709923642, 11718967111, 11727363197, 11735108645, 11742200108, 11748634122,
  11754407099, 11759515336, 11763954961, 11767722102, 11770812586, 11773222081, 11774946084, 11775979909, 11776318676, 11775957301,
  11774890475, 11773112657, 11770618049, 11767400646, 11763454059, 11758771576, 11753346133, 11747170279, 11740236135, 11732535353,
  11724059058, 11714797811, 11704741462, 11693879099, 11682198924, 11669688101, 11656332566, 11642116745, 11627023205, 11611032128,
  11594119674, 11576822855, 11559139967, 11541069278, 11522609048, 11503819116, 11484726727, 11465237461, 11445349515, 11425056800,
  11404361742, 11383262481, 11361757136, 11339843807, 11317516187, 11294776727, 11271623467, 11248054424, 11224067597, 11199656441,
  11174814325, 11149548293, 11123865471, 11097745247, 11071180763, 11044188567, 11016761766, 10988902900, 10960633659, 10931918267,
  10902749580, 10873130089, 10843067223, 10812548776, 10781572318, 10750135380, 10718235485, 10685870114, 10653041820, 10619748055,
  10585981065, 10551738194, 10517022030, 10481829884, 10446169677, 10410028026, 10373385944, 10336251371, 10298621423, 10260586792,
  10221973175, 10182860855, 10143246818, 10103128007, 10062501325, 10021363630, 9979711737, 9937542416, 9894846490, 9851626542,
  9807879201, 9763601046, 9718788607, 9673438360, 9627540540, 9581097715, 9534106200, 9486562266, 9438462101, 9389795378,
  9340564653, 9290765957, 9240395231, 9189448362, 9137921170, 9085809408, 9033108754, 8979807890, 8925909284, 8871408393,
  8816300593, 8760581179, 8704245365, 8647376051, 8590041610, 8532060697, 8473442919, 8414167992, 8354230409, 8293639951,
  8232375524, 8170431328, 8107896473, 8044669760, 7980745001, 7916115913, 7850776051, 7784718851, 7717937629, 7650442674,
  7582209816, 7513231925, 7443501676, 7373029615, 7301790052, 7229775188, 7156995722, 7083424706, 7009111322, 6934008701,
  6858088576, 6781341931, 6703759476, 6625331703, 6546069709, 6465942569, 6384939989, 6303051415, 6220265951, 6136594894,
  6052004214, 5966482039, 5880016164, 5792628313, 5704289317, 5614933775, 5524602215, 5433268143, 5340894424, 5247506893,
  5153045367, 5057545245, 4960932105, 4863227121, 4764401472, 4664434305, 4563309678, 4461003283, 4357489607, 4252749714,
  4146759929, 4039495709, 3930933284, 3821040293, 3709812647, 3597194958, 3483155336, 3367660157, 3250673615, 3132157438,
  3012071761, 2890372936, 2767015435, 2641949806, 2515134477, 2386497445, 2255976752, 2123505191, 1989009036, 1852407361,
  1713611465, 1572522462, 1429034400, 1283015707, 1134324822, 982798874, 828247255, 670446011, 509121334, 343937863,
  174467970, 0]

private def c172_out : List Nat :=
[0, 117756015, 234923888, 351503457, 467494549, 582896978, 697710546, 811935043, 925570245, 1038615915,
  1151071801, 1262937637, 1374213143, 1484898022, 1594991963, 1704494637, 1813405699, 1921724787, 2029451520, 2136585498,
  2243126304, 2349073498, 2454426622, 2559185196, 2663348717, 2766916660, 2869888474, 2972263584, 3074041389, 3175221260,
  3275802540, 3375784542, 3475166547, 3573947805, 3672127529, 3769704898, 3866679050, 3963049084, 4058814055, 4153972973,
  4248524797, 4342468434, 4435802733, 4528526483, 4620638404, 4712137142, 4803021261, 4893289231, 4982939416, 5071970051,
  5160382503, 5248178121, 5335358238, 5421924167, 5507877562, 5593220225, 5677953400, 5762078313, 5845596147, 5928508092,
  6010815321, 6092518988, 6173620231, 6254120143, 6334019827, 6413320366, 6492022826, 6570128255, 6647637657, 6724551992,
  6800872256, 6876599478, 6951734564, 7026278374, 7100231858, 7173595922, 7246371480, 7318559569, 7390161010, 7461176578,
  7531607058, 7601453275, 7670715976, 7739395891, 7807493732, 7875010191, 7941945941, 8008301668, 8074078037, 8139275666,
  8203895153, 8267937107, 8331402118, 8394290820, 8456603764, 8518341388, 8579504174, 8640092584, 8700107604, 8759549202,
  8818417812, 8876713848, 8934437705, 8991589756, 9048170355, 9104179835, 9159618508, 9214486631, 9268784475, 9322512289,
  9375670301, 9428258717, 9480277722, 9531727444, 9582608023, 9632919578, 9682662206, 9731835981, 9780440915, 9828477038,
  9875944354, 9922842844, 9969172465, 10014933151, 10060124812, 10104747331, 10148800528, 10192284238, 10235198270, 10277542408,
  10319316409, 10360520004, 10401153408, 10441217231, 10480711027, 10519634407, 10557986867, 10595767873, 10632976952, 10669613510,
  10705676925, 10741167094, 10776083327, 10810424904, 10844191070, 10877381038, 10909993988, 10942029065, 10973485479, 11004362304,
  11034658578, 11064373303, 11093505546, 11122054232, 11150018247, 11177396544, 11204187926, 11230391490, 11256006064, 11281030320,
  11305462885, 11329302340, 11352547218, 11375196126, 11397247499, 11418699721, 11439551124, 11459799987, 11479444665, 11498483323,
  11516914069, 11534734951, 11551944155, 11568539706, 11584519263, 11599880732, 11614621878, 11628740263, 11642233614, 11655099320,
  11667334992, 11678937823, 11689905143, 11700234132, 11709921864, 11718965338, 11727361429, 11735106882, 11742198351, 11748632371,
  11754405354, 11759513597, 11763953228, 11767720375, 11770810866, 11773220368, 11774944377, 11775978209, 11776316983, 11775955615,
  11774888796, 11773110985, 11770616384, 11767398989, 11763452410, 11758769935, 11753344500, 11747168654, 11740234518, 11732533744,
  11724057457, 11714796218, 11704739878, 11693877523, 11682197356, 11669686541, 11656331015, 11642115203, 11627021672, 11611030604,
  11594118159, 11576821349, 11559138469, 11541067788, 11522607566, 11503817642, 11484725262, 11465236005, 11445348068, 11425055362,
  11404360312, 11383261059, 11361755723, 11339842403, 11317514792, 11294775341, 11271622089, 11248053055, 11224066237, 11199655089,
  11174812982, 11149546959, 11123864145, 11097743930, 11071179455, 11044187268, 11016760476, 10988901619, 10960632387, 10931917004,
  10902748325, 10873128843, 10843065985, 10812547547, 10781571098, 10750134169, 10718234283, 10685868920, 10653040635, 10619746879,
  10585979898, 10551737036, 10517020881, 10481828744, 10446168545, 10410026903, 10373384830, 10336250266, 10298620327, 10260585705,
  10221972097, 10182859786, 10143245758, 10103126956, 10062500283, 10021362597, 9979710713, 9937541401, 9894845484, 9851625545,
  9807878213, 9763600067, 9718787637, 9673437399, 9627539588, 9581096772, 9534105266, 9486561341, 9438461185, 9389794471,
  9340563755, 9290765068, 9240394351, 9189447491, 9137920308, 9085808554, 9033107909, 8979807054, 8925908457, 8871407575,
  8816299784, 8760580379, 8704244574, 8647375269, 8590040836, 8532059932, 8473442163, 8414167245, 8354229671, 8293639222,
  8232374804, 8170430617, 8107895771, 8044669066, 7980744316, 7916115236, 7850775382, 7784718191, 7717936978, 7650442032,
  7582209183, 7513231301, 7443501061, 7373029009, 7301789455, 7229774600, 7156995143, 7083424136, 7009110761, 6934008149,
  6858088033, 6781341397, 6703758951, 6625331186, 6546069200, 6465942069, 6384939498, 6303050932, 6220265477, 6136594429,
  6052003758, 5966481592, 5880015726, 5792627884, 5704288897, 5614933364, 5524601813, 5433267750, 5340894040, 5247506518,
  5153045001, 5057544888, 4960931757, 4863226782, 4764401142, 4664433984, 4563309366, 4461002980, 4357489312, 4252749428,
  4146759652, 4039495441, 3930933024, 3821040042, 3709812405, 3597194725, 3483155112, 3367659942, 3250673409, 3132157241,
  3012071573, 2890372757, 2767015265, 2641949645, 2515134325, 2386497302, 2255976618, 2123505066, 1989008920, 1852407254,
  1713611367, 1572522373, 1429034320, 1283015636, 1134324760, 982798821, 828247211, 670445976, 509121307, 343937845,
  174467961, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 391 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 261 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 73386165 73955050 1000000 tailC_130_1024 261 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 152318693625 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    152318693625 * 568885 ^ 40 ≤ 25 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 25 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 391, (runPrimalTours 391 130 1024 40 (gsInitList180 391)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 391) (b := 130) (epsP := 1024) (s_sub_b := 261) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 73386165) (bp := 73955050) (p := 568885) (q := 1000000)
    (D := 1000000000) (A := 152318693625) (B := 25) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 391 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 219) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 391 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 219) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 391 172 44000 16 u130 = c172_out := by
  have ha0 : runPrimalTours 391 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 391 172 44000 16 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 391 172 44000 t u130) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 391 172 44000 14 2 u130).trans
        ((congrArg (runPrimalTours 391 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 391 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 391 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 117756011 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 391 W14_D_FIN W14_EPS_172 (runCone 391 w14OuterCone c172_out) = 117756011 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 117756011 D24 (33428292 * 33428292) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 391 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 391 391 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 391 391 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 391, (gsSchedUQ24_180 391 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 391 w14OuterStages = (runPrimalTours 391 172 W14_EPS_172 16 (runPrimalTours 391 130 W14_EPS_PRE 40 (gsInitList180 391))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 391 w14OuterStages = (runPrimalTours 391 172 44000 16 (runPrimalTours 391 130 1024 40 (gsInitList180 391))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 391 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 391) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 391) (le_refl 391)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 391) (le_refl 391)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 117756011 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 391 W14_D_FIN W14_EPS_172
            (runCone 391 w14OuterCone (gsSchedUQ24_180 391 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 391 W14_D_FIN W14_EPS_172 (runCone 391 w14OuterCone c172_out) := hmono_n
      _ = 117756011 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((117756011 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((33428292 * 33428292 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
