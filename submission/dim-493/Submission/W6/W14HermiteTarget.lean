import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 493` Hermite Multiplier (`gamma = 806482 / 10000 = 80.648200`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x5 -> 172x22` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `147306947` (`gamma_exact = 80.647606 <= 80.648200`).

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
def W14_GAMMA_NUM : Nat := 806482
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 5 W14_EPS_172
  , .primal 172 22 W14_EPS_172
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
[0, 1242736896, 2480422016, 3713055360, 4940636928, 6163166720, 7380644736, 8593070976, 9800445440, 11002768128,
  12200039040, 13392258176, 14579425536, 15761541120, 16938604928, 18110616960, 19277577216, 20439485696, 21596342400, 22748147328,
  23894900480, 25036601856, 26173251456, 27304849280, 28431395328, 29552889600, 30669332096, 31780722816, 32887061760, 33988348928,
  35084584320, 36175767936, 37261899776, 38342979840, 39419008128, 40489984640, 41555909376, 42616782336, 43672603520, 44723372928,
  45769090560, 46809756416, 47845370496, 48875932800, 49901443328, 50921902080, 51937309056, 52947664256, 53952967680, 54953219328,
  55948419200, 56938567296, 57923663616, 58903708160, 59878700928, 60848641920, 61813531136, 62773368576, 63728154240, 64677888128,
  65622570240, 66562200576, 67496779136, 68426305920, 69350780928, 70270204160, 71184575616, 72093895296, 72998163200, 73897379328,
  74791543680, 75680656256, 76564717056, 77443726080, 78317683328, 79186588800, 80050442496, 80909244416, 81762994560, 82611692928,
  83455339520, 84293934336, 85127477376, 85955968640, 86779408128, 87597795840, 88411131776, 89219415936, 90022648320, 90820828928,
  91613957760, 92402034816, 93185060096, 93963033600, 94735955328, 95503825280, 96266643456, 97024409856, 97777124480, 98524787328,
  99267398400, 100004957696, 100737465216, 101464920960, 102187324928, 102904677120, 103616977536, 104324226176, 105026423040, 105723568128,
  106415661440, 107102702976, 107784692736, 108461630720, 109133516928, 109800351360, 110462134016, 111118864896, 111770544000, 112417171328,
  113058746880, 113695270656, 114326742656, 114953162880, 115574531328, 116190848000, 116802112896, 117408326016, 118009487360, 118605596928,
  119196654720, 119782660736, 120363614976, 120939517440, 121510368128, 122076167040, 122636914176, 123192609536, 123743253120, 124288844928,
  124829384960, 125364873216, 125895309696, 126420694400, 126941027328, 127456308480, 127966537856, 128471715456, 128971841280, 129466915328,
  129956937600, 130441908096, 130921826816, 131396693760, 131866508928, 132331272320, 132790983936, 133245643776, 133695251840, 134139808128,
  134579312640, 135013765376, 135443166336, 135867515520, 136286812928, 136701058560, 137110252416, 137514394496, 137913484800, 138307523328,
  138696510080, 139080445056, 139459328256, 139833159680, 140201939328, 140565667200, 140924343296, 141277967616, 141626540160, 141970060928,
  142308529920, 142641947136, 142970312576, 143293626240, 143611888128, 143925098240, 144233256576, 144536363136, 144834417920, 145127420928,
  145415372160, 145698271616, 145976119296, 146248915200, 146516659328, 146779351680, 147036992256, 147289581056, 147537118080, 147779603328,
  148017036800, 148249418496, 148476748416, 148699026560, 148916252928, 149128427520, 149335550336, 149537621376, 149734640640, 149926608128,
  150113523840, 150295387776, 150472199936, 150643960320, 150810668928, 150972325760, 151128930816, 151280484096, 151426985600, 151568435328,
  151704833280, 151836179456, 151962473856, 152083716480, 152199907328, 152311046400, 152417133696, 152518169216, 152614152960, 152705084928,
  152790965120, 152871793536, 152947570176, 153018295040, 153083968128, 153144589440, 153200158976, 153250676736, 153296142720, 153336556928,
  153371919360, 153402230016, 153427488896, 153447696000, 153462851328, 153472954880, 153478006656, 153478006656, 153472954880, 153462851328,
  153447696000, 153427488896, 153402230016, 153371919360, 153336556928, 153296142720, 153250676736, 153200158976, 153144589440, 153083968128,
  153018295040, 152947570176, 152871793536, 152790965120, 152705084928, 152614152960, 152518169216, 152417133696, 152311046400, 152199907328,
  152083716480, 151962473856, 151836179456, 151704833280, 151568435328, 151426985600, 151280484096, 151128930816, 150972325760, 150810668928,
  150643960320, 150472199936, 150295387776, 150113523840, 149926608128, 149734640640, 149537621376, 149335550336, 149128427520, 148916252928,
  148699026560, 148476748416, 148249418496, 148017036800, 147779603328, 147537118080, 147289581056, 147036992256, 146779351680, 146516659328,
  146248915200, 145976119296, 145698271616, 145415372160, 145127420928, 144834417920, 144536363136, 144233256576, 143925098240, 143611888128,
  143293626240, 142970312576, 142641947136, 142308529920, 141970060928, 141626540160, 141277967616, 140924343296, 140565667200, 140201939328,
  139833159680, 139459328256, 139080445056, 138696510080, 138307523328, 137913484800, 137514394496, 137110252416, 136701058560, 136286812928,
  135867515520, 135443166336, 135013765376, 134579312640, 134139808128, 133695251840, 133245643776, 132790983936, 132331272320, 131866508928,
  131396693760, 130921826816, 130441908096, 129956937600, 129466915328, 128971841280, 128471715456, 127966537856, 127456308480, 126941027328,
  126420694400, 125895309696, 125364873216, 124829384960, 124288844928, 123743253120, 123192609536, 122636914176, 122076167040, 121510368128,
  120939517440, 120363614976, 119782660736, 119196654720, 118605596928, 118009487360, 117408326016, 116802112896, 116190848000, 115574531328,
  114953162880, 114326742656, 113695270656, 113058746880, 112417171328, 111770544000, 111118864896, 110462134016, 109800351360, 109133516928,
  108461630720, 107784692736, 107102702976, 106415661440, 105723568128, 105026423040, 104324226176, 103616977536, 102904677120, 102187324928,
  101464920960, 100737465216, 100004957696, 99267398400, 98524787328, 97777124480, 97024409856, 96266643456, 95503825280, 94735955328,
  93963033600, 93185060096, 92402034816, 91613957760, 90820828928, 90022648320, 89219415936, 88411131776, 87597795840, 86779408128,
  85955968640, 85127477376, 84293934336, 83455339520, 82611692928, 81762994560, 80909244416, 80050442496, 79186588800, 78317683328,
  77443726080, 76564717056, 75680656256, 74791543680, 73897379328, 72998163200, 72093895296, 71184575616, 70270204160, 69350780928,
  68426305920, 67496779136, 66562200576, 65622570240, 64677888128, 63728154240, 62773368576, 61813531136, 60848641920, 59878700928,
  58903708160, 57923663616, 56938567296, 55948419200, 54953219328, 53952967680, 52947664256, 51937309056, 50921902080, 49901443328,
  48875932800, 47845370496, 46809756416, 45769090560, 44723372928, 43672603520, 42616782336, 41555909376, 40489984640, 39419008128,
  38342979840, 37261899776, 36175767936, 35084584320, 33988348928, 32887061760, 31780722816, 30669332096, 29552889600, 28431395328,
  27304849280, 26173251456, 25036601856, 23894900480, 22748147328, 21596342400, 20439485696, 19277577216, 18110616960, 16938604928,
  15761541120, 14579425536, 13392258176, 12200039040, 11002768128, 9800445440, 8593070976, 7380644736, 6163166720, 4940636928,
  3713055360, 2480422016, 1242736896, 0]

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
[0, 178158299, 355596760, 532315367, 708314106, 883592962, 1058151922, 1231990975, 1405110109, 1577509316,
  1749188587, 1920147915, 2090387294, 2259906720, 2428706189, 2596785700, 2764145253, 2930784849, 3096704490, 3261904181,
  3426383927, 3590143735, 3753183614, 3915503574, 4077103627, 4237983786, 4398144065, 4557584481, 4716305051, 4874305795,
  5031586733, 5188147886, 5343989278, 5499110934, 5653512880, 5807195142, 5960157749, 6112400730, 6263924116, 6414727938,
  6564812229, 6714177023, 6862822354, 7010748257, 7157954769, 7304441926, 7450209766, 7595258326, 7739587646, 7883197764,
  8026088720, 8168260554, 8309713305, 8450447013, 8590461718, 8729757460, 8868334279, 9006192214, 9143331303, 9279751586,
  9415453100, 9550435882, 9684699968, 9818245394, 9951072194, 10083180400, 10214570044, 10345241156, 10475193765, 10604427897,
  10732943576, 10860740825, 10987819664, 11114180111, 11239822181, 11364745886, 11488951235, 11612438234, 11735206886, 11857257190,
  11978589141, 12099202730, 12219097943, 12338274763, 12456733167, 12574473127, 12691494611, 12807797579, 12923381987, 13038247783,
  13152394910, 13265823303, 13378532890, 13490523591, 13601795318, 13712347973, 13822181450, 13931295634, 14039690398, 14147365605,
  14254321105, 14360556738, 14466072329, 14570867689, 14674942614, 14778296884, 14880930261, 14982842524, 15084033471, 15184502918,
  15284250697, 15383276654, 15481580653, 15579162579, 15676022326, 15772159803, 15867574934, 15962267656, 16056237922, 16149485696,
  16242010955, 16333813690, 16424893903, 16515251608, 16604886829, 16693799603, 16781989976, 16869458005, 16956203757, 17042227307,
  17127528740, 17212108150, 17295965639, 17379101317, 17461515302, 17543207718, 17624178697, 17704428377, 17783956903, 17862764425,
  17940851100, 18018217088, 18094862555, 18170787671, 18245992610, 18320477550, 18394242673, 18467288169, 18539614239, 18611221087,
  18682108918, 18752277937, 18821728349, 18890460362, 18958474181, 19025770012, 19092348064, 19158208544, 19223351659, 19287777613,
  19351486606, 19414478836, 19476754497, 19538313781, 19599156875, 19659283963, 19718695222, 19777390826, 19835370943, 19892635734,
  19949185357, 20005019961, 20060139692, 20114544689, 20168235083, 20221210997, 20273472544, 20325019829, 20375852946, 20425971981,
  20475377008, 20524068090, 20572045278, 20619308612, 20665858120, 20711693816, 20756815701, 20801223763, 20844917976, 20887898298,
  20930164670, 20971717019, 21012555253, 21052679263, 21092088922, 21130784084, 21168764583, 21206030234, 21242580829, 21278416139,
  21313535912, 21347939873, 21381627722, 21414599133, 21446853755, 21478391207, 21509211081, 21539312940, 21568696315, 21597360707,
  21625305581, 21652530368, 21679034462, 21704817218, 21729877952, 21754215936, 21777830400, 21800720526, 21822885449, 21844324253,
  21865035966, 21885019560, 21904273945, 21922797968, 21940590406, 21957649963, 21973975265, 21989564853, 22004417176, 22018530582,
  22031903310, 22044533479, 22056419071, 22067557918, 22077947675, 22087585787, 22096474378, 22104615615, 22112011546, 22118664057,
  22124575081, 22129746514, 22134180935, 22137879563, 22140844224, 22143076707, 22144578764, 22145352110, 22145398422, 22144719340,
  22143316467, 22141191323, 22138345436, 22134780296, 22130497355, 22125498028, 22119783692, 22113355638, 22106215166, 22098363540,
  22089801983, 22080531681, 22070553731, 22059869241, 22048479280, 22036384878, 22023587026, 22010086673, 21995884731, 21980982069,
  21965379465, 21949077708, 21932077547, 21914379689, 21895984800, 21876893503, 21857107056, 21836627232, 21815454395, 21793588982,
  21771031268, 21747781486, 21723839941, 21699206774, 21673882080, 21647866639, 21621160447, 21593763452, 21565675555, 21536896606,
  21507426408, 21477264714, 21446411356, 21414865984, 21382628195, 21349697532, 21316073623, 21281755903, 21246743749, 21211036626,
  21174633797, 21137534908, 21099739247, 21061245891, 21022053855, 20982162089, 20941569479, 20900275004, 20858277415, 20815575391,
  20772167543, 20728052406, 20683228615, 20637694554, 20591448527, 20544488759, 20496813654, 20448421405, 20399309717, 20349476622,
  20298919966, 20247637325, 20195626493, 20142884817, 20089409938, 20035198943, 19980249104, 19924557492, 19868121042, 19810936588,
  19753000804, 19694310191, 19634861134, 19574649863, 19513672448, 19451924807, 19389402642, 19326101656, 19262017159, 19197144253,
  19131477819, 19065012503, 18997742698, 18929662535, 18860765854, 18791046193, 18720496761, 18649110500, 18576879854, 18503796849,
  18429853056, 18355039547, 18279346841, 18202764850, 18125282806, 18046889211, 17967571647, 17887316708, 17806109843, 17723935155,
  17640775158, 17556610411, 17471419070, 17385176224, 17297852177, 17210052481, 17121785059, 17033036532, 16943787916, 16854047152,
  16763811359, 16673171233, 16581952474, 16490235367, 16398016900, 16305294021, 16212063635, 16118322603, 16024067744, 15929295831,
  15833997689, 15738175906, 15641827114, 15544947895, 15447534782, 15349584256, 15251086554, 15152044249, 15052453660, 14952311061,
  14851612644, 14750348086, 14648519948, 14546124265, 14443156981, 14339613988, 14235491111, 14130784106, 14025488658, 13919593452,
  13813100961, 13706006647, 13598305891, 13489993994, 13381066173, 13271605335, 13161679858, 13051108404, 12939900585, 12828036122,
  12715509515, 12602330551, 12488478142, 12373946494, 12258824724, 12143011640, 12026501061, 11909286711, 11791362153, 11672720830,
  11553356066, 11433278158, 11312462944, 11190903301, 11068591914, 10945539338, 10821719893, 10697125788, 10571767732, 10445618787,
  10318728146, 10191048950, 10062552943, 9933231120, 9803074203, 9672072696, 9540237709, 9407538331, 9273964281, 9139505017,
  9004149660, 8867909520, 8730750584, 8592660996, 8453628567, 8313675038, 8172771260, 8030851850, 7887957357, 7744061307,
  7599126586, 7453179053, 7306158548, 7158100495, 7008930499, 6858669761, 6707289489, 6554768860, 6401091965, 6246234530,
  6090171077, 5932882710, 5774345794, 5614535829, 5453429091, 5290993269, 5127224327, 4962066934, 4795489261, 4627457750,
  4457936667, 4286887817, 4114271420, 3940043922, 3764159896, 3586570005, 3407232801, 3226076422, 3043039068, 2858053711,
  2671046830, 2481937735, 2290638000, 2097049064, 1901065367, 1702555814, 1501379441, 1297374144, 1090350338, 880085503,
  666307977, 448685983, 226799054, 0]

private def eVec130 : List Nat :=
[0, 9530578, 19026136, 28486388, 37911050, 47299843, 56652488, 65968711, 75248239, 84490802,
  93696133, 102863968, 111994046, 121086106, 130139894, 139155156, 148131640, 157069099, 165967287, 174825962,
  183644883, 192423813, 201162518, 209860766, 218518326, 227134974, 235710484, 244244636, 252737212, 261187994,
  269596771, 277963332, 286287469, 294568976, 302807652, 311003297, 319155712, 327264704, 335330081, 343351653,
  351329234, 359262639, 367151687, 374996199, 382795999, 390550913, 398260770, 405925402, 413544641, 421118325,
  428646293, 436128386, 443564448, 450954326, 458297870, 465594930, 472845360, 480049018, 487205763, 494315454,
  501377958, 508393139, 515360867, 522281013, 529153450, 535978054, 542754704, 549483281, 556163666, 562795747,
  569379410, 575914545, 582401046, 588838805, 595227722, 601567694, 607858623, 614100413, 620292970, 626436201,
  632530018, 638574334, 644569061, 650514119, 656409425, 662254902, 668050472, 673796061, 679491597, 685137010,
  690732230, 696277193, 701771834, 707216092, 712609905, 717953217, 723245971, 728488114, 733679593, 738820359,
  743910364, 748949561, 753937906, 758875358, 763761876, 768597420, 773381956, 778115450, 782797872, 787429196,
  792009400, 796538465, 801016375, 805443117, 809818682, 814143064, 818416260, 822638269, 826809094, 830928742,
  834997222, 839014545, 842980727, 846895784, 850759736, 854572608, 858334424, 862045213, 865705005, 869313834,
  872871736, 876378749, 879834913, 883240273, 886594874, 889898763, 893151990, 896354608, 899506671, 902608237,
  905659363, 908660110, 911610542, 914510724, 917360721, 920160604, 922910443, 925610310, 928260281, 930860430,
  933410837, 935911581, 938362744, 940764409, 943116660, 945419585, 947673271, 949877808, 952033287, 954139802,
  956197445, 958206313, 960166502, 962078112, 963941241, 965755992, 967522465, 969240767, 970911000, 972533272,
  974107689, 975634361, 977113398, 978544909, 979929008, 981265807, 982555420, 983797964, 984993553, 986142305,
  987244339, 988299774, 989308729, 990271326, 991187686, 992057933, 992882190, 993660582, 994393233, 995080269,
  995721819, 996318008, 996868966, 997374821, 997835703, 998251743, 998623070, 998949818, 999232119, 999470104,
  999663908, 999813665, 999919509, 999981576, 1000000000, 999974919, 999906468, 999794785, 999640008, 999442274,
  999201722, 998918490, 998592719, 998224547, 997814115, 997361562, 996867030, 996330660, 995752592, 995132969,
  994471933, 993769625, 993026188, 992241765, 991416499, 990550533, 989644010, 988697073, 987709868, 986682537,
  985615225, 984508076, 983361234, 982174844, 980949051, 979684000, 978379992, 977037327, 975656303, 974237214,
  972780354, 971286012, 969754478, 968186037, 966580974, 964939569, 963262103, 961548853, 959800094, 958016099,
  956197140, 954343485, 952455401, 950533153, 948577004, 946587215, 944564044, 942507748, 940418583, 938296800,
  936142650, 933956384, 931738247, 929488485, 927207342, 924895058, 922551873, 920178025, 917773749, 915339281,
  912874851, 910380691, 907857029, 905304092, 902722105, 900111292, 897471875, 894804073, 892108105, 889384188,
  886632536, 883853363, 881046880, 878213299, 875352826, 872465669, 869552034, 866612123, 863646139, 860654283,
  857636754, 854593749, 851525463, 848432093, 845313829, 842170865, 839003390, 835811592, 832595659, 829355776,
  826092127, 822804896, 819494264, 816160410, 812803514, 809423752, 806021301, 802596335, 799149027, 795679549,
  792188072, 788674764, 785139794, 781583329, 778005533, 774406572, 770786607, 767145800, 763484311, 759802301,
  756099925, 752377342, 748634707, 744872173, 741089894, 737288022, 733466708, 729626100, 725766348, 721887599,
  717989998, 714073692, 710138823, 706185534, 702213968, 698224265, 694216564, 690191004, 686147722, 682086855,
  678008537, 673912903, 669800087, 665670220, 661523433, 657359857, 653179621, 648982853, 644769680, 640540228,
  636294623, 632032989, 627755449, 623462125, 619153140, 614828612, 610488663, 606133410, 601762971, 597377464,
  592977003, 588561705, 584131682, 579687049, 575227918, 570768787, 566309656, 561850525, 557391394, 552932263,
  548473132, 544014001, 539554870, 535095739, 530636608, 526177477, 521718346, 517259215, 512800084, 508340953,
  503881822, 499422691, 494963560, 490504429, 486045298, 481586167, 477127036, 472667905, 468208774, 463749643,
  459290512, 454831381, 450372250, 445913119, 441453988, 436994857, 432535726, 428076595, 423617464, 419158333,
  414699202, 410240071, 405780940, 401321809, 396862678, 392403547, 387944416, 383485285, 379026154, 374567023,
  370107892, 365648761, 361189630, 356730499, 352271368, 347812237, 343353106, 338893975, 334434844, 329975713,
  325516582, 321057451, 316598320, 312139189, 307680058, 303220927, 298761796, 294302665, 289843534, 285384403,
  280925272, 276466141, 272007010, 267547879, 263088748, 258629617, 254170486, 249711355, 245252224, 240793093,
  236333962, 231874831, 227415700, 222956569, 218497438, 214038307, 209579176, 205120045, 200660914, 196201783,
  191742652, 187283521, 182824390, 178365259, 173906128, 169446997, 164987866, 160528735, 156069604, 151610473,
  147151342, 142692211, 138233080, 133773949, 129314818, 124855687, 120396556, 115937425, 111478294, 107019163,
  102560032, 98100901, 93641770, 89182639, 84723508, 80264376, 75805244, 71346112, 66886980, 62427848,
  57968716, 53509584, 49050452, 44591320, 40132188, 35673056, 31213924, 26754792, 22295660, 17836528,
  13377396, 8918264, 4459132, 0]

private def u130 : List Nat :=
[0, 178158300, 355596761, 532315368, 708314107, 883592963, 1058151923, 1231990976, 1405110110, 1577509317,
  1749188588, 1920147916, 2090387295, 2259906721, 2428706190, 2596785701, 2764145254, 2930784850, 3096704491, 3261904182,
  3426383928, 3590143736, 3753183615, 3915503575, 4077103628, 4237983787, 4398144066, 4557584482, 4716305052, 4874305796,
  5031586734, 5188147887, 5343989279, 5499110935, 5653512881, 5807195143, 5960157750, 6112400731, 6263924117, 6414727939,
  6564812230, 6714177024, 6862822355, 7010748258, 7157954770, 7304441927, 7450209767, 7595258327, 7739587647, 7883197765,
  8026088721, 8168260555, 8309713306, 8450447014, 8590461719, 8729757461, 8868334280, 9006192215, 9143331304, 9279751587,
  9415453101, 9550435883, 9684699969, 9818245395, 9951072195, 10083180401, 10214570045, 10345241157, 10475193766, 10604427898,
  10732943577, 10860740826, 10987819665, 11114180112, 11239822182, 11364745887, 11488951236, 11612438235, 11735206887, 11857257191,
  11978589142, 12099202731, 12219097944, 12338274764, 12456733168, 12574473128, 12691494612, 12807797580, 12923381988, 13038247784,
  13152394911, 13265823304, 13378532891, 13490523592, 13601795319, 13712347974, 13822181451, 13931295635, 14039690399, 14147365606,
  14254321106, 14360556739, 14466072330, 14570867690, 14674942615, 14778296885, 14880930262, 14982842525, 15084033472, 15184502919,
  15284250698, 15383276655, 15481580654, 15579162580, 15676022327, 15772159804, 15867574935, 15962267657, 16056237923, 16149485697,
  16242010956, 16333813691, 16424893904, 16515251609, 16604886830, 16693799604, 16781989977, 16869458006, 16956203758, 17042227308,
  17127528741, 17212108151, 17295965640, 17379101318, 17461515303, 17543207719, 17624178698, 17704428378, 17783956904, 17862764426,
  17940851101, 18018217089, 18094862556, 18170787672, 18245992611, 18320477551, 18394242674, 18467288170, 18539614240, 18611221088,
  18682108919, 18752277938, 18821728350, 18890460363, 18958474182, 19025770013, 19092348065, 19158208545, 19223351660, 19287777614,
  19351486607, 19414478837, 19476754498, 19538313782, 19599156876, 19659283964, 19718695223, 19777390827, 19835370944, 19892635735,
  19949185358, 20005019962, 20060139693, 20114544690, 20168235084, 20221210998, 20273472545, 20325019830, 20375852947, 20425971982,
  20475377009, 20524068091, 20572045279, 20619308613, 20665858121, 20711693817, 20756815702, 20801223764, 20844917977, 20887898299,
  20930164671, 20971717020, 21012555254, 21052679264, 21092088923, 21130784085, 21168764584, 21206030235, 21242580830, 21278416140,
  21313535913, 21347939874, 21381627723, 21414599134, 21446853756, 21478391208, 21509211082, 21539312941, 21568696316, 21597360708,
  21625305582, 21652530369, 21679034463, 21704817219, 21729877953, 21754215937, 21777830401, 21800720527, 21822885450, 21844324254,
  21865035967, 21885019561, 21904273946, 21922797969, 21940590407, 21957649964, 21973975266, 21989564854, 22004417177, 22018530583,
  22031903311, 22044533480, 22056419072, 22067557919, 22077947676, 22087585788, 22096474379, 22104615616, 22112011547, 22118664058,
  22124575082, 22129746515, 22134180936, 22137879564, 22140844225, 22143076708, 22144578765, 22145352111, 22145398423, 22144719341,
  22143316468, 22141191324, 22138345437, 22134780297, 22130497356, 22125498029, 22119783693, 22113355639, 22106215167, 22098363541,
  22089801984, 22080531682, 22070553732, 22059869242, 22048479281, 22036384879, 22023587027, 22010086674, 21995884732, 21980982070,
  21965379466, 21949077709, 21932077548, 21914379690, 21895984801, 21876893504, 21857107057, 21836627233, 21815454396, 21793588983,
  21771031269, 21747781487, 21723839942, 21699206775, 21673882081, 21647866640, 21621160448, 21593763453, 21565675556, 21536896607,
  21507426409, 21477264715, 21446411357, 21414865985, 21382628196, 21349697533, 21316073624, 21281755904, 21246743750, 21211036627,
  21174633798, 21137534909, 21099739248, 21061245892, 21022053856, 20982162090, 20941569480, 20900275005, 20858277416, 20815575392,
  20772167544, 20728052407, 20683228616, 20637694555, 20591448528, 20544488760, 20496813655, 20448421406, 20399309718, 20349476623,
  20298919967, 20247637326, 20195626494, 20142884818, 20089409939, 20035198944, 19980249105, 19924557493, 19868121043, 19810936589,
  19753000805, 19694310192, 19634861135, 19574649864, 19513672449, 19451924808, 19389402643, 19326101657, 19262017160, 19197144254,
  19131477820, 19065012504, 18997742699, 18929662536, 18860765855, 18791046194, 18720496762, 18649110501, 18576879855, 18503796850,
  18429853057, 18355039548, 18279346842, 18202764851, 18125282807, 18046889212, 17967571648, 17887316709, 17806109844, 17723935156,
  17640775159, 17556610412, 17471419071, 17385176225, 17297852178, 17210052482, 17121785060, 17033036533, 16943787917, 16854047153,
  16763811360, 16673171234, 16581952475, 16490235368, 16398016901, 16305294022, 16212063636, 16118322604, 16024067745, 15929295832,
  15833997690, 15738175907, 15641827115, 15544947896, 15447534783, 15349584257, 15251086555, 15152044250, 15052453661, 14952311062,
  14851612645, 14750348087, 14648519949, 14546124266, 14443156982, 14339613989, 14235491112, 14130784107, 14025488659, 13919593453,
  13813100962, 13706006648, 13598305892, 13489993995, 13381066174, 13271605336, 13161679859, 13051108405, 12939900586, 12828036123,
  12715509516, 12602330552, 12488478143, 12373946495, 12258824725, 12143011641, 12026501062, 11909286712, 11791362154, 11672720831,
  11553356067, 11433278159, 11312462945, 11190903302, 11068591915, 10945539339, 10821719894, 10697125789, 10571767733, 10445618788,
  10318728147, 10191048951, 10062552944, 9933231121, 9803074204, 9672072697, 9540237710, 9407538332, 9273964282, 9139505018,
  9004149661, 8867909521, 8730750585, 8592660997, 8453628568, 8313675039, 8172771261, 8030851851, 7887957358, 7744061308,
  7599126587, 7453179054, 7306158549, 7158100496, 7008930500, 6858669762, 6707289490, 6554768861, 6401091966, 6246234531,
  6090171078, 5932882711, 5774345795, 5614535830, 5453429092, 5290993270, 5127224328, 4962066935, 4795489262, 4627457751,
  4457936668, 4286887818, 4114271421, 3940043923, 3764159897, 3586570006, 3407232802, 3226076423, 3043039069, 2858053712,
  2671046831, 2481937736, 2290638001, 2097049065, 1901065368, 1702555815, 1501379442, 1297374145, 1090350339, 880085504,
  666307978, 448685984, 226799055, 0]

private def c171_out : List Nat :=
[0, 150118988, 299630248, 448533729, 596829388, 744517188, 891597099, 1038069096, 1183933162, 1329189285,
  1473837460, 1617877688, 1761309975, 1904134332, 2046350776, 2187959329, 2328960018, 2469352874, 2609137933, 2748315236,
  2886884827, 3024846756, 3162201077, 3298947846, 3435087125, 3570618978, 3705543475, 3839860688, 3973570692, 4106673566,
  4239169390, 4371058252, 4502340239, 4633015441, 4763083950, 4892545861, 5021401271, 5149650279, 5277292987, 5404329497,
  5530759914, 5656584344, 5781802894, 5906415674, 6030422793, 6153824363, 6276620495, 6398811302, 6520396897, 6641377394,
  6761752907, 6881523549, 7000689435, 7119250679, 7237207394, 7354559694, 7471307692, 7587451500, 7702991230, 7817926992,
  7932258895, 8045987048, 8159111557, 8271632527, 8383550061, 8494864264, 8605575245, 8715683108, 8825187957, 8934089892,
  9042389010, 9150085404, 9257179165, 9363670380, 9469559135, 9574845512, 9679529588, 9783611437, 9887091128, 9989968725,
  10092244288, 10193917871, 10294989523, 10395459288, 10495327205, 10594593306, 10693257619, 10791320164, 10888780957, 10985640005,
  11081897312, 11177552875, 11272606683, 11367058719, 11460908956, 11554157361, 11646803892, 11738848500, 11830291125, 11921131701,
  12011370150, 12101006386, 12190040314, 12278471828, 12366300811, 12453527138, 12540150673, 12626171267, 12711588760, 12796402980,
  12880613743, 12964220853, 13047224099, 13129623258, 13211418094, 13292608354, 13373193773, 13453174070, 13532548947, 13611318092,
  13689481174, 13767037846, 13843987742, 13920330478, 13996065652, 14071192840, 14145711599, 14219621464, 14292921949, 14365612543,
  14437692711, 14509161894, 14580019507, 14650264935, 14719897537, 14788916641, 14857321543, 14925111508, 14992285765, 15058843506,
  15124783885, 15190106015, 15254808965, 15318891757, 15382353365, 15445192709, 15507408652, 15568999993, 15629965464, 15690303723,
  15750013343, 15809092804, 15867540479, 15925354609, 15982536642, 16039088007, 16095010113, 16150304713, 16204973707, 16259018433,
  16312440210, 16365240314, 16417420027, 16468980614, 16519923321, 16570249375, 16619959960, 16669056266, 16717539466, 16765410714,
  16812671145, 16859321850, 16905363874, 16950798298, 16995626238, 17039848682, 17083466573, 17126480946, 17168892788, 17210703096,
  17251912988, 17292523366, 17332535085, 17371949010, 17410766044, 17448987013, 17486612725, 17523643968, 17560081510, 17595926102,
  17631178504, 17665839457, 17699909653, 17733389763, 17766280470, 17798582438, 17830296372, 17861422896, 17891962518, 17921915791,
  17951283246, 17980065943, 18008263915, 18035877665, 18062907676, 18089354410, 18115218308, 18140499790, 18165199254, 18189317079,
  18212853586, 18235809110, 18258183965, 18279978442, 18301192811, 18321827319, 18341882155, 18361357522, 18380253599, 18398570544,
  18416308491, 18433467512, 18450047695, 18466049104, 18481471777, 18496315730, 18510580954, 18524267414, 18537375051, 18549903741,
  18561853373, 18573223811, 18584014893, 18594226431, 18603858209, 18612910498, 18621383966, 18629278218, 18636592917, 18643327608,
  18649481809, 18655055096, 18660046925, 18664456722, 18668284435, 18671529423, 18674191011, 18676268493, 18677761127, 18678668139,
  18678988719, 18678722123, 18677867469, 18676423840, 18674390280, 18671765900, 18668549668, 18664740511, 18660337424, 18655339252,
  18649745134, 18643553940, 18636764380, 18629375120, 18621384780, 18612791931, 18603595218, 18593793113, 18583384037, 18572366358,
  18560738390, 18548498523, 18535644958, 18522175836, 18508089239, 18493383385, 18478056334, 18462105774, 18445529643, 18428325737,
  18410491647, 18392025130, 18372923604, 18353184708, 18332805661, 18311783822, 18290116396, 18267800482, 18244833105, 18221211163,
  18196931423, 18171990562, 18146385137, 18120111581, 18093166209, 18065545169, 18037244608, 18008260370, 17978588138, 17948223423,
  17917161554, 17885397662, 17852926674, 17819743292, 17785841982, 17751216953, 17715862206, 17679771354, 17642937687, 17605354140,
  17567013258, 17527907158, 17488027482, 17447365345, 17405911292, 17363655156, 17320586001, 17276692001, 17231960287, 17186376753,
  17139925776, 17092589863, 17044349122, 16995179616, 16945624041, 16895680665, 16845347748, 16794685129, 16743720054, 16692358101,
  16640597468, 16588432066, 16535864321, 16482892373, 16429514341, 16375728326, 16321528019, 16266915872, 16211889925, 16156448195,
  16100588681, 16044304838, 15987590035, 15930451316, 15872895807, 15814902896, 15756465725, 15697600842, 15638301355, 15578569802,
  15518427874, 15457839795, 15396798421, 15335306244, 15273370691, 15210979557, 15148130412, 15084820788, 15021048207, 14956810149,
  14892109168, 14826942716, 14761303039, 14695187481, 14628598630, 14561533797, 14494000903, 14425986565, 14357471797, 14288464537,
  14218961902, 14149054584, 14078568280, 14007583274, 13936096550, 13864105052, 13791605683, 13718595301, 13645070721, 13571028714,
  13496460101, 13421367466, 13345747438, 13269596597, 13192911471, 13115688537, 13037918030, 12959602518, 12880738316, 12801321695,
  12721348843, 12640809433, 12559706021, 12478034639, 12395791226, 12312971670, 12229571791, 12145587342, 12061014002, 11975840451,
  11890069159, 11803695581, 11716715095, 11629122995, 11540914494, 11452172493, 11362965365, 11273111765, 11182621301, 11091473687,
  10999663417, 10907200272, 10814063158, 10720246275, 10625838733, 10530739333, 10434941887, 10338440112, 10241227563, 10143297677,
  10044643768, 9945276127, 9845170582, 9744320004, 9642717068, 9540372320, 9437260071, 9333372521, 9228720368, 9123276665,
  9017090595, 8910115287, 8802322476, 8693703144, 8584248002, 8473947542, 8362812861, 8250813034, 8137937767, 8024176506,
  7909518355, 7793974611, 7677511244, 7560116382, 7441777820, 7322517282, 7202305599, 7081077370, 6958873123, 6835666365,
  6711419959, 6586159742, 6459825529, 6332452720, 6203966893, 6074389222, 5943690887, 5811851033, 5678853719, 5544674637,
  5409288274, 5272675694, 5134813222, 4995676315, 4855241203, 4713475525, 4570375192, 4425884816, 4279972507, 4132604641,
  3983745412, 3833356548, 3681398184, 3527826672, 3372596484, 3215658168, 3056970152, 2896460433, 2734067053, 2569722806,
  2403353964, 2234879603, 2064211021, 1891249331, 1715888582, 1537997203, 1357433631, 1174034996, 987610690, 797936759,
  604739395, 407683237, 206340657, 0]

private def c172_m0 : List Nat :=
[0, 147307451, 294020627, 440139542, 585664212, 730594661, 874930916, 1018673010, 1161820982, 1304374876,
  1446334739, 1587700623, 1728472585, 1868650685, 2008234988, 2147225562, 2285622478, 2423425812, 2560635642, 2697252051,
  2833275124, 2968704950, 3103541619, 3237785226, 3371435869, 3504493647, 3636958663, 3768831020, 3900110825, 4030798189,
  4160893223, 4290396039, 4419306751, 4547625476, 4675352330, 4802487432, 4929030903, 5054982863, 5180343434, 5305112739,
  5429290901, 5552878044, 5675874293, 5798279773, 5920094608, 6041318924, 6161952845, 6281996497, 6401450003, 6520313488,
  6638587075, 6756270887, 6873365045, 6989869670, 7105784882, 7221110799, 7335847539, 7449995217, 7563553947, 7676523840,
  7788905007, 7900697556, 8011901593, 8122517224, 8232544559, 8341983704, 8450834762, 8559097834, 8666773015, 8773860398,
  8880360071, 8986272120, 9091596628, 9196333674, 9300483333, 9404045674, 9507020762, 9609408656, 9711209410, 9812423074,
  9913049691, 10013089299, 10112541930, 10211407610, 10309686359, 10407378189, 10504483108, 10601001116, 10696932207, 10792276370,
  10887033584, 10981203822, 11074787049, 11167783220, 11260192283, 11352014178, 11443248835, 11533896176, 11623956111, 11713428543,
  11802313365, 11890610458, 11978319694, 12065440934, 12151974029, 12237918817, 12323275125, 12408042768, 12492221547, 12575811253,
  12658811661, 12741222534, 12823043620, 12904274653, 12984915353, 13064965424, 13144424554, 13223292414, 13301568660, 13379252929,
  13456344840, 13532843994, 13608749972, 13684062336, 13758780628, 13832904367, 13906433050, 13979366152, 14051703123, 14123443387,
  14194586344, 14265131364, 14335077790, 14404424935, 14473172081, 14541318477, 14608863337, 14675805838, 14742145120, 14807880282,
  14873010378, 14937534418, 15001451361, 15064760115, 15127459529, 15189548391, 15251025422, 15311889267, 15372138490, 15431771561,
  15490786845, 15549182576, 15606960121, 15664120831, 15720666036, 15776597051, 15831915529, 15886623273, 15940721527, 15994211516,
  16047094424, 16099371440, 16151043738, 16202112472, 16252578779, 16302443753, 16351708496, 16400374092, 16448441606, 16495912087,
  16542786539, 16589065922, 16634751231, 16679843497, 16724343624, 16768252472, 16811570992, 16854300090, 16896440680, 16937993798,
  16978960266, 17019340859, 17059136363, 17098347601, 17136975321, 17175020253, 17212483109, 17249364580, 17285665341, 17321386076,
  17356527452, 17391090085, 17425074574, 17458481528, 17491311538, 17523565236, 17555243175, 17586345792, 17616873568, 17646826966,
  17676206972, 17705013554, 17733247147, 17760908164, 17787997000, 17814514029, 17840459604, 17865834058, 17890637703, 17914870796,
  17938533608, 17961626388, 17984149364, 18006102743, 18027486709, 18048301389, 18068546925, 18088223436, 18107331018, 18125869744,
  18143839629, 18161240700, 18178072962, 18194336397, 18210030962, 18225156590, 18239713191, 18253700649, 18267118783, 18279967428,
  18292246394, 18303955464, 18315094395, 18325662919, 18335661250, 18345089999, 18353948719, 18362237021, 18369954401, 18377100326,
  18383674322, 18389675797, 18395104126, 18399959208, 18404240353, 18407946840, 18411077914, 18413632789, 18415610644, 18417010625,
  18417831941, 18418073667, 18417734841, 18416814464, 18415311604, 18413225186, 18410554095, 18407297285, 18403453559, 18399022013,
  18394001476, 18388390620, 18382188071, 18375392410, 18368002171, 18360015961, 18351432214, 18342249315, 18332465596, 18322079336,
  18311088889, 18299492421, 18287288040, 18274473794, 18261047868, 18247008289, 18232352714, 18217079050, 18201185062, 18184668311,
  18167526525, 18149757093, 18131357626, 18112325316, 18092657494, 18072351340, 18051403928, 18029812257, 18007573202, 17984683508,
  17961139828, 17936938698, 17912076530, 17886549621, 17860354099, 17833486091, 17805941426, 17777715771, 17748804623, 17719203296,
  17688906910, 17657910381, 17626208400, 17593795426, 17560665661, 17526813100, 17492231354, 17456913711, 17420853108, 17384042092,
  17346472786, 17308136841, 17269025382, 17229128970, 17188437455, 17146939924, 17104624581, 17061478589, 17017487884, 16972636893,
  16926908182, 16880281933, 16832734305, 16784802313, 16736484251, 16687778388, 16638682984, 16589257878, 16539530316, 16489405877,
  16438882758, 16387954870, 16336624638, 16284890203, 16232749685, 16180201183, 16127238390, 16073863757, 16020075323, 15965871107,
  15911249107, 15856202777, 15800725488, 15744824282, 15688506286, 15631750889, 15574551232, 15516923862, 15458861888, 15400367849,
  15341463435, 15282112869, 15222309008, 15162054344, 15101356304, 15040202683, 14978591052, 14916518941, 14853983873, 14790983328,
  14727519861, 14663590922, 14599188758, 14534310714, 14468959376, 14403132057, 14336836676, 14270059852, 14202782597, 14135012851,
  14066747729, 13998077925, 13928829135, 13859081642, 13788832431, 13718078447, 13646816591, 13575043722, 13502756656, 13429952162,
  13356621063, 13282765942, 13208383428, 13133470100, 13058022488, 12982037068, 12905504075, 12828426077, 12750799389, 12672620282,
  12593884943, 12514583047, 12434717149, 12354283280, 12273277381, 12191695339, 12109532974, 12026786038, 11943450211, 11859514174,
  11774980395, 11689844331, 11604101358, 11517746771, 11430775783, 11343271296, 11255301681, 11166685595, 11077432644, 10987522544,
  10896949788, 10805724157, 10713824557, 10621245188, 10528075160, 10434213273, 10339653340, 10244389078, 10148414042, 10051721669,
  9954305274, 9856175146, 9757307115, 9657694051, 9557328629, 9456221394, 9354346658, 9251696621, 9148281982, 9044075793,
  8939127236, 8833389442, 8726834144, 8619452326, 8511234698, 8402171751, 8292274583, 8181512270, 8069874517, 7957350769,
  7843930132, 7729623902, 7614398049, 7498240701, 7381139652, 7263116627, 7144142458, 7024151742, 6903185009, 6781215764,
  6658206871, 6534184167, 6409087468, 6282952173, 6155703860, 6027363703, 5897902881, 5767300541, 5635540741, 5502599173,
  5368450323, 5233075257, 5096450299, 4958550906, 4819353307, 4678825143, 4536962324, 4393709462, 4249034667, 4102904315,
  3955282600, 3806131250, 3655410400, 3503076402, 3349083727, 3193382925, 3035932423, 2876660217, 2715504351, 2552397617,
  2387266289, 2220029441, 2050598372, 1878874196, 1704750961, 1528097095, 1348771037, 1166609916, 981423123, 792986706,
  601026855, 405208210, 205103143, 0]

private def c172_out : List Nat :=
[0, 147306950, 294019628, 440138047, 585662224, 730592182, 874927949, 1018669558, 1161817047, 1304370461,
  1446329846, 1587695255, 1728466745, 1868644375, 2008228211, 2147218320, 2285614774, 2423417648, 2560627021, 2697242976,
  2833265598, 2968694975, 3103531198, 3237774362, 3371424564, 3504481904, 3636946484, 3768818408, 3900097783, 4030784720,
  4160879329, 4290381723, 4419292016, 4547610324, 4675336764, 4802471455, 4929014517, 5054966071, 5180326239, 5305095143,
  5429272907, 5552859655, 5675855512, 5798260603, 5920075052, 6041298984, 6161932525, 6281975799, 6401428930, 6520292043,
  6638565260, 6756248705, 6873342499, 6989846763, 7105761617, 7221087179, 7335823566, 7449970894, 7563529276, 7676498825,
  7788879651, 7900671862, 8011875563, 8122490861, 8232517866, 8341956684, 8450807418, 8559070168, 8666745030, 8773832096,
  8880331456, 8986243194, 9091567394, 9196304135, 9300453491, 9404015532, 9506990323, 9609377923, 9711178386, 9812391762,
  9913018094, 10013057420, 10112509772, 10211375175, 10309653650, 10407345209, 10504449860, 10600967602, 10696898430, 10792242333,
  10886999290, 10981169274, 11074752249, 11167748171, 11260156988, 11351978640, 11443213057, 11533860160, 11623919861, 11713392061,
  11802276654, 11890573521, 11978282533, 12065403552, 12151936429, 12237881002, 12323237098, 12408004531, 12492183103, 12575772604,
  12658772810, 12741183484, 12823004374, 12904235214, 12984875724, 13064925607, 13144384552, 13223252230, 13301528297, 13379212389,
  13456304126, 13532803109, 13608708919, 13684021117, 13758739245, 13832862823, 13906391348, 13979324295, 14051661113, 14123401228,
  14194544038, 14265088914, 14335035199, 14404382205, 14473129215, 14541275477, 14608820206, 14675762579, 14742101736, 14807836775,
  14872966751, 14937490673, 15001407501, 15064716142, 15127415446, 15189504201, 15250981127, 15311844870, 15372093994, 15431726969,
  15490742159, 15549137798, 15606915255, 15664075878, 15720621000, 15776551934, 15831870334, 15886578002, 15940676182, 15994166100,
  16047048939, 16099325889, 16150998123, 16202066795, 16252533043, 16302397961, 16351662650, 16400328194, 16448395659, 16495866093,
  16542740501, 16589019842, 16634705111, 16679797339, 16724297430, 16768206245, 16811524734, 16854253803, 16896394367, 16937947461,
  16978913907, 17019294480, 17059089966, 17098301188, 17136928895, 17174973816, 17212436662, 17249318126, 17285618882, 17321339614,
  17356480989, 17391043623, 17425028115, 17458435074, 17491265091, 17523518799, 17555196749, 17586299379, 17616827171, 17646780586,
  17676160612, 17704967215, 17733200830, 17760861872, 17787950735, 17814467792, 17840413397, 17865787883, 17890591562, 17914824691,
  17938487541, 17961580361, 17984103379, 18006056801, 18027440812, 18048255540, 18068501125, 18088177686, 18107285320, 18125824101,
  18143794041, 18161195170, 18178027492, 18194290988, 18209985615, 18225111308, 18239667975, 18253655500, 18267073703, 18279922419,
  18292201457, 18303910601, 18315049608, 18325618209, 18335616619, 18345045449, 18353904251, 18362192637, 18369910103, 18377056115,
  18383630200, 18389631765, 18395060186, 18399915361, 18404196601, 18407903184, 18411034356, 18413589330, 18415567286, 18416967369,
  18417788789, 18418030620, 18417691901, 18416771632, 18415268882, 18413182575, 18410511596, 18407254899, 18403411288, 18398979858,
  18393959439, 18388348702, 18382146274, 18375350735, 18367960619, 18359974533, 18351390912, 18342208140, 18332424550, 18322038420,
  18311048104, 18299451769, 18287247522, 18274433411, 18261007621, 18246968179, 18232312742, 18217039218, 18201145371, 18184628763,
  18167487121, 18149717834, 18131318513, 18112286350, 18092618677, 18072312673, 18051365412, 18029773893, 18007534991, 17984645451,
  17961101926, 17936900952, 17912038942, 17886512191, 17860316829, 17833448983, 17805904481, 17777678990, 17748768006, 17719166845,
  17688870626, 17657874264, 17626172452, 17593759648, 17560630054, 17526777665, 17492196093, 17456878625, 17420818197, 17384007358,
  17346438229, 17308102462, 17268991182, 17229094950, 17188403616, 17146906268, 17104591108, 17061445300, 17017454781, 16972603976,
  16926875452, 16880249391, 16832701953, 16784770150, 16736452277, 16687746604, 16638651389, 16589226472, 16539499099, 16489374849,
  16438851919, 16387924220, 16336594177, 16284859931, 16232719602, 16180171289, 16127208685, 16073834241, 16020045997, 15965841970,
  15911220159, 15856174018, 15800696918, 15744795902, 15688478095, 15631722887, 15574523419, 15516896239, 15458834454, 15400340604,
  15341436379, 15282086003, 15222282332, 15162027857, 15101330007, 15040176576, 14978565134, 14916493212, 14853958333, 14790957978,
  14727494700, 14663565951, 14599163977, 14534286122, 14468934974, 14403107844, 14336812652, 14270036017, 14202758951, 14134989394,
  14066724462, 13998054847, 13928806246, 13859058942, 13788809921, 13718056126, 13646794460, 13575021781, 13502734904, 13429930599,
  13356599689, 13282744757, 13208362432, 13133449293, 13058001870, 12982016639, 12905483835, 12828406026, 12750779527, 12672600609,
  12593865460, 12514563753, 12434698044, 12354264364, 12273258654, 12191676801, 12109514625, 12026767879, 11943432241, 11859496393,
  11774962803, 11689826928, 11604084144, 11517729746, 11430758948, 11343254650, 11255285224, 11166669327, 11077416565, 10987506654,
  10896934087, 10805708645, 10713809234, 10621230054, 10528060215, 10434198517, 10339638774, 10244374701, 10148399855, 10051707671,
  9954291465, 9856161526, 9757293684, 9657680809, 9557315576, 9456208531, 9354333984, 9251684136, 9148269686, 9044063686,
  8939115318, 8833377713, 8726822604, 8619440975, 8511223536, 8402160778, 8292263799, 8181501675, 8069864111, 7957340552,
  7843920104, 7729614063, 7614388399, 7498231240, 7381130381, 7263107546, 7144133566, 7024143040, 6903176496, 6781207440,
  6658198737, 6534176222, 6409079712, 6282944606, 6155696482, 6027356514, 5897895881, 5767293730, 5635534119, 5502592740,
  5368444080, 5233069203, 5096444434, 4958545230, 4819347820, 4678819845, 4536957215, 4393704542, 4249029936, 4102899773,
  3955278247, 3806127086, 3655406425, 3503072616, 3349080131, 3193379518, 3035929205, 2876657189, 2715501512, 2552394967,
  2387263828, 2220027169, 2050596289, 1878872302, 1704749256, 1528095579, 1348769710, 1166608778, 981422175, 792985947,
  601026286, 405207831, 205102954, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 493 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 363 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 90885273 91589810 1000000 tailC_130_1024 363 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 227833094423 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    227833094423 * 704537 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 493, (runPrimalTours 493 130 1024 80 (gsInitList180 493)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 493) (b := 130) (epsP := 1024) (s_sub_b := 363) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 90885273) (bp := 91589810) (p := 704537) (q := 1000000)
    (D := 1000000000) (A := 227833094423) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 493 171 44000 5 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 322) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 493 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 321) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 493 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 321) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 493 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 493 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 493 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 493 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 493 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 493 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 493 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 493 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 147306947 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 493 W14_D_FIN W14_EPS_172 (runCone 493 w14OuterCone c172_out) = 147306947 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 147306947 D24 (806482 * 806482) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 493 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 493 493 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 493 493 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 493, (gsSchedUQ24_180 493 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 493 w14OuterStages = (runPrimalTours 493 172 W14_EPS_172 22 (runPrimalTours 493 171 W14_EPS_172 5 (runPrimalTours 493 130 W14_EPS_PRE 80 (gsInitList180 493)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 493 w14OuterStages = (runPrimalTours 493 172 44000 22 (runPrimalTours 493 171 44000 5 (runPrimalTours 493 130 1024 80 (gsInitList180 493)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 493, (runPrimalTours 493 171 44000 5 (runPrimalTours 493 130 1024 80 (gsInitList180 493))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 493 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 493) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 493) (le_refl 493)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 493) (le_refl 493)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 147306947 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 493 W14_D_FIN W14_EPS_172
            (runCone 493 w14OuterCone (gsSchedUQ24_180 493 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 493 W14_D_FIN W14_EPS_172 (runCone 493 w14OuterCone c172_out) := hmono_n
      _ = 147306947 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((147306947 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((806482 * 806482 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
