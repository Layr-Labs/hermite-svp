import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 303` Hermite Multiplier (`gamma = 15443484 / 1000000 = 15.443484`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x10` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `91844749` (`gamma_exact = 15.443479 <= 15.443484`).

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
def W14_GAMMA_NUM : Nat := 15443484
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 10 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  []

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
[0, 762818176, 1520584576, 2273299200, 3020962048, 3763573120, 4501132416, 5233639936, 5961095680, 6683499648,
  7400851840, 8113152256, 8820400896, 9522597760, 10219742848, 10911836160, 11598877696, 12280867456, 12957805440, 13629691648,
  14296526080, 14958308736, 15615039616, 16266718720, 16913346048, 17554921600, 18191445376, 18822917376, 19449337600, 20070706048,
  20687022720, 21298287616, 21904500736, 22505662080, 23101771648, 23692829440, 24278835456, 24859789696, 25435692160, 26006542848,
  26572341760, 27133088896, 27688784256, 28239427840, 28785019648, 29325559680, 29861047936, 30391484416, 30916869120, 31437202048,
  31952483200, 32462712576, 32967890176, 33468016000, 33963090048, 34453112320, 34938082816, 35418001536, 35892868480, 36362683648,
  36827447040, 37287158656, 37741818496, 38191426560, 38635982848, 39075487360, 39509940096, 39939341056, 40363690240, 40782987648,
  41197233280, 41606427136, 42010569216, 42409659520, 42803698048, 43192684800, 43576619776, 43955502976, 44329334400, 44698114048,
  45061841920, 45420518016, 45774142336, 46122714880, 46466235648, 46804704640, 47138121856, 47466487296, 47789800960, 48108062848,
  48421272960, 48729431296, 49032537856, 49330592640, 49623595648, 49911546880, 50194446336, 50472294016, 50745089920, 51012834048,
  51275526400, 51533166976, 51785755776, 52033292800, 52275778048, 52513211520, 52745593216, 52972923136, 53195201280, 53412427648,
  53624602240, 53831725056, 54033796096, 54230815360, 54422782848, 54609698560, 54791562496, 54968374656, 55140135040, 55306843648,
  55468500480, 55625105536, 55776658816, 55923160320, 56064610048, 56201008000, 56332354176, 56458648576, 56579891200, 56696082048,
  56807221120, 56913308416, 57014343936, 57110327680, 57201259648, 57287139840, 57367968256, 57443744896, 57514469760, 57580142848,
  57640764160, 57696333696, 57746851456, 57792317440, 57832731648, 57868094080, 57898404736, 57923663616, 57943870720, 57959026048,
  57969129600, 57974181376, 57974181376, 57969129600, 57959026048, 57943870720, 57923663616, 57898404736, 57868094080, 57832731648,
  57792317440, 57746851456, 57696333696, 57640764160, 57580142848, 57514469760, 57443744896, 57367968256, 57287139840, 57201259648,
  57110327680, 57014343936, 56913308416, 56807221120, 56696082048, 56579891200, 56458648576, 56332354176, 56201008000, 56064610048,
  55923160320, 55776658816, 55625105536, 55468500480, 55306843648, 55140135040, 54968374656, 54791562496, 54609698560, 54422782848,
  54230815360, 54033796096, 53831725056, 53624602240, 53412427648, 53195201280, 52972923136, 52745593216, 52513211520, 52275778048,
  52033292800, 51785755776, 51533166976, 51275526400, 51012834048, 50745089920, 50472294016, 50194446336, 49911546880, 49623595648,
  49330592640, 49032537856, 48729431296, 48421272960, 48108062848, 47789800960, 47466487296, 47138121856, 46804704640, 46466235648,
  46122714880, 45774142336, 45420518016, 45061841920, 44698114048, 44329334400, 43955502976, 43576619776, 43192684800, 42803698048,
  42409659520, 42010569216, 41606427136, 41197233280, 40782987648, 40363690240, 39939341056, 39509940096, 39075487360, 38635982848,
  38191426560, 37741818496, 37287158656, 36827447040, 36362683648, 35892868480, 35418001536, 34938082816, 34453112320, 33963090048,
  33468016000, 32967890176, 32462712576, 31952483200, 31437202048, 30916869120, 30391484416, 29861047936, 29325559680, 28785019648,
  28239427840, 27688784256, 27133088896, 26572341760, 26006542848, 25435692160, 24859789696, 24278835456, 23692829440, 23101771648,
  22505662080, 21904500736, 21298287616, 20687022720, 20070706048, 19449337600, 18822917376, 18191445376, 17554921600, 16913346048,
  16266718720, 15615039616, 14958308736, 14296526080, 13629691648, 12957805440, 12280867456, 11598877696, 10911836160, 10219742848,
  9522597760, 8820400896, 8113152256, 7400851840, 6683499648, 5961095680, 5233639936, 4501132416, 3763573120, 3020962048,
  2273299200, 1520584576, 762818176, 0]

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
[0, 110628800, 220543485, 329743946, 438230056, 546001669, 653058620, 759400722, 865027768, 969939529,
  1074135753, 1177616165, 1280380465, 1382428327, 1483759400, 1584373303, 1684269628, 1783447938, 1881907764, 1979648607,
  2076669932, 2172971170, 2268551715, 2363410922, 2457548107, 2550962542, 2643653457, 2735620034, 2826861408, 2917376663,
  3007164827, 3096224872, 3184555708, 3272156182, 3359025071, 3445161080, 3530562834, 3615228873, 3699157647, 3782347504,
  3864796683, 3946503303, 4027465346, 4107680644, 4187146852, 4265861415, 4343826457, 4421044145, 4497516527, 4573245489,
  4648232964, 4722480849, 4795991722, 4868766801, 4940807913, 5012116847, 5082695355, 5152545152, 5221667915, 5290065284,
  5357738862, 5424690169, 5490920733, 5556432044, 5621225554, 5685302678, 5748664793, 5811313190, 5873249169, 5934473994,
  5994988888, 6054795037, 6113893538, 6172285499, 6229971989, 6286954038, 6343232637, 6398808735, 6453683244, 6507857034,
  6561330881, 6614105575, 6666181865, 6717560458, 6768242020, 6818227174, 6867517178, 6916113805, 6964017419, 7011228457,
  7057747194, 7103573863, 7148708769, 7193152053, 7236903810, 7279964820, 7322335079, 7364014535, 7405003089, 7445300591,
  7484906844, 7523821601, 7562044694, 7599575773, 7636414435, 7672560223, 7708012765, 7742771496, 7776835793, 7810205121,
  7842878743, 7874856305, 7906137095, 7936720190, 7966604605, 7995789290, 8024273131, 8052055107, 8079133969, 8105508397,
  8131177000, 8156138314, 8180390974, 8203933364, 8226763788, 8248880471, 8270281817, 8290966019, 8310930782, 8330174139,
  8348693934, 8366487744, 8383553363, 8399888138, 8415489710, 8430355166, 8444481778, 8457866617, 8470506618, 8482398615,
  8493539282, 8503925120, 8513552514, 8522417694, 8530516730, 8537845540, 8544399826, 8550175291, 8555167245, 8559370790,
  8562780807, 8565391942, 8567198588, 8568194876, 8568374646, 8567731436, 8566258455, 8563948645, 8560794450, 8556787896,
  8551920554, 8546183496, 8539567241, 8532061702, 8523656109, 8514338965, 8504097852, 8492919364, 8480788950, 8467690713,
  8453607167, 8438518871, 8422403981, 8405237586, 8386989990, 8368266745, 8349075775, 8329403699, 8309231534, 8288567221,
  8267407879, 8245844204, 8223701896, 8201061240, 8177919224, 8154272796, 8130118861, 8105454280, 8080275872, 8054580410,
  8028358719, 8001613387, 7974341046, 7946538278, 7918201616, 7889327541, 7859906290, 7829940436, 7799426298, 7768360150,
  7736738184, 7704550078, 7671798391, 7638479159, 7604588326, 7570121784, 7535075358, 7499444804, 7463225807, 7426407052,
  7388991012, 7350973149, 7312348844, 7273113398, 7233262028, 7192877641, 7152028616, 7110533613, 7068402245, 7025614233,
  6982164077, 6938061564, 6893285606, 6847830409, 6801785090, 6755048457, 6707614329, 6659476430, 6610628323, 6561063452,
  6510775139, 6459773682, 6408034919, 6355551728, 6302316792, 6248340667, 6193597673, 6138080019, 6081798414, 6024725920,
  5966911730, 5908308985, 5848889429, 5788644057, 5727563592, 5665638536, 5602880000, 5539257073, 5474759474, 5409376661,
  5343097755, 5275934066, 5207851581, 5138838444, 5068882466, 4998005389, 4926178062, 4853335103, 4779517061, 4704697462,
  4628839192, 4551968110, 4474024056, 4395042455, 4314948910, 4233764623, 4151460802, 4068016624, 3983416180, 3897635196,
  3810648194, 3722436278, 3632975813, 3542242299, 3450212012, 3356852641, 3262160150, 3166079208, 3068577986, 2969622926,
  2869178294, 2767205895, 2663665949, 2558514902, 2451707327, 2343193887, 2232933134, 2120853206, 2006892303, 1890983397,
  1773052967, 1653020323, 1530797039, 1406284554, 1279377308, 1149944206, 1017844284, 882915438, 744968083, 603779699,
  459078624, 310533081, 157722603, 0]

private def eVec130 : List Nat :=
[0, 19601210, 39006506, 58215286, 77226968, 96040991, 114656815, 133073917, 151291798, 169309975,
  187127987, 204745388, 222161756, 239376683, 256389780, 273200678, 289809025, 306214483, 322416736, 338415481,
  354210435, 369801329, 385187910, 400369944, 415347209, 430119500, 444686629, 459048420, 473204713, 487155364,
  500900242, 514439229, 527772225, 540899139, 553819896, 566534436, 579042707, 591344676, 603440319, 615329625,
  627012596, 638489246, 649759602, 660823701, 671681592, 682333337, 692780521, 703024718, 713067490, 722910385,
  732554941, 742002684, 751255128, 760313774, 769180115, 777855629, 786341784, 794640037, 802751833, 810678606,
  818421779, 825982766, 833362967, 840563772, 847586563, 854432708, 861103567, 867600486, 873924805, 880077852,
  886060942, 891875385, 897522478, 903003506, 908319749, 913472473, 918462937, 923292389, 927962066, 932473199,
  936827006, 941024699, 945067477, 948956532, 952693048, 956278197, 959713144, 962999043, 966137043, 969128279,
  971973882, 974674972, 977232659, 979648048, 981922233, 984056299, 986051326, 987908382, 989628529, 991212819,
  992662299, 993978004, 995160964, 996212201, 997132726, 997923547, 998585660, 999120056, 999527716, 999809617,
  999966725, 1000000000, 999910395, 999698855, 999366318, 998913715, 998341969, 997651996, 996844708, 995921004,
  994881782, 993727930, 992460329, 991079855, 989587376, 987983753, 986269841, 984446489, 982514538, 980474825,
  978328177, 976075418, 973717364, 971254824, 968688602, 966019497, 963248298, 960375793, 957402759, 954329971,
  951158195, 947888193, 944520721, 941056529, 937496359, 933840952, 930091038, 926247346, 922310597, 918281506,
  914160784, 909949135, 905647259, 901255851, 896775598, 892207185, 887551289, 882808583, 877979736, 873065409,
  868066261, 862982943, 857816104, 852566385, 847234424, 841820854, 836326303, 830751394, 825096744, 819362967,
  813550672, 807660462, 801692938, 795648694, 789528320, 783407946, 777287572, 771167198, 765046824, 758926450,
  752806076, 746685702, 740565328, 734444954, 728324580, 722204206, 716083832, 709963458, 703843084, 697722710,
  691602336, 685481962, 679361588, 673241214, 667120840, 661000466, 654880092, 648759718, 642639344, 636518970,
  630398596, 624278222, 618157848, 612037474, 605917100, 599796726, 593676352, 587555978, 581435604, 575315230,
  569194856, 563074482, 556954108, 550833734, 544713360, 538592986, 532472612, 526352238, 520231864, 514111490,
  507991116, 501870742, 495750368, 489629994, 483509620, 477389246, 471268872, 465148498, 459028124, 452907750,
  446787375, 440667000, 434546625, 428426250, 422305875, 416185500, 410065125, 403944750, 397824375, 391704000,
  385583625, 379463250, 373342875, 367222500, 361102125, 354981750, 348861375, 342741000, 336620625, 330500250,
  324379875, 318259500, 312139125, 306018750, 299898375, 293778000, 287657625, 281537250, 275416875, 269296500,
  263176125, 257055750, 250935375, 244815000, 238694625, 232574250, 226453875, 220333500, 214213125, 208092750,
  201972375, 195852000, 189731625, 183611250, 177490875, 171370500, 165250125, 159129750, 153009375, 146889000,
  140768625, 134648250, 128527875, 122407500, 116287125, 110166750, 104046375, 97926000, 91805625, 85685250,
  79564875, 73444500, 67324125, 61203750, 55083375, 48963000, 42842625, 36722250, 30601875, 24481500,
  18361125, 12240750, 6120375, 0]

private def u130 : List Nat :=
[0, 110628801, 220543486, 329743947, 438230057, 546001670, 653058621, 759400723, 865027769, 969939530,
  1074135754, 1177616166, 1280380466, 1382428328, 1483759401, 1584373304, 1684269629, 1783447939, 1881907765, 1979648608,
  2076669933, 2172971171, 2268551716, 2363410923, 2457548108, 2550962543, 2643653458, 2735620035, 2826861409, 2917376664,
  3007164828, 3096224873, 3184555709, 3272156183, 3359025072, 3445161081, 3530562835, 3615228874, 3699157648, 3782347505,
  3864796684, 3946503304, 4027465347, 4107680645, 4187146853, 4265861416, 4343826458, 4421044146, 4497516528, 4573245490,
  4648232965, 4722480850, 4795991723, 4868766802, 4940807914, 5012116848, 5082695356, 5152545153, 5221667916, 5290065285,
  5357738863, 5424690170, 5490920734, 5556432045, 5621225555, 5685302679, 5748664794, 5811313191, 5873249170, 5934473995,
  5994988889, 6054795038, 6113893539, 6172285500, 6229971990, 6286954039, 6343232638, 6398808736, 6453683245, 6507857035,
  6561330882, 6614105576, 6666181866, 6717560459, 6768242021, 6818227175, 6867517179, 6916113806, 6964017420, 7011228458,
  7057747195, 7103573864, 7148708770, 7193152054, 7236903811, 7279964821, 7322335080, 7364014536, 7405003090, 7445300592,
  7484906845, 7523821602, 7562044695, 7599575774, 7636414436, 7672560224, 7708012766, 7742771497, 7776835794, 7810205122,
  7842878744, 7874856306, 7906137096, 7936720191, 7966604606, 7995789291, 8024273132, 8052055108, 8079133970, 8105508398,
  8131177001, 8156138315, 8180390975, 8203933365, 8226763789, 8248880472, 8270281818, 8290966020, 8310930783, 8330174140,
  8348693935, 8366487745, 8383553364, 8399888139, 8415489711, 8430355167, 8444481779, 8457866618, 8470506619, 8482398616,
  8493539283, 8503925121, 8513552515, 8522417695, 8530516731, 8537845541, 8544399827, 8550175292, 8555167246, 8559370791,
  8562780808, 8565391943, 8567198589, 8568194877, 8568374647, 8567731437, 8566258456, 8563948646, 8560794451, 8556787897,
  8551920555, 8546183497, 8539567242, 8532061703, 8523656110, 8514338966, 8504097853, 8492919365, 8480788951, 8467690714,
  8453607168, 8438518872, 8422403982, 8405237587, 8386989991, 8368266746, 8349075776, 8329403700, 8309231535, 8288567222,
  8267407880, 8245844205, 8223701897, 8201061241, 8177919225, 8154272797, 8130118862, 8105454281, 8080275873, 8054580411,
  8028358720, 8001613388, 7974341047, 7946538279, 7918201617, 7889327542, 7859906291, 7829940437, 7799426299, 7768360151,
  7736738185, 7704550079, 7671798392, 7638479160, 7604588327, 7570121785, 7535075359, 7499444805, 7463225808, 7426407053,
  7388991013, 7350973150, 7312348845, 7273113399, 7233262029, 7192877642, 7152028617, 7110533614, 7068402246, 7025614234,
  6982164078, 6938061565, 6893285607, 6847830410, 6801785091, 6755048458, 6707614330, 6659476431, 6610628324, 6561063453,
  6510775140, 6459773683, 6408034920, 6355551729, 6302316793, 6248340668, 6193597674, 6138080020, 6081798415, 6024725921,
  5966911731, 5908308986, 5848889430, 5788644058, 5727563593, 5665638537, 5602880001, 5539257074, 5474759475, 5409376662,
  5343097756, 5275934067, 5207851582, 5138838445, 5068882467, 4998005390, 4926178063, 4853335104, 4779517062, 4704697463,
  4628839193, 4551968111, 4474024057, 4395042456, 4314948911, 4233764624, 4151460803, 4068016625, 3983416181, 3897635197,
  3810648195, 3722436279, 3632975814, 3542242300, 3450212013, 3356852642, 3262160151, 3166079209, 3068577987, 2969622927,
  2869178295, 2767205896, 2663665950, 2558514903, 2451707328, 2343193888, 2232933135, 2120853207, 2006892304, 1890983398,
  1773052968, 1653020324, 1530797040, 1406284555, 1279377309, 1149944207, 1017844285, 882915439, 744968084, 603779700,
  459078625, 310533082, 157722604, 0]

private def c172_out : List Nat :=
[0, 91844750, 183111358, 273800433, 363912566, 453448389, 542408455, 630793201, 718603108, 805838639,
  892500780, 978589499, 1064105230, 1149048388, 1233419367, 1317218540, 1400446261, 1483102863, 1565188658, 1646703903,
  1727648869, 1808023805, 1887828939, 1967064477, 2045730604, 2123827447, 2201355148, 2278313825, 2354703575, 2430524471,
  2505776527, 2580459771, 2654574208, 2728119819, 2801096562, 2873504370, 2945343152, 3016612793, 3087313112, 3157443944,
  3227005098, 3295996358, 3364417481, 3432268198, 3499548724, 3566259669, 3632400587, 3697971089, 3762970670, 3827398798,
  3891254999, 3954538679, 4017249215, 4079386506, 4140949861, 4201938560, 4262351848, 4322188938, 4381449010, 4440131209,
  4498234745, 4555758692, 4612702088, 4669063935, 4724843300, 4780039108, 4834650245, 4888675664, 4942114168, 4994964854,
  5047226551, 5098897930, 5149977617, 5200464194, 5250356194, 5299652224, 5348350719, 5396450063, 5443948588, 5490844573,
  5537136373, 5582822153, 5627900022, 5672368027, 5716224353, 5759467027, 5802093706, 5844102297, 5885490565, 5926256072,
  5966396545, 6005909373, 6044792168, 6083042121, 6120656563, 6157632674, 6193967528, 6229658125, 6264701339, 6299093914,
  6332832505, 6365913647, 6398333753, 6430089118, 6461175871, 6491590140, 6521327753, 6550384377, 6578755509, 6606436463,
  6633422359, 6659708113, 6685288417, 6710157728, 6734310250, 6757739977, 6780440520, 6802405167, 6823626854, 6844098130,
  6863811116, 6882757464, 6900928299, 6918314182, 6934904964, 6950689731, 6965656687, 6979792995, 6993084591, 7005515901,
  7017069492, 7027725546, 7037460223, 7046810535, 7055774778, 7064351220, 7072538121, 7080395320, 7087950063, 7095107928,
  7101867113, 7108221530, 7114173603, 7119721473, 7124863259, 7129597062, 7133916573, 7137824244, 7141318115, 7144396203,
  7147056507, 7149292482, 7151097498, 7152478597, 7153442906, 7153969814, 7154052462, 7153707397, 7152927728, 7151715993,
  7150093883, 7148025622, 7145504066, 7142531707, 7139115972, 7135244656, 7130915329, 7126125523, 7120872760, 7115154520,
  7108973357, 7102326723, 7095206864, 7087611124, 7079542091, 7070997076, 7061984000, 7052489480, 7042494530, 7032007088,
  7021024271, 7009636771, 6997670285, 6985205097, 6972238191, 6958766512, 6944786961, 6930296397, 6915291635, 6899769446,
  6883720651, 6867147835, 6850047626, 6832416603, 6814251295, 6795548180, 6776297491, 6756501797, 6736157414, 6715260611,
  6693807577, 6671787985, 6649204391, 6626052827, 6602329232, 6578029494, 6553149434, 6527684803, 6501631281, 6474977548,
  6447726074, 6419872315, 6391411647, 6362339365, 6332650682, 6302428499, 6271741189, 6240407407, 6208436761, 6175808965,
  6142518513, 6108575186, 6073957890, 6038660825, 6002773101, 5966193519, 5928915891, 5890933934, 5852241203, 5812831135,
  5772697044, 5731849221, 5690263495, 5647932735, 5604849617, 5561024687, 5516432256, 5471064524, 5424932189, 5378008304,
  5330342052, 5281886562, 5232613569, 5182514055, 5131578731, 5079798089, 5027183226, 4973703218, 4919347770, 4864106327,
  4807967994, 4750944068, 4693000519, 4634125475, 4574306731, 4513566011, 4451874146, 4389165735, 4325481306, 4260794366,
  4195067778, 4128327379, 4060512984, 3991659993, 3921693985, 3850636132, 3778457615, 3705137579, 3630660083, 3555000819,
  3478134274, 3400041512, 3320698858, 3240081769, 3158166475, 3074920615, 2990340100, 2904369542, 2816977052, 2728129004,
  2637789594, 2545920548, 2452482002, 2357430308, 2260719938, 2162301441, 2062133244, 1960143343, 1856269782, 1750445353,
  1642596330, 1532641787, 1420493023, 1306051151, 1189210220, 1069838659, 947794905, 822916088, 695011600, 563857487,
  429179941, 290643601, 147820839, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 303 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 173 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 49530969 49914930 1000000 tailC_130_1024 173 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 98865767703 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    98865767703 * 383961 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 303, (runPrimalTours 303 130 1024 40 (gsInitList180 303)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 303) (b := 130) (epsP := 1024) (s_sub_b := 173) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 49530969) (bp := 49914930) (p := 383961) (q := 1000000)
    (D := 1000000000) (A := 98865767703) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 303 172 44000 10 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 131) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 303 W14_D_FIN W14_EPS_172 (runCone 303 w14OuterCone c172_out) = 91844749 := by
  change gsClosingVal 303 172 44000 c172_out = 91844749
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 91844749 D24 (15443484 * 15443484) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 303 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 303 303 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 303 303 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 303, (gsSchedUQ24_180 303 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 303 w14OuterStages = (runPrimalTours 303 172 W14_EPS_172 10 (runPrimalTours 303 130 W14_EPS_PRE 40 (gsInitList180 303))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 303 w14OuterStages = (runPrimalTours 303 172 44000 10 (runPrimalTours 303 130 1024 40 (gsInitList180 303))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 10 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 303 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 303) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 303) (le_refl 303)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 303) (le_refl 303)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 91844749 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 303 W14_D_FIN W14_EPS_172
            (runCone 303 w14OuterCone (gsSchedUQ24_180 303 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 303 W14_D_FIN W14_EPS_172 (runCone 303 w14OuterCone c172_out) := hmono_n
      _ = 91844749 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((91844749 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((15443484 * 15443484 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
