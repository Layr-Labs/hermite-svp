import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 465` Hermite Multiplier (`gamma = 631010 / 10000 = 63.101000`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x24` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `139074241` (`gamma_exact = 63.100921 <= 63.101000`).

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
def W14_GAMMA_NUM : Nat := 631010
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 24 W14_EPS_172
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
[0, 1172012032, 2338972288, 3500880768, 4657737472, 5809542400, 6956295552, 8097996928, 9234646528, 10366244352,
  11492790400, 12614284672, 13730727168, 14842117888, 15948456832, 17049744000, 18145979392, 19237163008, 20323294848, 21404374912,
  22480403200, 23551379712, 24617304448, 25678177408, 26733998592, 27784768000, 28830485632, 29871151488, 30906765568, 31937327872,
  32962838400, 33983297152, 34998704128, 36009059328, 37014362752, 38014614400, 39009814272, 39999962368, 40985058688, 41965103232,
  42940096000, 43910036992, 44874926208, 45834763648, 46789549312, 47739283200, 48683965312, 49623595648, 50558174208, 51487700992,
  52412176000, 53331599232, 54245970688, 55155290368, 56059558272, 56958774400, 57852938752, 58742051328, 59626112128, 60505121152,
  61379078400, 62247983872, 63111837568, 63970639488, 64824389632, 65673088000, 66516734592, 67355329408, 68188872448, 69017363712,
  69840803200, 70659190912, 71472526848, 72280811008, 73084043392, 73882224000, 74675352832, 75463429888, 76246455168, 77024428672,
  77797350400, 78565220352, 79328038528, 80085804928, 80838519552, 81586182400, 82328793472, 83066352768, 83798860288, 84526316032,
  85248720000, 85966072192, 86678372608, 87385621248, 88087818112, 88784963200, 89477056512, 90164098048, 90846087808, 91523025792,
  92194912000, 92861746432, 93523529088, 94180259968, 94831939072, 95478566400, 96120141952, 96756665728, 97388137728, 98014557952,
  98635926400, 99252243072, 99863507968, 100469721088, 101070882432, 101666992000, 102258049792, 102844055808, 103425010048, 104000912512,
  104571763200, 105137562112, 105698309248, 106254004608, 106804648192, 107350240000, 107890780032, 108426268288, 108956704768, 109482089472,
  110002422400, 110517703552, 111027932928, 111533110528, 112033236352, 112528310400, 113018332672, 113503303168, 113983221888, 114458088832,
  114927904000, 115392667392, 115852379008, 116307038848, 116756646912, 117201203200, 117640707712, 118075160448, 118504561408, 118928910592,
  119348208000, 119762453632, 120171647488, 120575789568, 120974879872, 121368918400, 121757905152, 122141840128, 122520723328, 122894554752,
  123263334400, 123627062272, 123985738368, 124339362688, 124687935232, 125031456000, 125369924992, 125703342208, 126031707648, 126355021312,
  126673283200, 126986493312, 127294651648, 127597758208, 127895812992, 128188816000, 128476767232, 128759666688, 129037514368, 129310310272,
  129578054400, 129840746752, 130098387328, 130350976128, 130598513152, 130840998400, 131078431872, 131310813568, 131538143488, 131760421632,
  131977648000, 132189822592, 132396945408, 132599016448, 132796035712, 132988003200, 133174918912, 133356782848, 133533595008, 133705355392,
  133872064000, 134033720832, 134190325888, 134341879168, 134488380672, 134629830400, 134766228352, 134897574528, 135023868928, 135145111552,
  135261302400, 135372441472, 135478528768, 135579564288, 135675548032, 135766480000, 135852360192, 135933188608, 136008965248, 136079690112,
  136145363200, 136205984512, 136261554048, 136312071808, 136357537792, 136397952000, 136433314432, 136463625088, 136488883968, 136509091072,
  136524246400, 136534349952, 136539401728, 136539401728, 136534349952, 136524246400, 136509091072, 136488883968, 136463625088, 136433314432,
  136397952000, 136357537792, 136312071808, 136261554048, 136205984512, 136145363200, 136079690112, 136008965248, 135933188608, 135852360192,
  135766480000, 135675548032, 135579564288, 135478528768, 135372441472, 135261302400, 135145111552, 135023868928, 134897574528, 134766228352,
  134629830400, 134488380672, 134341879168, 134190325888, 134033720832, 133872064000, 133705355392, 133533595008, 133356782848, 133174918912,
  132988003200, 132796035712, 132599016448, 132396945408, 132189822592, 131977648000, 131760421632, 131538143488, 131310813568, 131078431872,
  130840998400, 130598513152, 130350976128, 130098387328, 129840746752, 129578054400, 129310310272, 129037514368, 128759666688, 128476767232,
  128188816000, 127895812992, 127597758208, 127294651648, 126986493312, 126673283200, 126355021312, 126031707648, 125703342208, 125369924992,
  125031456000, 124687935232, 124339362688, 123985738368, 123627062272, 123263334400, 122894554752, 122520723328, 122141840128, 121757905152,
  121368918400, 120974879872, 120575789568, 120171647488, 119762453632, 119348208000, 118928910592, 118504561408, 118075160448, 117640707712,
  117201203200, 116756646912, 116307038848, 115852379008, 115392667392, 114927904000, 114458088832, 113983221888, 113503303168, 113018332672,
  112528310400, 112033236352, 111533110528, 111027932928, 110517703552, 110002422400, 109482089472, 108956704768, 108426268288, 107890780032,
  107350240000, 106804648192, 106254004608, 105698309248, 105137562112, 104571763200, 104000912512, 103425010048, 102844055808, 102258049792,
  101666992000, 101070882432, 100469721088, 99863507968, 99252243072, 98635926400, 98014557952, 97388137728, 96756665728, 96120141952,
  95478566400, 94831939072, 94180259968, 93523529088, 92861746432, 92194912000, 91523025792, 90846087808, 90164098048, 89477056512,
  88784963200, 88087818112, 87385621248, 86678372608, 85966072192, 85248720000, 84526316032, 83798860288, 83066352768, 82328793472,
  81586182400, 80838519552, 80085804928, 79328038528, 78565220352, 77797350400, 77024428672, 76246455168, 75463429888, 74675352832,
  73882224000, 73084043392, 72280811008, 71472526848, 70659190912, 69840803200, 69017363712, 68188872448, 67355329408, 66516734592,
  65673088000, 64824389632, 63970639488, 63111837568, 62247983872, 61379078400, 60505121152, 59626112128, 58742051328, 57852938752,
  56958774400, 56059558272, 55155290368, 54245970688, 53331599232, 52412176000, 51487700992, 50558174208, 49623595648, 48683965312,
  47739283200, 46789549312, 45834763648, 44874926208, 43910036992, 42940096000, 41965103232, 40985058688, 39999962368, 39009814272,
  38014614400, 37014362752, 36009059328, 34998704128, 33983297152, 32962838400, 31937327872, 30906765568, 29871151488, 28830485632,
  27784768000, 26733998592, 25678177408, 24617304448, 23551379712, 22480403200, 21404374912, 20323294848, 19237163008, 18145979392,
  17049744000, 15948456832, 14842117888, 13730727168, 12614284672, 11492790400, 10366244352, 9234646528, 8097996928, 6956295552,
  5809542400, 4657737472, 3500880768, 2338972288, 1172012032, 0]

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
[0, 168143335, 335566864, 502270609, 668254593, 833518841, 998063378, 1161888232, 1324993430, 1487379003,
  1649044980, 1809991394, 1970218277, 2129725662, 2288513584, 2446582079, 2603931182, 2760560930, 2916471361, 3071662513,
  3226134424, 3379887134, 3532920682, 3685235107, 3836830449, 3987706749, 4137864046, 4287302380, 4436021790, 4584022316,
  4731303997, 4877866871, 5023710976, 5168836349, 5313243027, 5456931044, 5599900435, 5742151233, 5883683469, 6024497173,
  6164592373, 6303969096, 6442627367, 6580567208, 6717788639, 6854291678, 6990076339, 7125142635, 7259490576, 7393120167,
  7526031411, 7658224306, 7789698848, 7920455028, 8050492833, 8179812244, 8308413240, 8436295792, 8563459867, 8689905427,
  8815632426, 8940640814, 9064930533, 9188501518, 9311353697, 9433486989, 9554901307, 9675596554, 9795572623, 9914829398,
  10033366753, 10151184551, 10268282643, 10384660867, 10500319049, 10615257001, 10729474518, 10842971380, 10955747348, 11067802202,
  11179135741, 11289747780, 11399638150, 11508806699, 11617253290, 11724977807, 11831980145, 11938260213, 12043817935, 12148653249,
  12252766106, 12356156471, 12458824322, 12560769649, 12661992454, 12762492750, 12862270563, 12961325928, 13059658893, 13157269514,
  13254157857, 13350323998, 13445768023, 13540490025, 13634490106, 13727768376, 13820324952, 13912159959, 14003273529, 14093665800,
  14183336917, 14272287031, 14360516297, 14448024876, 14534812934, 14620880641, 14706228172, 14790855704, 14874763419, 14957951506,
  15040420168, 15122169607, 15203200029, 15283511639, 15363104643, 15441979247, 15520135658, 15597574080, 15674294723, 15750297795,
  15825583502, 15900152047, 15974003631, 16047138452, 16119556705, 16191258581, 16262244267, 16332513946, 16402067796, 16470905991,
  16539028699, 16606436082, 16673128296, 16739105491, 16804367813, 16868915402, 16932748388, 16995866894, 17058271033, 17119960909,
  17180936618, 17241198244, 17300745862, 17359579535, 17417699314, 17475105239, 17531797338, 17587775626, 17643040102, 17697590755,
  17751427560, 17804550473, 17856959437, 17908654378, 17959635203, 18009901805, 18059454055, 18108291809, 18156414900, 18203823142,
  18250516328, 18296494229, 18341756594, 18386303147, 18430133588, 18473247591, 18515644804, 18557324848, 18598287314, 18638531764,
  18678057731, 18716864714, 18754952180, 18792319559, 18828966244, 18864891592, 18900094917, 18934575493, 18968332549, 19001365267,
  19033672782, 19065254177, 19096108481, 19126234666, 19155631643, 19184298257, 19212233287, 19239435436, 19265903330, 19291635510,
  19316630424, 19340886421, 19364401741, 19387174501, 19409202685, 19430484123, 19451016471, 19470797175, 19489828357, 19508112185,
  19525650707, 19542445810, 19558499426, 19573813451, 19588390464, 19602231683, 19615338935, 19627714009, 19639358657, 19650274594,
  19660463498, 19669927008, 19678666727, 19686684175, 19693980879, 19700558330, 19706417981, 19711561246, 19715989501, 19719704038,
  19722706158, 19724997123, 19726578158, 19727450447, 19727615088, 19727073189, 19725825820, 19723874010, 19721218749, 19717860988,
  19713801637, 19709041567, 19703581554, 19697422388, 19690564818, 19683009551, 19674757253, 19665808548, 19656164693, 19645827461,
  19634797216, 19623074394, 19610659272, 19597552081, 19583753127, 19569262551, 19554080449, 19538207600, 19521644000, 19504389597,
  19486444291, 19467807934, 19448480328, 19428461225, 19407750459, 19386347679, 19364252481, 19341464409, 19317983092, 19293807963,
  19268938400, 19243373869, 19217113632, 19190157334, 19162504265, 19134153501, 19105104056, 19075354882, 19044904863, 19013752980,
  18981897982, 18949338550, 18916073293, 18882100748, 18847419549, 18812028079, 18775924644, 18739107467, 18701574954, 18663325297,
  18624356200, 18584665697, 18544251633, 18503111584, 18461243343, 18418644259, 18375311972, 18331243568, 18286436320, 18240887300,
  18194593441, 18147551579, 18099758386, 18051210365, 18001903900, 17951835220, 17901000396, 17849395347, 17797015773, 17743857378,
  17689915472, 17635185157, 17579661314, 17523338590, 17466211377, 17408273805, 17349519715, 17289942646, 17229535806, 17168292137,
  17106204082, 17043263668, 16979462467, 16914791550, 16849241436, 16782802037, 16715462585, 16647211581, 16578036609, 16507924261,
  16436859987, 16364827891, 16291810486, 16217788331, 16142739581, 16066639327, 15989457871, 15911800767, 15833675937, 15755070002,
  15675963977, 15596365805, 15516272604, 15435775070, 15354698902, 15273124386, 15191048511, 15108468224, 15025380429, 14941781989,
  14857669721, 14773040399, 14687884849, 14602205658, 14515999457, 14429262830, 14341992309, 14254184374, 14165829264, 14076929551,
  13987481553, 13897481545, 13806925719, 13715803753, 13624118206, 13531865114, 13439040421, 13345640019, 13251659733, 13157095320,
  13061942463, 12966189848, 12869839949, 12772888227, 12675330063, 12577160757, 12478375528, 12379057282, 12279274397, 12178845534,
  12077780307, 11976058435, 11873674419, 11770638046, 11666928228, 11562539172, 11457559994, 11351889501, 11245521514, 11138449756,
  11030667789, 10922169058, 10812946885, 10703011568, 10592338945, 10480921894, 10368753099, 10255843114, 10142166260, 10027714747,
  9912499283, 9796492930, 9679744880, 9562208275, 9443854860, 9324675629, 9204661304, 9083802389, 8962109994, 8839553208,
  8716121749, 8591805077, 8466592311, 8340494763, 8213478418, 8085531421, 7956641583, 7826830646, 7696069460, 7564292642,
  7431540740, 7297787282, 7162995153, 7027190212, 6890312299, 6752396838, 6613369434, 6473251287, 6332013606, 6189635569,
  6046101265, 5901386421, 5755465560, 5608319784, 5459925459, 5310258086, 5159293940, 5007000710, 4853374360, 4698359559,
  4541924478, 4384035558, 4224657066, 4063750807, 3901277002, 3737192095, 3571450661, 3404003361, 3234808749, 3063794961,
  2890900198, 2716057433, 2539193143, 2360226639, 2179069495, 1995623151, 1809782045, 1621415083, 1430381301, 1236518595,
  1039637381, 839515137, 635880203, 428400800, 216656463, 0]

private def eVec130 : List Nat :=
[0, 10335313, 20627798, 30877125, 41082971, 51245015, 61362939, 71436429, 81465175, 91448870,
  101387212, 111279900, 121126638, 130927133, 140681097, 150388244, 160048290, 169660959, 179225974, 188743063,
  198211958, 207632395, 217004111, 226326848, 235600353, 244824373, 253998661, 263122972, 272197065, 281220701,
  290193648, 299115673, 307986548, 316806050, 325573957, 334290050, 342954115, 351565941, 360125320, 368632046,
  377085918, 385486736, 393834307, 402128437, 410368937, 418555622, 426688308, 434766816, 442790970, 450760595,
  458675521, 466535582, 474340612, 482090450, 489784937, 497423920, 505007244, 512534761, 520006324, 527421789,
  534781017, 542083868, 549330209, 556519907, 563652833, 570728861, 577747867, 584709730, 591614332, 598461559,
  605251297, 611983438, 618657873, 625274499, 631833214, 638333919, 644776517, 651160915, 657487022, 663754751,
  669964022, 676114756, 682206883, 688240333, 694215046, 700130961, 705988024, 711786186, 717525401, 723205627,
  728826827, 734388967, 739892019, 745335958, 750720760, 756046410, 761312892, 766520197, 771668319, 776757254,
  781787003, 786757571, 791668964, 796521194, 801314276, 806048225, 810723065, 815338817, 819895511, 824393175,
  828831843, 833211551, 837532339, 841794248, 845997323, 850141612, 854227165, 858254036, 862222279, 866131955,
  869983123, 873775847, 877510192, 881186228, 884804026, 888363657, 891865199, 895308728, 898694325, 902022071,
  905292052, 908504353, 911659064, 914756275, 917796078, 920778569, 923703843, 926572000, 929383139, 932137364,
  934834777, 937475484, 940059594, 942587214, 945058457, 947473435, 949832261, 952135052, 954381924, 956572997,
  958708390, 960788225, 962812626, 964781716, 966695622, 968554471, 970358391, 972107512, 973801965, 975441883,
  977027398, 978558646, 980035762, 981458883, 982828148, 984143694, 985405663, 986614195, 987769433, 988871520,
  989920599, 990916816, 991860316, 992751247, 993589756, 994375992, 995110103, 995792240, 996422554, 997001197,
  997528320, 998004077, 998428622, 998802109, 999124693, 999396530, 999617776, 999788588, 999909124, 999979542,
  1000000000, 999970658, 999891675, 999763211, 999585427, 999358484, 999082544, 998757768, 998384320, 997962360,
  997492054, 996973564, 996407054, 995792687, 995130630, 994421046, 993664101, 992859959, 992008985, 991111537,
  990167974, 989178650, 988143918, 987064127, 985939622, 984770749, 983557849, 982301259, 981001317, 979658355,
  978272706, 976844696, 975374652, 973862897, 972309753, 970715536, 969080565, 967405151, 965689606, 963934238,
  962139355, 960305260, 958432254, 956520637, 954570706, 952582756, 950557079, 948493965, 946393702, 944256577,
  942082872, 939872869, 937626847, 935345084, 933027853, 930675429, 928288082, 925866080, 923409689, 920919176,
  918394801, 915836826, 913245508, 910621105, 907963871, 905274059, 902551918, 899797698, 897011646, 894194006,
  891345021, 888464933, 885553980, 882612401, 879640430, 876638302, 873606248, 870544499, 867453283, 864332826,
  861183355, 858005091, 854798257, 851563071, 848299753, 845008519, 841689583, 838343158, 834969457, 831568688,
  828141060, 824686779, 821206051, 817699079, 814166065, 810607210, 807022711, 803412766, 799777572, 796117321,
  792432208, 788722423, 784988155, 781229594, 777446927, 773640337, 769810011, 765956130, 762078875, 758178426,
  754254962, 750308660, 746339695, 742348241, 738334473, 734298560, 730240675, 726160985, 722059658, 717936861,
  713792759, 709627516, 705441295, 701234256, 697006561, 692758367, 688489833, 684201115, 679892369, 675563747,
  671215404, 666847491, 662460159, 658053556, 653627832, 649183132, 644719604, 640237392, 635736640, 631217490,
  626680083, 622124561, 617551063, 612959727, 608350690, 603724088, 599080057, 594436026, 589791995, 585147964,
  580503933, 575859902, 571215871, 566571840, 561927809, 557283778, 552639747, 547995716, 543351685, 538707654,
  534063623, 529419592, 524775561, 520131530, 515487499, 510843468, 506199437, 501555406, 496911375, 492267344,
  487623313, 482979282, 478335251, 473691220, 469047189, 464403158, 459759127, 455115096, 450471065, 445827034,
  441183003, 436538972, 431894941, 427250910, 422606879, 417962848, 413318817, 408674786, 404030755, 399386724,
  394742693, 390098662, 385454631, 380810600, 376166569, 371522538, 366878507, 362234476, 357590445, 352946414,
  348302383, 343658352, 339014321, 334370290, 329726259, 325082228, 320438197, 315794166, 311150135, 306506104,
  301862073, 297218042, 292574011, 287929980, 283285949, 278641918, 273997887, 269353856, 264709824, 260065792,
  255421760, 250777728, 246133696, 241489664, 236845632, 232201600, 227557568, 222913536, 218269504, 213625472,
  208981440, 204337408, 199693376, 195049344, 190405312, 185761280, 181117248, 176473216, 171829184, 167185152,
  162541120, 157897088, 153253056, 148609024, 143964992, 139320960, 134676928, 130032896, 125388864, 120744832,
  116100800, 111456768, 106812736, 102168704, 97524672, 92880640, 88236608, 83592576, 78948544, 74304512,
  69660480, 65016448, 60372416, 55728384, 51084352, 46440320, 41796288, 37152256, 32508224, 27864192,
  23220160, 18576128, 13932096, 9288064, 4644032, 0]

private def u130 : List Nat :=
[0, 168143336, 335566865, 502270610, 668254594, 833518842, 998063379, 1161888233, 1324993431, 1487379005,
  1649044982, 1809991396, 1970218279, 2129725664, 2288513586, 2446582081, 2603931184, 2760560932, 2916471363, 3071662516,
  3226134427, 3379887137, 3532920685, 3685235110, 3836830452, 3987706752, 4137864049, 4287302383, 4436021793, 4584022320,
  4731304001, 4877866875, 5023710980, 5168836353, 5313243031, 5456931048, 5599900439, 5742151237, 5883683473, 6024497178,
  6164592378, 6303969101, 6442627372, 6580567213, 6717788644, 6854291683, 6990076344, 7125142640, 7259490581, 7393120172,
  7526031417, 7658224312, 7789698854, 7920455034, 8050492839, 8179812250, 8308413246, 8436295798, 8563459873, 8689905433,
  8815632432, 8940640820, 9064930540, 9188501525, 9311353704, 9433486996, 9554901314, 9675596561, 9795572630, 9914829405,
  10033366760, 10151184558, 10268282650, 10384660874, 10500319056, 10615257009, 10729474526, 10842971388, 10955747356, 11067802210,
  11179135749, 11289747788, 11399638158, 11508806707, 11617253298, 11724977815, 11831980153, 11938260221, 12043817943, 12148653257,
  12252766115, 12356156480, 12458824331, 12560769658, 12661992463, 12762492759, 12862270572, 12961325937, 13059658902, 13157269523,
  13254157866, 13350324007, 13445768032, 13540490034, 13634490115, 13727768385, 13820324961, 13912159968, 14003273539, 14093665810,
  14183336927, 14272287041, 14360516307, 14448024886, 14534812944, 14620880651, 14706228182, 14790855714, 14874763429, 14957951516,
  15040420178, 15122169617, 15203200039, 15283511649, 15363104653, 15441979257, 15520135668, 15597574090, 15674294733, 15750297805,
  15825583512, 15900152057, 15974003642, 16047138463, 16119556716, 16191258592, 16262244278, 16332513957, 16402067807, 16470906002,
  16539028710, 16606436093, 16673128307, 16739105502, 16804367824, 16868915413, 16932748399, 16995866905, 17058271044, 17119960920,
  17180936629, 17241198255, 17300745873, 17359579546, 17417699325, 17475105250, 17531797349, 17587775637, 17643040113, 17697590766,
  17751427571, 17804550484, 17856959448, 17908654389, 17959635214, 18009901816, 18059454066, 18108291820, 18156414911, 18203823153,
  18250516339, 18296494240, 18341756605, 18386303158, 18430133599, 18473247602, 18515644815, 18557324859, 18598287325, 18638531775,
  18678057742, 18716864725, 18754952191, 18792319570, 18828966255, 18864891603, 18900094928, 18934575504, 18968332560, 19001365278,
  19033672793, 19065254188, 19096108492, 19126234677, 19155631654, 19184298268, 19212233298, 19239435447, 19265903341, 19291635521,
  19316630435, 19340886432, 19364401752, 19387174512, 19409202696, 19430484134, 19451016482, 19470797186, 19489828368, 19508112196,
  19525650718, 19542445821, 19558499437, 19573813462, 19588390475, 19602231694, 19615338946, 19627714020, 19639358668, 19650274605,
  19660463509, 19669927019, 19678666738, 19686684186, 19693980890, 19700558341, 19706417992, 19711561257, 19715989512, 19719704049,
  19722706169, 19724997134, 19726578169, 19727450458, 19727615099, 19727073200, 19725825831, 19723874021, 19721218760, 19717860999,
  19713801648, 19709041578, 19703581565, 19697422399, 19690564829, 19683009562, 19674757264, 19665808559, 19656164704, 19645827472,
  19634797227, 19623074405, 19610659283, 19597552092, 19583753137, 19569262561, 19554080459, 19538207610, 19521644010, 19504389607,
  19486444301, 19467807944, 19448480338, 19428461235, 19407750469, 19386347689, 19364252491, 19341464419, 19317983102, 19293807973,
  19268938410, 19243373879, 19217113642, 19190157344, 19162504275, 19134153511, 19105104066, 19075354892, 19044904873, 19013752990,
  18981897992, 18949338560, 18916073303, 18882100757, 18847419558, 18812028088, 18775924653, 18739107476, 18701574963, 18663325306,
  18624356209, 18584665706, 18544251642, 18503111593, 18461243352, 18418644268, 18375311981, 18331243577, 18286436329, 18240887309,
  18194593450, 18147551588, 18099758395, 18051210374, 18001903909, 17951835229, 17901000405, 17849395355, 17797015781, 17743857386,
  17689915480, 17635185165, 17579661322, 17523338598, 17466211385, 17408273813, 17349519723, 17289942654, 17229535814, 17168292145,
  17106204090, 17043263676, 16979462475, 16914791558, 16849241444, 16782802045, 16715462593, 16647211589, 16578036616, 16507924268,
  16436859994, 16364827898, 16291810493, 16217788338, 16142739588, 16066639334, 15989457878, 15911800774, 15833675944, 15755070009,
  15675963984, 15596365812, 15516272611, 15435775077, 15354698909, 15273124393, 15191048518, 15108468231, 15025380435, 14941781995,
  14857669727, 14773040405, 14687884855, 14602205664, 14515999463, 14429262836, 14341992315, 14254184380, 14165829270, 14076929557,
  13987481559, 13897481551, 13806925725, 13715803759, 13624118212, 13531865120, 13439040427, 13345640025, 13251659738, 13157095325,
  13061942468, 12966189853, 12869839954, 12772888232, 12675330068, 12577160762, 12478375533, 12379057287, 12279274402, 12178845539,
  12077780312, 11976058440, 11873674424, 11770638051, 11666928233, 11562539177, 11457559999, 11351889505, 11245521518, 11138449760,
  11030667793, 10922169062, 10812946889, 10703011572, 10592338949, 10480921898, 10368753103, 10255843118, 10142166264, 10027714751,
  9912499287, 9796492934, 9679744884, 9562208279, 9443854864, 9324675633, 9204661308, 9083802392, 8962109997, 8839553211,
  8716121752, 8591805080, 8466592314, 8340494766, 8213478421, 8085531424, 7956641586, 7826830649, 7696069463, 7564292645,
  7431540743, 7297787285, 7162995156, 7027190215, 6890312302, 6752396841, 6613369436, 6473251289, 6332013608, 6189635571,
  6046101267, 5901386423, 5755465562, 5608319786, 5459925461, 5310258088, 5159293942, 5007000712, 4853374362, 4698359561,
  4541924480, 4384035560, 4224657068, 4063750809, 3901277004, 3737192097, 3571450662, 3404003362, 3234808750, 3063794962,
  2890900199, 2716057434, 2539193144, 2360226640, 2179069496, 1995623152, 1809782046, 1621415084, 1430381302, 1236518596,
  1039637382, 839515138, 635880204, 428400801, 216656464, 0]

private def c172_m0 : List Nat :=
[0, 139076773, 277561205, 415453407, 552753494, 689461582, 825577788, 961102230, 1096035029, 1230376305,
  1364126180, 1497284777, 1629852220, 1761828632, 1893214138, 2024008863, 2154212931, 2283826468, 2412849598, 2541282447,
  2669125138, 2796377796, 2923040544, 3049113504, 3174596798, 3299490547, 3423794871, 3547509888, 3670635715, 3793172468,
  3915120260, 4036479204, 4157249409, 4277430984, 4397024034, 4516028666, 4634444990, 4752273111, 4869513133, 4986165156,
  5102229275, 5217705584, 5332594171, 5446895121, 5560608517, 5673734439, 5786272961, 5898224152, 6009588078, 6120364797,
  6230554364, 6340156828, 6449172233, 6557600616, 6665442010, 6772696440, 6879363926, 6985444481, 7090938112, 7195844819,
  7300164597, 7403897433, 7507043308, 7609602195, 7711574057, 7812958851, 7913756525, 8013967018, 8113590260, 8212626173,
  8311074668, 8408935647, 8506209003, 8602894618, 8698992363, 8794502099, 8889423678, 8983756937, 9077501703, 9170657792,
  9263225004, 9355203130, 9446591945, 9537391213, 9627600681, 9717220084, 9806249141, 9894687556, 9982535018, 10069791198,
  10156455751, 10242528314, 10328008507, 10412895930, 10497190165, 10580890773, 10663997296, 10746509254, 10828426144, 10909747440,
  10990472592, 11070601025, 11150132138, 11229065302, 11307399860, 11385135124, 11462270377, 11538804867, 11614737809, 11690068380,
  11764795720, 11838918927, 11912437056, 11985349116, 12057654067, 12129350816, 12200438213, 12270915046, 12340780036, 12410031828,
  12478668986, 12546689980, 12614093174, 12680876803, 12747042234, 12812590817, 12877523884, 12941842749, 13005549065, 13068644636,
  13131130705, 13193008498, 13254279197, 13314943994, 13375004061, 13434460552, 13493314605, 13551567314, 13609219781, 13666273089,
  13722728305, 13778586477, 13833848609, 13888515661, 13942588628, 13996068541, 14048956305, 14101252780, 14152958917, 14204075621,
  14254603807, 14304544510, 14353898553, 14402666711, 14450849769, 14498448551, 14545463805, 14591896262, 14637746632, 14683015608,
  14727703864, 14771812084, 14815340935, 14858291034, 14900662979, 14942457380, 14983674827, 15024315953, 15064381310, 15103871336,
  15142786512, 15181127301, 15218894689, 15256088644, 15292709600, 15328757972, 15364234153, 15399138518, 15433471421, 15467233194,
  15500424149, 15533044544, 15565094649, 15596574714, 15627484966, 15657825612, 15687596837, 15716798768, 15745431546, 15773495291,
  15800990099, 15827916043, 15854273137, 15880061410, 15905280866, 15929931486, 15954013228, 15977526026, 16000469789, 16022844401,
  16044649681, 16065885465, 16086551562, 16106647755, 16126173802, 16145129434, 16163514866, 16181330708, 16198576514, 16215251895,
  16231356346, 16246889335, 16261850388, 16276238912, 16290054283, 16303296400, 16315964573, 16328058081, 16339576170, 16350518052,
  16360882908, 16370669882, 16379878185, 16388506891, 16396555038, 16404021628, 16410905728, 16417206263, 16422922118, 16428052248,
  16432595455, 16436550836, 16439917220, 16442693278, 16444877637, 16446468878, 16447465534, 16447866213, 16447669349, 16446873327,
  16445476479, 16443477083, 16440873494, 16437663879, 16433846345, 16429418939, 16424379847, 16418727096, 16412458343, 16405571495,
  16398064317, 16389934372, 16381179385, 16371796747, 16361784068, 16351138540, 16339857495, 16327938112, 16315377466, 16302172555,
  16288320255, 16273817310, 16258660374, 16242845982, 16226370548, 16209230366, 16191421566, 16172940276, 16153782323, 16133943375,
  16113418929, 16092204299, 16070294604, 16047684761, 16024369462, 16000343164, 15975600071, 15950134177, 15923939093, 15897008107,
  15869334155, 15840909787, 15811727123, 15781777815, 15751052988, 15719543204, 15687238312, 15654127400, 15620198671, 15585439288,
  15549835188, 15513370797, 15476028681, 15437789023, 15398627982, 15359082576, 15319151101, 15278831825, 15238123008, 15197084489,
  15155743514, 15114005662, 15071869129, 15029327828, 14986384183, 14943036335, 14899282403, 14855120488, 14810544282, 14765556236,
  14720154389, 14674336760, 14628101346, 14581441603, 14534350901, 14486836282, 14438904873, 14390536063, 14341722993, 14292482210,
  14242806823, 14192699371, 14142181543, 14091217564, 14039800290, 13987932213, 13935620760, 13882853726, 13829628681, 13775943157,
  13721794676, 13667180718, 13612103838, 13556561486, 13500545909, 13444054451, 13387089700, 13329648967, 13271740173, 13213349935,
  13154459267, 13095076107, 13035197572, 12974914354, 12914052150, 12852691244, 12790828620, 12728461223, 12665585954, 12602199672,
  12538299192, 12473881285, 12408936772, 12343468238, 12277472311, 12210945570, 12143884544, 12076285711, 12008139304, 11939447893,
  11870207792, 11800415271, 11730066519, 11659151210, 11587671898, 11515624616, 11443005303, 11369809847, 11296034069, 11221673720,
  11146724480, 11071175030, 10995027838, 10918278361, 10840921975, 10762953975, 10684369574, 10605251673, 10525668645, 10445439145,
  10364572781, 10283049267, 10200863097, 10118024052, 10034511038, 9950318255, 9865534813, 9780059513, 9693886167, 9607008492,
  9519420043, 9431114257, 9342084449, 9252340908, 9161859464, 9070632986, 8978654150, 8885933502, 8792445353, 8698181903,
  8603153851, 8507334248, 8410772278, 8313421071, 8215252360, 8116257128, 8016426086, 7915749726, 7814239145, 7711863419,
  7608612253, 7504475092, 7399441042, 7293521398, 7186682132, 7078911371, 6970196909, 6860560471, 6749972888, 6638368759,
  6525788612, 6412205954, 6297583648, 6181947531, 6065237419, 5947488711, 5828626985, 5708673415, 5587599180, 5465383426,
  5342010212, 5217455230, 5091692967, 4964704487, 4836466115, 4706953309, 4576142297, 4444000719, 4310524486, 4175658210,
  4039370002, 3901626236, 3762391108, 3621626344, 3479292080, 3335344668, 3189738580, 3042424365, 2893360450, 2742474831,
  2589705552, 2434985405, 2278240664, 2119390403, 1958345921, 1795008331, 1629271682, 1461004403, 1290064931, 1116290396,
  939490190, 759440359, 575867095, 388435037, 196716557, 0]

private def c172_out : List Nat :=
[0, 139074243, 277556158, 415445858, 552743457, 689449071, 825562818, 961084815, 1096015183, 1230354043,
  1364101517, 1497257728, 1629822799, 1761796854, 1893180017, 2023972414, 2154174169, 2283785407, 2412806254, 2541236834,
  2669077271, 2796327690, 2922988214, 3049058965, 3174540065, 3299431635, 3423733795, 3547446663, 3670570356, 3793104990,
  3915050679, 4036407534, 4157175666, 4277355183, 4396946191, 4515948796, 4634363107, 4752189231, 4869427271, 4986077327,
  5102139495, 5217613868, 5332500534, 5446799579, 5560511086, 5673635133, 5786171796, 5898121144, 6009483241, 6120258148,
  6230445918, 6340046600, 6449060239, 6557486871, 6665326529, 6772579239, 6879245020, 6985323886, 7090815843, 7195720892,
  7300039027, 7403770236, 7506914500, 7609471790, 7711442072, 7812825301, 7913621425, 8013830384, 8113452108, 8212486518,
  8310933525, 8408793032, 8506064931, 8602749104, 8698845423, 8794353749, 8889273933, 8983605813, 9077349215, 9170503955,
  9263069834, 9355046642, 9446434155, 9537232136, 9627440333, 9717058480, 9806086296, 9894523486, 9982369737, 10069624722,
  10156288095, 10242359494, 10327838538, 10412724827, 10497017944, 10580717449, 10663822884, 10746333769, 10828249601, 10909569855,
  10990293980, 11070421401, 11149951517, 11228883699, 11307217290, 11384951603, 11462085919, 11538619488, 11614551524, 11689881204,
  11764607668, 11838730014, 11912247297, 11985158526, 12057462661, 12129158609, 12200245220, 12270721282, 12340585515, 12409836565,
  12478472996, 12546493278, 12613895774, 12680678720, 12746843483, 12812391413, 12877323841, 12941642081, 13005347787, 13068442762,
  13130928249, 13192805474, 13254075620, 13314739877, 13374799418, 13434255397, 13493108952, 13551361176, 13609013172, 13666066023,
  13722520795, 13778378536, 13833640250, 13888306898, 13942379474, 13995859009, 14048746407, 14101042529, 14152748325, 14203864701,
  14254392572, 14304332973, 14353686726, 14402454606, 14450637399, 14498235928, 14545250942, 14591683170, 14637533323, 14682802094,
  14727490157, 14771598196, 14815126878, 14858076820, 14900448619, 14942242885, 14983460209, 15024101224, 15064166481, 15103656418,
  15142571517, 15180912239, 15218679572, 15255873482, 15292494405, 15328542754, 15364018924, 15398923288, 15433256200, 15467017993,
  15500208979, 15532829415, 15564879572, 15596359699, 15627270024, 15657610753, 15687382071, 15716584106, 15745216998, 15773280866,
  15800775807, 15827701895, 15854059143, 15879847579, 15905067208, 15929718011, 15953799946, 15977312946, 16000256920, 16022631753,
  16044437264, 16065673287, 16086339633, 16106436084, 16125962398, 16144918307, 16163304024, 16181120161, 16198366270, 16215041963,
  16231146736, 16246680055, 16261641447, 16276030319, 16289846047, 16303088529, 16315757076, 16327850966, 16339369445, 16350311726,
  16360676989, 16370464379, 16379673106, 16388302244, 16396350832, 16403817870, 16410702427, 16417003427, 16422719755, 16427850365,
  16432394061, 16436349939, 16439716827, 16442493397, 16444678276, 16446270044, 16447267236, 16447668457, 16447472143, 16446676679,
  16445280396, 16443281573, 16440678565, 16437469537, 16433652597, 16429225793, 16424187311, 16418535176, 16412267047, 16405380830,
  16397874290, 16389744989, 16380990654, 16371608674, 16361596660, 16350951805, 16339671439, 16327752742, 16315192788, 16301988576,
  16288136981, 16273634748, 16258478531, 16242664865, 16226190162, 16209050719, 16191242664, 16172762125, 16153604930, 16133766746,
  16113243070, 16092029216, 16070120304, 16047511250, 16024196746, 16000171249, 15975428963, 15949963882, 15923769617, 15896839456,
  15869166335, 15840742803, 15811560981, 15781612521, 15750888548, 15719379623, 15687075597, 15653965556, 15620037704, 15585279204,
  15549675992, 15513212494, 15475871277, 15437632523, 15398472392, 15358927896, 15318997331, 15278678965, 15237971058, 15196933449,
  15155593384, 15113856441, 15071720818, 15029180427, 14986237692, 14942890754, 14899137732, 14854976727, 14810401430, 14765414293,
  14720013356, 14674196636, 14627962132, 14581303299, 14534213507, 14486699798, 14438769299, 14390401399, 14341589239, 14292349366,
  14242674889, 14192568346, 14142051428, 14091088359, 14039671995, 13987804828, 13935494285, 13882728161, 13829504026, 13775819412,
  13721671841, 13667058793, 13611982822, 13556441380, 13500426713, 13443936165, 13386972324, 13329532501, 13271624617, 13213235289,
  13154345531, 13094963281, 13035085656, 12974803348, 12913942054, 12852582058, 12790720344, 12728353857, 12665479498, 12602094126,
  12538194556, 12473777559, 12408833956, 12343366332, 12277371315, 12210845484, 12143785368, 12076187445, 12008041948, 11939351446,
  11870112254, 11800320643, 11729972801, 11659058401, 11587579999, 11515533627, 11442915224, 11369720678, 11295945810, 11221586371,
  11146638041, 11071089500, 10994943218, 10918194651, 10840839175, 10762872085, 10684288594, 10605171603, 10525589485, 10445360895,
  10364495441, 10282972837, 10200787577, 10117949442, 10034437338, 9950245465, 9865462933, 9779988543, 9693816107, 9606939342,
  9519351803, 9431046927, 9342018028, 9252275397, 9161794863, 9070569295, 8978591369, 8885871631, 8792384392, 8698121852,
  8603094709, 8507276016, 8410714956, 8313364658, 8215196857, 8116202535, 8016372403, 7915696953, 7814187282, 7711812466,
  7608562210, 7504425959, 7399392818, 7293474084, 7186635727, 7078865875, 6970152323, 6860516795, 6749930122, 6638326903,
  6525747666, 6412165918, 6297544522, 6181909315, 6065200112, 5947452313, 5828591497, 5708638836, 5587565511, 5465350667,
  5341978363, 5217424291, 5091662938, 4964675368, 4836437906, 4706926009, 4576115907, 4443975239, 4310499916, 4175634550,
  4039347252, 3901604396, 3762370178, 3621606324, 3479272970, 3335326468, 3189721290, 3042407985, 2893344980, 2742460271,
  2589691902, 2434972665, 2278228834, 2119379483, 1958335911, 1794999231, 1629263492, 1460997123, 1290058561, 1116284936,
  939485640, 759436719, 575864365, 388433217, 196715647, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 465 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 335 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 86921619 87595430 1000000 tailC_130_1024 335 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 205716835931 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    205716835931 * 673811 ^ 60 ≤ 11 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 11 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 465, (runPrimalTours 465 130 1024 60 (gsInitList180 465)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 465) (b := 130) (epsP := 1024) (s_sub_b := 335) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 86921619) (bp := 87595430) (p := 673811) (q := 1000000)
    (D := 1000000000) (A := 205716835931) (B := 11) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 465 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 293) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 465 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 293) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 465 172 44000 24 u130 = c172_out := by
  have ha0 : runPrimalTours 465 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 465 172 44000 24 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 465 172 44000 t u130) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 465 172 44000 14 10 u130).trans
        ((congrArg (runPrimalTours 465 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 465 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 465 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 139074241 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 465 W14_D_FIN W14_EPS_172 (runCone 465 w14OuterCone c172_out) = 139074241 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 139074241 D24 (631010 * 631010) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 465 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 465 465 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 465 465 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 465, (gsSchedUQ24_180 465 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 465 w14OuterStages = (runPrimalTours 465 172 W14_EPS_172 24 (runPrimalTours 465 130 W14_EPS_PRE 60 (gsInitList180 465))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 465 w14OuterStages = (runPrimalTours 465 172 44000 24 (runPrimalTours 465 130 1024 60 (gsInitList180 465))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 465 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 465) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 465) (le_refl 465)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 465) (le_refl 465)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 139074241 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 465 W14_D_FIN W14_EPS_172
            (runCone 465 w14OuterCone (gsSchedUQ24_180 465 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 465 W14_D_FIN W14_EPS_172 (runCone 465 w14OuterCone c172_out) := hmono_n
      _ = 139074241 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((139074241 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((631010 * 631010 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
