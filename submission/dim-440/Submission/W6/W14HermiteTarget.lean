import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 440` Hermite Multiplier (`gamma = 508045 / 10000 = 50.804500`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x22` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `131800866` (`gamma_exact = 50.803838 <= 50.804500`).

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
def W14_GAMMA_NUM : Nat := 508045
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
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
[0, 1108864832, 2212677888, 3311439168, 4405148672, 5493806400, 6577412352, 7655966528, 8729468928, 9797919552,
  10861318400, 11919665472, 12972960768, 14021204288, 15064396032, 16102536000, 17135624192, 18163660608, 19186645248, 20204578112,
  21217459200, 22225288512, 23228066048, 24225791808, 25218465792, 26206088000, 27188658432, 28166177088, 29138643968, 30106059072,
  31068422400, 32025733952, 32977993728, 33925201728, 34867357952, 35804462400, 36736515072, 37663515968, 38585465088, 39502362432,
  40414208000, 41321001792, 42222743808, 43119434048, 44011072512, 44897659200, 45779194112, 46655677248, 47527108608, 48393488192,
  49254816000, 50111092032, 50962316288, 51808488768, 52649609472, 53485678400, 54316695552, 55142660928, 55963574528, 56779436352,
  57590246400, 58396004672, 59196711168, 59992365888, 60782968832, 61568520000, 62349019392, 63124467008, 63894862848, 64660206912,
  65420499200, 66175739712, 66925928448, 67671065408, 68411150592, 69146184000, 69876165632, 70601095488, 71320973568, 72035799872,
  72745574400, 73450297152, 74149968128, 74844587328, 75534154752, 76218670400, 76898134272, 77572546368, 78241906688, 78906215232,
  79565472000, 80219676992, 80868830208, 81512931648, 82151981312, 82785979200, 83414925312, 84038819648, 84657662208, 85271452992,
  85880192000, 86483879232, 87082514688, 87676098368, 88264630272, 88848110400, 89426538752, 89999915328, 90568240128, 91131513152,
  91689734400, 92242903872, 92791021568, 93334087488, 93872101632, 94405064000, 94932974592, 95455833408, 95973640448, 96486395712,
  96994099200, 97496750912, 97994350848, 98486899008, 98974395392, 99456840000, 99934232832, 100406573888, 100873863168, 101336100672,
  101793286400, 102245420352, 102692502528, 103134532928, 103571511552, 104003438400, 104430313472, 104852136768, 105268908288, 105680628032,
  106087296000, 106488912192, 106885476608, 107276989248, 107663450112, 108044859200, 108421216512, 108792522048, 109158775808, 109519977792,
  109876128000, 110227226432, 110573273088, 110914267968, 111250211072, 111581102400, 111906941952, 112227729728, 112543465728, 112854149952,
  113159782400, 113460363072, 113755891968, 114046369088, 114331794432, 114612168000, 114887489792, 115157759808, 115422978048, 115683144512,
  115938259200, 116188322112, 116433333248, 116673292608, 116908200192, 117138056000, 117362860032, 117582612288, 117797312768, 118006961472,
  118211558400, 118411103552, 118605596928, 118795038528, 118979428352, 119158766400, 119333052672, 119502287168, 119666469888, 119825600832,
  119979680000, 120128707392, 120272683008, 120411606848, 120545478912, 120674299200, 120798067712, 120916784448, 121030449408, 121139062592,
  121242624000, 121341133632, 121434591488, 121522997568, 121606351872, 121684654400, 121757905152, 121826104128, 121889251328, 121947346752,
  122000390400, 122048382272, 122091322368, 122129210688, 122162047232, 122189832000, 122212564992, 122230246208, 122242875648, 122250453312,
  122252979200, 122250453312, 122242875648, 122230246208, 122212564992, 122189832000, 122162047232, 122129210688, 122091322368, 122048382272,
  122000390400, 121947346752, 121889251328, 121826104128, 121757905152, 121684654400, 121606351872, 121522997568, 121434591488, 121341133632,
  121242624000, 121139062592, 121030449408, 120916784448, 120798067712, 120674299200, 120545478912, 120411606848, 120272683008, 120128707392,
  119979680000, 119825600832, 119666469888, 119502287168, 119333052672, 119158766400, 118979428352, 118795038528, 118605596928, 118411103552,
  118211558400, 118006961472, 117797312768, 117582612288, 117362860032, 117138056000, 116908200192, 116673292608, 116433333248, 116188322112,
  115938259200, 115683144512, 115422978048, 115157759808, 114887489792, 114612168000, 114331794432, 114046369088, 113755891968, 113460363072,
  113159782400, 112854149952, 112543465728, 112227729728, 111906941952, 111581102400, 111250211072, 110914267968, 110573273088, 110227226432,
  109876128000, 109519977792, 109158775808, 108792522048, 108421216512, 108044859200, 107663450112, 107276989248, 106885476608, 106488912192,
  106087296000, 105680628032, 105268908288, 104852136768, 104430313472, 104003438400, 103571511552, 103134532928, 102692502528, 102245420352,
  101793286400, 101336100672, 100873863168, 100406573888, 99934232832, 99456840000, 98974395392, 98486899008, 97994350848, 97496750912,
  96994099200, 96486395712, 95973640448, 95455833408, 94932974592, 94405064000, 93872101632, 93334087488, 92791021568, 92242903872,
  91689734400, 91131513152, 90568240128, 89999915328, 89426538752, 88848110400, 88264630272, 87676098368, 87082514688, 86483879232,
  85880192000, 85271452992, 84657662208, 84038819648, 83414925312, 82785979200, 82151981312, 81512931648, 80868830208, 80219676992,
  79565472000, 78906215232, 78241906688, 77572546368, 76898134272, 76218670400, 75534154752, 74844587328, 74149968128, 73450297152,
  72745574400, 72035799872, 71320973568, 70601095488, 69876165632, 69146184000, 68411150592, 67671065408, 66925928448, 66175739712,
  65420499200, 64660206912, 63894862848, 63124467008, 62349019392, 61568520000, 60782968832, 59992365888, 59196711168, 58396004672,
  57590246400, 56779436352, 55963574528, 55142660928, 54316695552, 53485678400, 52649609472, 51808488768, 50962316288, 50111092032,
  49254816000, 48393488192, 47527108608, 46655677248, 45779194112, 44897659200, 44011072512, 43119434048, 42222743808, 41321001792,
  40414208000, 39502362432, 38585465088, 37663515968, 36736515072, 35804462400, 34867357952, 33925201728, 32977993728, 32025733952,
  31068422400, 30106059072, 29138643968, 28166177088, 27188658432, 26206088000, 25218465792, 24225791808, 23228066048, 22225288512,
  21217459200, 20204578112, 19186645248, 18163660608, 17135624192, 16102536000, 15064396032, 14021204288, 12972960768, 11919665472,
  10861318400, 9797919552, 8729468928, 7655966528, 6577412352, 5493806400, 4405148672, 3311439168, 2212677888, 1108864832,
  0]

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
[0, 159220267, 317721571, 475503951, 632567447, 788912098, 944537942, 1099445017, 1253633360, 1407103008,
  1559853995, 1711886356, 1863200124, 2013795330, 2163672004, 2312830174, 2461269867, 2608991108, 2755993919, 2902278320,
  3047844329, 3192691960, 3336821226, 3480232137, 3622924698, 3764898912, 3906154777, 4046692289, 4186511439, 4325612214,
  4463994595, 4601658560, 4738604082, 4874831127, 5010339657, 5145129626, 5279200984, 5412553673, 5545187628, 5677102777,
  5808299039, 5938776327, 6068534543, 6197573582, 6325893327, 6453493652, 6580374420, 6706535482, 6831976676, 6956697828,
  7080698749, 7203979236, 7326539068, 7448378006, 7569495830, 7689892339, 7809567348, 7928520688, 8046752207, 8164261768,
  8281049255, 8397114563, 8512457601, 8627078293, 8740976577, 8854152404, 8966605739, 9078336560, 9189344857, 9299630631,
  9409193897, 9518034680, 9626153015, 9733548949, 9840222540, 9946173853, 10051402964, 10155909958, 10259694929, 10362757980,
  10465099220, 10566718766, 10667616743, 10767793283, 10867248524, 10965982611, 11063995695, 11161287931, 11257859480, 11353710508,
  11448841185, 11543251686, 11636942188, 11729912873, 11822163930, 11913695562, 12004507971, 12094601363, 12183975943, 12272631917,
  12360569491, 12447788871, 12534290263, 12620073876, 12705139918, 12789488595, 12873120110, 12956034664, 13038232455, 13119713678,
  13200478523, 13280527179, 13359859828, 13438476648, 13516377813, 13593563491, 13670033844, 13745789028, 13820829193, 13895154485,
  13968765044, 14041661000, 14113842476, 14185309585, 14256062431, 14326101110, 14395425706, 14464036294, 14531932937, 14599115686,
  14665584581, 14731339650, 14796380907, 14860708353, 14924321976, 14987221751, 15049407634, 15110879568, 15171637478, 15231681273,
  15291010845, 15349626065, 15407526789, 15464712850, 15521184062, 15576940218, 15631981089, 15686306424, 15739915947, 15792809358,
  15844986331, 15896446514, 15947189527, 15997214963, 16046522383, 16095111320, 16142981273, 16190131708, 16236562056, 16282271711,
  16327260029, 16371526324, 16415069870, 16457889895, 16499985583, 16541356068, 16582000433, 16621917707, 16661106862, 16699566808,
  16737296392, 16774294392, 16810559511, 16846090375, 16880885525, 16914943409, 16948262376, 16980840665, 17012676395, 17043767549,
  17074111957, 17103707275, 17132550949, 17160645101, 17187991899, 17214593391, 17240451464, 17265568050, 17289945045, 17313585028,
  17336489217, 17358659439, 17380097483, 17400805101, 17420784008, 17440035881, 17458562361, 17476365050, 17493445468, 17509805142,
  17525445563, 17540368183, 17554574417, 17568065642, 17580843149, 17592908239, 17604262174, 17614906178, 17624841437, 17634069048,
  17642590119, 17650405720, 17657516880, 17663924589, 17669629798, 17674633417, 17678936317, 17682539274, 17685443078, 17687648478,
  17689156181, 17689966853, 17690081118, 17689500233, 17688225970, 17686258695, 17683598843, 17680246691, 17676202470, 17671466486,
  17666038880, 17659919748, 17653109869, 17645609239, 17637417806, 17628535470, 17618962083, 17608697447, 17597741314, 17586093518,
  17573753708, 17560721480, 17546996378, 17532578031, 17517465872, 17501659279, 17485157718, 17467960450, 17450067122, 17431477023,
  17412189229, 17392202754, 17371516549, 17350129500, 17328040587, 17305248559, 17281752097, 17257549810, 17232640234, 17207022005,
  17180693505, 17153653040, 17125898833, 17097429289, 17068242602, 17038336475, 17007708942, 16976357848, 16944280769, 16911475498,
  16877939383, 16843670066, 16808664632, 16772920354, 16736434304, 16699203415, 16661224523, 16622494300, 16583009249, 16542765753,
  16501760043, 16459988189, 16417446110, 16374129506, 16330034081, 16285155145, 16239487800, 16193026927, 16145767172, 16097702929,
  16048828327, 15999137207, 15948623108, 15897279238, 15845098539, 15792073454, 15738196010, 15683457779, 15627849832, 15571362688,
  15513986259, 15455709776, 15396521742, 15336409739, 15275360361, 15213359057, 15150389930, 15086435495, 15021476309, 14955490529,
  14888453245, 14820334759, 14751740625, 14682678765, 14613135800, 14543092745, 14472557543, 14401527312, 14330092748, 14258079550,
  14185568004, 14112555099, 14039037781, 13965012956, 13890477485, 13815428187, 13739861835, 13663769255, 13587153033, 13510009802,
  13432336144, 13354128593, 13275383628, 13196091488, 13116254745, 13035869717, 12954932679, 12873439823, 12791380827, 12708758250,
  12625568128, 12541806405, 12457468973, 12372551657, 12287050214, 12200960327, 12114270682, 12026983752, 11939095000, 11850599806,
  11761493470, 11671771211, 11581515935, 11490796020, 11399430127, 11307427869, 11214768967, 11121447921, 11027474518, 10932827670,
  10837501583, 10741585375, 10644977852, 10547672834, 10449664045, 10350945048, 10251509287, 10151350084, 10050477737, 9948868084,
  9846514003, 9743408178, 9639561163, 9534947279, 9429558736, 9323406241, 9216462857, 9108777777, 9000304142, 8891013697,
  8780897436, 8669946081, 8558150136, 8445520711, 8332026894, 8217658405, 8102404702, 7986254906, 7869220328, 7751266953,
  7632382926, 7512556058, 7391808091, 7270109875, 7147396027, 7023707095, 6899016607, 6773287447, 6646545476, 6518730533,
  6389878042, 6259913607, 6128858430, 5996683719, 5863368652, 5728897318, 5593245444, 5456387553, 5318304747, 5178973392,
  5038368989, 4896467812, 4753237552, 4608674171, 4462722339, 4315350228, 4166524278, 4016208756, 3864365467, 3710954632,
  3555932695, 3399254231, 3240869901, 3080738259, 2918787441, 2754955648, 2589175853, 2421374533, 2251470999, 2079376825,
  1904993451, 1728215315, 1548911323, 1366940511, 1182140775, 994322531, 803263257, 608691293, 410274860, 207593493,
  0]

private def eVec130 : List Nat :=
[0, 11172954, 22294102, 33363070, 44379487, 55342988, 66253214, 77109807, 87912415, 98660692,
  109354293, 119992881, 130576121, 141103683, 151575241, 161990474, 172349064, 182650699, 192895071, 203081874,
  213210809, 223281580, 233293895, 243247467, 253142012, 262977251, 272752908, 282468714, 292124400, 301719705,
  311254368, 320728136, 330140757, 339491985, 348781576, 358009293, 367174899, 376278164, 385318860, 394296764,
  403211657, 412063323, 420851550, 429576130, 438236858, 446833534, 455365962, 463833947, 472237300, 480575836,
  488849372, 497057730, 505200735, 513278214, 521290004, 529235946, 537115887, 544929681, 552677189, 560358277,
  567972817, 575520687, 583001772, 590415960, 597763147, 605043235, 612256129, 619401741, 626479988, 633490793,
  640434083, 647309791, 654117855, 660858216, 667530824, 674135629, 680672590, 687141668, 693542829, 699876044,
  706141288, 712338542, 718467790, 724529019, 730522222, 736447396, 742304542, 748093665, 753814773, 759467879,
  765052999, 770570154, 776019368, 781400668, 786714085, 791959655, 797137415, 802247407, 807289675, 812264270,
  817171241, 822010644, 826782536, 831486980, 836124038, 840693779, 845196271, 849631589, 853999808, 858301006,
  862535265, 866702670, 870803306, 874837264, 878804636, 882705515, 886539999, 890308187, 894010182, 897646087,
  901216009, 904720057, 908158341, 911530976, 914838075, 918079758, 921256143, 924367351, 927413507, 930394737,
  933311166, 936162925, 938950145, 941672960, 944331502, 946925910, 949456321, 951922875, 954325714, 956664980,
  958940819, 961153377, 963302801, 965389240, 967412845, 969373769, 971272164, 973108185, 974881989, 976593732,
  978243574, 979831674, 981358193, 982823293, 984227139, 985569893, 986851723, 988072794, 989233275, 990333333,
  991373140, 992352865, 993272680, 994132757, 994933270, 995674394, 996356303, 996979173, 997543182, 998048506,
  998495324, 998883814, 999214158, 999486534, 999701125, 999858111, 999957675, 1000000000, 999985270, 999913668,
  999785380, 999600589, 999359483, 999062495, 998710053, 998302585, 997840514, 997324259, 996754239, 996130866,
  995454550, 994725700, 993944719, 993112008, 992227964, 991292984, 990307459, 989271777, 988186324, 987051484,
  985867635, 984635156, 983354420, 982025798, 980649659, 979226369, 977756289, 976239780, 974677199, 973068901,
  971415236, 969716555, 967973203, 966185524, 964353859, 962478546, 960559922, 958598318, 956594066, 954547495,
  952458928, 950328690, 948157101, 945944480, 943691141, 941397397, 939063561, 936689940, 934276840, 931824565,
  929333416, 926803692, 924235690, 921629705, 918986028, 916304950, 913586758, 910831738, 908040173, 905212344,
  902348530, 899449008, 896514052, 893543936, 890538929, 887499301, 884425316, 881317241, 878175336, 874999862,
  871791077, 868549238, 865274599, 861967412, 858627927, 855256393, 851853057, 848418163, 844951953, 841454669,
  837926550, 834367833, 830778754, 827159545, 823510438, 819831665, 816123452, 812386027, 808619613, 804824434,
  801000712, 797148666, 793268513, 789360470, 785424751, 781461570, 777471138, 773453663, 769409355, 765338420,
  761241061, 757117484, 752967889, 748792477, 744591445, 740364992, 736113313, 731836601, 727535050, 723208850,
  718858191, 714483261, 710084247, 705661335, 701214707, 696744547, 692251035, 687734351, 683194673, 678632179,
  674047043, 669439440, 664809543, 660157523, 655483550, 650787794, 646070421, 641331598, 636571491, 631790262,
  626988074, 622165089, 617342104, 612519119, 607696134, 602873149, 598050164, 593227179, 588404194, 583581209,
  578758224, 573935239, 569112254, 564289269, 559466284, 554643299, 549820314, 544997329, 540174344, 535351359,
  530528374, 525705389, 520882404, 516059419, 511236434, 506413449, 501590464, 496767479, 491944494, 487121509,
  482298524, 477475539, 472652554, 467829569, 463006584, 458183599, 453360614, 448537629, 443714644, 438891659,
  434068674, 429245689, 424422704, 419599719, 414776734, 409953749, 405130764, 400307779, 395484794, 390661809,
  385838824, 381015839, 376192854, 371369869, 366546884, 361723899, 356900914, 352077929, 347254944, 342431959,
  337608974, 332785989, 327963004, 323140019, 318317034, 313494049, 308671064, 303848079, 299025094, 294202109,
  289379124, 284556139, 279733154, 274910169, 270087184, 265264199, 260441214, 255618229, 250795244, 245972259,
  241149274, 236326289, 231503304, 226680319, 221857334, 217034349, 212211364, 207388379, 202565394, 197742409,
  192919424, 188096439, 183273454, 178450469, 173627484, 168804499, 163981514, 159158529, 154335544, 149512559,
  144689574, 139866589, 135043604, 130220619, 125397634, 120574649, 115751664, 110928678, 106105692, 101282706,
  96459720, 91636734, 86813748, 81990762, 77167776, 72344790, 67521804, 62698818, 57875832, 53052846,
  48229860, 43406874, 38583888, 33760902, 28937916, 24114930, 19291944, 14468958, 9645972, 4822986,
  0]

private def u130 : List Nat :=
[0, 159220268, 317721572, 475503952, 632567448, 788912099, 944537943, 1099445018, 1253633361, 1407103009,
  1559853996, 1711886357, 1863200125, 2013795331, 2163672005, 2312830175, 2461269868, 2608991109, 2755993920, 2902278321,
  3047844330, 3192691961, 3336821227, 3480232138, 3622924699, 3764898913, 3906154778, 4046692290, 4186511440, 4325612215,
  4463994596, 4601658561, 4738604083, 4874831128, 5010339658, 5145129627, 5279200985, 5412553674, 5545187629, 5677102778,
  5808299040, 5938776328, 6068534544, 6197573583, 6325893328, 6453493653, 6580374421, 6706535483, 6831976677, 6956697829,
  7080698750, 7203979237, 7326539069, 7448378007, 7569495831, 7689892340, 7809567349, 7928520689, 8046752208, 8164261769,
  8281049256, 8397114564, 8512457602, 8627078294, 8740976578, 8854152405, 8966605740, 9078336561, 9189344858, 9299630632,
  9409193898, 9518034681, 9626153016, 9733548950, 9840222541, 9946173854, 10051402965, 10155909959, 10259694930, 10362757981,
  10465099221, 10566718767, 10667616744, 10767793284, 10867248525, 10965982612, 11063995696, 11161287932, 11257859481, 11353710509,
  11448841186, 11543251687, 11636942189, 11729912874, 11822163931, 11913695563, 12004507972, 12094601364, 12183975944, 12272631918,
  12360569492, 12447788872, 12534290264, 12620073877, 12705139919, 12789488596, 12873120111, 12956034665, 13038232456, 13119713679,
  13200478524, 13280527180, 13359859829, 13438476649, 13516377814, 13593563492, 13670033845, 13745789029, 13820829194, 13895154486,
  13968765045, 14041661001, 14113842477, 14185309586, 14256062432, 14326101111, 14395425707, 14464036295, 14531932938, 14599115687,
  14665584582, 14731339651, 14796380908, 14860708354, 14924321977, 14987221752, 15049407635, 15110879569, 15171637479, 15231681274,
  15291010846, 15349626066, 15407526790, 15464712851, 15521184063, 15576940219, 15631981090, 15686306425, 15739915948, 15792809359,
  15844986332, 15896446515, 15947189528, 15997214964, 16046522384, 16095111321, 16142981274, 16190131709, 16236562057, 16282271712,
  16327260030, 16371526325, 16415069871, 16457889896, 16499985584, 16541356069, 16582000434, 16621917708, 16661106863, 16699566809,
  16737296393, 16774294393, 16810559512, 16846090376, 16880885526, 16914943410, 16948262377, 16980840666, 17012676396, 17043767550,
  17074111958, 17103707276, 17132550950, 17160645102, 17187991900, 17214593392, 17240451465, 17265568051, 17289945046, 17313585029,
  17336489218, 17358659440, 17380097484, 17400805102, 17420784009, 17440035882, 17458562362, 17476365051, 17493445469, 17509805143,
  17525445564, 17540368184, 17554574418, 17568065643, 17580843150, 17592908240, 17604262175, 17614906179, 17624841438, 17634069049,
  17642590120, 17650405721, 17657516881, 17663924590, 17669629799, 17674633418, 17678936318, 17682539275, 17685443079, 17687648479,
  17689156182, 17689966854, 17690081119, 17689500234, 17688225971, 17686258696, 17683598844, 17680246692, 17676202471, 17671466487,
  17666038881, 17659919749, 17653109870, 17645609240, 17637417807, 17628535471, 17618962084, 17608697448, 17597741315, 17586093519,
  17573753709, 17560721481, 17546996379, 17532578032, 17517465873, 17501659280, 17485157719, 17467960451, 17450067123, 17431477024,
  17412189230, 17392202755, 17371516550, 17350129501, 17328040588, 17305248560, 17281752098, 17257549811, 17232640235, 17207022006,
  17180693506, 17153653041, 17125898834, 17097429290, 17068242603, 17038336476, 17007708943, 16976357849, 16944280770, 16911475499,
  16877939384, 16843670067, 16808664633, 16772920355, 16736434305, 16699203416, 16661224524, 16622494301, 16583009250, 16542765754,
  16501760044, 16459988190, 16417446111, 16374129507, 16330034082, 16285155146, 16239487801, 16193026928, 16145767173, 16097702930,
  16048828328, 15999137208, 15948623109, 15897279239, 15845098540, 15792073455, 15738196011, 15683457780, 15627849833, 15571362689,
  15513986260, 15455709777, 15396521743, 15336409740, 15275360362, 15213359058, 15150389931, 15086435496, 15021476310, 14955490530,
  14888453246, 14820334760, 14751740626, 14682678766, 14613135801, 14543092746, 14472557544, 14401527313, 14330092749, 14258079551,
  14185568005, 14112555100, 14039037782, 13965012957, 13890477486, 13815428188, 13739861836, 13663769256, 13587153034, 13510009803,
  13432336145, 13354128594, 13275383629, 13196091489, 13116254746, 13035869718, 12954932680, 12873439824, 12791380828, 12708758251,
  12625568129, 12541806406, 12457468974, 12372551658, 12287050215, 12200960328, 12114270683, 12026983753, 11939095001, 11850599807,
  11761493471, 11671771212, 11581515936, 11490796021, 11399430128, 11307427870, 11214768968, 11121447922, 11027474519, 10932827671,
  10837501584, 10741585376, 10644977853, 10547672835, 10449664046, 10350945049, 10251509288, 10151350085, 10050477738, 9948868085,
  9846514004, 9743408179, 9639561164, 9534947280, 9429558737, 9323406242, 9216462858, 9108777778, 9000304143, 8891013698,
  8780897437, 8669946082, 8558150137, 8445520712, 8332026895, 8217658406, 8102404703, 7986254907, 7869220329, 7751266954,
  7632382927, 7512556059, 7391808092, 7270109876, 7147396028, 7023707096, 6899016608, 6773287448, 6646545477, 6518730534,
  6389878043, 6259913608, 6128858431, 5996683720, 5863368653, 5728897319, 5593245445, 5456387554, 5318304748, 5178973393,
  5038368990, 4896467813, 4753237553, 4608674172, 4462722340, 4315350229, 4166524279, 4016208757, 3864365468, 3710954633,
  3555932696, 3399254232, 3240869902, 3080738260, 2918787442, 2754955649, 2589175854, 2421374534, 2251471000, 2079376826,
  1904993452, 1728215316, 1548911324, 1366940512, 1182140776, 994322532, 803263258, 608691294, 410274861, 207593494,
  0]

private def c172_m0 : List Nat :=
[0, 131801620, 263013943, 393637087, 523671167, 653116297, 781972589, 910240153, 1037919097, 1165009527,
  1291511549, 1417425273, 1542750805, 1667488248, 1791637702, 1915199263, 2038173024, 2160559074, 2282357497, 2403568377,
  2524191793, 2644227820, 2763676527, 2882537979, 3000812235, 3118499349, 3235599371, 3352112344, 3468038306, 3583377289,
  3698129318, 3812294414, 3925872590, 4038863852, 4151268201, 4263085631, 4374316130, 4484959678, 4595016248, 4704485804,
  4813368303, 4921663692, 5029371911, 5136492890, 5243026550, 5348972802, 5454331549, 5559102683, 5663286086, 5766881630,
  5869889176, 5972308575, 6074139664, 6175382271, 6276036211, 6376101285, 6475577283, 6574463980, 6672761140, 6770468511,
  6867585828, 6964112809, 7060049158, 7155394564, 7250148698, 7344311216, 7437881754, 7530859932, 7623245351, 7715037592,
  7806236217, 7896840767, 7986850761, 8076265698, 8165085051, 8253308271, 8340934782, 8427963983, 8514395245, 8600227911,
  8685461293, 8770094674, 8854127302, 8937558392, 9020387122, 9102612630, 9184234015, 9265250333, 9345660592, 9425463752,
  9504658720, 9583244346, 9661219418, 9738582656, 9815332706, 9891468132, 9966987404, 10041888886, 10116170813, 10189834552,
  10262881453, 10335312847, 10407130049, 10478334712, 10548928639, 10618913073, 10688289240, 10757058323, 10825221513, 10892779982,
  10959734885, 11026087359, 11091838498, 11156989404, 11221541160, 11285494833, 11348851471, 11411612078, 11473777614, 11535349074,
  11596327488, 11656713762, 11716508755, 11775713418, 11834328657, 11892355386, 11949794641, 12006647244, 12062913970, 12118595604,
  12173692971, 12228206818, 12282137876, 12335486855, 12388254448, 12440441329, 12492048182, 12543075674, 12593524422, 12643395023,
  12692688088, 12741404206, 12789544011, 12837108055, 12884096775, 12930510653, 12976350151, 13021616256, 13066308935, 13110428622,
  13153975732, 13196950659, 13239353777, 13281185440, 13322445980, 13363135710, 13403254886, 13442803779, 13481782639, 13520191693,
  13558031148, 13595301189, 13632001943, 13668133551, 13703696132, 13738689782, 13773114576, 13806970526, 13840257661, 13872975986,
  13905125482, 13936706106, 13967717792, 13998160449, 14028033962, 14057338150, 14086072847, 14114237863, 14141832982, 14168857961,
  14195312531, 14221196907, 14246511700, 14271256462, 14295430805, 14319034225, 14342066188, 14364526221, 14386413731, 14407728094,
  14428469209, 14448636385, 14468228902, 14487246005, 14505686907, 14523550788, 14540836794, 14557544134, 14573671882, 14589219077,
  14604184720, 14618567879, 14632367478, 14645582403, 14658211607, 14670253894, 14681708360, 14692573834, 14702848988, 14712532448,
  14721622795, 14730118562, 14738018357, 14745320614, 14752023718, 14758126001, 14763625741, 14768521293, 14772810823, 14776492439,
  14779564189, 14782024258, 14783870672, 14785101089, 14785713416, 14785705418, 14785074657, 14783818859, 14781935414, 14779421933,
  14776275608, 14772493770, 14768073599, 14763012169, 14757306479, 14750953404, 14743949688, 14736291985, 14727976831, 14719000639,
  14709359704, 14699050155, 14688068120, 14676409427, 14664069743, 14651044564, 14637329206, 14622918787, 14607808224, 14591992209,
  14575465200, 14558221399, 14540254801, 14521559017, 14502127335, 14481952692, 14461027636, 14439344288, 14416894300, 14393668797,
  14369658340, 14344852780, 14319241203, 14292811813, 14265551773, 14237447019, 14208481978, 14178639216, 14147898915, 14116237235,
  14084191191, 14051759077, 14018939162, 13985729706, 13952190548, 13918348934, 13884110443, 13849473271, 13814431331, 13778987047,
  13743138560, 13706883989, 13670221435, 13633144590, 13595655905, 13557753419, 13519435151, 13480699099, 13441538717, 13401947376,
  13361932118, 13321500070, 13280630621, 13239316912, 13197575490, 13155399464, 13112791373, 13069772906, 13026308288, 12982390375,
  12938021659, 12893209567, 12847941894, 12802216210, 12756030047, 12709380927, 12662266330, 12614688811, 12566645820, 12518129604,
  12469137507, 12419672117, 12369730745, 12319321312, 12268430435, 12217039128, 12165155329, 12112776155, 12059992299, 12006629457,
  11952767912, 11898404649, 11843536613, 11788160705, 11732273784, 11675872665, 11618954119, 11561508967, 11503539794, 11445043228,
  11386015848, 11326454184, 11266354712, 11205707666, 11144515616, 11082774876, 11020481717, 10957632326, 10894216378, 10830236428,
  10765688507, 10700568555, 10634872460, 10568596043, 10501735055, 10434285176, 10366235087, 10297587256, 10228337140, 10158480115,
  10088011476, 10016926436, 9945307896, 9873224229, 9800494091, 9727127088, 9653102935, 9578416126, 9503076443, 9427062790,
  9350369368, 9273085287, 9195109348, 9116435363, 9037057049, 8956967961, 8876161536, 8794631089, 8712386909, 8629404826,
  8545677709, 8461198234, 8375976947, 8289988159, 8203224070, 8115695379, 8027375138, 7938312529, 7848460683, 7757791333,
  7666295462, 7573963781, 7480786782, 7386775562, 7291899197, 7196147392, 7099509592, 7001974903, 6903554620, 6804214715,
  6703943315, 6602728214, 6500591137, 6397502915, 6293398147, 6188317361, 6082234064, 5975111119, 5866974363, 5757763612,
  5647514265, 5536151900, 5423697691, 5310122817, 5195406425, 5079532572, 4962476951, 4844214049, 4724724930, 4603985919,
  4481972474, 4358660823, 4234018606, 4108041734, 3980674820, 3851885973, 3721641569, 3589905802, 3456640400, 3321805497,
  3185357446, 3047250719, 2907435865, 2765871311, 2622485053, 2477215135, 2329994349, 2180748969, 2029398069, 1875852948,
  1720014719, 1561777432, 1401009514, 1237569403, 1071294229, 901993384, 729442915, 553369012, 373436315, 189217196,
  0]

private def c172_out : List Nat :=
[0, 131800868, 263012444, 393634845, 523668187, 653112584, 781968147, 910234987, 1037913212, 1165002927,
  1291504239, 1417417258, 1542742090, 1667478838, 1791627602, 1915188478, 2038161559, 2160546933, 2282344685, 2403554899,
  2524177654, 2644213025, 2763661081, 2882521886, 3000795500, 3118481978, 3235581368, 3352093714, 3468019054, 3583357420,
  3698108837, 3812273326, 3925850900, 4038841565, 4151245322, 4263062165, 4374292082, 4484935053, 4594991051, 4704460040,
  4813341977, 4921636809, 5029344475, 5136464906, 5242998023, 5348943738, 5454301953, 5559072560, 5663255441, 5766850468,
  5869857502, 5972276394, 6074106981, 6175349091, 6276002539, 6376067126, 6475542642, 6574428863, 6672725552, 6770432457,
  6867549312, 6964075836, 7060011734, 7155356693, 7250110386, 7344272467, 7437842574, 7530820326, 7623205323, 7714997147,
  7806195360, 7896799503, 7986809096, 8076223636, 8165042598, 8253265431, 8340891560, 8427920384, 8514351274, 8600183573,
  8685416594, 8770049618, 8854081895, 8937512639, 9020341027, 9102566199, 9184187253, 9265203244, 9345613181, 9425416024,
  9504610680, 9583195999, 9661170769, 9738533710, 9815283468, 9891418607, 9966937597, 10041838801, 10116120455, 10189783926,
  10262830564, 10335261700, 10407078648, 10478283062, 10548876745, 10618860940, 10688236873, 10757005727, 10825168692, 10892726941,
  10959681628, 11026033891, 11091784824, 11156935528, 11221487087, 11285440567, 11348797016, 11411557439, 11473722795, 11535294079,
  11596272322, 11656658428, 11716453258, 11775657762, 11834272846, 11892299425, 11949738534, 12006590995, 12062857583, 12118539084,
  12173636321, 12228150043, 12282080979, 12335429840, 12388197319, 12440384090, 12491990838, 12543018228, 12593466878, 12643337385,
  12692630360, 12741346392, 12789486115, 12837050080, 12884038725, 12930452532, 12976291963, 13021558004, 13066250623, 13110370254,
  13153917311, 13196892189, 13239295262, 13281126883, 13322387385, 13363077080, 13403196225, 13442745090, 13481723925, 13520132958,
  13557972395, 13595242422, 13631943165, 13668074765, 13703637341, 13738630990, 13773055786, 13806911742, 13840198886, 13872917223,
  13905066734, 13936647377, 13967659085, 13998101767, 14027975308, 14057279527, 14086014259, 14114179313, 14141774473, 14168799496,
  14195254113, 14221138539, 14246453384, 14271198202, 14295372604, 14318976085, 14342008113, 14364468213, 14386355793, 14407670229,
  14428411420, 14448578675, 14468171273, 14487188461, 14505629451, 14523493422, 14540779520, 14557486956, 14573614803, 14589162099,
  14604127846, 14618511111, 14632310819, 14645525856, 14658155175, 14670197579, 14681652165, 14692517762, 14702793041, 14712476628,
  14721567105, 14730063005, 14737962935, 14745265330, 14751968574, 14758070999, 14763570884, 14768466584, 14772756264, 14776438033,
  14779509938, 14781970164, 14783816738, 14785047317, 14785659808, 14785651976, 14785021384, 14783765757, 14781882486, 14779369181,
  14776223034, 14772441376, 14768021387, 14762960142, 14757254639, 14750901753, 14743898229, 14736240720, 14727925762, 14718949768,
  14709309033, 14698999686, 14688017855, 14676359368, 14664019892, 14650994924, 14637279778, 14622869574, 14607759228, 14591943432,
  14575416644, 14558173066, 14540206693, 14521511136, 14502079683, 14481905271, 14460980447, 14439297334, 14416847583, 14393622319,
  14369612103, 14344806785, 14319195453, 14292766309, 14265506517, 14237402013, 14208437224, 14178594716, 14147854671, 14116193248,
  14084147461, 14051715604, 14018895946, 13985686747, 13952147846, 13918306489, 13884068255, 13849431341, 13814389658, 13778945631,
  13743097401, 13706843088, 13670180791, 13633104203, 13595615775, 13557713546, 13519395535, 13480659740, 13441499615, 13401908531,
  13361893530, 13321461739, 13280592547, 13239279095, 13197537930, 13155362161, 13112754327, 13069736118, 13026271757, 12982354101,
  12937985642, 12893173807, 12847906391, 12802180965, 12755995059, 12709346196, 12662231856, 12614654594, 12566611860, 12518095901,
  12469104062, 12419638929, 12369697815, 12319288639, 12268398020, 12217006970, 12165123429, 12112744512, 12059960913, 12006598328,
  11952737040, 11898374034, 11843506255, 11788130604, 11732243940, 11675843079, 11618924790, 11561479896, 11503510980, 11445014671,
  11385987548, 11326426141, 11266326926, 11205680138, 11144488345, 11082747862, 11020454960, 10957605826, 10894190135, 10830210442,
  10765662778, 10700543084, 10634847247, 10568571087, 10501710356, 10434260734, 10366210902, 10297563328, 10228313469, 10158456701,
  10087988319, 10016903536, 9945285254, 9873201844, 9800471963, 9727105217, 9653081322, 9578394771, 9503055345, 9427041950,
  9350348786, 9273064963, 9195089281, 9116415553, 9037037496, 8956948665, 8876142497, 8794612307, 8712368384, 8629386558,
  8545659699, 8461180482, 8375959452, 8289970921, 8203207089, 8115678655, 8027358671, 7938296319, 7848444730, 7757775637,
  7666280024, 7573948601, 7480771859, 7386760896, 7291884788, 7196133240, 7099495697, 7001961265, 6903541240, 6804201592,
  6703930449, 6602715606, 6500578786, 6397490822, 6293386311, 6188305783, 6082222743, 5975100055, 5866963556, 5757753062,
  5647503972, 5536141864, 5423687912, 5310113295, 5195397160, 5079523565, 4962468202, 4844205557, 4724716696, 4603977943,
  4481964755, 4358653361, 4234011402, 4108034788, 3980668131, 3851879541, 3721635394, 3589899884, 3456634739, 3321800094,
  3185352301, 3047245831, 2907431234, 2765866937, 2622480936, 2477211275, 2329990746, 2180745623, 2029394980, 1875850116,
  1720012145, 1561775115, 1401007454, 1237567601, 1071292685, 901992098, 729441886, 553368240, 373435800, 189216938,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 440 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 310 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 82893852 83536440 1000000 tailC_130_1024 310 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 186869988634 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    186869988634 * 642588 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 440, (runPrimalTours 440 130 1024 60 (gsInitList180 440)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 440) (b := 130) (epsP := 1024) (s_sub_b := 310) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 82893852) (bp := 83536440) (p := 642588) (q := 1000000)
    (D := 1000000000) (A := 186869988634) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 440 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 268) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 440 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 268) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 440 172 44000 22 u130 = c172_out := by
  have ha0 : runPrimalTours 440 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 440 172 44000 22 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 440 172 44000 t u130) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 440 172 44000 14 8 u130).trans
        ((congrArg (runPrimalTours 440 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 440 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 440 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 131800866 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 440 W14_D_FIN W14_EPS_172 (runCone 440 w14OuterCone c172_out) = 131800866 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 131800866 D24 (508045 * 508045) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 440 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 440 440 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 440 440 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 440, (gsSchedUQ24_180 440 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 440 w14OuterStages = (runPrimalTours 440 172 W14_EPS_172 22 (runPrimalTours 440 130 W14_EPS_PRE 60 (gsInitList180 440))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 440 w14OuterStages = (runPrimalTours 440 172 44000 22 (runPrimalTours 440 130 1024 60 (gsInitList180 440))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 440 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 440) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 440) (le_refl 440)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 440) (le_refl 440)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 131800866 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 440 W14_D_FIN W14_EPS_172
            (runCone 440 w14OuterCone (gsSchedUQ24_180 440 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 440 W14_D_FIN W14_EPS_172 (runCone 440 w14OuterCone c172_out) := hmono_n
      _ = 131800866 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((131800866 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((508045 * 508045 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
