import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 414` Hermite Multiplier (`gamma = 406605 / 10000 = 40.660500`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x19` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `124327759` (`gamma_exact = 40.660453 <= 40.660500`).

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
def W14_GAMMA_NUM : Nat := 406605
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 19 W14_EPS_172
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
[0, 1043191744, 2081331712, 3114419904, 4142456320, 5165440960, 6183373824, 7196254912, 8204084224, 9206861760,
  10204587520, 11197261504, 12184883712, 13167454144, 14144972800, 15117439680, 16084854784, 17047218112, 18004529664, 18956789440,
  19903997440, 20846153664, 21783258112, 22715310784, 23642311680, 24564260800, 25481158144, 26393003712, 27299797504, 28201539520,
  29098229760, 29989868224, 30876454912, 31757989824, 32634472960, 33505904320, 34372283904, 35233611712, 36089887744, 36941112000,
  37787284480, 38628405184, 39464474112, 40295491264, 41121456640, 41942370240, 42758232064, 43569042112, 44374800384, 45175506880,
  45971161600, 46761764544, 47547315712, 48327815104, 49103262720, 49873658560, 50639002624, 51399294912, 52154535424, 52904724160,
  53649861120, 54389946304, 55124979712, 55854961344, 56579891200, 57299769280, 58014595584, 58724370112, 59429092864, 60128763840,
  60823383040, 61512950464, 62197466112, 62876929984, 63551342080, 64220702400, 64885010944, 65544267712, 66198472704, 66847625920,
  67491727360, 68130777024, 68764774912, 69393721024, 70017615360, 70636457920, 71250248704, 71858987712, 72462674944, 73061310400,
  73654894080, 74243425984, 74826906112, 75405334464, 75978711040, 76547035840, 77110308864, 77668530112, 78221699584, 78769817280,
  79312883200, 79850897344, 80383859712, 80911770304, 81434629120, 81952436160, 82465191424, 82972894912, 83475546624, 83973146560,
  84465694720, 84953191104, 85435635712, 85913028544, 86385369600, 86852658880, 87314896384, 87772082112, 88224216064, 88671298240,
  89113328640, 89550307264, 89982234112, 90409109184, 90830932480, 91247704000, 91659423744, 92066091712, 92467707904, 92864272320,
  93255784960, 93642245824, 94023654912, 94400012224, 94771317760, 95137571520, 95498773504, 95854923712, 96206022144, 96552068800,
  96893063680, 97229006784, 97559898112, 97885737664, 98206525440, 98522261440, 98832945664, 99138578112, 99439158784, 99734687680,
  100025164800, 100310590144, 100590963712, 100866285504, 101136555520, 101401773760, 101661940224, 101917054912, 102167117824, 102412128960,
  102652088320, 102886995904, 103116851712, 103341655744, 103561408000, 103776108480, 103985757184, 104190354112, 104389899264, 104584392640,
  104773834240, 104958224064, 105137562112, 105311848384, 105481082880, 105645265600, 105804396544, 105958475712, 106107503104, 106251478720,
  106390402560, 106524274624, 106653094912, 106776863424, 106895580160, 107009245120, 107117858304, 107221419712, 107319929344, 107413387200,
  107501793280, 107585147584, 107663450112, 107736700864, 107804899840, 107868047040, 107926142464, 107979186112, 108027177984, 108070118080,
  108108006400, 108140842944, 108168627712, 108191360704, 108209041920, 108221671360, 108229249024, 108231774912, 108229249024, 108221671360,
  108209041920, 108191360704, 108168627712, 108140842944, 108108006400, 108070118080, 108027177984, 107979186112, 107926142464, 107868047040,
  107804899840, 107736700864, 107663450112, 107585147584, 107501793280, 107413387200, 107319929344, 107221419712, 107117858304, 107009245120,
  106895580160, 106776863424, 106653094912, 106524274624, 106390402560, 106251478720, 106107503104, 105958475712, 105804396544, 105645265600,
  105481082880, 105311848384, 105137562112, 104958224064, 104773834240, 104584392640, 104389899264, 104190354112, 103985757184, 103776108480,
  103561408000, 103341655744, 103116851712, 102886995904, 102652088320, 102412128960, 102167117824, 101917054912, 101661940224, 101401773760,
  101136555520, 100866285504, 100590963712, 100310590144, 100025164800, 99734687680, 99439158784, 99138578112, 98832945664, 98522261440,
  98206525440, 97885737664, 97559898112, 97229006784, 96893063680, 96552068800, 96206022144, 95854923712, 95498773504, 95137571520,
  94771317760, 94400012224, 94023654912, 93642245824, 93255784960, 92864272320, 92467707904, 92066091712, 91659423744, 91247704000,
  90830932480, 90409109184, 89982234112, 89550307264, 89113328640, 88671298240, 88224216064, 87772082112, 87314896384, 86852658880,
  86385369600, 85913028544, 85435635712, 84953191104, 84465694720, 83973146560, 83475546624, 82972894912, 82465191424, 81952436160,
  81434629120, 80911770304, 80383859712, 79850897344, 79312883200, 78769817280, 78221699584, 77668530112, 77110308864, 76547035840,
  75978711040, 75405334464, 74826906112, 74243425984, 73654894080, 73061310400, 72462674944, 71858987712, 71250248704, 70636457920,
  70017615360, 69393721024, 68764774912, 68130777024, 67491727360, 66847625920, 66198472704, 65544267712, 64885010944, 64220702400,
  63551342080, 62876929984, 62197466112, 61512950464, 60823383040, 60128763840, 59429092864, 58724370112, 58014595584, 57299769280,
  56579891200, 55854961344, 55124979712, 54389946304, 53649861120, 52904724160, 52154535424, 51399294912, 50639002624, 49873658560,
  49103262720, 48327815104, 47547315712, 46761764544, 45971161600, 45175506880, 44374800384, 43569042112, 42758232064, 41942370240,
  41121456640, 40295491264, 39464474112, 38628405184, 37787284480, 36941112000, 36089887744, 35233611712, 34372283904, 33505904320,
  32634472960, 31757989824, 30876454912, 29989868224, 29098229760, 28201539520, 27299797504, 26393003712, 25481158144, 24564260800,
  23642311680, 22715310784, 21783258112, 20846153664, 19903997440, 18956789440, 18004529664, 17047218112, 16084854784, 15117439680,
  14144972800, 13167454144, 12184883712, 11197261504, 10204587520, 9206861760, 8204084224, 7196254912, 6183373824, 5165440960,
  4142456320, 3114419904, 2081331712, 1043191744, 0]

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
[0, 149972669, 299226975, 447762906, 595580444, 742679566, 889060244, 1034722446, 1179666132, 1323891258,
  1467397772, 1610185617, 1752254728, 1893605033, 2034236452, 2174148896, 2313342269, 2451816464, 2589571366, 2726606848,
  2862922772, 2998518990, 3133395341, 3267551650, 3400987728, 3533703371, 3665698359, 3796972454, 3927525435, 4057357100,
  4186467265, 4314855761, 4442522436, 4569467153, 4695689797, 4821190261, 4945968456, 5070024304, 5193357744, 5315968727,
  5437857219, 5559023196, 5679466649, 5799187580, 5918186003, 6036461942, 6154015434, 6270846525, 6386955272, 6502341741,
  6617006009, 6730948160, 6844168288, 6956666495, 7068442891, 7179497593, 7289830727, 7399442424, 7508332822, 7616502066,
  7723950306, 7830677699, 7936684405, 8041970590, 8146536424, 8250382081, 8353507739, 8455913580, 8557599794, 8658566582,
  8758814148, 8858342696, 8957152432, 9055243562, 9152616293, 9249270830, 9345207378, 9440426147, 9534927345, 9628711178,
  9721777849, 9814127560, 9905760508, 9996676887, 10086876889, 10176360701, 10265128507, 10353180484, 10440516806, 10527137640,
  10613043149, 10698233490, 10782708812, 10866469261, 10949514976, 11031846088, 11113462720, 11194364985, 11274552988, 11354026823,
  11432786576, 11510832321, 11588164120, 11664782025, 11740686077, 11815876303, 11890352717, 11964115320, 12037164100, 12109499031,
  12181120071, 12252027161, 12322220228, 12391699180, 12460463908, 12528514285, 12595850165, 12662471382, 12728377751, 12793569064,
  12858045092, 12921805583, 12984850262, 13047178829, 13108790958, 13169686297, 13229864467, 13289325059, 13348067636, 13406091729,
  13463396839, 13519982431, 13575847936, 13630992748, 13685416222, 13739117674, 13792096376, 13844351558, 13895882402, 13946688043,
  13996767565, 14046119996, 14094744307, 14142639410, 14189804151, 14236237307, 14281937582, 14326903602, 14371133908, 14414626948,
  14457381072, 14499394518, 14540665404, 14581191714, 14620971279, 14660001754, 14698280584, 14735809892, 14772591846, 14808628495,
  14843921724, 14878473466, 14912285617, 14945360756, 14977700102, 15009305480, 15040178681, 15070321456, 15099735520, 15128422550,
  15156384186, 15183622031, 15210137605, 15235932436, 15261008013, 15285365790, 15309007181, 15331933563, 15354146227, 15375646473,
  15396435564, 15416514725, 15435885141, 15454547909, 15472504137, 15489754894, 15506301210, 15522144075, 15537284440, 15551723216,
  15565461272, 15578499386, 15590838347, 15602478903, 15613421763, 15623667591, 15633217012, 15642071283, 15650232177, 15657700058,
  15664475363, 15670558367, 15675949303, 15680648476, 15684656027, 15687972051, 15690597328, 15692531854, 15693775577, 15694328397,
  15694190166, 15693360686, 15691839709, 15689627069, 15686722415, 15683125344, 15678835399, 15673852208, 15668175205, 15661803769,
  15654737364, 15646975253, 15638517082, 15629362139, 15619509501, 15608958183, 15597707135, 15585755243, 15573101486, 15559744615,
  15545683309, 15530916178, 15515441759, 15499258686, 15482365343, 15464760034, 15446440983, 15427406596, 15407655065, 15387184095,
  15365991718, 15344075780, 15321433857, 15298063743, 15273962785, 15249128624, 15223558347, 15197249226, 15170198332, 15142402599,
  15113858863, 15084563796, 15054513901, 15023705562, 14992135009, 14959798312, 14926691389, 14892809942, 14858149673, 14822705894,
  14786473706, 14749447990, 14711623392, 14672994305, 14633554860, 14593298897, 14552219954, 14510311240, 14467565697, 14423975769,
  14379533481, 14334230406, 14288057615, 14241005627, 14193064354, 14144223028, 14094470151, 14043793305, 13992179083, 13939612936,
  13886078966, 13831559687, 13776035658, 13719485035, 13661882907, 13603199578, 13544040600, 13484413896, 13424306087, 13363698189,
  13302598143, 13241003068, 13179003660, 13116425618, 13053349229, 12989771480, 12925689319, 12861099650, 12795999336, 12730385194,
  12664253999, 12597596575, 12530415510, 12462707436, 12394468935, 12325696540, 12256386732, 12186529748, 12116128161, 12045178290,
  11973676409, 11901618710, 11828994870, 11755807450, 11682052484, 11607725918, 11532823643, 11457341484, 11381275197, 11304620467,
  11227365979, 11149514206, 11071060610, 10992000572, 10912329392, 10832042289, 10751222169, 10669937410, 10588006674, 10505439573,
  10422215828, 10338329939, 10253791692, 10168580000, 10082689070, 9996208018, 9909035652, 9821165791, 9732592159, 9643308318,
  9553307713, 9462583667, 9371146477, 9278971980, 9186053055, 9092382386, 8997970528, 8902791800, 8806838413, 8710121075,
  8612612848, 8514362925, 8415324447, 8315469158, 8214788053, 8113271854, 8010911065, 7907716796, 7803658136, 7698724803,
  7592906257, 7486191617, 7378592195, 7270073977, 7160625106, 7050233394, 6938920583, 6826657523, 6713378831, 6599125055,
  6483869723, 6367575720, 6250268905, 6131889118, 6012471783, 5891942505, 5770322485, 5647582931, 5523703020, 5398666842,
  5272450124, 5145027389, 5016379740, 4886483542, 4755314295, 4622848275, 4489053171, 4353924947, 4217408272, 4079471317,
  3940080524, 3799200159, 3656792027, 3512816348, 3367229567, 3219986259, 3071037085, 2920340599, 2767824937, 2613428301,
  2457083662, 2298717499, 2138249121, 1975590104, 1810641886, 1643298907, 1473430072, 1300894416, 1125529837, 947146749,
  765522631, 580385823, 391404547, 198158336, 0]

private def eVec130 : List Nat :=
[0, 12197775, 24331416, 36400487, 48404553, 60343189, 72215973, 84022489, 95762327, 107435082,
  119040355, 130577752, 142046886, 153447373, 164778836, 176040903, 187233207, 198355387, 209407087, 220387956,
  231297648, 242135824, 252902148, 263596291, 274217927, 284766737, 295242406, 305644625, 315973094, 326227520,
  336407621, 346513124, 356543763, 366499281, 376379431, 386183971, 395912669, 405565303, 415141656, 424641519,
  434064692, 443410983, 452680206, 461872183, 470986743, 480023723, 488982967, 497864325, 506667655, 515392821,
  524039695, 532608153, 541098080, 549509366, 557841909, 566095612, 574270384, 582366139, 590382801, 598320295,
  606178556, 613957521, 621657135, 629277348, 636818115, 644279397, 651661160, 658963376, 666186021, 673329076,
  680392528, 687376368, 694280593, 701105204, 707850205, 714515609, 721101429, 727607685, 734034401, 740381605,
  746649329, 752837610, 758946489, 764976011, 770926223, 776797180, 782588938, 788301557, 793935102, 799489640,
  804965243, 810361986, 815679948, 820919211, 826079860, 831161985, 836165677, 841091032, 845938148, 850707127,
  855398074, 860011097, 864546305, 869003813, 873383738, 877686198, 881911315, 886059215, 890130024, 894123873,
  898040894, 901881222, 905644995, 909332353, 912943437, 916478394, 919937369, 923320512, 926627974, 929859910,
  933016473, 936097823, 939104119, 942035523, 944892198, 947674311, 950382028, 953015519, 955574956, 958060511,
  960472358, 962810674, 965075638, 967267427, 969386225, 971432213, 973405576, 975306499, 977135169, 978891775,
  980576507, 982189556, 983731115, 985201377, 986600538, 987928793, 989186341, 990373380, 991490109, 992536730,
  993513445, 994420456, 995257968, 996026185, 996725313, 997355560, 997917133, 998410560, 998836366, 999195070,
  999487189, 999713236, 999873717, 999969139, 1000000000, 999966798, 999870026, 999710172, 999487722, 999203157,
  998856955, 998449591, 997981534, 997453251, 996865207, 996217860, 995511667, 994747080, 993924549, 993044519,
  992107432, 991113728, 990063842, 988958206, 987797250, 986581397, 985311072, 983986692, 982608674, 981177431,
  979693371, 978156901, 976568424, 974928340, 973237047, 971494937, 969702403, 967859831, 965967607, 964026113,
  962035727, 959996826, 957909784, 955774969, 953592750, 951363492, 949087556, 946765301, 944397084, 941983258,
  939524174, 937020180, 934471622, 931878842, 929242181, 926561976, 923838562, 921072272, 918263434, 915412378,
  912519426, 909584902, 906609126, 903592414, 900535082, 897437442, 894299804, 891122476, 887905763, 884649968,
  881355392, 878022333, 874651086, 871241947, 867795206, 864311152, 860790073, 857232253, 853637975, 850007520,
  846341165, 842639187, 838901860, 835129456, 831322244, 827480493, 823604468, 819694433, 815750648, 811773375,
  807762870, 803719390, 799643187, 795534514, 791393620, 787220753, 783016159, 778780083, 774512766, 770214448,
  765885369, 761525764, 757135869, 752715916, 748266137, 743786761, 739278016, 734740128, 730173321, 725577817,
  720953838, 716301601, 711621326, 706913226, 702177517, 697414410, 692624117, 687806846, 682962805, 678092200,
  673195236, 668272115, 663323037, 658348204, 653347813, 648322061, 643296309, 638270557, 633244805, 628219053,
  623193301, 618167549, 613141797, 608116045, 603090293, 598064541, 593038789, 588013037, 582987285, 577961533,
  572935781, 567910029, 562884277, 557858525, 552832773, 547807021, 542781269, 537755517, 532729765, 527704013,
  522678261, 517652509, 512626757, 507601005, 502575253, 497549501, 492523749, 487497997, 482472245, 477446493,
  472420741, 467394989, 462369237, 457343485, 452317733, 447291981, 442266229, 437240477, 432214725, 427188973,
  422163221, 417137469, 412111717, 407085965, 402060213, 397034461, 392008709, 386982957, 381957205, 376931453,
  371905701, 366879949, 361854197, 356828445, 351802693, 346776941, 341751189, 336725437, 331699685, 326673933,
  321648181, 316622429, 311596677, 306570925, 301545173, 296519421, 291493669, 286467917, 281442165, 276416413,
  271390661, 266364909, 261339156, 256313403, 251287650, 246261897, 241236144, 236210391, 231184638, 226158885,
  221133132, 216107379, 211081626, 206055873, 201030120, 196004367, 190978614, 185952861, 180927108, 175901355,
  170875602, 165849849, 160824096, 155798343, 150772590, 145746837, 140721084, 135695331, 130669578, 125643825,
  120618072, 115592319, 110566566, 105540813, 100515060, 95489307, 90463554, 85437801, 80412048, 75386295,
  70360542, 65334789, 60309036, 55283283, 50257530, 45231777, 40206024, 35180271, 30154518, 25128765,
  20103012, 15077259, 10051506, 5025753, 0]

private def u130 : List Nat :=
[0, 149972670, 299226976, 447762907, 595580445, 742679567, 889060245, 1034722447, 1179666133, 1323891259,
  1467397773, 1610185618, 1752254729, 1893605034, 2034236453, 2174148897, 2313342270, 2451816465, 2589571367, 2726606849,
  2862922773, 2998518991, 3133395342, 3267551651, 3400987729, 3533703372, 3665698360, 3796972455, 3927525436, 4057357101,
  4186467266, 4314855762, 4442522437, 4569467154, 4695689798, 4821190262, 4945968457, 5070024305, 5193357745, 5315968728,
  5437857220, 5559023197, 5679466650, 5799187581, 5918186004, 6036461943, 6154015435, 6270846526, 6386955273, 6502341742,
  6617006010, 6730948161, 6844168289, 6956666496, 7068442892, 7179497594, 7289830728, 7399442425, 7508332823, 7616502067,
  7723950307, 7830677700, 7936684406, 8041970591, 8146536425, 8250382082, 8353507740, 8455913581, 8557599795, 8658566583,
  8758814149, 8858342697, 8957152433, 9055243563, 9152616294, 9249270831, 9345207379, 9440426148, 9534927346, 9628711179,
  9721777850, 9814127561, 9905760509, 9996676888, 10086876890, 10176360702, 10265128508, 10353180485, 10440516807, 10527137641,
  10613043150, 10698233491, 10782708813, 10866469262, 10949514977, 11031846089, 11113462721, 11194364986, 11274552989, 11354026824,
  11432786577, 11510832322, 11588164121, 11664782026, 11740686078, 11815876304, 11890352718, 11964115321, 12037164101, 12109499032,
  12181120072, 12252027162, 12322220229, 12391699181, 12460463909, 12528514286, 12595850166, 12662471383, 12728377752, 12793569065,
  12858045093, 12921805584, 12984850263, 13047178830, 13108790959, 13169686298, 13229864468, 13289325060, 13348067637, 13406091730,
  13463396840, 13519982432, 13575847937, 13630992749, 13685416223, 13739117675, 13792096377, 13844351559, 13895882403, 13946688044,
  13996767566, 14046119997, 14094744308, 14142639411, 14189804152, 14236237308, 14281937583, 14326903603, 14371133909, 14414626949,
  14457381073, 14499394519, 14540665405, 14581191715, 14620971280, 14660001755, 14698280585, 14735809893, 14772591847, 14808628496,
  14843921725, 14878473467, 14912285618, 14945360757, 14977700103, 15009305481, 15040178682, 15070321457, 15099735521, 15128422551,
  15156384187, 15183622032, 15210137606, 15235932437, 15261008014, 15285365791, 15309007182, 15331933564, 15354146228, 15375646474,
  15396435565, 15416514726, 15435885142, 15454547910, 15472504138, 15489754895, 15506301211, 15522144076, 15537284441, 15551723217,
  15565461273, 15578499387, 15590838348, 15602478904, 15613421764, 15623667592, 15633217013, 15642071284, 15650232178, 15657700059,
  15664475364, 15670558368, 15675949304, 15680648477, 15684656028, 15687972052, 15690597329, 15692531855, 15693775578, 15694328398,
  15694190167, 15693360687, 15691839710, 15689627070, 15686722416, 15683125345, 15678835400, 15673852209, 15668175206, 15661803770,
  15654737365, 15646975254, 15638517083, 15629362140, 15619509502, 15608958184, 15597707136, 15585755244, 15573101487, 15559744616,
  15545683310, 15530916179, 15515441760, 15499258687, 15482365344, 15464760035, 15446440984, 15427406597, 15407655066, 15387184096,
  15365991719, 15344075781, 15321433858, 15298063744, 15273962786, 15249128625, 15223558348, 15197249227, 15170198333, 15142402600,
  15113858864, 15084563797, 15054513902, 15023705563, 14992135010, 14959798313, 14926691390, 14892809943, 14858149674, 14822705895,
  14786473707, 14749447991, 14711623393, 14672994306, 14633554861, 14593298898, 14552219955, 14510311241, 14467565698, 14423975770,
  14379533482, 14334230407, 14288057616, 14241005628, 14193064355, 14144223029, 14094470152, 14043793306, 13992179084, 13939612937,
  13886078967, 13831559688, 13776035659, 13719485036, 13661882908, 13603199579, 13544040601, 13484413897, 13424306088, 13363698190,
  13302598144, 13241003069, 13179003661, 13116425619, 13053349230, 12989771481, 12925689320, 12861099651, 12795999337, 12730385195,
  12664254000, 12597596576, 12530415511, 12462707437, 12394468936, 12325696541, 12256386733, 12186529749, 12116128162, 12045178291,
  11973676410, 11901618711, 11828994871, 11755807451, 11682052485, 11607725919, 11532823644, 11457341485, 11381275198, 11304620468,
  11227365980, 11149514207, 11071060611, 10992000573, 10912329393, 10832042290, 10751222170, 10669937411, 10588006675, 10505439574,
  10422215829, 10338329940, 10253791693, 10168580001, 10082689071, 9996208019, 9909035653, 9821165792, 9732592160, 9643308319,
  9553307714, 9462583668, 9371146478, 9278971981, 9186053056, 9092382387, 8997970529, 8902791801, 8806838414, 8710121076,
  8612612849, 8514362926, 8415324448, 8315469159, 8214788054, 8113271855, 8010911066, 7907716797, 7803658137, 7698724804,
  7592906258, 7486191618, 7378592196, 7270073978, 7160625107, 7050233395, 6938920584, 6826657524, 6713378832, 6599125056,
  6483869724, 6367575721, 6250268906, 6131889119, 6012471784, 5891942506, 5770322486, 5647582932, 5523703021, 5398666843,
  5272450125, 5145027390, 5016379741, 4886483543, 4755314296, 4622848276, 4489053172, 4353924948, 4217408273, 4079471318,
  3940080525, 3799200160, 3656792028, 3512816349, 3367229568, 3219986260, 3071037086, 2920340600, 2767824938, 2613428302,
  2457083663, 2298717500, 2138249122, 1975590105, 1810641887, 1643298908, 1473430073, 1300894417, 1125529838, 947146750,
  765522632, 580385824, 391404548, 198158337, 0]

private def c172_m0 : List Nat :=
[0, 124327926, 248068845, 371222788, 493789782, 615769846, 737162994, 857969232, 978188560, 1097820973,
  1216866459, 1335324999, 1453196564, 1570481119, 1687178620, 1803289015, 1918812244, 2033748236, 2148096913, 2261858186,
  2375031958, 2487618121, 2599616557, 2711027137, 2821849723, 2932084166, 3041730303, 3150787962, 3259256957, 3367137090,
  3474428151, 3581129916, 3687242147, 3792764593, 3897696988, 4002039051, 4105790487, 4208950983, 4311520211, 4413497826,
  4514883466, 4615676749, 4715877277, 4815484631, 4914498372, 5012918042, 5110743160, 5207973224, 5304607709, 5400646064,
  5496087714, 5590932057, 5685178465, 5778826281, 5871874817, 5964323356, 6056171146, 6147417401, 6238061300, 6328101981,
  6417538543, 6506370041, 6594595484, 6682213832, 6769223991, 6855624812, 6941415082, 7026593522, 7111158778, 7195109414,
  7278443899, 7361160598, 7443257746, 7524736710, 7605598839, 7685845465, 7765477902, 7844497804, 7922906973, 8000706653,
  8077898070, 8154482406, 8230460852, 8305834581, 8380604747, 8454772488, 8528338897, 8601305076, 8673672109, 8745441062,
  8816612983, 8887188877, 8957169703, 9026556456, 9095350167, 9163551740, 9231162036, 9298182005, 9364612553, 9430454594,
  9495709165, 9560377087, 9624459135, 9687956094, 9750868789, 9813197967, 9874944358, 9936108674, 9996691607, 10056693830,
  10116116029, 10174958870, 10233222969, 10290908925, 10348017347, 10404548826, 10460503994, 10515883404, 10570687493, 10624916743,
  10678571615, 10731653097, 10784161156, 10836096226, 10887458722, 10938249037, 10988467546, 11038114602, 11087190538, 11135695666,
  11183630244, 11230994541, 11277788807, 11324013270, 11369668137, 11414753592, 11459269763, 11503216790, 11546594793, 11589403868,
  11631644088, 11673315467, 11714418034, 11754951793, 11794916725, 11834312788, 11873139915, 11911398016, 11949086975, 11986206611,
  12022756759, 12058737228, 12094147802, 12128988239, 12163258269, 12196958107, 12230088364, 12262648593, 12294638405, 12326057296,
  12356904732, 12387180241, 12416883228, 12446013071, 12474569667, 12502552327, 12529960330, 12556792921, 12583049314, 12608728688,
  12633830188, 12658353024, 12682296271, 12705658967, 12728440113, 12750638777, 12772253883, 12793284317, 12813729032, 12833586832,
  12852856813, 12871537804, 12889628476, 12907127456, 12924033325, 12940344617, 12956059938, 12971177723, 12985696357, 12999614172,
  13012929446, 13025640534, 13037745602, 13049242757, 13060130048, 13070405660, 13080067619, 13089113582, 13097541457, 13105349009,
  13112533799, 13119093554, 13125025664, 13130327740, 13134996973, 13139030695, 13142426085, 13145180218, 13147290093, 13148752584,
  13149564437, 13149722305, 13149222723, 13148062104, 13146236744, 13143742772, 13140576315, 13136733201, 13132209098, 13126999502,
  13121099728, 13114504895, 13107209920, 13099209494, 13090498075, 13081069866, 13070918862, 13060038673, 13048422588, 13036063543,
  13022954086, 13009086339, 12994451953, 12979042054, 12962847202, 12945857248, 12928061279, 12909447498, 12890003069, 12869713928,
  12848564500, 12826537353, 12803612669, 12779766607, 12755536180, 12730919684, 12705915387, 12680521549, 12654798009, 12628772013,
  12602349139, 12575527585, 12548301263, 12520672597, 12492639728, 12464200775, 12435353839, 12406092611, 12376419543, 12346332675,
  12315830024, 12284909589, 12253564825, 12221789101, 12189589461, 12156973031, 12123919199, 12090421108, 12056495304, 12022134896,
  11987342422, 11952139573, 11916490573, 11880388278, 11843835180, 11806838706, 11769386651, 11731476585, 11693106040, 11654272538,
  11614973559, 11575211657, 11534984284, 11494283686, 11453107207, 11411457435, 11369331681, 11326737866, 11283662607, 11240086918,
  11196018737, 11151455181, 11106486942, 11060939717, 11014893790, 10968346145, 10921293726, 10873733436, 10825662133, 10777076632,
  10727973704, 10678344170, 10628190615, 10577509666, 10526297904, 10474551857, 10422268002, 10369436574, 10316060141, 10262135018,
  10207657476, 10152623703, 10097023372, 10040859039, 9984126736, 9926822402, 9868941925, 9810481125, 9751435755, 9691801494,
  9631567022, 9570734809, 9509300311, 9447258904, 9384605883, 9321336461, 9257533539, 9193265490, 9128350969, 9062799584,
  8996591049, 8929719858, 8862195792, 8793997757, 8725119953, 8655651490, 8585491169, 8514632802, 8443070106, 8370796636,
  8297805829, 8224090999, 8149662437, 8074495971, 7998584472, 7921920615, 7844514946, 7766341776, 7687393305, 7607680231,
  7527175607, 7445928616, 7363892387, 7281038655, 7197358402, 7112842339, 7027480958, 6941285356, 6854224608, 6766288420,
  6677466238, 6587747166, 6497142501, 6405618213, 6313162430, 6219762947, 6125441488, 6030168884, 5933879734, 5836614566,
  5738346887, 5639039560, 5538718422, 5437323288, 5334889558, 5231342811, 5126704219, 5020944963, 4914044188, 4805985953,
  4696745950, 4586298666, 4474625165, 4361701772, 4247503944, 4132007911, 4015181312, 3897020058, 3777468761, 3656495531,
  3534066744, 3410146594, 3284696809, 3157677524, 3029045091, 2898753982, 2766754745, 2633005809, 2497435169, 2359980868,
  2220575700, 2079145937, 1935610655, 1789881152, 1641858541, 1491436871, 1338484571, 1182860078, 1024400522, 862915295,
  698180443, 529922158, 357805079, 181401578, 0]

private def c172_out : List Nat :=
[0, 124327761, 248068516, 371222296, 493789128, 615769032, 737162020, 857968100, 978187271, 1097819528,
  1216864859, 1335323245, 1453194658, 1570479062, 1687176413, 1803286659, 1918809740, 2033745586, 2148094118, 2261855247,
  2375028876, 2487614898, 2599613194, 2711023635, 2821846083, 2932080389, 3041726391, 3150783916, 3259252778, 3367132779,
  3474423709, 3581125344, 3687237447, 3792759766, 3897692035, 4002033974, 4105785286, 4208945660, 4311514767, 4413492263,
  4514877784, 4615670950, 4715871362, 4815478601, 4914492228, 5012911785, 5110736792, 5207966746, 5304601122, 5400639369,
  5496080913, 5590925152, 5685171457, 5778819171, 5871867606, 5964316045, 6056163736, 6147409894, 6238053696, 6328094282,
  6417530750, 6506362155, 6594587506, 6682205763, 6769215833, 6855616566, 6941406750, 7026585105, 7111150277, 7195100830,
  7278435234, 7361151853, 7443248922, 7524727808, 7605589860, 7685836411, 7765468774, 7844488603, 7922897700, 8000697310,
  8077888657, 8154472925, 8230451304, 8305824967, 8380595069, 8454762746, 8528329093, 8601295211, 8673662184, 8745431078,
  8816602941, 8887178778, 8957159548, 9026546246, 9095339903, 9163541424, 9231151668, 9298171587, 9364602085, 9430444078,
  9495698601, 9560366476, 9624448478, 9687945393, 9750858044, 9813187180, 9874933530, 9936097805, 9996680698, 10056682883,
  10116105045, 10174947849, 10233211913, 10290897834, 10348006223, 10404537669, 10460492806, 10515872185, 10570676244, 10624905465,
  10678560310, 10731641765, 10784149798, 10836084843, 10887447314, 10938237606, 10988456093, 11038103128, 11087179044, 11135684153,
  11183618712, 11230982991, 11277777240, 11324001687, 11369656538, 11414741979, 11459258136, 11503205150, 11546583140, 11589392203,
  11631632413, 11673303783, 11714406341, 11754940092, 11794905017, 11834301074, 11873128196, 11911386292, 11949075247, 11986194880,
  12022745026, 12058725494, 12094136067, 12128976504, 12163246535, 12196946374, 12230076633, 12262636865, 12294626680, 12326045575,
  12356893016, 12387168530, 12416871524, 12446001374, 12474557978, 12502540647, 12529948659, 12556781261, 12583037665, 12608717050,
  12633818562, 12658341411, 12682284672, 12705647382, 12728428543, 12750627222, 12772242344, 12793272795, 12813717528, 12833575346,
  12852845346, 12871526356, 12889617048, 12907116049, 12924021940, 12940333254, 12956048598, 12971166407, 12985685065, 12999602904,
  13012918203, 13025629317, 13037734411, 13049231594, 13060118913, 13070394553, 13080056541, 13089102534, 13097530439, 13105338021,
  13112522842, 13119082629, 13125014771, 13130316880, 13134986147, 13139019903, 13142415328, 13145169496, 13147279407, 13148741935,
  13149553825, 13149711730, 13149212186, 13148051606, 13146226285, 13143732352, 13140565935, 13136722862, 13132198800, 13126989246,
  13121089514, 13114494724, 13107199792, 13099199410, 13090488035, 13081059871, 13070908912, 13060028769, 13048412730, 13036053731,
  13022944321, 13009076622, 12994442285, 12979032435, 12962837632, 12945847728, 12928051809, 12909438079, 12889993701, 12869704611,
  12848555235, 12826528140, 12803603509, 12779757500, 12755527127, 12730910684, 12705906440, 12680512655, 12654789168, 12628763225,
  12602340405, 12575518904, 12548292635, 12520664022, 12492631206, 12464192306, 12435345423, 12406084249, 12376411235, 12346324420,
  12315821823, 12284901442, 12253556731, 12221781061, 12189581474, 12156965097, 12123911319, 12090413281, 12056487530, 12022127175,
  11987334755, 11952131959, 11916483012, 11880380770, 11843827725, 11806831304, 11769379302, 11731469289, 11693098797, 11654265348,
  11614966422, 11575204574, 11534977254, 11494276709, 11453100283, 11411450564, 11369324863, 11326731101, 11283655895, 11240080259,
  11196012131, 11151448628, 11106480443, 11060933272, 11014887398, 10968339806, 10921287441, 10873727204, 10825655954, 10777070506,
  10727967631, 10678338150, 10628184648, 10577503753, 10526292044, 10474546050, 10422262249, 10369430874, 10316054495, 10262129426,
  10207651938, 10152618218, 10097017941, 10040853662, 9984121412, 9926817131, 9868936707, 9810475961, 9751430644, 9691796436,
  9631562018, 9570729858, 9509295413, 9447254059, 9384601091, 9321331722, 9257528853, 9193260857, 9128346389, 9062795057,
  8996586575, 8929715437, 8862191425, 8793993443, 8725115692, 8655647282, 8585487014, 8514628700, 8443066057, 8370792640,
  8297801886, 8224087110, 8149658601, 8074492189, 7998580743, 7921916939, 7844511323, 7766338206, 7687389788, 7607676768,
  7527172197, 7445925259, 7363889084, 7281035405, 7197355205, 7112839195, 7027477867, 6941282318, 6854221624, 6766285490,
  6677463361, 6587744343, 6497139731, 6405615497, 6313159768, 6219760338, 6125438932, 6030166381, 5933877284, 5836612169,
  5738344543, 5639037269, 5538716184, 5437321104, 5334887428, 5231340734, 5126702196, 5020942993, 4914042272, 4805984090,
  4696744140, 4586296909, 4474623461, 4361700121, 4247502347, 4132006367, 4015179821, 3897018620, 3777467377, 3656494201,
  3534065467, 3410145371, 3284695639, 3157676407, 3029044027, 2898752971, 2766753788, 2633004905, 2497434318, 2359980071,
  2220574956, 2079145247, 1935610018, 1789880568, 1641858010, 1491436393, 1338484146, 1182859706, 1024400203, 862915029,
  698180231, 529921999, 357804973, 181401525, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 414 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 284 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 78139170 78744900 1000000 tailC_130_1024 284 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 168140656336 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    168140656336 * 605730 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 414, (runPrimalTours 414 130 1024 60 (gsInitList180 414)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 414) (b := 130) (epsP := 1024) (s_sub_b := 284) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 78139170) (bp := 78744900) (p := 605730) (q := 1000000)
    (D := 1000000000) (A := 168140656336) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 414 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 242) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 414 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 242) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 414 172 44000 19 u130 = c172_out := by
  have ha0 : runPrimalTours 414 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 414 172 44000 19 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 414 172 44000 t u130) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 414 172 44000 14 5 u130).trans
        ((congrArg (runPrimalTours 414 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 414 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 414 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 124327759 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 414 W14_D_FIN W14_EPS_172 (runCone 414 w14OuterCone c172_out) = 124327759 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 124327759 D24 (406605 * 406605) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 414 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 414 414 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 414 414 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 414, (gsSchedUQ24_180 414 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 414 w14OuterStages = (runPrimalTours 414 172 W14_EPS_172 19 (runPrimalTours 414 130 W14_EPS_PRE 60 (gsInitList180 414))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 414 w14OuterStages = (runPrimalTours 414 172 44000 19 (runPrimalTours 414 130 1024 60 (gsInitList180 414))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 414 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 414) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 414) (le_refl 414)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 414) (le_refl 414)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 124327759 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 414 W14_D_FIN W14_EPS_172
            (runCone 414 w14OuterCone (gsSchedUQ24_180 414 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 414 W14_D_FIN W14_EPS_172 (runCone 414 w14OuterCone c172_out) := hmono_n
      _ = 124327759 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((124327759 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((406605 * 406605 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
