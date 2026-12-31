import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 495` Hermite Multiplier (`gamma = 820785 / 10000 = 82.078500`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x6 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `147896724` (`gamma_exact = 82.077658 <= 82.078500`).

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
def W14_GAMMA_NUM : Nat := 820785
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 6 W14_EPS_172
  , .primal 172 23 W14_EPS_172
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
[0, 1247788672, 2490525568, 3728210688, 4960844032, 6188425600, 7410955392, 8628433408, 9840859648, 11048234112,
  12250556800, 13447827712, 14640046848, 15827214208, 17009329792, 18186393600, 19358405632, 20525365888, 21687274368, 22844131072,
  23995936000, 25142689152, 26284390528, 27421040128, 28552637952, 29679184000, 30800678272, 31917120768, 33028511488, 34134850432,
  35236137600, 36332372992, 37423556608, 38509688448, 39590768512, 40666796800, 41737773312, 42803698048, 43864571008, 44920392192,
  45971161600, 47016879232, 48057545088, 49093159168, 50123721472, 51149232000, 52169690752, 53185097728, 54195452928, 55200756352,
  56201008000, 57196207872, 58186355968, 59171452288, 60151496832, 61126489600, 62096430592, 63061319808, 64021157248, 64975942912,
  65925676800, 66870358912, 67809989248, 68744567808, 69674094592, 70598569600, 71517992832, 72432364288, 73341683968, 74245951872,
  75145168000, 76039332352, 76928444928, 77812505728, 78691514752, 79565472000, 80434377472, 81298231168, 82157033088, 83010783232,
  83859481600, 84703128192, 85541723008, 86375266048, 87203757312, 88027196800, 88845584512, 89658920448, 90467204608, 91270436992,
  92068617600, 92861746432, 93649823488, 94432848768, 95210822272, 95983744000, 96751613952, 97514432128, 98272198528, 99024913152,
  99772576000, 100515187072, 101252746368, 101985253888, 102712709632, 103435113600, 104152465792, 104864766208, 105572014848, 106274211712,
  106971356800, 107663450112, 108350491648, 109032481408, 109709419392, 110381305600, 111048140032, 111709922688, 112366653568, 113018332672,
  113664960000, 114306535552, 114943059328, 115574531328, 116200951552, 116822320000, 117438636672, 118049901568, 118656114688, 119257276032,
  119853385600, 120444443392, 121030449408, 121611403648, 122187306112, 122758156800, 123323955712, 123884702848, 124440398208, 124991041792,
  125536633600, 126077173632, 126612661888, 127143098368, 127668483072, 128188816000, 128704097152, 129214326528, 129719504128, 130219629952,
  130714704000, 131204726272, 131689696768, 132169615488, 132644482432, 133114297600, 133579060992, 134038772608, 134493432448, 134943040512,
  135387596800, 135827101312, 136261554048, 136690955008, 137115304192, 137534601600, 137948847232, 138358041088, 138762183168, 139161273472,
  139555312000, 139944298752, 140328233728, 140707116928, 141080948352, 141449728000, 141813455872, 142172131968, 142525756288, 142874328832,
  143217849600, 143556318592, 143889735808, 144218101248, 144541414912, 144859676800, 145172886912, 145481045248, 145784151808, 146082206592,
  146375209600, 146663160832, 146946060288, 147223907968, 147496703872, 147764448000, 148027140352, 148284780928, 148537369728, 148784906752,
  149027392000, 149264825472, 149497207168, 149724537088, 149946815232, 150164041600, 150376216192, 150583339008, 150785410048, 150982429312,
  151174396800, 151361312512, 151543176448, 151719988608, 151891748992, 152058457600, 152220114432, 152376719488, 152528272768, 152674774272,
  152816224000, 152952621952, 153083968128, 153210262528, 153331505152, 153447696000, 153558835072, 153664922368, 153765957888, 153861941632,
  153952873600, 154038753792, 154119582208, 154195358848, 154266083712, 154331756800, 154392378112, 154447947648, 154498465408, 154543931392,
  154584345600, 154619708032, 154650018688, 154675277568, 154695484672, 154710640000, 154720743552, 154725795328, 154725795328, 154720743552,
  154710640000, 154695484672, 154675277568, 154650018688, 154619708032, 154584345600, 154543931392, 154498465408, 154447947648, 154392378112,
  154331756800, 154266083712, 154195358848, 154119582208, 154038753792, 153952873600, 153861941632, 153765957888, 153664922368, 153558835072,
  153447696000, 153331505152, 153210262528, 153083968128, 152952621952, 152816224000, 152674774272, 152528272768, 152376719488, 152220114432,
  152058457600, 151891748992, 151719988608, 151543176448, 151361312512, 151174396800, 150982429312, 150785410048, 150583339008, 150376216192,
  150164041600, 149946815232, 149724537088, 149497207168, 149264825472, 149027392000, 148784906752, 148537369728, 148284780928, 148027140352,
  147764448000, 147496703872, 147223907968, 146946060288, 146663160832, 146375209600, 146082206592, 145784151808, 145481045248, 145172886912,
  144859676800, 144541414912, 144218101248, 143889735808, 143556318592, 143217849600, 142874328832, 142525756288, 142172131968, 141813455872,
  141449728000, 141080948352, 140707116928, 140328233728, 139944298752, 139555312000, 139161273472, 138762183168, 138358041088, 137948847232,
  137534601600, 137115304192, 136690955008, 136261554048, 135827101312, 135387596800, 134943040512, 134493432448, 134038772608, 133579060992,
  133114297600, 132644482432, 132169615488, 131689696768, 131204726272, 130714704000, 130219629952, 129719504128, 129214326528, 128704097152,
  128188816000, 127668483072, 127143098368, 126612661888, 126077173632, 125536633600, 124991041792, 124440398208, 123884702848, 123323955712,
  122758156800, 122187306112, 121611403648, 121030449408, 120444443392, 119853385600, 119257276032, 118656114688, 118049901568, 117438636672,
  116822320000, 116200951552, 115574531328, 114943059328, 114306535552, 113664960000, 113018332672, 112366653568, 111709922688, 111048140032,
  110381305600, 109709419392, 109032481408, 108350491648, 107663450112, 106971356800, 106274211712, 105572014848, 104864766208, 104152465792,
  103435113600, 102712709632, 101985253888, 101252746368, 100515187072, 99772576000, 99024913152, 98272198528, 97514432128, 96751613952,
  95983744000, 95210822272, 94432848768, 93649823488, 92861746432, 92068617600, 91270436992, 90467204608, 89658920448, 88845584512,
  88027196800, 87203757312, 86375266048, 85541723008, 84703128192, 83859481600, 83010783232, 82157033088, 81298231168, 80434377472,
  79565472000, 78691514752, 77812505728, 76928444928, 76039332352, 75145168000, 74245951872, 73341683968, 72432364288, 71517992832,
  70598569600, 69674094592, 68744567808, 67809989248, 66870358912, 65925676800, 64975942912, 64021157248, 63061319808, 62096430592,
  61126489600, 60151496832, 59171452288, 58186355968, 57196207872, 56201008000, 55200756352, 54195452928, 53185097728, 52169690752,
  51149232000, 50123721472, 49093159168, 48057545088, 47016879232, 45971161600, 44920392192, 43864571008, 42803698048, 41737773312,
  40666796800, 39590768512, 38509688448, 37423556608, 36332372992, 35236137600, 34134850432, 33028511488, 31917120768, 30800678272,
  29679184000, 28552637952, 27421040128, 26284390528, 25142689152, 23995936000, 22844131072, 21687274368, 20525365888, 19358405632,
  18186393600, 17009329792, 15827214208, 14640046848, 13447827712, 12250556800, 11048234112, 9840859648, 8628433408, 7410955392,
  6188425600, 4960844032, 3728210688, 2490525568, 1247788672, 0]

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
[0, 178873728, 357027653, 534461758, 711176025, 887170438, 1062444983, 1236999645, 1410834411, 1583949270,
  1756344210, 1928019223, 2098974300, 2269209434, 2438724619, 2607519851, 2775595126, 2942950443, 3109585802, 3275501204,
  3440696651, 3605172148, 3768927700, 3931963314, 4094278999, 4255874765, 4416750624, 4576906589, 4736342674, 4895058896,
  5053055272, 5210331822, 5366888566, 5522725525, 5677842723, 5832240185, 5985917937, 6138876005, 6291114418, 6442633205,
  6593432397, 6743512025, 6892872122, 7041512722, 7189433859, 7336635568, 7483117886, 7628880849, 7773924495, 7918248861,
  8061853987, 8204739911, 8346906673, 8488354313, 8629082870, 8769092384, 8908382895, 9046954443, 9184807068, 9321940809,
  9458355704, 9594051793, 9729029113, 9863287701, 9996827593, 10129648825, 10261751431, 10393135443, 10523800893, 10653747811,
  10782976226, 10911486164, 11039277649, 11166350704, 11292705349, 11418341602, 11543259478, 11667458989, 11790940144, 11913702949,
  12035747407, 12157073517, 12277681274, 12397570669, 12516741688, 12635194314, 12752928524, 12869944290, 12986241580, 13101820354,
  13216680568, 13330822170, 13444245103, 13556949302, 13668934695, 13780201202, 13890748735, 14000577196, 14109686479, 14218076469,
  14325747039, 14432698052, 14538929358, 14644440797, 14749232194, 14853303360, 14956654091, 15059284167, 15161193350, 15262381419,
  15362848172, 15462593425, 15561617010, 15659918773, 15757498578, 15854356310, 15950491863, 16045905146, 16140596083, 16234564611,
  16327810683, 16420334263, 16512135328, 16603213869, 16693569888, 16783203399, 16872114426, 16960303006, 17047769185, 17134513020,
  17220534578, 17305833934, 17390411173, 17474266389, 17557399684, 17639811168, 17721500959, 17802469181, 17882715966, 17962241452,
  18041045784, 18119129112, 18196491593, 18273133387, 18349054660, 18424255582, 18498736327, 18572497073, 18645538002, 18717859304,
  18789461180, 18860343834, 18930507471, 18999952296, 19068678514, 19136686333, 19203975958, 19270547595, 19336401453, 19401537739,
  19465956660, 19529658420, 19592643219, 19654911255, 19716462722, 19777297812, 19837416712, 19896819606, 19955506671, 20013478081,
  20070734004, 20127274601, 20183100030, 20238210440, 20292605977, 20346286780, 20399252980, 20451504700, 20503042053, 20553865144,
  20603974067, 20653368908, 20702049741, 20750016629, 20797269623, 20843808763, 20889634077, 20934745579, 20979143270, 21022827138,
  21065797157, 21108053285, 21149595463, 21190423618, 21230537658, 21269937474, 21308622939, 21346593907, 21383850212, 21420391669,
  21456218070, 21491329186, 21525724765, 21559404532, 21592368187, 21624615404, 21656145832, 21686959090, 21717054770, 21746432435,
  21775091616, 21803031814, 21830252494, 21856753087, 21882532987, 21907591549, 21931928089, 21955541879, 21978432149, 22000598081,
  22022038810, 22042753420, 22062740939, 22082000339, 22100530530, 22118330359, 22135398603, 22151733966, 22167335074, 22182200468,
  22196328596, 22209717808, 22222366342, 22234272317, 22245433715, 22255848368, 22265513931, 22274427849, 22282592245, 22290009288,
  22296681025, 22302609342, 22307796172, 22312243411, 22315953638, 22318928072, 22321168539, 22322676828, 22323454691, 22323503843,
  22322825961, 22321422685, 22319295618, 22316446280, 22312876199, 22308586865, 22303579730, 22297856209, 22291417679, 22284265431,
  22276400765, 22267824945, 22258539194, 22248544698, 22237842554, 22226433870, 22214319715, 22201501119, 22187979073, 22173754526,
  22158828390, 22143201534, 22126874736, 22109848785, 22092124429, 22073702377, 22054583294, 22034767803, 22014257162, 21993053144,
  21971156113, 21948566506, 21925284598, 21901310622, 21876644883, 21851287522, 21825238634, 21798498999, 21771068613, 21742947424,
  21714135333, 21684632190, 21654437798, 21623551910, 21591974358, 21559704792, 21526742809, 21493087952, 21458739849, 21423697935,
  21387961587, 21351530270, 21314403247, 21276580164, 21238060309, 21198842759, 21158926529, 21118310569, 21076993765, 21034975096,
  20992253313, 20948827095, 20904695052, 20859855721, 20814307736, 20768049481, 20721079260, 20673395298, 20624995999, 20575879556,
  20526043674, 20475486385, 20424205535, 20372198700, 20319463674, 20265997804, 20211798731, 20156863542, 20101189509, 20044773703,
  19987613058, 19929704410, 19871044431, 19811629624, 19751456373, 19690520908, 19628819299, 19566347464, 19503101105, 19439075924,
  19374267233, 19308670133, 19242279505, 19175089995, 19107095996, 19038291639, 18968670764, 18898226909, 18826953283, 18754842828,
  18681887988, 18608080788, 18533412801, 18457875098, 18381458198, 18304152013, 18225945775, 18146827986, 18066786228, 17985807094,
  17903876035, 17820977153, 17737092962, 17652204021, 17566288486, 17479321446, 17391273205, 17302749315, 17213757699, 17124284978,
  17034312168, 16943847210, 16852887223, 16761522903, 16669579949, 16577138648, 16484195987, 16390748914, 16296794334, 16202329108,
  16107350055, 16011853948, 15915831612, 15819285635, 15722212649, 15624609236, 15526471929, 15427797209, 15328575313, 15228808814,
  15128494031, 15027627238, 14926204627, 14824215875, 14721663543, 14618543666, 14514852188, 14410585001, 14305737930, 14200306731,
  14094287089, 13987667689, 13880451004, 13772632496, 13664207546, 13555171455, 13445519440, 13335334408, 13224684737, 13113389089,
  13001457076, 12888868419, 12775617618, 12661714460, 12547137857, 12431882015, 12316036051, 12199498773, 12082264000, 11964325456,
  11845676704, 11726311187, 11606222229, 11485420127, 11363880718, 11241596881, 11118561300, 10994784530, 10870240891, 10744922592,
  10618840342, 10491967203, 10364352368, 10235948978, 10106728777, 9976682760, 9845801649, 9714075948, 9581516767, 9448093195,
  9313794951, 9178611493, 9042531942, 8905567608, 8767684478, 8628870696, 8489114073, 8348436350, 8206808378, 8064164774,
  7920546087, 7775925843, 7630266928, 7483595201, 7335850502, 7187068255, 7037174065, 6886189133, 6734084667, 6580839844,
  6426438755, 6270857126, 6114069479, 5956056918, 5796795808, 5636261649, 5474430717, 5311270701, 5146777565, 4980895978,
  4813594111, 4644838406, 4474593129, 4302820085, 4129479494, 3954527802, 3777919582, 3599605497, 3419544099, 3237663526,
  3053901978, 2868192427, 2680461352, 2490628063, 2298604134, 2104291004, 1907583113, 1708349366, 1506448799, 1301719308,
  1093971308, 882982279, 668480559, 450134371, 227523248, 0]

private def eVec130 : List Nat :=
[0, 9477635, 18920735, 28329018, 37702203, 47040013, 56342172, 65608408, 74838450, 84032033,
  93188890, 102308761, 111391385, 120436506, 129443870, 138413226, 147344324, 156236919, 165090768, 173905629,
  182681264, 191417438, 200113918, 208770474, 217386878, 225962906, 234498334, 242992943, 251446517, 259858841,
  268229703, 276558894, 284846208, 293091440, 301294390, 309454859, 317572650, 325647570, 333679428, 341668036,
  349613209, 357514762, 365372516, 373186293, 380955916, 388681213, 396362013, 403998149, 411589456, 419135769,
  426636930, 434092780, 441503163, 448867928, 456186922, 463459999, 470687013, 477867821, 485002282, 492090258,
  499131613, 506126213, 513073928, 519974629, 526828190, 533634486, 540393397, 547104803, 553768586, 560384633,
  566952831, 573473071, 579945243, 586369244, 592744969, 599072319, 605351193, 611581497, 617763134, 623896015,
  629980047, 636015145, 642001222, 647938194, 653825982, 659664505, 665453687, 671193452, 676883729, 682524446,
  688115534, 693656928, 699148562, 704590373, 709982303, 715324291, 720616282, 725858221, 731050055, 736191733,
  741283208, 746324432, 751315361, 756255951, 761146161, 765985953, 770775288, 775514132, 780202451, 784840215,
  789427397, 793963973, 798449924, 802885233, 807269888, 811603876, 815887193, 820119833, 824301796, 828433084,
  832513702, 836543658, 840522963, 844451631, 848329679, 852157125, 855933991, 859660303, 863336088, 866961374,
  870536196, 874060587, 877534584, 880958228, 884331561, 887654626, 890927471, 894150145, 897322698, 900445185,
  903517660, 906540181, 909512808, 912435603, 915308629, 918131952, 920905639, 923629761, 926304388, 928929594,
  931505454, 934032044, 936509443, 938937732, 941316992, 943647307, 945928762, 948161443, 950345440, 952480841,
  954567739, 956606226, 958596396, 960538345, 962432170, 964277970, 966075844, 967825894, 969528221, 971182929,
  972790123, 974349910, 975862396, 977327689, 978745900, 980117138, 981441516, 982719146, 983950143, 985134620,
  986272693, 987364480, 988410099, 989409667, 990363304, 991271131, 992133269, 992949841, 993720968, 994446776,
  995127388, 995762930, 996353528, 996899309, 997400400, 997856929, 998269026, 998636820, 998960440, 999240019,
  999475686, 999667575, 999815817, 999920546, 999981896, 1000000000, 999974993, 999907011, 999796188, 999642662,
  999446568, 999208043, 998927225, 998604252, 998239261, 997832392, 997383782, 996893571, 996361899, 995788906,
  995174731, 994519516, 993823400, 993086524, 992309031, 991491061, 990632756, 989734259, 988795710, 987817253,
  986799029, 985741182, 984643854, 983507189, 982331329, 981116417, 979862597, 978570013, 977238962, 975869740,
  974462642, 973017958, 971535977, 970016987, 968461271, 966869114, 965240794, 963576591, 961876779, 960141633,
  958371426, 956566426, 954726901, 952853116, 950945336, 949003822, 947028833, 945020627, 942979459, 940905583,
  938799250, 936660711, 934490212, 932288000, 930054319, 927789410, 925493514, 923166870, 920809713, 918422279,
  916004800, 913557508, 911080632, 908574399, 906039035, 903474765, 900881810, 898260392, 895610729, 892933039,
  890227536, 887494436, 884733950, 881946290, 879131663, 876290278, 873422340, 870528054, 867607622, 864661246,
  861689124, 858691456, 855668437, 852620262, 849547126, 846449220, 843326734, 840179858, 837008779, 833813684,
  830594756, 827352181, 824086139, 820796810, 817484375, 814149011, 810790894, 807410199, 804007099, 800581769,
  797134377, 793665094, 790174089, 786661528, 783127577, 779572401, 775996164, 772399026, 768781149, 765142692,
  761483814, 757804672, 754105422, 750386217, 746647213, 742888561, 739110412, 735312916, 731496222, 727660478,
  723805830, 719932424, 716040404, 712129913, 708201093, 704254086, 700289030, 696306066, 692305330, 688286960,
  684251091, 680197857, 676127393, 672039831, 667935302, 663813937, 659675865, 655521215, 651350114, 647162689,
  642959066, 638739369, 634503722, 630252247, 625985066, 621702300, 617404070, 613090493, 608761688, 604417772,
  600058861, 595685071, 591296516, 586893309, 582475564, 578043393, 573596906, 569150419, 564703932, 560257445,
  555810958, 551364471, 546917984, 542471497, 538025010, 533578523, 529132036, 524685549, 520239062, 515792575,
  511346088, 506899601, 502453114, 498006627, 493560140, 489113653, 484667166, 480220679, 475774192, 471327705,
  466881218, 462434731, 457988244, 453541757, 449095270, 444648783, 440202296, 435755809, 431309322, 426862835,
  422416348, 417969861, 413523374, 409076887, 404630400, 400183913, 395737426, 391290939, 386844452, 382397965,
  377951478, 373504991, 369058504, 364612016, 360165528, 355719040, 351272552, 346826064, 342379576, 337933088,
  333486600, 329040112, 324593624, 320147136, 315700648, 311254160, 306807672, 302361184, 297914696, 293468208,
  289021720, 284575232, 280128744, 275682256, 271235768, 266789280, 262342792, 257896304, 253449816, 249003328,
  244556840, 240110352, 235663864, 231217376, 226770888, 222324400, 217877912, 213431424, 208984936, 204538448,
  200091960, 195645472, 191198984, 186752496, 182306008, 177859520, 173413032, 168966544, 164520056, 160073568,
  155627080, 151180592, 146734104, 142287616, 137841128, 133394640, 128948152, 124501664, 120055176, 115608688,
  111162200, 106715712, 102269224, 97822736, 93376248, 88929760, 84483272, 80036784, 75590296, 71143808,
  66697320, 62250832, 57804344, 53357856, 48911368, 44464880, 40018392, 35571904, 31125416, 26678928,
  22232440, 17785952, 13339464, 8892976, 4446488, 0]

private def u130 : List Nat :=
[0, 178873729, 357027654, 534461759, 711176026, 887170439, 1062444984, 1236999646, 1410834412, 1583949271,
  1756344211, 1928019224, 2098974301, 2269209435, 2438724620, 2607519852, 2775595127, 2942950444, 3109585803, 3275501205,
  3440696652, 3605172149, 3768927701, 3931963315, 4094279000, 4255874766, 4416750625, 4576906590, 4736342675, 4895058897,
  5053055273, 5210331823, 5366888567, 5522725526, 5677842724, 5832240186, 5985917938, 6138876006, 6291114419, 6442633206,
  6593432398, 6743512026, 6892872123, 7041512723, 7189433860, 7336635569, 7483117887, 7628880850, 7773924496, 7918248862,
  8061853988, 8204739912, 8346906674, 8488354314, 8629082871, 8769092385, 8908382896, 9046954444, 9184807069, 9321940810,
  9458355705, 9594051794, 9729029114, 9863287702, 9996827594, 10129648826, 10261751432, 10393135444, 10523800894, 10653747812,
  10782976227, 10911486165, 11039277650, 11166350705, 11292705350, 11418341603, 11543259479, 11667458990, 11790940145, 11913702950,
  12035747408, 12157073518, 12277681275, 12397570670, 12516741689, 12635194315, 12752928525, 12869944291, 12986241581, 13101820355,
  13216680569, 13330822171, 13444245104, 13556949303, 13668934696, 13780201203, 13890748736, 14000577197, 14109686480, 14218076470,
  14325747040, 14432698053, 14538929359, 14644440798, 14749232195, 14853303361, 14956654092, 15059284168, 15161193351, 15262381420,
  15362848173, 15462593426, 15561617011, 15659918774, 15757498579, 15854356311, 15950491864, 16045905147, 16140596084, 16234564612,
  16327810684, 16420334264, 16512135329, 16603213870, 16693569889, 16783203400, 16872114427, 16960303007, 17047769186, 17134513021,
  17220534579, 17305833935, 17390411174, 17474266390, 17557399685, 17639811169, 17721500960, 17802469182, 17882715967, 17962241453,
  18041045785, 18119129113, 18196491594, 18273133388, 18349054661, 18424255583, 18498736328, 18572497074, 18645538003, 18717859305,
  18789461181, 18860343835, 18930507472, 18999952297, 19068678515, 19136686334, 19203975959, 19270547596, 19336401454, 19401537740,
  19465956661, 19529658421, 19592643220, 19654911256, 19716462723, 19777297813, 19837416713, 19896819607, 19955506672, 20013478082,
  20070734005, 20127274602, 20183100031, 20238210441, 20292605978, 20346286781, 20399252981, 20451504701, 20503042054, 20553865145,
  20603974068, 20653368909, 20702049742, 20750016630, 20797269624, 20843808764, 20889634078, 20934745580, 20979143271, 21022827139,
  21065797158, 21108053286, 21149595464, 21190423619, 21230537659, 21269937475, 21308622940, 21346593908, 21383850213, 21420391670,
  21456218071, 21491329187, 21525724766, 21559404533, 21592368188, 21624615405, 21656145833, 21686959091, 21717054771, 21746432436,
  21775091617, 21803031815, 21830252495, 21856753088, 21882532988, 21907591550, 21931928090, 21955541880, 21978432150, 22000598082,
  22022038811, 22042753421, 22062740940, 22082000340, 22100530531, 22118330360, 22135398604, 22151733967, 22167335075, 22182200469,
  22196328597, 22209717809, 22222366343, 22234272318, 22245433716, 22255848369, 22265513932, 22274427850, 22282592246, 22290009289,
  22296681026, 22302609343, 22307796173, 22312243412, 22315953639, 22318928073, 22321168540, 22322676829, 22323454692, 22323503844,
  22322825962, 22321422686, 22319295619, 22316446281, 22312876200, 22308586866, 22303579731, 22297856210, 22291417680, 22284265432,
  22276400766, 22267824946, 22258539195, 22248544699, 22237842555, 22226433871, 22214319716, 22201501120, 22187979074, 22173754527,
  22158828391, 22143201535, 22126874737, 22109848786, 22092124430, 22073702378, 22054583295, 22034767804, 22014257163, 21993053145,
  21971156114, 21948566507, 21925284599, 21901310623, 21876644884, 21851287523, 21825238635, 21798499000, 21771068614, 21742947425,
  21714135334, 21684632191, 21654437799, 21623551911, 21591974359, 21559704793, 21526742810, 21493087953, 21458739850, 21423697936,
  21387961588, 21351530271, 21314403248, 21276580165, 21238060310, 21198842760, 21158926530, 21118310570, 21076993766, 21034975097,
  20992253314, 20948827096, 20904695053, 20859855722, 20814307737, 20768049482, 20721079261, 20673395299, 20624996000, 20575879557,
  20526043675, 20475486386, 20424205536, 20372198701, 20319463675, 20265997805, 20211798732, 20156863543, 20101189510, 20044773704,
  19987613059, 19929704411, 19871044432, 19811629625, 19751456374, 19690520909, 19628819300, 19566347465, 19503101106, 19439075925,
  19374267234, 19308670134, 19242279506, 19175089996, 19107095997, 19038291640, 18968670765, 18898226910, 18826953284, 18754842829,
  18681887989, 18608080789, 18533412802, 18457875099, 18381458199, 18304152014, 18225945776, 18146827987, 18066786229, 17985807095,
  17903876036, 17820977154, 17737092963, 17652204022, 17566288487, 17479321447, 17391273206, 17302749316, 17213757700, 17124284979,
  17034312169, 16943847211, 16852887224, 16761522904, 16669579950, 16577138649, 16484195988, 16390748915, 16296794335, 16202329109,
  16107350056, 16011853949, 15915831613, 15819285636, 15722212650, 15624609237, 15526471930, 15427797210, 15328575314, 15228808815,
  15128494032, 15027627239, 14926204628, 14824215876, 14721663544, 14618543667, 14514852189, 14410585002, 14305737931, 14200306732,
  14094287090, 13987667690, 13880451005, 13772632497, 13664207547, 13555171456, 13445519441, 13335334409, 13224684738, 13113389090,
  13001457077, 12888868420, 12775617619, 12661714461, 12547137858, 12431882016, 12316036052, 12199498774, 12082264001, 11964325457,
  11845676705, 11726311188, 11606222230, 11485420128, 11363880719, 11241596882, 11118561301, 10994784531, 10870240892, 10744922593,
  10618840343, 10491967204, 10364352369, 10235948979, 10106728778, 9976682761, 9845801650, 9714075949, 9581516768, 9448093196,
  9313794952, 9178611494, 9042531943, 8905567609, 8767684479, 8628870697, 8489114074, 8348436351, 8206808379, 8064164775,
  7920546088, 7775925844, 7630266929, 7483595202, 7335850503, 7187068256, 7037174066, 6886189134, 6734084668, 6580839845,
  6426438756, 6270857127, 6114069480, 5956056919, 5796795809, 5636261650, 5474430718, 5311270702, 5146777566, 4980895979,
  4813594112, 4644838407, 4474593130, 4302820086, 4129479495, 3954527803, 3777919583, 3599605498, 3419544100, 3237663527,
  3053901979, 2868192428, 2680461353, 2490628064, 2298604135, 2104291005, 1907583114, 1708349367, 1506448800, 1301719309,
  1093971309, 882982280, 668480560, 450134372, 227523249, 0]

private def c171_out : List Nat :=
[0, 149728914, 298855048, 447378360, 595298814, 742616382, 889331041, 1035442775, 1180951574, 1325857432,
  1470160352, 1613860340, 1756957410, 1899451580, 2041342875, 2182631323, 2323316957, 2463399817, 2602879945, 2741757388,
  2880032198, 3017704430, 3154774144, 3291241404, 3427106277, 3562368834, 3697029150, 3831087302, 3964543372, 4097397445,
  4229649608, 4361299952, 4492348568, 4622795555, 4752641011, 4881885037, 5010527734, 5138569208, 5266009564, 5392848912,
  5519087361, 5644725023, 5769762011, 5894198440, 6018034424, 6141270080, 6263905526, 6385940879, 6507376259, 6628211784,
  6748447573, 6868083746, 6987120423, 7105557723, 7223395766, 7340634670, 7457274554, 7573315536, 7688757732, 7803601260,
  7917846234, 8031492768, 8144540975, 8256990965, 8368842849, 8480096733, 8590752724, 8700810929, 8810271458, 8919134418,
  9027399913, 9135068045, 9242138912, 9348612608, 9454489225, 9559768850, 9664451569, 9768537464, 9872026614, 9974919091,
  10077214964, 10178914296, 10280017146, 10380523567, 10480433608, 10579747311, 10678464713, 10776585845, 10874110732, 10971039394,
  11067371842, 11163108083, 11258248118, 11352791941, 11446739538, 11540090889, 11632845964, 11725004727, 11816567132, 11907533126,
  11997902647, 12087675623, 12176851973, 12265431607, 12353414426, 12440800319, 12527589165, 12613780833, 12699375183, 12784372061,
  12868771301, 12952572727, 13035776149, 13118381365, 13200388160, 13281796305, 13362605556, 13442815656, 13522426334, 13601437301,
  13679848255, 13757658875, 13834868826, 13911477753, 13987485284, 14062891028, 14137694575, 14211895494, 14285493336, 14358487629,
  14430877878, 14502663565, 14573844149, 14644419062, 14714387710, 14783749473, 14852503700, 14920649712, 14988186797, 15055114211,
  15121431175, 15187136873, 15252230451, 15316711012, 15380577617, 15443829280, 15506464966, 15568483586, 15629883994, 15690664980,
  15750825268, 15810363505, 15869278256, 15927567992, 15985231075, 16042265739, 16098673401, 16154455459, 16209613294, 16264148629,
  16318063335, 16371358720, 16424036075, 16476096647, 16527541690, 16578372439, 16628590113, 16678195911, 16727190988, 16775576507,
  16823353613, 16870523433, 16917087074, 16963045601, 17008400031, 17053151419, 17097300853, 17140849296, 17183797664, 17226146966,
  17267898163, 17309052226, 17349610247, 17389573103, 17428941623, 17467716647, 17505899053, 17543489642, 17580489196, 17616898480,
  17652718237, 17687949193, 17722592084, 17756647627, 17790116490, 17822999320, 17855296777, 17887009501, 17918138173, 17948683394,
  17978645649, 18008025468, 18036823359, 18065040359, 18092676479, 18119732200, 18146207982, 18172104264, 18197421466, 18222159985,
  18246320198, 18269902462, 18292907077, 18315334356, 18337184591, 18358458053, 18379154990, 18399275629, 18418820138, 18437788698,
  18456181469, 18473998588, 18491240168, 18507906262, 18523996937, 18539512237, 18554452181, 18568816764, 18582605958, 18595819708,
  18608457937, 18620520499, 18632007266, 18642918083, 18653252768, 18663011115, 18672192889, 18680798341, 18688828122, 18696281818,
  18703159074, 18709459418, 18715182348, 18720327423, 18724894081, 18728881729, 18732290299, 18735119131, 18737367534, 18739034783,
  18740120120, 18740622753, 18740541855, 18739876666, 18738626287, 18736789783, 18734366182, 18731354579, 18727753925, 18723563130,
  18718781174, 18713406885, 18707439386, 18700877531, 18693720014, 18685965486, 18677612550, 18668659762, 18659105752, 18648948976,
  18638187839, 18626820695, 18614845842, 18602261656, 18589066322, 18575257966, 18560834655, 18545794593, 18530135825, 18513856024,
  18496953114, 18479424877, 18461268889, 18442482893, 18423064293, 18403010714, 18382319361, 18360987578, 18339012557, 18316391384,
  18293121069, 18269198497, 18244620423, 18219383509, 18193484298, 18166919211, 18139684550, 18111776449, 18083191042, 18053924161,
  18023971475, 17993328483, 17961990500, 17929952646, 17897209835, 17863756756, 17829587862, 17794697351, 17759079210, 17722727042,
  17685634123, 17647793377, 17609197337, 17569838107, 17529707319, 17488796074, 17447094907, 17404593639, 17361281321, 17317146118,
  17272175147, 17226354292, 17179667919, 17132098523, 17083626201, 17034227005, 16984441739, 16934268672, 16883706064, 16832813754,
  16781618988, 16730027345, 16678037022, 16625641930, 16572844494, 16519642855, 16466035133, 16412019427, 16357589430, 16302747593,
  16247491955, 16191820535, 16135731331, 16079217797, 16022273304, 15964904894, 15907119694, 15848897093, 15790230232, 15731135658,
  15671606480, 15611645237, 15551273618, 15490455848, 15429184783, 15367462915, 15305297671, 15242676846, 15179598010, 15116058695,
  15052056423, 14987588674, 14922658003, 14857261860, 14791392492, 14725047243, 14658228701, 14590934178, 14523171593, 14454927565,
  14386183106, 14316946156, 14247213830, 14177076822, 14106360828, 14035146131, 13963429716, 13891208528, 13818479468, 13745239395,
  13671485124, 13597213426, 13522415123, 13447092798, 13371243080, 13294862548, 13217947732, 13140495108, 13062494910, 12983949708,
  12904855816, 12825209505, 12745006962, 12664237862, 12582904760, 12501003687, 12418530584, 12335481338, 12251851769, 12167637629,
  12082834598, 11997431357, 11911430374, 11824827106, 11737616929, 11649795138, 11561356946, 11472385254, 11382948435, 11292865145,
  11202144990, 11110767685, 11018727725, 10926034890, 10832668086, 10738621512, 10643984280, 10548655189, 10452628052, 10355896586,
  10258454346, 10160294769, 10061411170, 9961813838, 9861478603, 9760398335, 9658565709, 9555991270, 9452649330, 9348532089,
  9243650246, 9137976853, 9031561092, 8924356094, 8816333592, 8707484570, 8597799738, 8487269587, 8375905215, 8263675698,
  8150570741, 8036579789, 7921691948, 7805918514, 7689225457, 7571600905, 7453032652, 7333542423, 7213101050, 7091643130,
  6969209192, 6845772743, 6721296646, 6595806738, 6469242835, 6341640336, 6212924819, 6083117458, 5952189432, 5820119888,
  5686892884, 5552484112, 5416868058, 5280025788, 5141933626, 5002567029, 4861902226, 4719906858, 4576576834, 4431856768,
  4285714769, 4138117213, 3989028294, 3838409740, 3686221685, 3532420483, 3376960604, 3219792598, 3060874892, 2900135482,
  2737512412, 2572938474, 2406339942, 2237635890, 2066737617, 1893546237, 1717955798, 1539834728, 1359041465, 1175413140,
  988759143, 798855522, 605428467, 408142618, 206570347, 0]

private def c172_m0 : List Nat :=
[0, 147897097, 295199912, 441908446, 588022707, 733542707, 878468463, 1022799998, 1166537340, 1309680522,
  1452229583, 1594184566, 1735545519, 1876312494, 2016485547, 2156064739, 2295050135, 2433441802, 2571239812, 2708444240,
  2845055166, 2981072671, 3116496841, 3251327764, 3385565532, 3519210238, 3652261980, 3784720858, 3916586974, 4047860433,
  4178541340, 4308629807, 4438125945, 4567029866, 4695341684, 4823061515, 4950189476, 5076725686, 5202670265, 5328023334,
  5452785014, 5576955429, 5700534702, 5823522957, 5945920318, 6067726911, 6188942860, 6309568290, 6429603327, 6549048095,
  6667902718, 6786167321, 6903842026, 7020926957, 7137422235, 7253327981, 7368644314, 7483371353, 7597509216, 7711058018,
  7824017872, 7936388891, 8048171184, 8159364860, 8269970025, 8379986785, 8489415249, 8598255524, 8706507713, 8814171916,
  8921248229, 9027736744, 9133637551, 9238950734, 9343676377, 9447814559, 9551365354, 9654328832, 9756705057, 9858494089,
  9959695983, 10060310787, 10160338545, 10259779295, 10358633068, 10456899891, 10554579784, 10651672759, 10748178823, 10844097977,
  10939430215, 11034175525, 11128333888, 11221905275, 11314889651, 11407286972, 11499097187, 11590320234, 11680956044, 11771004538,
  11860465628, 11949339215, 12037625193, 12125323443, 12212433836, 12298956234, 12384890488, 12470236436, 12554993904, 12639162708,
  12722742649, 12805733517, 12888135088, 12969947125, 13051169376, 13131801575, 13211843441, 13291294679, 13370154976, 13448424005,
  13526101420, 13603186859, 13679679941, 13755580266, 13830887416, 13905600953, 13979720418, 14053245331, 14126175189, 14198509467,
  14270247614, 14341389055, 14411933189, 14481879387, 14551226992, 14619975317, 14688123644, 14755671221, 14822617263, 14888960947,
  14954701413, 15019837759, 15084369040, 15148294265, 15211612395, 15274322336, 15336422938, 15397912988, 15458791208, 15519056243,
  15578706657, 15637740920, 15696157396, 15753954319, 15811133058, 15867694962, 15923641362, 15978973572, 16033693246, 16087802187,
  16141301638, 16194192825, 16246476931, 16298155147, 16349228645, 16399698579, 16449566087, 16498832263, 16547498208, 16595565007,
  16643033725, 16689905411, 16736181068, 16781861657, 16826948172, 16871441644, 16915342979, 16958653035, 17001372764, 17043503071,
  17085044871, 17125999200, 17166366879, 17206148684, 17245345400, 17283957851, 17321986785, 17359432931, 17396297001, 17432579688,
  17468281665, 17503403617, 17537946210, 17571910061, 17605295768, 17638103941, 17670335170, 17701990088, 17733069247, 17763573084,
  17793502082, 17822856702, 17851637931, 17879845736, 17907480552, 17934542793, 17961032853, 17986951106, 18012297906, 18037073586,
  18061278457, 18084912777, 18107976816, 18130470824, 18152395028, 18173749635, 18194534830, 18214750740, 18234397506, 18253475247,
  18271984060, 18289924018, 18307295135, 18324097439, 18340330934, 18355995602, 18371091401, 18385618263, 18399576098, 18412964791,
  18425784161, 18438034042, 18449714244, 18460824551, 18471364720, 18481334482, 18490734051, 18499564039, 18507823998, 18515513540,
  18522632160, 18529179325, 18535154562, 18540557278, 18545386849, 18549643173, 18553325561, 18556433291, 18558965609, 18560921728,
  18562300827, 18563102052, 18563324613, 18562967584, 18562030004, 18560510873, 18558409260, 18555724089, 18552454245, 18548598682,
  18544156204, 18539125906, 18533506618, 18527297011, 18520495712, 18513101301, 18505112312, 18496527352, 18487344856, 18477563208,
  18467180741, 18456195733, 18444606538, 18432411323, 18419608195, 18406195202, 18392170530, 18377532205, 18362277884, 18346405474,
  18329912741, 18312797246, 18295056716, 18276688540, 18257690329, 18238059276, 18217792711, 18196887814, 18175341660, 18153151247,
  18130313450, 18106825014, 18082682593, 18057882722, 18032421814, 18006296164, 17979501902, 17952035155, 17923891751, 17895067357,
  17865557470, 17835357405, 17804462281, 17772867014, 17740566296, 17707554585, 17673826083, 17639374786, 17604194304, 17568277925,
  17531618586, 17494208835, 17456040793, 17417106113, 17377395919, 17336900772, 17295610523, 17253514258, 17210600181, 17166855455,
  17122266017, 17076816293, 17030488849, 16983263867, 16935117507, 16886586783, 16837669989, 16788365394, 16738671258, 16688647420,
  16638321126, 16587597955, 16536476104, 16484949484, 16433020520, 16380687353, 16327948103, 16274800869, 16221239344, 16167265979,
  16112878813, 16058075865, 16002855133, 15947210071, 15891134050, 15834634112, 15777717384, 15720363255, 15662564866, 15604338764,
  15545678058, 15486585287, 15427082140, 15367132842, 15306730249, 15245876853, 15184580081, 15122827728, 15060617364, 14997946521,
  14934812721, 14871213444, 14807151245, 14742623574, 14677622678, 14612145901, 14546195831, 14479769780, 14412875667, 14345500111,
  14277624124, 14209255646, 14140391792, 14071123256, 14001275734, 13930929509, 13860081566, 13788728850, 13716868262, 13644496661,
  13571610862, 13498207636, 13424277804, 13349823951, 13274842705, 13199330645, 13123284301, 13046700149, 12969568423, 12891891693,
  12813666273, 12734888434, 12655554363, 12575653735, 12495189105, 12414156504, 12332551872, 12250371097, 12167610000, 12084264332,
  12000329773, 11915795004, 11830662493, 11744927697, 11658585992, 11571632673, 11484062953, 11395959733, 11307391386, 11218176568,
  11128324885, 11037816052, 10946644563, 10854820200, 10762321867, 10669143765, 10575375004, 10480914385, 10385755720, 10289892726,
  10193318958, 10096027853, 9998012726, 9899283866, 9799817103, 9699605306, 9598641151, 9496935184, 9394461716, 9291212947,
  9187199576, 9082394655, 8976847366, 8870510840, 8763356810, 8655376259, 8546559899, 8436898220, 8326402320, 8215041275,
  8102804790, 7989682310, 7875662941, 7760757979, 7644933394, 7528177314, 7410477533, 7291855776, 7172282874, 7051693426,
  6930127960, 6807559983, 6683952358, 6559330922, 6433635491, 6306901464, 6179054419, 6050115530, 5920055976, 5788854904,
  5656496371, 5522956070, 5388208488, 5252234689, 5115010998, 4976512873, 4836716542, 4695589645, 4553128093, 4409276499,
  4264002972, 4117273888, 3969053441, 3819303359, 3667983776, 3515051045, 3360459638, 3204160104, 3046110870, 2886239932,
  2724485334, 2560779868, 2395049808, 2227214228, 2057184427, 1884861518, 1710139551, 1532886953, 1352962162, 1170202309,
  984416784, 795381635, 602823052, 406405675, 205701876, 0]

private def c172_out : List Nat :=
[0, 147896725, 295199170, 441907337, 588021232, 733540868, 878466262, 1022797437, 1166534421, 1309677246,
  1452225952, 1594180582, 1735541184, 1876307810, 2016480516, 2156059363, 2295044415, 2433435741, 2571233412, 2708437503,
  2845048093, 2981065265, 3116489104, 3251319698, 3385557138, 3519201519, 3652252938, 3784711495, 3916577292, 4047850433,
  4178531025, 4308619179, 4438115005, 4567018616, 4695330126, 4823049651, 4950177308, 5076713216, 5202657495, 5328010266,
  5452771651, 5576941773, 5700520755, 5823508721, 5945905795, 6067712103, 6188927769, 6309552918, 6429587676, 6549032167,
  6667886515, 6786150845, 6903825280, 7020909942, 7137404953, 7253310434, 7368626505, 7483353284, 7597490888, 7711039433,
  7823999033, 7936369799, 8048151842, 8159345270, 8269950189, 8379966705, 8489394927, 8598234962, 8706486913, 8814150880,
  8921226959, 9027715243, 9133615821, 9238928777, 9343654195, 9447792154, 9551342728, 9654305987, 9756681996, 9858470814,
  9959672495, 10060287088, 10160314638, 10259755182, 10358608751, 10456875372, 10554555064, 10651647841, 10748153709, 10844072669,
  10939404715, 11034149835, 11128308010, 11221879212, 11314863405, 11407260545, 11499070580, 11590293450, 11680929085, 11770977406,
  11860438324, 11949311742, 12037597553, 12125295638, 12212405868, 12298928105, 12384862200, 12470207991, 12554965305, 12639133956,
  12722713746, 12805704465, 12888105889, 12969917781, 13051139889, 13131771947, 13211813675, 13291264776, 13370124939, 13448393835,
  13526071120, 13603156430, 13679649385, 13755549586, 13830856614, 13905570030, 13979689376, 14053214172, 14126143916, 14198478081,
  14270216118, 14341357451, 14411901479, 14481847573, 14551195076, 14619943300, 14688091528, 14755639008, 14822584955, 14888928546,
  14954668921, 15019805178, 15084336372, 15148261513, 15211579560, 15274289420, 15336389942, 15397879915, 15458758059, 15519023021,
  15578673363, 15637707556, 15696123964, 15753920822, 15811099497, 15867661339, 15923607679, 15978939831, 16033659449, 16087768336,
  16141267735, 16194158872, 16246442929, 16298121098, 16349194550, 16399664441, 16449531908, 16498798044, 16547463951, 16595530713,
  16642999396, 16689871049, 16736146675, 16781827234, 16826913721, 16871407167, 16915308477, 16958618510, 17001338218, 17043468506,
  17085010288, 17125964601, 17166332266, 17206114058, 17245310762, 17283923203, 17321952128, 17359398268, 17396262333, 17432545016,
  17468246991, 17503368942, 17537911536, 17571875389, 17605261100, 17638069278, 17670300514, 17701955440, 17733034608, 17763538457,
  17793467467, 17822822101, 17851603345, 17879811167, 17907446001, 17934508262, 17960998344, 17986916620, 18012263444, 18037039149,
  18061244047, 18084878395, 18107942464, 18130436503, 18152360740, 18173715381, 18194500611, 18214716557, 18234363361, 18253441141,
  18271949994, 18289889993, 18307261152, 18324063500, 18340297040, 18355961755, 18371057601, 18385584513, 18399542399, 18412931143,
  18425750565, 18438000500, 18449680757, 18460791120, 18471331346, 18481301166, 18490700795, 18499530844, 18507790865, 18515480470,
  18522599155, 18529146386, 18535121690, 18540524474, 18545354114, 18549610508, 18553292967, 18556400769, 18558933160, 18560889353,
  18562268528, 18563069830, 18563292469, 18562935519, 18561998019, 18560478969, 18558377438, 18555692350, 18552422590, 18548567112,
  18544124720, 18539094510, 18533475310, 18527265792, 18520464583, 18513070263, 18505081367, 18496496500, 18487314098, 18477532545,
  18467150174, 18456165263, 18444576167, 18432381051, 18419578023, 18406165131, 18392140561, 18377502338, 18362248121, 18346375816,
  18329883188, 18312767799, 18295027376, 18276659308, 18257661206, 18238030263, 18217763809, 18196859024, 18175312982, 18153122682,
  18130285000, 18106796679, 18082654374, 18057854620, 18032393830, 18006268299, 17979474156, 17952007529, 17923864246, 17895039974,
  17865530210, 17835330268, 17804435268, 17772840126, 17740539534, 17707527949, 17673799575, 17639348406, 17604168053, 17568251804,
  17531592595, 17494182975, 17456015065, 17417080517, 17377370456, 17336875443, 17295585329, 17253489200, 17210575260, 17166830672,
  17122241372, 17076791786, 17030464481, 16983239639, 16935093420, 16886562836, 16837646183, 16788341729, 16738647734, 16688624037,
  16638297884, 16587574854, 16536453143, 16484926664, 16432997841, 16380664815, 16327925705, 16274778612, 16221217228, 16167244004,
  16112856979, 16058054172, 16002833580, 15947188659, 15891112779, 15834612982, 15777696395, 15720342407, 15662544159, 15604318198,
  15545657633, 15486565003, 15427061997, 15367112840, 15306710388, 15245857133, 15184560502, 15122808290, 15060598067, 14997927365,
  14934793706, 14871194570, 14807132512, 14742604982, 14677604227, 14612127591, 14546177662, 14479751751, 14412857779, 14345482363,
  14277606517, 14209238179, 14140374466, 14071106070, 14001258688, 13930912604, 13860064802, 13788712227, 13716851780, 13644480320,
  13571594662, 13498191577, 13424261886, 13349808174, 13274827069, 13199315150, 13123268946, 13046684935, 12969553350, 12891876761,
  12813651482, 12734873783, 12655539853, 12575639366, 12495174876, 12414142416, 12332537925, 12250357291, 12167596335, 12084250808,
  12000316390, 11915781762, 11830649392, 11744914737, 11658573173, 11571619995, 11484050416, 11395947337, 11307379131, 11218164453,
  11128312911, 11037804219, 10946632871, 10854808648, 10762310456, 10669132495, 10575363875, 10480903397, 10385744873, 10289882020,
  10193308393, 10096017429, 9998002443, 9899273724, 9799807102, 9699595446, 9598631432, 9496925606, 9394452279, 9291203651,
  9187190421, 9082385640, 8976838492, 8870502107, 8763348218, 8655367808, 8546551588, 8436890050, 8326394291, 8215033387,
  8102797043, 7989674704, 7875655476, 7760750654, 7644926210, 7528170271, 7410470631, 7291849015, 7172276254, 7051686947,
  6930121622, 6807553786, 6683946302, 6559325007, 6433629717, 6306895831, 6179048927, 6050110179, 5920050766, 5788849834,
  5656491442, 5522951282, 5388203841, 5252230183, 5115006633, 4976508649, 4836712459, 4695585703, 4553124292, 4409272838,
  4263999452, 4117270508, 3969050202, 3819300260, 3667980818, 3515048228, 3360456962, 3204157569, 3046108476, 2886237679,
  2724483222, 2560777897, 2395047978, 2227212539, 2057182879, 1884860111, 1710138284, 1532885827, 1352961177, 1170201464,
  984416080, 795381071, 602822629, 406405393, 205701735, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 495 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 365 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 91148304 91854880 1000000 tailC_130_1024 365 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 229454217351 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    229454217351 * 706576 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 495, (runPrimalTours 495 130 1024 80 (gsInitList180 495)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 495) (b := 130) (epsP := 1024) (s_sub_b := 365) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 91148304) (bp := 91854880) (p := 706576) (q := 1000000)
    (D := 1000000000) (A := 229454217351) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 495 171 44000 6 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 324) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 495 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 323) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 495 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 323) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 495 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 495 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 495 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 495 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 495 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 495 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 495 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 495 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 147896724 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 495 W14_D_FIN W14_EPS_172 (runCone 495 w14OuterCone c172_out) = 147896724 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 147896724 D24 (820785 * 820785) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 495 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 495 495 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 495 495 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 495, (gsSchedUQ24_180 495 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 495 w14OuterStages = (runPrimalTours 495 172 W14_EPS_172 23 (runPrimalTours 495 171 W14_EPS_172 6 (runPrimalTours 495 130 W14_EPS_PRE 80 (gsInitList180 495)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 495 w14OuterStages = (runPrimalTours 495 172 44000 23 (runPrimalTours 495 171 44000 6 (runPrimalTours 495 130 1024 80 (gsInitList180 495)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 495, (runPrimalTours 495 171 44000 6 (runPrimalTours 495 130 1024 80 (gsInitList180 495))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 495 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 495) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 495) (le_refl 495)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 495) (le_refl 495)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 147896724 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 495 W14_D_FIN W14_EPS_172
            (runCone 495 w14OuterCone (gsSchedUQ24_180 495 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 495 W14_D_FIN W14_EPS_172 (runCone 495 w14OuterCone c172_out) := hmono_n
      _ = 147896724 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((147896724 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((820785 * 820785 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
