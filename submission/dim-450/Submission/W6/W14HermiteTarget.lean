import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 450` Hermite Multiplier (`gamma = 553877 / 10000 = 55.387700`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x22` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `134699470` (`gamma_exact = 55.387671 <= 55.387700`).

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
def W14_GAMMA_NUM : Nat := 553877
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
[0, 1134123712, 2263195648, 3387215808, 4506184192, 5620100800, 6728965632, 7832778688, 8931539968, 10025249472,
  11113907200, 12197513152, 13276067328, 14349569728, 15418020352, 16481419200, 17539766272, 18593061568, 19641305088, 20684496832,
  21722636800, 22755724992, 23783761408, 24806746048, 25824678912, 26837560000, 27845389312, 28848166848, 29845892608, 30838566592,
  31826188800, 32808759232, 33786277888, 34758744768, 35726159872, 36688523200, 37645834752, 38598094528, 39545302528, 40487458752,
  41424563200, 42356615872, 43283616768, 44205565888, 45122463232, 46034308800, 46941102592, 47842844608, 48739534848, 49631173312,
  50517760000, 51399294912, 52275778048, 53147209408, 54013588992, 54874916800, 55731192832, 56582417088, 57428589568, 58269710272,
  59105779200, 59936796352, 60762761728, 61583675328, 62399537152, 63210347200, 64016105472, 64816811968, 65612466688, 66403069632,
  67188620800, 67969120192, 68744567808, 69514963648, 70280307712, 71040600000, 71795840512, 72546029248, 73291166208, 74031251392,
  74766284800, 75496266432, 76221196288, 76941074368, 77655900672, 78365675200, 79070397952, 79770068928, 80464688128, 81154255552,
  81838771200, 82518235072, 83192647168, 83862007488, 84526316032, 85185572800, 85839777792, 86488931008, 87133032448, 87772082112,
  88406080000, 89035026112, 89658920448, 90277763008, 90891553792, 91500292800, 92103980032, 92702615488, 93296199168, 93884731072,
  94468211200, 95046639552, 95620016128, 96188340928, 96751613952, 97309835200, 97863004672, 98411122368, 98954188288, 99492202432,
  100025164800, 100553075392, 101075934208, 101593741248, 102106496512, 102614200000, 103116851712, 103614451648, 104106999808, 104594496192,
  105076940800, 105554333632, 106026674688, 106493963968, 106956201472, 107413387200, 107865521152, 108312603328, 108754633728, 109191612352,
  109623539200, 110050414272, 110472237568, 110889009088, 111300728832, 111707396800, 112109012992, 112505577408, 112897090048, 113283550912,
  113664960000, 114041317312, 114412622848, 114778876608, 115140078592, 115496228800, 115847327232, 116193373888, 116534368768, 116870311872,
  117201203200, 117527042752, 117847830528, 118163566528, 118474250752, 118779883200, 119080463872, 119375992768, 119666469888, 119951895232,
  120232268800, 120507590592, 120777860608, 121043078848, 121303245312, 121558360000, 121808422912, 122053434048, 122293393408, 122528300992,
  122758156800, 122982960832, 123202713088, 123417413568, 123627062272, 123831659200, 124031204352, 124225697728, 124415139328, 124599529152,
  124778867200, 124953153472, 125122387968, 125286570688, 125445701632, 125599780800, 125748808192, 125892783808, 126031707648, 126165579712,
  126294400000, 126418168512, 126536885248, 126650550208, 126759163392, 126862724800, 126961234432, 127054692288, 127143098368, 127226452672,
  127304755200, 127378005952, 127446204928, 127509352128, 127567447552, 127620491200, 127668483072, 127711423168, 127749311488, 127782148032,
  127809932800, 127832665792, 127850347008, 127862976448, 127870554112, 127873080000, 127870554112, 127862976448, 127850347008, 127832665792,
  127809932800, 127782148032, 127749311488, 127711423168, 127668483072, 127620491200, 127567447552, 127509352128, 127446204928, 127378005952,
  127304755200, 127226452672, 127143098368, 127054692288, 126961234432, 126862724800, 126759163392, 126650550208, 126536885248, 126418168512,
  126294400000, 126165579712, 126031707648, 125892783808, 125748808192, 125599780800, 125445701632, 125286570688, 125122387968, 124953153472,
  124778867200, 124599529152, 124415139328, 124225697728, 124031204352, 123831659200, 123627062272, 123417413568, 123202713088, 122982960832,
  122758156800, 122528300992, 122293393408, 122053434048, 121808422912, 121558360000, 121303245312, 121043078848, 120777860608, 120507590592,
  120232268800, 119951895232, 119666469888, 119375992768, 119080463872, 118779883200, 118474250752, 118163566528, 117847830528, 117527042752,
  117201203200, 116870311872, 116534368768, 116193373888, 115847327232, 115496228800, 115140078592, 114778876608, 114412622848, 114041317312,
  113664960000, 113283550912, 112897090048, 112505577408, 112109012992, 111707396800, 111300728832, 110889009088, 110472237568, 110050414272,
  109623539200, 109191612352, 108754633728, 108312603328, 107865521152, 107413387200, 106956201472, 106493963968, 106026674688, 105554333632,
  105076940800, 104594496192, 104106999808, 103614451648, 103116851712, 102614200000, 102106496512, 101593741248, 101075934208, 100553075392,
  100025164800, 99492202432, 98954188288, 98411122368, 97863004672, 97309835200, 96751613952, 96188340928, 95620016128, 95046639552,
  94468211200, 93884731072, 93296199168, 92702615488, 92103980032, 91500292800, 90891553792, 90277763008, 89658920448, 89035026112,
  88406080000, 87772082112, 87133032448, 86488931008, 85839777792, 85185572800, 84526316032, 83862007488, 83192647168, 82518235072,
  81838771200, 81154255552, 80464688128, 79770068928, 79070397952, 78365675200, 77655900672, 76941074368, 76221196288, 75496266432,
  74766284800, 74031251392, 73291166208, 72546029248, 71795840512, 71040600000, 70280307712, 69514963648, 68744567808, 67969120192,
  67188620800, 66403069632, 65612466688, 64816811968, 64016105472, 63210347200, 62399537152, 61583675328, 60762761728, 59936796352,
  59105779200, 58269710272, 57428589568, 56582417088, 55731192832, 54874916800, 54013588992, 53147209408, 52275778048, 51399294912,
  50517760000, 49631173312, 48739534848, 47842844608, 46941102592, 46034308800, 45122463232, 44205565888, 43283616768, 42356615872,
  41424563200, 40487458752, 39545302528, 38598094528, 37645834752, 36688523200, 35726159872, 34758744768, 33786277888, 32808759232,
  31826188800, 30838566592, 29845892608, 28848166848, 27845389312, 26837560000, 25824678912, 24806746048, 23783761408, 22755724992,
  21722636800, 20684496832, 19641305088, 18593061568, 17539766272, 16481419200, 15418020352, 14349569728, 13276067328, 12197513152,
  11113907200, 10025249472, 8931539968, 7832778688, 6728965632, 5620100800, 4506184192, 3387215808, 2263195648, 1134123712,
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
[0, 162785952, 324852549, 486199829, 646827830, 806736590, 965926149, 1124396546, 1282147820, 1439180011,
  1595493160, 1751087306, 1905962489, 2060118748, 2213556123, 2366274653, 2518274376, 2669555330, 2820117552, 2969961079,
  3119085945, 3267492185, 3415179832, 3562148917, 3708399470, 3853931519, 3998745091, 4142840211, 4286216901, 4428875181,
  4570815069, 4712036580, 4852539726, 4992324516, 5131390956, 5269739049, 5407368793, 5544280184, 5680473213, 5815947867,
  5950704127, 6084741972, 6218061373, 6350662297, 6482544706, 6613708554, 6744153791, 6873880359, 7002888193, 7131177221,
  7258747363, 7385598530, 7511730626, 7637143544, 7761837168, 7885811372, 8009066019, 8131600960, 8253416033, 8374511064,
  8494885865, 8614540231, 8733473942, 8851686759, 8969178463, 9085948851, 9201997739, 9317324958, 9431930356, 9545813796,
  9658975162, 9771414349, 9883131266, 9994125837, 10104398000, 10213947706, 10322774920, 10430879620, 10538261796, 10644921450,
  10750858595, 10856073257, 10960565471, 11064335285, 11167382755, 11269707947, 11371310937, 11472191811, 11572350662, 11671787592,
  11770502711, 11868496136, 11965767992, 12062318411, 12158147532, 12253255498, 12347642461, 12441308576, 12534254005, 12626478912,
  12717983468, 12808767848, 12898832229, 12988176793, 13076801729, 13164707240, 13251893528, 13338360799, 13424109258, 13509139111,
  13593450564, 13677043824, 13759919095, 13842076587, 13923516508, 14004239064, 14084244458, 14163532891, 14242104561, 14319959663,
  14397098388, 14473520923, 14549227451, 14624218150, 14698493194, 14772052751, 14844896983, 14917026046, 14988440091, 15059139262,
  15129123700, 15198393535, 15266948890, 15334789878, 15401916603, 15468329161, 15534027637, 15599012104, 15663282626, 15726839254,
  15789682029, 15851810977, 15913226114, 15973927439, 16033914941, 16093188595, 16151748357, 16209594170, 16266725960, 16323143634,
  16378847085, 16433836184, 16488110787, 16541670727, 16594515818, 16646645853, 16698060603, 16748759817, 16798743219, 16848010509,
  16896561361, 16944395423, 16991512316, 17037911631, 17083592930, 17128555746, 17172799578, 17216323893, 17259128121, 17301211655,
  17342573852, 17383214026, 17423131451, 17462325356, 17500794923, 17538539287, 17575557531, 17611848684, 17647411718, 17682245544,
  17716349007, 17749720886, 17782359884, 17814264627, 17845433656, 17875865419, 17905558265, 17934510434, 17962720043, 17990185076,
  18016903363, 18042872560, 18068090113, 18092558144, 18116278821, 18139254192, 18161486144, 18182976609, 18203727483, 18223741345,
  18243019413, 18261563514, 18279375437, 18296456934, 18312809720, 18328435473, 18343335832, 18357512400, 18370966697, 18383700250,
  18395714550, 18407011050, 18417591164, 18427456269, 18436607655, 18445046624, 18452774438, 18459792322, 18466101461, 18471702951,
  18476597902, 18480787382, 18484272421, 18487054009, 18489133097, 18490510595, 18491187374, 18491164210, 18490441893, 18489021172,
  18486902754, 18484087305, 18480575449, 18476368443, 18471468060, 18465874664, 18459588691, 18452610418, 18444940076, 18436577972,
  18427524246, 18417778993, 18407342993, 18396216242, 18384398688, 18371890231, 18358690723, 18344799966, 18330217712, 18314943795,
  18298977864, 18282319515, 18264968292, 18246923824, 18228185544, 18208752830, 18188625148, 18167801760, 18146282312, 18124066092,
  18101152177, 18077539581, 18053227256, 18028214086, 18002499052, 17976080903, 17948958320, 17921129912, 17892594216, 17863349866,
  17833395245, 17802728659, 17771348331, 17739252667, 17706439859, 17672907611, 17638653957, 17603676742, 17567973542, 17531542150,
  17494379915, 17456484477, 17417852923, 17378482524, 17338370353, 17297513343, 17255908330, 17213551986, 17170440814, 17126571198,
  17081939367, 17036541393, 16990373193, 16943430469, 16895708923, 16847203866, 16797910400, 16747823407, 16696937532, 16645247168,
  16592746446, 16539429206, 16485288986, 16430318995, 16374512175, 16317860969, 16260357404, 16201993052, 16142758984, 16082645719,
  16021643169, 15959740566, 15896926411, 15833188288, 15768512789, 15702885364, 15636290117, 15568709561, 15500124255, 15430512354,
  15359848949, 15288104342, 15215884087, 15143196106, 15070027020, 14996357844, 14922196521, 14847540169, 14772479484, 14696840165,
  14620702499, 14544063473, 14466920035, 14389269089, 14311107498, 14232432079, 14153239607, 14073520906, 13993278564, 13912509212,
  13831209434, 13749375762, 13667004676, 13584086415, 13500623551, 13416612402, 13332049244, 13246930267, 13161245150, 13074996452,
  12988180209, 12900792365, 12812828812, 12724285375, 12635157811, 12545441803, 12455126037, 12364212987, 12272698114, 12180576799,
  12087844342, 11994495962, 11900614565, 11806268529, 11711276516, 11615648138, 11519363116, 11422415949, 11324816425, 11226543456,
  11127591249, 11028048920, 10927815277, 10826884139, 10725249230, 10622904112, 10519842230, 10416056906, 10311558438, 10206322664,
  10100342462, 9993610516, 9886137380, 9777897375, 9668882711, 9559104096, 9448534592, 9337223391, 9225123635, 9112207069,
  8998464687, 8883887211, 8768465145, 8652209599, 8535089662, 8417095052, 8298215229, 8178439312, 8057778613, 7936199117,
  7813688969, 7690235980, 7565861892, 7440537555, 7314197586, 7186882533, 7058565924, 6929210644, 6798842552, 6667401488,
  6534922876, 6401332321, 6266651023, 6130850191, 5993909003, 5855811548, 5716533553, 5576049541, 5434340614, 5291383138,
  5147152614, 5001625317, 4854768936, 4706579435, 4557001483, 4406003251, 4253551180, 4099609537, 3944140128, 3787103172,
  3628455114, 3468150529, 3306140078, 3142382315, 2976805376, 2809347462, 2639941546, 2468514105, 2294984450, 2119264155,
  1941254660, 1760850403, 1577920291, 1392323358, 1203897501, 1012453136, 817767741, 619569656, 417527102, 211219614,
  0]

private def eVec130 : List Nat :=
[0, 10822499, 21597058, 32323321, 43000940, 53629566, 64208859, 74738481, 85218097, 95647377,
  106025996, 116353632, 126629966, 136854685, 147027479, 157148041, 167216070, 177231268, 187193341, 197101997,
  206956952, 216757921, 226504627, 236196796, 245834155, 255416438, 264943381, 274414725, 283830215, 293189598,
  302492626, 311739054, 320928642, 330061153, 339136353, 348154012, 357113904, 366015808, 374859503, 383644774,
  392371411, 401039204, 409647949, 418197445, 426687495, 435117904, 443488481, 451799040, 460049396, 468239369,
  476368783, 484437463, 492445240, 500391946, 508277418, 516101496, 523864022, 531564843, 539203808, 546780769,
  554295584, 561748111, 569138211, 576465751, 583730602, 590932640, 598071748, 605147814, 612160731, 619110397,
  625996718, 632819602, 639578964, 646274723, 652906803, 659475135, 665979652, 672420293, 678797003, 685109729,
  691358425, 697543048, 703663560, 709719927, 715712120, 721640114, 727503888, 733303424, 739038712, 744709740,
  750316506, 755859007, 761337247, 766751232, 772100972, 777386483, 782607780, 787764885, 792857824, 797886623,
  802851314, 807751931, 812588514, 817361102, 822069740, 826714476, 831295360, 835812445, 840265787, 844655447,
  848981486, 853243970, 857442965, 861578543, 865650776, 869659741, 873605515, 877488180, 881307819, 885064518,
  888758365, 892389451, 895957868, 899463712, 902907080, 906288072, 909606790, 912863338, 916057822, 919190349,
  922261030, 925269978, 928217305, 931103128, 933927565, 936690735, 939392760, 942033763, 944613869, 947133203,
  949591895, 951990075, 954327873, 956605423, 958822859, 960980317, 963077935, 965115852, 967094207, 969013143,
  970872803, 972673330, 974414872, 976097573, 977721584, 979287052, 980794129, 982242966, 983633715, 984966532,
  986241570, 987458985, 988618936, 989721579, 990767073, 991755579, 992687257, 993562270, 994380779, 995142948,
  995848941, 996498924, 997093063, 997631523, 998114473, 998542080, 998914513, 999231942, 999494537, 999702469,
  999855908, 999955028, 1000000000, 999990998, 999928195, 999811765, 999641884, 999418726, 999142467, 998813284,
  998431352, 997996848, 997509950, 996971061, 996380582, 995738907, 995046433, 994303548, 993510642, 992668098,
  991776299, 990835624, 989846448, 988809145, 987724085, 986591635, 985412159, 984186020, 982913576, 981595184,
  980231197, 978821966, 977367839, 975869160, 974326274, 972739519, 971109234, 969435753, 967719409, 965960530,
  964159445, 962316479, 960431952, 958506185, 956539496, 954532198, 952484605, 950397026, 948269769, 946103139,
  943897438, 941652969, 939370028, 937048911, 934689913, 932293325, 929859436, 927388532, 924880899, 922336819,
  919756572, 917140437, 914488689, 911801603, 909079451, 906322502, 903531024, 900705282, 897845540, 894952060,
  892025100, 889064920, 886071773, 883045915, 879987596, 876897066, 873774572, 870620362, 867434678, 864217763,
  860969857, 857691199, 854382024, 851042568, 847673064, 844273743, 840844834, 837386565, 833899161, 830382847,
  826837845, 823264376, 819662659, 816032911, 812375348, 808690183, 804977629, 801237897, 797471196, 793677732,
  789857713, 786011342, 782138823, 778240355, 774316139, 770366373, 766391253, 762390975, 758365732, 754315715,
  750241116, 746142124, 742018926, 737871709, 733700657, 729505953, 725287780, 721046318, 716781746, 712494242,
  708183982, 703851142, 699495895, 695118413, 690718868, 686297429, 681854264, 677389542, 672903427, 668396084,
  663867676, 659318366, 654748315, 650157681, 645546623, 640915298, 636263863, 631592471, 626901277, 622190432,
  617460088, 612710396, 607960704, 603211011, 598461318, 593711625, 588961932, 584212239, 579462546, 574712853,
  569963160, 565213467, 560463774, 555714081, 550964388, 546214695, 541465002, 536715309, 531965616, 527215923,
  522466230, 517716537, 512966844, 508217151, 503467458, 498717765, 493968072, 489218379, 484468686, 479718993,
  474969300, 470219607, 465469914, 460720221, 455970528, 451220835, 446471142, 441721449, 436971756, 432222063,
  427472370, 422722677, 417972984, 413223291, 408473598, 403723905, 398974212, 394224519, 389474826, 384725133,
  379975440, 375225747, 370476054, 365726361, 360976668, 356226975, 351477282, 346727589, 341977896, 337228203,
  332478510, 327728817, 322979124, 318229431, 313479738, 308730045, 303980352, 299230659, 294480966, 289731273,
  284981580, 280231887, 275482194, 270732501, 265982808, 261233115, 256483422, 251733729, 246984036, 242234343,
  237484650, 232734957, 227985264, 223235571, 218485878, 213736185, 208986492, 204236799, 199487106, 194737413,
  189987720, 185238027, 180488334, 175738641, 170988948, 166239255, 161489562, 156739869, 151990176, 147240483,
  142490790, 137741097, 132991404, 128241711, 123492018, 118742325, 113992632, 109242939, 104493246, 99743553,
  94993860, 90244167, 85494474, 80744781, 75995088, 71245395, 66495702, 61746009, 56996316, 52246623,
  47496930, 42747237, 37997544, 33247851, 28498158, 23748465, 18998772, 14249079, 9499386, 4749693,
  0]

private def u130 : List Nat :=
[0, 162785953, 324852550, 486199830, 646827831, 806736591, 965926150, 1124396547, 1282147821, 1439180012,
  1595493161, 1751087307, 1905962490, 2060118749, 2213556124, 2366274654, 2518274377, 2669555331, 2820117553, 2969961080,
  3119085946, 3267492186, 3415179833, 3562148918, 3708399471, 3853931520, 3998745092, 4142840212, 4286216902, 4428875182,
  4570815070, 4712036581, 4852539727, 4992324517, 5131390957, 5269739050, 5407368794, 5544280185, 5680473214, 5815947868,
  5950704128, 6084741973, 6218061374, 6350662298, 6482544707, 6613708555, 6744153792, 6873880360, 7002888194, 7131177222,
  7258747364, 7385598531, 7511730627, 7637143546, 7761837170, 7885811374, 8009066021, 8131600962, 8253416035, 8374511066,
  8494885867, 8614540233, 8733473944, 8851686761, 8969178465, 9085948853, 9201997741, 9317324960, 9431930358, 9545813798,
  9658975164, 9771414351, 9883131268, 9994125839, 10104398002, 10213947708, 10322774922, 10430879622, 10538261798, 10644921452,
  10750858597, 10856073259, 10960565473, 11064335287, 11167382757, 11269707949, 11371310939, 11472191813, 11572350664, 11671787594,
  11770502713, 11868496138, 11965767994, 12062318413, 12158147534, 12253255500, 12347642463, 12441308578, 12534254007, 12626478914,
  12717983470, 12808767850, 12898832231, 12988176795, 13076801731, 13164707242, 13251893530, 13338360801, 13424109260, 13509139113,
  13593450566, 13677043826, 13759919097, 13842076589, 13923516510, 14004239066, 14084244460, 14163532893, 14242104563, 14319959665,
  14397098390, 14473520925, 14549227453, 14624218152, 14698493196, 14772052753, 14844896985, 14917026048, 14988440093, 15059139264,
  15129123702, 15198393537, 15266948892, 15334789880, 15401916605, 15468329163, 15534027639, 15599012106, 15663282628, 15726839256,
  15789682031, 15851810979, 15913226116, 15973927441, 16033914943, 16093188597, 16151748359, 16209594172, 16266725962, 16323143636,
  16378847087, 16433836186, 16488110789, 16541670729, 16594515820, 16646645855, 16698060605, 16748759819, 16798743221, 16848010511,
  16896561363, 16944395425, 16991512318, 17037911633, 17083592932, 17128555748, 17172799580, 17216323895, 17259128123, 17301211657,
  17342573854, 17383214028, 17423131453, 17462325358, 17500794925, 17538539289, 17575557533, 17611848686, 17647411720, 17682245546,
  17716349009, 17749720888, 17782359886, 17814264629, 17845433658, 17875865421, 17905558267, 17934510436, 17962720045, 17990185078,
  18016903365, 18042872562, 18068090115, 18092558146, 18116278823, 18139254194, 18161486146, 18182976611, 18203727485, 18223741347,
  18243019415, 18261563516, 18279375439, 18296456936, 18312809722, 18328435475, 18343335834, 18357512402, 18370966699, 18383700252,
  18395714552, 18407011052, 18417591166, 18427456271, 18436607657, 18445046626, 18452774440, 18459792324, 18466101463, 18471702953,
  18476597904, 18480787384, 18484272423, 18487054011, 18489133099, 18490510597, 18491187376, 18491164212, 18490441895, 18489021174,
  18486902756, 18484087307, 18480575451, 18476368445, 18471468062, 18465874666, 18459588693, 18452610420, 18444940078, 18436577974,
  18427524248, 18417778995, 18407342995, 18396216244, 18384398690, 18371890233, 18358690725, 18344799968, 18330217714, 18314943797,
  18298977866, 18282319517, 18264968294, 18246923826, 18228185546, 18208752832, 18188625150, 18167801762, 18146282314, 18124066094,
  18101152179, 18077539583, 18053227258, 18028214088, 18002499054, 17976080905, 17948958322, 17921129914, 17892594218, 17863349868,
  17833395247, 17802728661, 17771348333, 17739252669, 17706439861, 17672907613, 17638653959, 17603676744, 17567973544, 17531542152,
  17494379917, 17456484479, 17417852925, 17378482526, 17338370355, 17297513345, 17255908332, 17213551988, 17170440816, 17126571200,
  17081939369, 17036541395, 16990373195, 16943430471, 16895708925, 16847203868, 16797910402, 16747823409, 16696937534, 16645247170,
  16592746448, 16539429208, 16485288988, 16430318997, 16374512177, 16317860971, 16260357406, 16201993054, 16142758986, 16082645721,
  16021643171, 15959740568, 15896926413, 15833188290, 15768512791, 15702885366, 15636290119, 15568709563, 15500124257, 15430512356,
  15359848951, 15288104344, 15215884089, 15143196108, 15070027022, 14996357846, 14922196523, 14847540171, 14772479486, 14696840167,
  14620702501, 14544063475, 14466920037, 14389269091, 14311107500, 14232432081, 14153239609, 14073520908, 13993278566, 13912509214,
  13831209436, 13749375764, 13667004678, 13584086417, 13500623553, 13416612403, 13332049245, 13246930268, 13161245151, 13074996453,
  12988180210, 12900792366, 12812828813, 12724285376, 12635157812, 12545441804, 12455126038, 12364212988, 12272698115, 12180576800,
  12087844343, 11994495963, 11900614566, 11806268530, 11711276517, 11615648139, 11519363117, 11422415950, 11324816426, 11226543457,
  11127591250, 11028048921, 10927815278, 10826884140, 10725249231, 10622904113, 10519842231, 10416056907, 10311558439, 10206322665,
  10100342463, 9993610517, 9886137381, 9777897376, 9668882712, 9559104097, 9448534593, 9337223392, 9225123636, 9112207070,
  8998464688, 8883887212, 8768465146, 8652209600, 8535089663, 8417095053, 8298215230, 8178439313, 8057778614, 7936199118,
  7813688970, 7690235981, 7565861893, 7440537556, 7314197587, 7186882534, 7058565925, 6929210645, 6798842553, 6667401489,
  6534922877, 6401332322, 6266651024, 6130850192, 5993909004, 5855811549, 5716533554, 5576049542, 5434340615, 5291383139,
  5147152615, 5001625318, 4854768937, 4706579436, 4557001484, 4406003252, 4253551181, 4099609538, 3944140129, 3787103173,
  3628455115, 3468150530, 3306140079, 3142382316, 2976805377, 2809347463, 2639941547, 2468514106, 2294984451, 2119264156,
  1941254661, 1760850404, 1577920292, 1392323359, 1203897502, 1012453137, 817767742, 619569657, 417527103, 211219615,
  0]

private def c172_m0 : List Nat :=
[0, 134700724, 268810924, 402330725, 535260251, 667599627, 799348977, 930508424, 1061078091, 1191058100,
  1320448571, 1449249624, 1577461377, 1705083948, 1832117452, 1958562003, 2084417713, 2209684692, 2334363048, 2458452887,
  2581954315, 2704867442, 2827192374, 2948929214, 3070078062, 3190639014, 3310612163, 3429997598, 3548795403, 3667005662,
  3784628454, 3901663853, 4018111930, 4133972748, 4249246367, 4363932842, 4478032221, 4591544548, 4704469861, 4816808192,
  4928559567, 5039724005, 5150301520, 5260292118, 5369695800, 5478512560, 5586742386, 5694385258, 5801441149, 5907910023,
  6013791836, 6119086537, 6223794064, 6327914348, 6431447310, 6534392861, 6636750904, 6738521331, 6839704025, 6940298856,
  7040305686, 7139724366, 7238554733, 7336796615, 7434449826, 7531514169, 7627989433, 7723875393, 7819171813, 7913878441,
  8007995011, 8101521243, 8194456840, 8286801491, 8378554867, 8469716623, 8560286397, 8650263808, 8739648457, 8828439925,
  8916637773, 9004241543, 9091250755, 9177664906, 9263483471, 9348705899, 9433331615, 9517360018, 9600790480, 9683622342,
  9765854918, 9847487490, 9928519306, 10008949581, 10088777492, 10168002179, 10246622740, 10324638231, 10402047660, 10478849987,
  10555044119, 10630628906, 10705603136, 10779965529, 10853714732, 10926849307, 10999367725, 11071268351, 11142549419, 11213212296,
  11283258332, 11352688859, 11421505190, 11489708979, 11557302030, 11624285585, 11690660871, 11756429070, 11821591373, 11886148952,
  11950102962, 12013454541, 12076204782, 12138354787, 12199905640, 12260858407, 12321214136, 12380973832, 12440138454, 12498708997,
  12556686492, 12614071844, 12670865913, 12727069650, 12782683960, 12837709758, 12892148079, 12945999746, 12999265533, 13051946226,
  13104042649, 13155555550, 13206485659, 13256833687, 13306600327, 13355786252, 13404392148, 13452418680, 13499866465, 13546736102,
  13593028200, 13638743349, 13683882183, 13728445253, 13772432997, 13815845897, 13858684415, 13900949537, 13942641231, 13983759932,
  14024306053, 14064279989, 14103682114, 14142512782, 14180772325, 14218461055, 14255579230, 14292127120, 14328104974, 14363513021,
  14398351467, 14432620497, 14466320237, 14499450829, 14532012392, 14564005023, 14595428795, 14626283722, 14656569832, 14686287130,
  14715435597, 14744015190, 14772025843, 14799467465, 14826339941, 14852643090, 14878376747, 14903540721, 14928134796, 14952158729,
  14975612252, 14998495579, 15020809320, 15042553029, 15063726317, 15084328680, 15104359585, 15123818558, 15142705006, 15161018306,
  15178758356, 15195924466, 15212515914, 15228531947, 15243971778, 15258834586, 15273119517, 15286825780, 15299952450, 15312498565,
  15324463126, 15335845202, 15346643717, 15356857556, 15366485673, 15375526871, 15383980246, 15391844628, 15399118688, 15405801052,
  15411890302, 15417384971, 15422283666, 15426584822, 15430286823, 15433388001, 15435886636, 15437781081, 15439069503, 15439750009,
  15439820647, 15439279603, 15438124903, 15436354204, 15433965414, 15430956297, 15427324416, 15423067497, 15418182929, 15412668324,
  15406520874, 15399737909, 15392316610, 15384254050, 15375547229, 15366193022, 15356188173, 15345529336, 15334213046, 15322235717,
  15309593644, 15296282956, 15282299780, 15267639945, 15252299117, 15236272794, 15219556290, 15202144725, 15184033014, 15165215850,
  15145687690, 15125442737, 15104474986, 15082778048, 15060345211, 15037169411, 15013243197, 14988558690, 14963107542, 14936880878,
  14909869259, 14882062536, 14853449795, 14824019239, 14793758032, 14762652111, 14730685901, 14697841969, 14664100497, 14629437645,
  14594390429, 14558957143, 14523136056, 14486925428, 14450385098, 14413542312, 14376302649, 14338664305, 14300621193, 14262175737,
  14223326078, 14184070336, 14144406610, 14104328593, 14063838736, 14022935078, 13981615638, 13939878414, 13897716860, 13855124347,
  13812107917, 13768674697, 13724804076, 13680489195, 13635746601, 13590569403, 13544960140, 13498940501, 13452474711, 13405555626,
  13358185738, 13310372474, 13262103629, 13213376773, 13164189438, 13114539146, 13064423377, 13013844686, 12962800523, 12911283135,
  12859289866, 12806823304, 12753880760, 12700470155, 12646578106, 12592185627, 12537300656, 12481920310, 12426135282, 12369771268,
  12312908551, 12255544116, 12197674908, 12139297828, 12080409735, 12021007444, 11961087726, 11900641402, 11839671057, 11778173319,
  11716144767, 11653581931, 11590481287, 11526833069, 11462639847, 11397897935, 11332603604, 11266753041, 11200335921, 11133354799,
  11065805706, 10997684582, 10928987315, 10859709726, 10789847566, 10719396515, 10648345254, 10576696251, 10504444963, 10431586766,
  10358116955, 10284030743, 10209411031, 10134326192, 10058594882, 9982226707, 9905201382, 9827513401, 9749172546, 9670157721,
  9590463127, 9510177874, 9429200763, 9347525606, 9265146120, 9182055860, 9098248263, 9013716644, 8928471292, 8842488037,
  8755759748, 8668279101, 8580056642, 8491066682, 8401301421, 8310771558, 8219450145, 8127386364, 8034533346, 7940862824,
  7846365781, 7751032928, 7654854757, 7557842365, 7459964828, 7361211851, 7261572879, 7161037018, 7059615563, 6957274486,
  6854001914, 6749785641, 6644647392, 6538557998, 6431452058, 6323370100, 6214285631, 6104161514, 5993023586, 5880811663,
  5767561144, 5653197607, 5537742226, 5421166180, 5303448616, 5184573591, 5064516798, 4943252724, 4820762433, 4697022250,
  4572007633, 4445694810, 4318051421, 4189073377, 4058705291, 3926915272, 3793669696, 3658932757, 3522666183, 3384830108,
  3245380885, 3104272986, 2961456960, 2816891234, 2670503804, 2522232714, 2372010756, 2219764204, 2065412132, 1908865839,
  1750026438, 1588787979, 1425018889, 1258577606, 1089301261, 916999244, 741447603, 562372528, 379438659, 192218368,
  0]

private def c172_out : List Nat :=
[0, 134699473, 268808429, 402326993, 535255290, 667593445, 799341581, 930499822, 1061068290, 1191047108,
  1320436395, 1449236272, 1577446857, 1705068268, 1832100620, 1958544026, 2084398599, 2209664448, 2334341682, 2458430407,
  2581930729, 2704842758, 2827166599, 2948902356, 3070050129, 3190610014, 3310582104, 3429966488, 3548763250, 3666972474,
  3784594239, 3901628619, 4018075684, 4133935499, 4249208123, 4363893610, 4477992010, 4591503366, 4704427716, 4816765091,
  4928515518, 5039679016, 5150255599, 5260245273, 5369648039, 5478463891, 5586692817, 5694334798, 5801389806, 5907857805,
  6013738751, 6119032592, 6223739268, 6327858709, 6431390836, 6534335560, 6636692784, 6738462400, 6839644291, 6940238327,
  7040244370, 7139662271, 7238491868, 7336732987, 7434385444, 7531449040, 7627923565, 7723808795, 7819104493, 7913810407,
  8007926271, 8101451804, 8194386711, 8286730679, 8378483381, 8469644471, 8560213587, 8650190348, 8739574354, 8828365188,
  8916562410, 9004165562, 9091174164, 9177587713, 9263405684, 9348627526, 9433252664, 9517280497, 9600710396, 9683541704,
  9765773734, 9847405767, 9928437053, 10008866805, 10088694202, 10167918382, 10246538445, 10324553445, 10401962391, 10478764243,
  10554957908, 10630542236, 10705516015, 10779877965, 10853626732, 10926760879, 10999278877, 11071179090, 11142459753, 11213122233,
  11283167880, 11352598025, 11421413982, 11489617405, 11557210097, 11624193301, 11690568243, 11756336106, 11821498080, 11886055337,
  11950009033, 12013360305, 12076110246, 12138259958, 12199810525, 12260763013, 12321118471, 12380877902, 12440042266, 12498612558,
  12556589809, 12613974924, 12670768762, 12726972275, 12782586368, 12837611955, 12892050073, 12945901543, 12999167140, 13051847649,
  13103943895, 13155456625, 13206386569, 13256734439, 13306500927, 13355686706, 13404292462, 13452318860, 13499766518, 13546636034,
  13592928017, 13638643058, 13683781789, 13728344762, 13772332415, 13815745230, 13858583669, 13900848718, 13942540345, 13983658984,
  14024205050, 14064178936, 14103581017, 14142411646, 14180671156, 14218359859, 14255478012, 14292025886, 14328003729, 14363411770,
  14398250216, 14432519251, 14466219002, 14499349610, 14531911195, 14563903852, 14595327656, 14626182620, 14656468772, 14686186117,
  14715334636, 14743914287, 14771925003, 14799366693, 14826239242, 14852542469, 14878276209, 14903440271, 14928034439, 14952058470,
  14975512095, 14998395529, 15020709382, 15042453208, 15063626618, 15084229107, 15104260143, 15123719252, 15142605840, 15160919284,
  15178659483, 15195825746, 15212417352, 15228433548, 15243873546, 15258736525, 15273021631, 15286728075, 15299854930, 15312401234,
  15324365989, 15335748262, 15346546978, 15356761023, 15366389350, 15375430762, 15383884356, 15391748960, 15399023247, 15405705842,
  15411795327, 15417290235, 15422189173, 15426490576, 15430192828, 15433294261, 15435793154, 15437687862, 15438976550, 15439657327,
  15439728240, 15439187474, 15438033056, 15436262643, 15433874142, 15430865318, 15427233733, 15422977114, 15418092851, 15412578554,
  15406431415, 15399648765, 15392227784, 15384165546, 15375459051, 15366105173, 15356100657, 15345442156, 15334126206, 15322149220,
  15309507493, 15296197154, 15282214331, 15267554852, 15252214384, 15236188424, 15219472286, 15202061090, 15183949752, 15165132964,
  15145605183, 15125360613, 15104393248, 15082696699, 15060264254, 15037088849, 15013163033, 14988478928, 14963028184, 14936801928,
  14909790719, 14881984409, 14853372084, 14823941948, 14793681164, 14762575668, 14730609886, 14697766385, 14664025347, 14629362932,
  14594316152, 14558883303, 14523062653, 14486852462, 14450312569, 14413470220, 14376230994, 14338593087, 14300550412, 14262105393,
  14223256171, 14184000865, 14144337576, 14104259996, 14063770576, 14022867355, 13981548352, 13939811564, 13897650447, 13855058371,
  13812042378, 13768609595, 13724739411, 13680424967, 13635682810, 13590506049, 13544897223, 13498878021, 13452412668, 13405494020,
  13358124569, 13310311742, 13262043334, 13213316915, 13164130017, 13114480162, 13064364830, 13013786576, 12962742850, 12911225899,
  12859233067, 12806766942, 12753824835, 12700414667, 12646523055, 12592131013, 12537246479, 12481866570, 12426081978, 12369718401,
  12312856121, 12255492123, 12197623352, 12139246709, 12080359053, 12020957199, 11961037918, 11900592031, 11839622123, 11778124822,
  11716096707, 11653534307, 11590434100, 11526786319, 11462593534, 11397852059, 11332558165, 11266708039, 11200291356, 11133310670,
  11065762014, 10997641327, 10928944497, 10859667345, 10789805622, 10719355008, 10648304184, 10576655618, 10504404767, 10431547007,
  10358077633, 10283991858, 10209372583, 10134288181, 10058557307, 9982189569, 9905164681, 9827477137, 9749136718, 9670122330,
  9590428173, 9510143357, 9429166683, 9347491963, 9265112914, 9182023091, 9098215931, 9013684749, 8928439834, 8842457016,
  8755729164, 8668248954, 8580026932, 8491037409, 8401272585, 8310743159, 8219422182, 8127358838, 8034506257, 7940836172,
  7846339566, 7751007150, 7654829416, 7557817461, 7459940361, 7361187821, 7261549286, 7161013862, 7059592844, 6957252204,
  6853980069, 6749764233, 6644626421, 6538537464, 6431431961, 6323350440, 6214266408, 6104142728, 5993005237, 5880793751,
  5767543669, 5653180569, 5537725625, 5421150016, 5303432888, 5184558300, 5064501944, 4943238307, 4820748453, 4697008707,
  4571994527, 4445682141, 4318039189, 4189061582, 4058693933, 3926904351, 3793659211, 3658922709, 3522656571, 3384820933,
  3245372147, 3104264685, 2961449096, 2816883807, 2670496814, 2522226161, 2372004640, 2219758525, 2065406890, 1908861034,
  1750022070, 1588784047, 1425015394, 1258574548, 1089298639, 916997059, 741445855, 562371217, 379437785, 192217931,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 450 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 320 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 84564789 85220330 1000000 tailC_130_1024 320 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 194308158023 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    194308158023 * 655541 ^ 60 ≤ 2 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 450, (runPrimalTours 450 130 1024 60 (gsInitList180 450)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 450) (b := 130) (epsP := 1024) (s_sub_b := 320) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 84564789) (bp := 85220330) (p := 655541) (q := 1000000)
    (D := 1000000000) (A := 194308158023) (B := 2) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 450 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 278) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 450 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 278) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 450 172 44000 22 u130 = c172_out := by
  have ha0 : runPrimalTours 450 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 450 172 44000 22 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 450 172 44000 t u130) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 450 172 44000 14 8 u130).trans
        ((congrArg (runPrimalTours 450 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 450 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 450 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 134699470 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 450 W14_D_FIN W14_EPS_172 (runCone 450 w14OuterCone c172_out) = 134699470 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 134699470 D24 (553877 * 553877) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 450 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 450 450 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 450 450 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 450, (gsSchedUQ24_180 450 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 450 w14OuterStages = (runPrimalTours 450 172 W14_EPS_172 22 (runPrimalTours 450 130 W14_EPS_PRE 60 (gsInitList180 450))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 450 w14OuterStages = (runPrimalTours 450 172 44000 22 (runPrimalTours 450 130 1024 60 (gsInitList180 450))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 450 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 450) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 450) (le_refl 450)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 450) (le_refl 450)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 134699470 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 450 W14_D_FIN W14_EPS_172
            (runCone 450 w14OuterCone (gsSchedUQ24_180 450 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 450 W14_D_FIN W14_EPS_172 (runCone 450 w14OuterCone c172_out) := hmono_n
      _ = 134699470 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((134699470 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((553877 * 553877 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
