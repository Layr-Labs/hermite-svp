import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 354` Hermite Multiplier (`gamma = 24231590 / 1000000 = 24.231590`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x13` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `106960022` (`gamma_exact = 24.231588 <= 24.231590`).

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
def W14_GAMMA_NUM : Nat := 24231590
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 13 W14_EPS_172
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
[0, 891638464, 1778225152, 2659760064, 3536243200, 4407674560, 5274054144, 6135381952, 6991657984, 7842882240,
  8689054720, 9530175424, 10366244352, 11197261504, 12023226880, 12844140480, 13660002304, 14470812352, 15276570624, 16077277120,
  16872931840, 17663534784, 18449085952, 19229585344, 20005032960, 20775428800, 21540772864, 22301065152, 23056305664, 23806494400,
  24551631360, 25291716544, 26026749952, 26756731584, 27481661440, 28201539520, 28916365824, 29626140352, 30330863104, 31030534080,
  31725153280, 32414720704, 33099236352, 33778700224, 34453112320, 35122472640, 35786781184, 36446037952, 37100242944, 37749396160,
  38393497600, 39032547264, 39666545152, 40295491264, 40919385600, 41538228160, 42152018944, 42760757952, 43364445184, 43963080640,
  44556664320, 45145196224, 45728676352, 46307104704, 46880481280, 47448806080, 48012079104, 48570300352, 49123469824, 49671587520,
  50214653440, 50752667584, 51285629952, 51813540544, 52336399360, 52854206400, 53366961664, 53874665152, 54377316864, 54874916800,
  55367464960, 55854961344, 56337405952, 56814798784, 57287139840, 57754429120, 58216666624, 58673852352, 59125986304, 59573068480,
  60015098880, 60452077504, 60884004352, 61310879424, 61732702720, 62149474240, 62561193984, 62967861952, 63369478144, 63766042560,
  64157555200, 64544016064, 64925425152, 65301782464, 65673088000, 66039341760, 66400543744, 66756693952, 67107792384, 67453839040,
  67794833920, 68130777024, 68461668352, 68787507904, 69108295680, 69424031680, 69734715904, 70040348352, 70340929024, 70636457920,
  70926935040, 71212360384, 71492733952, 71768055744, 72038325760, 72303544000, 72563710464, 72818825152, 73068888064, 73313899200,
  73553858560, 73788766144, 74018621952, 74243425984, 74463178240, 74677878720, 74887527424, 75092124352, 75291669504, 75486162880,
  75675604480, 75859994304, 76039332352, 76213618624, 76382853120, 76547035840, 76706166784, 76860245952, 77009273344, 77153248960,
  77292172800, 77426044864, 77554865152, 77678633664, 77797350400, 77911015360, 78019628544, 78123189952, 78221699584, 78315157440,
  78403563520, 78486917824, 78565220352, 78638471104, 78706670080, 78769817280, 78827912704, 78880956352, 78928948224, 78971888320,
  79009776640, 79042613184, 79070397952, 79093130944, 79110812160, 79123441600, 79131019264, 79133545152, 79131019264, 79123441600,
  79110812160, 79093130944, 79070397952, 79042613184, 79009776640, 78971888320, 78928948224, 78880956352, 78827912704, 78769817280,
  78706670080, 78638471104, 78565220352, 78486917824, 78403563520, 78315157440, 78221699584, 78123189952, 78019628544, 77911015360,
  77797350400, 77678633664, 77554865152, 77426044864, 77292172800, 77153248960, 77009273344, 76860245952, 76706166784, 76547035840,
  76382853120, 76213618624, 76039332352, 75859994304, 75675604480, 75486162880, 75291669504, 75092124352, 74887527424, 74677878720,
  74463178240, 74243425984, 74018621952, 73788766144, 73553858560, 73313899200, 73068888064, 72818825152, 72563710464, 72303544000,
  72038325760, 71768055744, 71492733952, 71212360384, 70926935040, 70636457920, 70340929024, 70040348352, 69734715904, 69424031680,
  69108295680, 68787507904, 68461668352, 68130777024, 67794833920, 67453839040, 67107792384, 66756693952, 66400543744, 66039341760,
  65673088000, 65301782464, 64925425152, 64544016064, 64157555200, 63766042560, 63369478144, 62967861952, 62561193984, 62149474240,
  61732702720, 61310879424, 60884004352, 60452077504, 60015098880, 59573068480, 59125986304, 58673852352, 58216666624, 57754429120,
  57287139840, 56814798784, 56337405952, 55854961344, 55367464960, 54874916800, 54377316864, 53874665152, 53366961664, 52854206400,
  52336399360, 51813540544, 51285629952, 50752667584, 50214653440, 49671587520, 49123469824, 48570300352, 48012079104, 47448806080,
  46880481280, 46307104704, 45728676352, 45145196224, 44556664320, 43963080640, 43364445184, 42760757952, 42152018944, 41538228160,
  40919385600, 40295491264, 39666545152, 39032547264, 38393497600, 37749396160, 37100242944, 36446037952, 35786781184, 35122472640,
  34453112320, 33778700224, 33099236352, 32414720704, 31725153280, 31030534080, 30330863104, 29626140352, 28916365824, 28201539520,
  27481661440, 26756731584, 26026749952, 25291716544, 24551631360, 23806494400, 23056305664, 22301065152, 21540772864, 20775428800,
  20005032960, 19229585344, 18449085952, 17663534784, 16872931840, 16077277120, 15276570624, 14470812352, 13660002304, 12844140480,
  12023226880, 11197261504, 10366244352, 9530175424, 8689054720, 7842882240, 6991657984, 6135381952, 5274054144, 4407674560,
  3536243200, 2659760064, 1778225152, 891638464, 0]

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
[0, 128546461, 256372235, 383477488, 509862390, 635527116, 760471843, 884696753, 1008202035, 1130987892,
  1253054526, 1374402143, 1495030948, 1614941147, 1734132946, 1852606552, 1970362169, 2087400007, 2203720274, 2319323176,
  2434208916, 2548377695, 2661829711, 2774565159, 2886584230, 2997887111, 3108473985, 3218345030, 3327500420, 3435940323,
  3543664901, 3650674310, 3756968700, 3862548217, 3967413001, 4071563182, 4174998883, 4277720217, 4379727288, 4481020192,
  4581599013, 4681463826, 4780614694, 4879051668, 4976774788, 5073784082, 5170079565, 5265661236, 5360529084, 5454683084,
  5548123192, 5640849351, 5732861487, 5824159507, 5914743304, 6004612749, 6093767698, 6182207984, 6269933421, 6356943802,
  6443238898, 6528818458, 6613682206, 6697829842, 6781261040, 6863975448, 6945972687, 7027252348, 7107813993, 7187657155,
  7266781333, 7345185994, 7422870568, 7499834448, 7576076991, 7651597511, 7726395282, 7800469533, 7873819446, 7946444156,
  8018342746, 8089514245, 8159957625, 8229671797, 8298655606, 8366907831, 8434427175, 8501212264, 8567261639, 8632573748,
  8697146940, 8760979455, 8824069410, 8886414789, 8948013422, 9008862965, 9068960864, 9128309241, 9186910264, 9244765981,
  9301878279, 9358249090, 9413880310, 9468774518, 9522932932, 9576357379, 9629049648, 9681011491, 9732244623, 9782750722,
  9832531427, 9881588341, 9929922984, 9977536883, 10024431529, 10070608375, 10116068835, 10160814285, 10204846017, 10248165332,
  10290773492, 10332671722, 10373861207, 10414343043, 10454118339, 10493188165, 10531553550, 10569215484, 10606174918, 10642432762,
  10677989887, 10712847069, 10747005098, 10780464723, 10813226651, 10845291548, 10876660038, 10907333378, 10937313341, 10966600291,
  10995194664, 11023096737, 11050306741, 11076824982, 11102651601, 11127786694, 11152231040, 11175984635, 11199047427, 11221419316,
  11243100154, 11264089743, 11284387835, 11303994264, 11322908679, 11341130676, 11358659799, 11375495677, 11391637743, 11407085375,
  11421838039, 11435894997, 11449255894, 11461920020, 11473886451, 11485154201, 11495722222, 11505589398, 11514754710, 11523216907,
  11530974670, 11538026608, 11544371258, 11550007254, 11554932979, 11559146739, 11562646757, 11565431439, 11567498977, 11568847075,
  11569473767, 11569376898, 11568554044, 11567002998, 11564721109, 11561706017, 11557954808, 11553464755, 11548232930, 11542256266,
  11535531599, 11528055601, 11519824775, 11510835505, 11501084020, 11490566391, 11479278537, 11467216158, 11454374958, 11440750247,
  11426337127, 11411130479, 11395124950, 11378314932, 11360694555, 11342257660, 11322997786, 11302908141, 11281981667, 11260210807,
  11237587588, 11214103582, 11189749860, 11164516941, 11138394737, 11111372480, 11083438671, 11054580894, 11024785741, 10994038662,
  10962323761, 10929623551, 10895918591, 10861187036, 10825403977, 10788539716, 10751199807, 10713392172, 10675103432, 10636314602,
  10597033625, 10557257619, 10517077280, 10476318307, 10435060986, 10393302306, 10351039214, 10308268614, 10264987369, 10221192296,
  10176880169, 10132041814, 10086679818, 10040790812, 9994371380, 9947418054, 9899927314, 9851889399, 9803306881, 9754176078,
  9704493265, 9654254634, 9603449863, 9552081511, 9500145614, 9447638116, 9394554909, 9340891818, 9286644600, 9231808938,
  9176373518, 9120340814, 9063706287, 9006465318, 8948613207, 8890145173, 8831144122, 8771678432, 8711566764, 8650818732,
  8589414055, 8527347234, 8464628056, 8401235433, 8337163572, 8272501589, 8207148291, 8141097499, 8074342936, 8006878164,
  7938696628, 7869791650, 7800173528, 7729818100, 7658718244, 7586866644, 7514273854, 7440914195, 7366779877, 7291881608,
  7216192450, 7139761595, 7062542185, 6984505965, 6905643929, 6825946799, 6745405079, 6664029879, 6581790288, 6498676024,
  6414676547, 6329780976, 6244000623, 6157301473, 6069671671, 5981099028, 5891605286, 5801161295, 5709701672, 5617266965,
  5523830702, 5429355768, 5333868022, 5237307304, 5139709038, 5040998829, 4941197877, 4840277391, 4738216549, 4634999440,
  4530601791, 4424998125, 4318169544, 4210092414, 4100742236, 3990095285, 3878119250, 3764810095, 3650112489, 3533994603,
  3416422878, 3297361581, 3176772517, 3054615907, 2930848195, 2805423956, 2678293851, 2549416434, 2418719841, 2286142273,
  2151616703, 2015069608, 1876420299, 1735580350, 1592451201, 1446927290, 1298877523, 1148160936, 994615425, 838051406,
  678246357, 514928618, 347766410, 176339268, 0]

private def eVec130 : List Nat :=
[0, 15366016, 30619485, 45759913, 60786819, 75699735, 90498208, 105181800, 119750083, 134202647,
  148539090, 162759028, 176862087, 190847905, 204716134, 218466439, 232098495, 245611990, 259006624, 272282109,
  285438166, 298474532, 311390950, 324187177, 336862981, 349418140, 361852441, 374165683, 386357677, 398428240,
  410377202, 422204402, 433909689, 445492921, 456953965, 468292698, 479509006, 490602784, 501573936, 512422375,
  523148020, 533750803, 544230661, 554587540, 564821394, 574932186, 584919886, 594784472, 604525929, 614144250,
  623639435, 633011493, 642260437, 651386291, 660389082, 669268847, 678025628, 686659473, 695170439, 703558587,
  711823986, 719966710, 727986841, 735884463, 743659671, 751312562, 758843241, 766251817, 773538406, 780703128,
  787746109, 794667482, 801467382, 808145951, 814703336, 821139689, 827455165, 833649926, 839724138, 845677972,
  851511601, 857225207, 862818972, 868293084, 873647736, 878883124, 883999449, 888996914, 893875728, 898636104,
  903278256, 907802405, 912208773, 916497588, 920669080, 924723482, 928661030, 932482625, 936189158, 939781514,
  943260571, 946627201, 949882269, 953026632, 956061143, 958986647, 961803981, 964513978, 967117464, 969615259,
  972008174, 974297017, 976482588, 978565682, 980547087, 982427585, 984207953, 985888961, 987471372, 988955946,
  990343435, 991634586, 992830140, 993930832, 994937392, 995850544, 996671006, 997399493, 998036710, 998583360,
  999040141, 999407742, 999686851, 999878147, 999982307, 1000000000, 999931892, 999778643, 999540907, 999219335,
  998814572, 998327257, 997758025, 997107507, 996376328, 995565108, 994674463, 993705004, 992657337, 991532064,
  990329781, 989051082, 987696554, 986266780, 984762339, 983183806, 981531750, 979806737, 978009328, 976140081,
  974199547, 972188275, 970106809, 967955689, 965735451, 963446627, 961089744, 958665325, 956173891, 953615956,
  950992033, 948302629, 945548247, 942729388, 939846547, 936900216, 933890884, 930819036, 927685153, 924489711,
  921233184, 917916042, 914538751, 911101775, 907605572, 904050597, 900437303, 896766139, 893037549, 889251975,
  885409856, 881511627, 877557718, 873548560, 869484575, 865366188, 861193814, 856967871, 852688770, 848356920,
  843972727, 839536593, 835048918, 830510098, 825920528, 821280596, 816590691, 811851197, 807062496, 802224966,
  797338982, 792404917, 787423142, 782394023, 777317924, 772195207, 767026231, 761811350, 756550919, 751245287,
  745894803, 740499812, 735060655, 729577672, 724051202, 718481578, 712911954, 707342330, 701772706, 696203082,
  690633458, 685063834, 679494210, 673924586, 668354962, 662785338, 657215714, 651646090, 646076466, 640506842,
  634937218, 629367594, 623797970, 618228346, 612658722, 607089098, 601519474, 595949850, 590380226, 584810602,
  579240978, 573671354, 568101730, 562532106, 556962482, 551392858, 545823234, 540253610, 534683986, 529114362,
  523544738, 517975114, 512405490, 506835866, 501266242, 495696618, 490126994, 484557370, 478987746, 473418122,
  467848498, 462278874, 456709250, 451139625, 445570000, 440000375, 434430750, 428861125, 423291500, 417721875,
  412152250, 406582625, 401013000, 395443375, 389873750, 384304125, 378734500, 373164875, 367595250, 362025625,
  356456000, 350886375, 345316750, 339747125, 334177500, 328607875, 323038250, 317468625, 311899000, 306329375,
  300759750, 295190125, 289620500, 284050875, 278481250, 272911625, 267342000, 261772375, 256202750, 250633125,
  245063500, 239493875, 233924250, 228354625, 222785000, 217215375, 211645750, 206076125, 200506500, 194936875,
  189367250, 183797625, 178228000, 172658375, 167088750, 161519125, 155949500, 150379875, 144810250, 139240625,
  133671000, 128101375, 122531750, 116962125, 111392500, 105822875, 100253250, 94683625, 89114000, 83544375,
  77974750, 72405125, 66835500, 61265875, 55696250, 50126625, 44557000, 38987375, 33417750, 27848125,
  22278500, 16708875, 11139250, 5569625, 0]

private def u130 : List Nat :=
[0, 128546462, 256372236, 383477489, 509862391, 635527117, 760471844, 884696754, 1008202036, 1130987893,
  1253054527, 1374402144, 1495030949, 1614941148, 1734132947, 1852606553, 1970362170, 2087400008, 2203720275, 2319323177,
  2434208917, 2548377696, 2661829712, 2774565160, 2886584231, 2997887112, 3108473986, 3218345031, 3327500421, 3435940324,
  3543664902, 3650674311, 3756968701, 3862548218, 3967413002, 4071563183, 4174998884, 4277720218, 4379727289, 4481020193,
  4581599014, 4681463827, 4780614695, 4879051669, 4976774789, 5073784083, 5170079566, 5265661237, 5360529085, 5454683085,
  5548123193, 5640849352, 5732861488, 5824159508, 5914743305, 6004612750, 6093767699, 6182207985, 6269933422, 6356943803,
  6443238899, 6528818459, 6613682207, 6697829843, 6781261041, 6863975449, 6945972688, 7027252349, 7107813994, 7187657156,
  7266781334, 7345185995, 7422870569, 7499834449, 7576076992, 7651597512, 7726395283, 7800469534, 7873819447, 7946444157,
  8018342747, 8089514246, 8159957626, 8229671798, 8298655607, 8366907832, 8434427176, 8501212265, 8567261640, 8632573749,
  8697146941, 8760979456, 8824069411, 8886414790, 8948013423, 9008862966, 9068960865, 9128309242, 9186910265, 9244765982,
  9301878280, 9358249091, 9413880311, 9468774519, 9522932933, 9576357380, 9629049649, 9681011492, 9732244624, 9782750723,
  9832531428, 9881588342, 9929922985, 9977536884, 10024431530, 10070608376, 10116068836, 10160814286, 10204846018, 10248165333,
  10290773493, 10332671723, 10373861208, 10414343044, 10454118340, 10493188166, 10531553551, 10569215485, 10606174919, 10642432763,
  10677989888, 10712847070, 10747005099, 10780464724, 10813226652, 10845291549, 10876660039, 10907333379, 10937313342, 10966600292,
  10995194665, 11023096738, 11050306742, 11076824983, 11102651602, 11127786695, 11152231041, 11175984636, 11199047428, 11221419317,
  11243100155, 11264089744, 11284387836, 11303994265, 11322908680, 11341130677, 11358659800, 11375495678, 11391637744, 11407085376,
  11421838040, 11435894998, 11449255895, 11461920021, 11473886452, 11485154202, 11495722223, 11505589399, 11514754711, 11523216908,
  11530974671, 11538026609, 11544371259, 11550007255, 11554932980, 11559146740, 11562646758, 11565431440, 11567498978, 11568847076,
  11569473768, 11569376899, 11568554045, 11567002999, 11564721110, 11561706018, 11557954809, 11553464756, 11548232931, 11542256267,
  11535531600, 11528055602, 11519824776, 11510835506, 11501084021, 11490566392, 11479278538, 11467216159, 11454374959, 11440750248,
  11426337128, 11411130480, 11395124951, 11378314933, 11360694556, 11342257661, 11322997787, 11302908142, 11281981668, 11260210808,
  11237587589, 11214103583, 11189749861, 11164516942, 11138394738, 11111372481, 11083438672, 11054580895, 11024785742, 10994038663,
  10962323762, 10929623552, 10895918592, 10861187037, 10825403978, 10788539717, 10751199808, 10713392173, 10675103433, 10636314603,
  10597033626, 10557257620, 10517077281, 10476318308, 10435060987, 10393302307, 10351039215, 10308268615, 10264987370, 10221192297,
  10176880170, 10132041815, 10086679819, 10040790813, 9994371381, 9947418055, 9899927315, 9851889400, 9803306882, 9754176079,
  9704493266, 9654254635, 9603449864, 9552081512, 9500145615, 9447638117, 9394554910, 9340891819, 9286644601, 9231808939,
  9176373519, 9120340815, 9063706288, 9006465319, 8948613208, 8890145174, 8831144123, 8771678433, 8711566765, 8650818733,
  8589414056, 8527347235, 8464628057, 8401235434, 8337163573, 8272501590, 8207148292, 8141097500, 8074342937, 8006878165,
  7938696629, 7869791651, 7800173529, 7729818101, 7658718245, 7586866645, 7514273855, 7440914196, 7366779878, 7291881609,
  7216192451, 7139761596, 7062542186, 6984505966, 6905643930, 6825946800, 6745405080, 6664029880, 6581790289, 6498676025,
  6414676548, 6329780977, 6244000624, 6157301474, 6069671672, 5981099029, 5891605287, 5801161296, 5709701673, 5617266966,
  5523830703, 5429355769, 5333868023, 5237307305, 5139709039, 5040998830, 4941197878, 4840277392, 4738216550, 4634999441,
  4530601792, 4424998126, 4318169545, 4210092415, 4100742237, 3990095286, 3878119251, 3764810096, 3650112490, 3533994604,
  3416422879, 3297361582, 3176772518, 3054615908, 2930848196, 2805423957, 2678293852, 2549416435, 2418719842, 2286142274,
  2151616704, 2015069609, 1876420300, 1735580351, 1592451202, 1446927291, 1298877524, 1148160937, 994615426, 838051407,
  678246358, 514928619, 347766411, 176339269, 0]

private def c172_out : List Nat :=
[0, 106960026, 213313998, 319060876, 424199567, 528728921, 632647726, 735954702, 838648495, 940727669,
  1042190694, 1143035933, 1243261622, 1342869128, 1441859801, 1540234972, 1637995955, 1735144404, 1831682122, 1927610352,
  2022930320, 2117643208, 2211750208, 2305252491, 2398151213, 2490447511, 2582142478, 2673237216, 2763732809, 2853630323,
  2942930806, 3031635263, 3119744653, 3207259971, 3294182248, 3380512389, 3466251253, 3551399791, 3635958909, 3719929522,
  3803312665, 3886109160, 3968319782, 4049945317, 4130986588, 4211444344, 4291319314, 4370612209, 4449323722, 4527454527,
  4605005308, 4681976732, 4758369415, 4834183956, 4909420964, 4984081030, 5058164786, 5131672784, 5204605463, 5276963303,
  5348746767, 5419956841, 5490593493, 5560657157, 5630148247, 5699067158, 5767414264, 5835189918, 5902394453, 5969028181,
  6035091359, 6100584257, 6165507125, 6229860191, 6293643661, 6356857721, 6419502497, 6481578130, 6543084739, 6604022421,
  6664391250, 6724191239, 6783422416, 6842084786, 6900178330, 6957703006, 7014658747, 7071045462, 7126863035, 7182111286,
  7236790050, 7290899136, 7344438328, 7397407383, 7449806032, 7501634490, 7552893368, 7603582218, 7653700652, 7703248166,
  7752224226, 7800628359, 7848459971, 7895718440, 7942403663, 7988514950, 8034051581, 8079012801, 8123397823, 8167205827,
  8210435957, 8253087425, 8295159304, 8336650632, 8377560411, 8417887708, 8457631448, 8496790517, 8535363868, 8573350304,
  8610748922, 8647558550, 8683777860, 8719405479, 8754439988, 8788879920, 8822723882, 8855970308, 8888617584, 8920664041,
  8952107958, 8982947690, 9013181402, 9042807202, 9071823138, 9100227396, 9128018001, 9155192612, 9181749135, 9207685335,
  9232998774, 9257687179, 9281747939, 9305178665, 9327976549, 9350138923, 9371662966, 9392545752, 9412784280, 9432375425,
  9451315932, 9469602455, 9487231528, 9504199565, 9520502861, 9536137546, 9551099747, 9565385292, 9578989848, 9591908911,
  9604137797, 9615671624, 9626505309, 9636633544, 9646050787, 9654751240, 9662728898, 9669977372, 9676489950, 9682259569,
  9687278777, 9691539695, 9695033975, 9697752742, 9699686557, 9700825270, 9701157968, 9700672855, 9699357094, 9697196621,
  9694175862, 9690277385, 9685481371, 9679763979, 9673662223, 9667174397, 9660298770, 9653033602, 9645438732, 9637541406,
  9629247203, 9620554320, 9611456668, 9601956672, 9592052473, 9581742191, 9571023925, 9559891368, 9548346971, 9536388773,
  9524014793, 9511223029, 9498006935, 9484359882, 9470288912, 9455801152, 9440875991, 9425506570, 9409709436, 9393477698,
  9376813895, 9359739716, 9342219386, 9324245761, 9305821333, 9286953529, 9267630144, 9247848748, 9227606873, 9206902041,
  9185731732, 9164098501, 9141999798, 9119427870, 9096380061, 9072858959, 9048861876, 9024396731, 8999450143, 8974003124,
  8948063614, 8921628728, 8894789160, 8867370606, 8839453349, 8811034374, 8782110626, 8752679006, 8722736373, 8692279542,
  8661305284, 8629804420, 8597779535, 8565227257, 8532144165, 8498526789, 8464371605, 8429668847, 8394421085, 8358624633,
  8322275762, 8285370659, 8247898999, 8209863337, 8171259704, 8132084040, 8092332233, 8052000104, 8011083404, 7969577813,
  7927472012, 7884768469, 7841462641, 7797549904, 7753025553, 7707884801, 7662210549, 7616071170, 7569285320, 7521862605,
  7473782740, 7425040219, 7375644824, 7325575459, 7274826325, 7223486532, 7171454881, 7118725184, 7065291158, 7011146358,
  6956284221, 6900698062, 6844398170, 6787360375, 6729577546, 6671042359, 6611765360, 6551720860, 6490901059, 6429316656,
  6366940703, 6303822382, 6239914824, 6175189762, 6109638179, 6043250787, 5976018076, 5907951144, 5839019067, 5769211550,
  5698518038, 5626927637, 5554451643, 5481056026, 5406728914, 5331458101, 5255265312, 5178121378, 5099960898, 5020824400,
  4940685391, 4859506734, 4777314266, 4694047803, 4609742744, 4524324667, 4437814746, 4350184160, 4261412056, 4171482491,
  4080371158, 3988052544, 3894507713, 3799712990, 3703643833, 3606276470, 3507578541, 3407545957, 3306123331, 3203278772,
  3098978656, 2993187177, 2885866063, 2776975448, 2666471685, 2554309246, 2440438680, 2324818414, 2207376444, 2088050814,
  1966774316, 1843473224, 1718066612, 1590465779, 1460571838, 1328278839, 1193455209, 1055959386, 915628501, 772271944,
  625665763, 475536148, 321547739, 163272908, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 354 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 224 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 64519350 65019500 1000000 tailC_130_1024 224 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 128428609826 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    128428609826 * 500150 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 354, (runPrimalTours 354 130 1024 40 (gsInitList180 354)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 354) (b := 130) (epsP := 1024) (s_sub_b := 224) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 64519350) (bp := 65019500) (p := 500150) (q := 1000000)
    (D := 1000000000) (A := 128428609826) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 354 172 44000 13 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 182) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 354 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 354 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 106960022 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 354 W14_D_FIN W14_EPS_172 (runCone 354 w14OuterCone c172_out) = 106960022 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 106960022 D24 (24231590 * 24231590) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 354 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 354 354 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 354 354 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 354, (gsSchedUQ24_180 354 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 354 w14OuterStages = (runPrimalTours 354 172 W14_EPS_172 13 (runPrimalTours 354 130 W14_EPS_PRE 40 (gsInitList180 354))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 354 w14OuterStages = (runPrimalTours 354 172 44000 13 (runPrimalTours 354 130 1024 40 (gsInitList180 354))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 13 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 354 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 354) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 354) (le_refl 354)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 354) (le_refl 354)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 106960022 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 354 W14_D_FIN W14_EPS_172
            (runCone 354 w14OuterCone (gsSchedUQ24_180 354 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 354 W14_D_FIN W14_EPS_172 (runCone 354 w14OuterCone c172_out) := hmono_n
      _ = 106960022 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((106960022 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((24231590 * 24231590 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
