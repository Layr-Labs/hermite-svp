import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 407` Hermite Multiplier (`gamma = 383071 / 10000 = 38.307100`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x18` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `122327199` (`gamma_exact = 38.307076 <= 38.307100`).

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
def W14_GAMMA_NUM : Nat := 383071
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 18 W14_EPS_172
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
[0, 1025510528, 2045969280, 3061376256, 4071731456, 5077034880, 6077286528, 7072486400, 8062634496, 9047730816,
  10027775360, 11002768128, 11972709120, 12937598336, 13897435776, 14852221440, 15801955328, 16746637440, 17686267776, 18620846336,
  19550373120, 20474848128, 21394271360, 22308642816, 23217962496, 24122230400, 25021446528, 25915610880, 26804723456, 27688784256,
  28567793280, 29441750528, 30310656000, 31174509696, 32033311616, 32887061760, 33735760128, 34579406720, 35418001536, 36251544576,
  37080035840, 37903475328, 38721863040, 39535198976, 40343483136, 41146715520, 41944896128, 42738024960, 43526102016, 44309127296,
  45087100800, 45860022528, 46627892480, 47390710656, 48148477056, 48901191680, 49648854528, 50391465600, 51129024896, 51861532416,
  52588988160, 53311392128, 54028744320, 54741044736, 55448293376, 56150490240, 56847635328, 57539728640, 58226770176, 58908759936,
  59585697920, 60257584128, 60924418560, 61586201216, 62242932096, 62894611200, 63541238528, 64182814080, 64819337856, 65450809856,
  66077230080, 66698598528, 67314915200, 67926180096, 68532393216, 69133554560, 69729664128, 70320721920, 70906727936, 71487682176,
  72063584640, 72634435328, 73200234240, 73760981376, 74316676736, 74867320320, 75412912128, 75953452160, 76488940416, 77019376896,
  77544761600, 78065094528, 78580375680, 79090605056, 79595782656, 80095908480, 80590982528, 81081004800, 81565975296, 82045894016,
  82520760960, 82990576128, 83455339520, 83915051136, 84369710976, 84819319040, 85263875328, 85703379840, 86137832576, 86567233536,
  86991582720, 87410880128, 87825125760, 88234319616, 88638461696, 89037552000, 89431590528, 89820577280, 90204512256, 90583395456,
  90957226880, 91326006528, 91689734400, 92048410496, 92402034816, 92750607360, 93094128128, 93432597120, 93766014336, 94094379776,
  94417693440, 94735955328, 95049165440, 95357323776, 95660430336, 95958485120, 96251488128, 96539439360, 96822338816, 97100186496,
  97372982400, 97640726528, 97903418880, 98161059456, 98413648256, 98661185280, 98903670528, 99141104000, 99373485696, 99600815616,
  99823093760, 100040320128, 100252494720, 100459617536, 100661688576, 100858707840, 101050675328, 101237591040, 101419454976, 101596267136,
  101768027520, 101934736128, 102096392960, 102252998016, 102404551296, 102551052800, 102692502528, 102828900480, 102960246656, 103086541056,
  103207783680, 103323974528, 103435113600, 103541200896, 103642236416, 103738220160, 103829152128, 103915032320, 103995860736, 104071637376,
  104142362240, 104208035328, 104268656640, 104324226176, 104374743936, 104420209920, 104460624128, 104495986560, 104526297216, 104551556096,
  104571763200, 104586918528, 104597022080, 104602073856, 104602073856, 104597022080, 104586918528, 104571763200, 104551556096, 104526297216,
  104495986560, 104460624128, 104420209920, 104374743936, 104324226176, 104268656640, 104208035328, 104142362240, 104071637376, 103995860736,
  103915032320, 103829152128, 103738220160, 103642236416, 103541200896, 103435113600, 103323974528, 103207783680, 103086541056, 102960246656,
  102828900480, 102692502528, 102551052800, 102404551296, 102252998016, 102096392960, 101934736128, 101768027520, 101596267136, 101419454976,
  101237591040, 101050675328, 100858707840, 100661688576, 100459617536, 100252494720, 100040320128, 99823093760, 99600815616, 99373485696,
  99141104000, 98903670528, 98661185280, 98413648256, 98161059456, 97903418880, 97640726528, 97372982400, 97100186496, 96822338816,
  96539439360, 96251488128, 95958485120, 95660430336, 95357323776, 95049165440, 94735955328, 94417693440, 94094379776, 93766014336,
  93432597120, 93094128128, 92750607360, 92402034816, 92048410496, 91689734400, 91326006528, 90957226880, 90583395456, 90204512256,
  89820577280, 89431590528, 89037552000, 88638461696, 88234319616, 87825125760, 87410880128, 86991582720, 86567233536, 86137832576,
  85703379840, 85263875328, 84819319040, 84369710976, 83915051136, 83455339520, 82990576128, 82520760960, 82045894016, 81565975296,
  81081004800, 80590982528, 80095908480, 79595782656, 79090605056, 78580375680, 78065094528, 77544761600, 77019376896, 76488940416,
  75953452160, 75412912128, 74867320320, 74316676736, 73760981376, 73200234240, 72634435328, 72063584640, 71487682176, 70906727936,
  70320721920, 69729664128, 69133554560, 68532393216, 67926180096, 67314915200, 66698598528, 66077230080, 65450809856, 64819337856,
  64182814080, 63541238528, 62894611200, 62242932096, 61586201216, 60924418560, 60257584128, 59585697920, 58908759936, 58226770176,
  57539728640, 56847635328, 56150490240, 55448293376, 54741044736, 54028744320, 53311392128, 52588988160, 51861532416, 51129024896,
  50391465600, 49648854528, 48901191680, 48148477056, 47390710656, 46627892480, 45860022528, 45087100800, 44309127296, 43526102016,
  42738024960, 41944896128, 41146715520, 40343483136, 39535198976, 38721863040, 37903475328, 37080035840, 36251544576, 35418001536,
  34579406720, 33735760128, 32887061760, 32033311616, 31174509696, 30310656000, 29441750528, 28567793280, 27688784256, 26804723456,
  25915610880, 25021446528, 24122230400, 23217962496, 22308642816, 21394271360, 20474848128, 19550373120, 18620846336, 17686267776,
  16746637440, 15801955328, 14852221440, 13897435776, 12937598336, 11972709120, 11002768128, 10027775360, 9047730816, 8062634496,
  7072486400, 6077286528, 5077034880, 4071731456, 3061376256, 2045969280, 1025510528, 0]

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
[0, 147486002, 294253443, 440302273, 585632434, 730243861, 874136482, 1017310216, 1159764976, 1301500665,
  1442517176, 1582814393, 1722392190, 1861250430, 1999388964, 2136807630, 2273506254, 2409484648, 2544742607, 2679279911,
  2813096321, 2946191617, 3078565598, 3210218079, 3341148891, 3471357882, 3600844915, 3729609874, 3857652654, 3984973164,
  4111571328, 4237447084, 4362600383, 4487031190, 4610739483, 4733725252, 4855988499, 4977529237, 5098347492, 5218443299,
  5337816705, 5456467768, 5574396553, 5691603136, 5808087603, 5923850047, 6038890570, 6153209282, 6266806300, 6379681749,
  6491835761, 6603268474, 6713980033, 6823970589, 6933240297, 7041789318, 7149617818, 7256725967, 7363113940, 7468781914,
  7573730071, 7677958600, 7781467704, 7884257585, 7986328449, 8087680501, 8188313947, 8288228993, 8387425846, 8485904710,
  8583665795, 8680709309, 8777035458, 8872644445, 8967536471, 9061711734, 9155170429, 9247912747, 9339938875, 9431248996,
  9521843288, 9611721925, 9700885075, 9789332900, 9877065556, 9964083193, 10050385957, 10135973988, 10220847416, 10305006364,
  10388450945, 10471181263, 10553197414, 10634499482, 10715087542, 10794961657, 10874121878, 10952568245, 11030300786, 11107319515,
  11183624433, 11259215528, 11334092775, 11408256130, 11481705536, 11554440918, 11626462185, 11697769229, 11768361921, 11838240117,
  11907403650, 11975852334, 12043585962, 12110604305, 12176907112, 12242494107, 12307364990, 12371519435, 12434957090, 12497677575,
  12559680483, 12620965375, 12681531784, 12741379209, 12800507116, 12858914936, 12916602063, 12973567853, 13029811620, 13085332638,
  13140130136, 13194203296, 13247551253, 13300173090, 13352067836, 13403234463, 13453671882, 13503378938, 13552354410, 13600597001,
  13648105337, 13694877959, 13740913315, 13786209754, 13830765515, 13874578717, 13917647343, 13959969223, 14001542013, 14042363159,
  14082434783, 14121759053, 14160338017, 14198173562, 14235267620, 14271622087, 14307239542, 14342121203, 14376268897, 14409684413,
  14442369503, 14474325882, 14505555228, 14536059180, 14565839341, 14594897231, 14623234377, 14650852270, 14677752362, 14703936069,
  14729404766, 14754159745, 14778202307, 14801533714, 14824155190, 14846067921, 14867273004, 14887771547, 14907564620, 14926653252,
  14945038433, 14962721114, 14979702205, 14995982577, 15011563006, 15026444282, 15040627154, 15054112329, 15066900473, 15078992210,
  15090388797, 15101092006, 15111102203, 15120419823, 15129045143, 15136978394, 15144219882, 15150769748, 15156628088, 15161795681,
  15166272523, 15170058562, 15173153698, 15175557783, 15177270619, 15178291958, 15178621634, 15178259296, 15177204540, 15175456910,
  15173016035, 15169881348, 15166052227, 15161528138, 15156308342, 15150392486, 15143779859, 15136469537, 15128460534, 15119751801,
  15110342224, 15100230783, 15089416227, 15077897237, 15065672422, 15052740318, 15039099561, 15024748533, 15009685540, 14993908805,
  14977416733, 14960207518, 14942278863, 14923628802, 14904255180, 14884155573, 14863327774, 14841769132, 14819477287, 14796449325,
  14772682519, 14748173941, 14722920524, 14696919104, 14670166353, 14642658774, 14614392750, 14585364512, 14555570130, 14525005523,
  14493666391, 14461548438, 14428646974, 14394957101, 14360473700, 14325191417, 14289104646, 14252207516, 14214493868, 14175957241,
  14136590843, 14096387616, 14055340003, 14013440031, 13970679272, 13927048797, 13882539125, 13837140168, 13790841158, 13743630596,
  13695496065, 13646424159, 13596400327, 13545408673, 13493431710, 13440449996, 13386441688, 13331381876, 13275240862, 13218624200,
  13161539812, 13103974319, 13045908736, 12987351006, 12928298247, 12868841155, 12808805429, 12748271355, 12687235922, 12625696077,
  12563648724, 12501090725, 12438018899, 12374430019, 12310314911, 12245676162, 12180510403, 12114814218, 12048584139, 11981816646,
  11914501978, 11846642707, 11778235151, 11709275585, 11639760201, 11569678677, 11499033572, 11427820922, 11356036671, 11283676711,
  11210736867, 11137212896, 11063100481, 10988388308, 10913078851, 10837167571, 10760649849, 10683520985, 10605776198, 10527498394,
  10448755951, 10369367530, 10289342744, 10208661314, 10127317740, 10045321809, 9962652433, 9879303818, 9795365082, 9710735031,
  9625407486, 9539376169, 9452634644, 9365176355, 9276994624, 9188099749, 9098467568, 9008090959, 8916962606, 8825093063,
  8732456651, 8639045580, 8544870557, 8449904645, 8354197037, 8257700874, 8160387901, 8062249112, 7963275229, 7863456756,
  7762804803, 7661288459, 7558897442, 7455621212, 7351448888, 7246391782, 7140415879, 7033509324, 6925659928, 6816889433,
  6707168689, 6596432313, 6484720853, 6372007837, 6258256150, 6143491651, 6027654180, 5910779161, 5792792198, 5673714493,
  5553517254, 5432179659, 5309685797, 5186011395, 5061130976, 4935025642, 4807671759, 4679044828, 4549121124, 4417868336,
  4285282427, 4151308067, 4015913428, 3879064950, 3740726900, 3600861083, 3459427720, 3316383255, 3171682263, 3025275405,
  2877121235, 2727147889, 2575293568, 2421491245, 2265667397, 2107741335, 1947624633, 1785218731, 1620418067, 1453091547,
  1283098207, 1110275943, 934435171, 755353369, 572758877, 386319916, 195616021, 0]

private def eVec130 : List Nat :=
[0, 12505392, 24942608, 37311186, 49610675, 61840625, 74000596, 86090151, 98108860, 110056300,
  121932052, 133735704, 145466850, 157125089, 168710025, 180221271, 191658442, 203021160, 214309054, 225521757,
  236658907, 247720154, 258705156, 269613583, 280445112, 291199432, 301876239, 312475239, 322996148, 333438691,
  343802600, 354087617, 364293494, 374419989, 384466870, 394433913, 404320900, 414127626, 423853888, 433499496,
  443064265, 452548017, 461950583, 471271802, 480511518, 489669584, 498745860, 507740212, 516652513, 525482644,
  534230492, 542895950, 551478919, 559979304, 568397019, 576731983, 584984120, 593153363, 601239647, 609242917,
  617163120, 625000212, 632754153, 640424907, 648012448, 655516750, 662937795, 670275571, 677530070, 684701289,
  691789229, 698793899, 705715309, 712553477, 719308423, 725980173, 732568759, 739074214, 745496577, 751835893,
  758092210, 764265578, 770356055, 776363699, 782288577, 788130754, 793890304, 799567301, 805161826, 810673961,
  816103793, 821451413, 826716912, 831900390, 837001946, 842021684, 846959711, 851816138, 856591077, 861284645,
  865896962, 870428149, 874878333, 879247641, 883536205, 887744159, 891871638, 895918783, 899885734, 903772637,
  907579638, 911306887, 914954536, 918522738, 922011651, 925421433, 928752245, 932004251, 935177615, 938272507,
  941289094, 944227550, 947088047, 949870762, 952575871, 955203554, 957753993, 960227370, 962623871, 964943681,
  967186989, 969353985, 971444861, 973459808, 975399022, 977262699, 979051036, 980764233, 982402489, 983966006,
  985454988, 986869638, 988210163, 989476768, 990669663, 991789056, 992835158, 993808179, 994708334, 995535834,
  996291240, 996975105, 997587981, 998130412, 998602942, 999006107, 999340441, 999606475, 999804732, 999935734,
  1000000000, 999998042, 999930369, 999797487, 999599898, 999338100, 999012586, 998623846, 998172367, 997658631,
  997083118, 996446303, 995748656, 994990647, 994172739, 993295393, 992359066, 991364212, 990311282, 989200722,
  988032975, 986808481, 985527676, 984190995, 982798866, 981351717, 979849970, 978294045, 976684360, 975021327,
  973305357, 971536858, 969716233, 967843883, 965920207, 963945598, 961920450, 959845150, 957720084, 955545636,
  953322184, 951050107, 948729777, 946361567, 943945844, 941482975, 938973321, 936417242, 933815096, 931167237,
  928474017, 925735785, 922952886, 920125665, 917254462, 914339616, 911381462, 908380334, 905336562, 902250474,
  899122395, 895952650, 892741557, 889489436, 886196601, 882863367, 879490043, 876076939, 872624360, 869132609,
  865601989, 862032798, 858425332, 854779887, 851096755, 847376224, 843618584, 839824119, 835993113, 832125846,
  828222598, 824283646, 820309264, 816299725, 812255298, 808176254, 804062857, 799915372, 795734061, 791519185,
  787271001, 782989766, 778675735, 774329158, 769950288, 765539371, 761096655, 756622385, 752116802, 747580149,
  743012663, 738414582, 733786141, 729127575, 724439114, 719720989, 714973427, 710196656, 705390900, 700556381,
  695693322, 690801941, 685882457, 680935085, 675960041, 670957537, 665927784, 660870992, 655787369, 650703746,
  645620123, 640536500, 635452877, 630369254, 625285631, 620202008, 615118385, 610034762, 604951139, 599867516,
  594783893, 589700270, 584616647, 579533024, 574449401, 569365778, 564282155, 559198532, 554114909, 549031286,
  543947663, 538864040, 533780417, 528696794, 523613171, 518529548, 513445925, 508362302, 503278679, 498195056,
  493111433, 488027810, 482944187, 477860564, 472776941, 467693318, 462609695, 457526072, 452442449, 447358826,
  442275203, 437191580, 432107957, 427024334, 421940711, 416857088, 411773465, 406689842, 401606219, 396522596,
  391438973, 386355350, 381271727, 376188104, 371104481, 366020858, 360937235, 355853612, 350769989, 345686366,
  340602743, 335519120, 330435497, 325351874, 320268251, 315184628, 310101005, 305017382, 299933759, 294850136,
  289766513, 284682890, 279599267, 274515644, 269432021, 264348398, 259264775, 254181152, 249097529, 244013906,
  238930283, 233846660, 228763037, 223679414, 218595791, 213512168, 208428545, 203344922, 198261299, 193177676,
  188094053, 183010430, 177926807, 172843184, 167759561, 162675938, 157592315, 152508692, 147425069, 142341446,
  137257823, 132174200, 127090577, 122006954, 116923331, 111839708, 106756085, 101672462, 96588839, 91505216,
  86421593, 81337970, 76254347, 71170724, 66087101, 61003478, 55919855, 50836232, 45752609, 40668986,
  35585363, 30501740, 25418117, 20334494, 15250871, 10167248, 5083624, 0]

private def u130 : List Nat :=
[0, 147486003, 294253444, 440302274, 585632435, 730243862, 874136483, 1017310217, 1159764977, 1301500666,
  1442517177, 1582814394, 1722392191, 1861250431, 1999388965, 2136807631, 2273506255, 2409484649, 2544742608, 2679279912,
  2813096322, 2946191618, 3078565599, 3210218080, 3341148892, 3471357883, 3600844916, 3729609875, 3857652655, 3984973165,
  4111571329, 4237447085, 4362600384, 4487031191, 4610739484, 4733725253, 4855988500, 4977529238, 5098347493, 5218443300,
  5337816706, 5456467769, 5574396554, 5691603137, 5808087604, 5923850048, 6038890571, 6153209283, 6266806301, 6379681750,
  6491835762, 6603268475, 6713980034, 6823970590, 6933240298, 7041789319, 7149617819, 7256725968, 7363113941, 7468781915,
  7573730072, 7677958601, 7781467705, 7884257586, 7986328450, 8087680502, 8188313948, 8288228994, 8387425847, 8485904711,
  8583665796, 8680709310, 8777035459, 8872644446, 8967536472, 9061711735, 9155170430, 9247912748, 9339938876, 9431248997,
  9521843289, 9611721926, 9700885076, 9789332901, 9877065557, 9964083194, 10050385958, 10135973989, 10220847417, 10305006365,
  10388450946, 10471181264, 10553197415, 10634499483, 10715087543, 10794961658, 10874121879, 10952568246, 11030300787, 11107319516,
  11183624434, 11259215529, 11334092776, 11408256131, 11481705537, 11554440919, 11626462186, 11697769230, 11768361922, 11838240118,
  11907403651, 11975852335, 12043585963, 12110604306, 12176907113, 12242494108, 12307364991, 12371519436, 12434957091, 12497677576,
  12559680484, 12620965376, 12681531785, 12741379210, 12800507117, 12858914937, 12916602064, 12973567854, 13029811621, 13085332639,
  13140130137, 13194203297, 13247551254, 13300173091, 13352067837, 13403234464, 13453671883, 13503378939, 13552354411, 13600597002,
  13648105338, 13694877960, 13740913316, 13786209755, 13830765516, 13874578718, 13917647344, 13959969224, 14001542014, 14042363160,
  14082434784, 14121759054, 14160338018, 14198173563, 14235267621, 14271622088, 14307239543, 14342121204, 14376268898, 14409684414,
  14442369504, 14474325883, 14505555229, 14536059181, 14565839342, 14594897232, 14623234378, 14650852271, 14677752363, 14703936070,
  14729404767, 14754159746, 14778202308, 14801533715, 14824155191, 14846067922, 14867273005, 14887771548, 14907564621, 14926653253,
  14945038434, 14962721115, 14979702206, 14995982578, 15011563007, 15026444283, 15040627155, 15054112330, 15066900474, 15078992211,
  15090388798, 15101092007, 15111102204, 15120419824, 15129045144, 15136978395, 15144219883, 15150769749, 15156628089, 15161795682,
  15166272524, 15170058563, 15173153699, 15175557784, 15177270620, 15178291959, 15178621635, 15178259297, 15177204541, 15175456911,
  15173016036, 15169881349, 15166052228, 15161528139, 15156308343, 15150392487, 15143779860, 15136469538, 15128460535, 15119751802,
  15110342225, 15100230784, 15089416228, 15077897238, 15065672423, 15052740319, 15039099562, 15024748534, 15009685541, 14993908806,
  14977416734, 14960207519, 14942278864, 14923628803, 14904255181, 14884155574, 14863327775, 14841769133, 14819477288, 14796449326,
  14772682520, 14748173942, 14722920525, 14696919105, 14670166354, 14642658775, 14614392751, 14585364513, 14555570131, 14525005524,
  14493666392, 14461548439, 14428646975, 14394957102, 14360473701, 14325191418, 14289104647, 14252207517, 14214493869, 14175957242,
  14136590844, 14096387617, 14055340004, 14013440032, 13970679273, 13927048798, 13882539126, 13837140169, 13790841159, 13743630597,
  13695496066, 13646424160, 13596400328, 13545408674, 13493431711, 13440449997, 13386441689, 13331381877, 13275240863, 13218624201,
  13161539813, 13103974320, 13045908737, 12987351007, 12928298248, 12868841156, 12808805430, 12748271356, 12687235923, 12625696078,
  12563648725, 12501090726, 12438018900, 12374430020, 12310314912, 12245676163, 12180510404, 12114814219, 12048584140, 11981816647,
  11914501979, 11846642708, 11778235152, 11709275586, 11639760202, 11569678678, 11499033573, 11427820923, 11356036672, 11283676712,
  11210736868, 11137212897, 11063100482, 10988388309, 10913078852, 10837167572, 10760649850, 10683520986, 10605776199, 10527498395,
  10448755952, 10369367531, 10289342745, 10208661315, 10127317741, 10045321810, 9962652434, 9879303819, 9795365083, 9710735032,
  9625407487, 9539376170, 9452634645, 9365176356, 9276994625, 9188099750, 9098467569, 9008090960, 8916962607, 8825093064,
  8732456652, 8639045581, 8544870558, 8449904646, 8354197038, 8257700875, 8160387902, 8062249113, 7963275230, 7863456757,
  7762804804, 7661288460, 7558897443, 7455621213, 7351448889, 7246391783, 7140415880, 7033509325, 6925659929, 6816889434,
  6707168690, 6596432314, 6484720854, 6372007838, 6258256151, 6143491652, 6027654181, 5910779162, 5792792199, 5673714494,
  5553517255, 5432179660, 5309685798, 5186011396, 5061130977, 4935025643, 4807671760, 4679044829, 4549121125, 4417868337,
  4285282428, 4151308068, 4015913429, 3879064951, 3740726901, 3600861084, 3459427721, 3316383256, 3171682264, 3025275406,
  2877121236, 2727147890, 2575293569, 2421491246, 2265667398, 2107741336, 1947624634, 1785218732, 1620418068, 1453091548,
  1283098208, 1110275944, 934435172, 755353370, 572758878, 386319917, 195616022, 0]

private def c172_m0 : List Nat :=
[0, 122327305, 244067695, 365221159, 485787676, 605767219, 725159753, 843965233, 962183608, 1079814817,
  1196858790, 1313315448, 1429184703, 1544466457, 1659160602, 1773267021, 1886785585, 1999716155, 2112058582, 2223812704,
  2334978348, 2445555328, 2555543447, 2664942494, 2773752245, 2881972463, 2989602896, 3096643279, 3203093331, 3308952755,
  3414221240, 3518898458, 3622984063, 3726477693, 3829378967, 3931687486, 4033402831, 4134524564, 4235052226, 4334985337,
  4434323395, 4533065873, 4631212222, 4728761866, 4825714205, 4922068609, 5017824421, 5112980954, 5207537490, 5301493277,
  5394847530, 5487599427, 5579748107, 5671292668, 5762232165, 5852565608, 5942291956, 6031410116, 6119918938, 6207817210,
  6295103652, 6381776911, 6467835549, 6553278038, 6638102741, 6722307893, 6805894861, 6888864995, 6971219626, 7052960069,
  7134087977, 7214605153, 7294512840, 7373812264, 7452504608, 7530591063, 7608072801, 7684950976, 7761226726, 7836901145,
  7911975335, 7986450379, 8060327343, 8133607276, 8206291181, 8278380019, 8349874784, 8420776507, 8491086094, 8560804403,
  8629932386, 8698470948, 8766421004, 8833783590, 8900559527, 8966749591, 9032354566, 9097375277, 9161812472, 9225666881,
  9288939214, 9351630165, 9413740407, 9475270625, 9536221484, 9596593602, 9656387577, 9715604019, 9774243518, 9832306707,
  9889794138, 9946706248, 10003043519, 10058806413, 10113995917, 10168611998, 10222655091, 10276125610, 10329023949, 10381350482,
  10433105562, 10484289523, 10534902676, 10584945279, 10634417602, 10683319894, 10731652383, 10779415276, 10826608758, 10873232955,
  10919288009, 10964774039, 11009691141, 11054039389, 11097818797, 11141029392, 11183671180, 11225744141, 11267248234, 11308183391,
  11348549522, 11388346511, 11427574177, 11466232356, 11504320856, 11541839462, 11578787930, 11615165992, 11650973862, 11686212151,
  11720880412, 11754978257, 11788505181, 11821460651, 11853844193, 11885655214, 11916893091, 11947557722, 11977648417, 12007164455,
  12036105081, 12064469509, 12092256918, 12119466454, 12146097327, 12172148610, 12197619342, 12222508524, 12246815225, 12270538368,
  12293676839, 12316229592, 12338195430, 12359573449, 12380362478, 12400561189, 12420168208, 12439182116, 12457601447, 12475424807,
  12492650632, 12509277306, 12525303161, 12540726475, 12555545603, 12569758712, 12583363908, 12596359240, 12608742893, 12620512893,
  12631666898, 12642202815, 12652118409, 12661411242, 12670079040, 12678119193, 12685529312, 12692306588, 12698448354, 12703951788,
  12708813965, 12713031884, 12716602419, 12719522316, 12721788228, 12723396691, 12724344117, 12724626802, 12724240875, 12723182463,
  12721447395, 12719031338, 12715929788, 12712138060, 12707651274, 12702464345, 12696571966, 12689968594, 12682648432, 12674605475,
  12665833334, 12656325297, 12646074299, 12635072890, 12623313191, 12610786854, 12597485003, 12583398200, 12568516295, 12552828375,
  12536322643, 12518986263, 12500805171, 12481763793, 12461844696, 12441028062, 12419290050, 12397167673, 12374659227, 12351762980,
  12328477192, 12304861702, 12280943756, 12256628932, 12231915428, 12206797156, 12181276540, 12155351721, 12129020818, 12102281932,
  12075128754, 12047563736, 12019584918, 11991190317, 11962377932, 11933141218, 11903473544, 11873381954, 11842873574, 11811927793,
  11780537752, 11748719998, 11716467640, 11683783216, 11650688417, 11617147467, 11583153222, 11548708174, 11513819750, 11478475745,
  11442673729, 11406411234, 11369685782, 11332494853, 11294841001, 11256721678, 11218129130, 11179060701, 11139518979, 11099501275,
  11059015510, 11018048301, 10976580662, 10934620531, 10892165025, 10849304836, 10805865661, 10761927784, 10717488189, 10672543821,
  10627091581, 10581128328, 10534650877, 10487655999, 10440134515, 10392089010, 10343516111, 10294412399, 10244774402, 10194598598,
  10143875220, 10092606837, 10040789764, 9988420272, 9935494549, 9882002268, 9827945985, 9773321732, 9718125448, 9662353021,
  9606000272, 9549062952, 9491536741, 9433410319, 9374686156, 9315359708, 9255426351, 9194881380, 9133720008, 9072025136,
  9009865137, 8947058666, 8883615331, 8819514846, 8754751705, 8689335689, 8623245704, 8556475950, 8489115537, 8421063266,
  8352312949, 8282858303, 8212692883, 8141810126, 8070203346, 7997882834, 7924824418, 7851020969, 7776465162, 7701167543,
  7625102423, 7548262002, 7470656978, 7392260404, 7313121463, 7233193284, 7152447602, 7070875399, 6988467386, 6905214055,
  6821126503, 6736173805, 6650345668, 6563631536, 6476020514, 6387523899, 6298107661, 6207759928, 6116468495, 6024255086,
  5931090532, 5836909432, 5741752314, 5645592685, 5548393408, 5450180320, 5350893236, 5250567556, 5149128859, 5046598317,
  4942947111, 4838154386, 4732204201, 4625072248, 4516733014, 4407167563, 4296352220, 4184262442, 4070874459, 3956155910,
  3840102706, 3722659459, 3603794280, 3483473543, 3361661444, 3238319709, 3113408474, 2986884091, 2858701032, 2728809845,
  2597168959, 2463706369, 2328360118, 2191063000, 2051741287, 1910314055, 1766692602, 1620778041, 1472464421, 1321620171,
  1168103728, 1011752222, 852375045, 689748243, 523598008, 353588979, 179293528, 0]

private def c172_out : List Nat :=
[0, 122327202, 244067490, 365220852, 485787268, 605766711, 725159145, 843964527, 962182804, 1079813915,
  1196857791, 1313314353, 1429183513, 1544465173, 1659159225, 1773265551, 1886784023, 1999714502, 2112056838, 2223810870,
  2334976425, 2445553318, 2555541350, 2664940311, 2773749976, 2881970109, 2989600458, 3096640758, 3203090727, 3308950070,
  3414218474, 3518895612, 3622981138, 3726474689, 3829375885, 3931684327, 4033399596, 4134521254, 4235048842, 4334981880,
  4434319865, 4533062271, 4631208549, 4728758123, 4825710392, 4922064727, 5017820471, 5112976936, 5207533405, 5301489126,
  5394843314, 5487595147, 5579743763, 5671288261, 5762227696, 5852561078, 5942287366, 6031405467, 6119914230, 6207812444,
  6295098829, 6381772032, 6467830615, 6553273049, 6638097698, 6722302797, 6805889713, 6888859796, 6971214377, 7052954770,
  7134082629, 7214599757, 7294507397, 7373806774, 7452499072, 7530585481, 7608067174, 7684945306, 7761221013, 7836895390,
  7911969538, 7986444541, 8060321465, 8133601358, 8206285225, 8278374025, 8349868753, 8420770440, 8491079991, 8560798265,
  8629926214, 8698464742, 8766414765, 8833777318, 8900553223, 8966743255, 9032348200, 9097368881, 9161806047, 9225660427,
  9288932732, 9351623655, 9413733870, 9475264062, 9536214896, 9596586990, 9656380941, 9715597359, 9774236835, 9832300002,
  9889787411, 9946699500, 10003036751, 10058799625, 10113989110, 10168605172, 10222648247, 10276118748, 10329017070, 10381343586,
  10433098650, 10484282595, 10534895733, 10584938322, 10634410631, 10683312910, 10731645387, 10779408268, 10826601739, 10873225926,
  10919280970, 10964766990, 11009684083, 11054032323, 11097811723, 11141022311, 11183664092, 11225737047, 11267241134, 11308176286,
  11348542412, 11388339397, 11427567060, 11466225235, 11504313733, 11541832336, 11578780802, 11615158862, 11650966731, 11686205020,
  11720873281, 11754971126, 11788498051, 11821453522, 11853837066, 11885648090, 11916885970, 11947550604, 11977641303, 12007157345,
  12036097976, 12064462409, 12092249824, 12119459366, 12146090245, 12172141535, 12197612275, 12222501465, 12246808174, 12270531326,
  12293669806, 12316222568, 12338188416, 12359566445, 12380355485, 12400554207, 12420161238, 12439175158, 12457594501, 12475417874,
  12492643712, 12509270399, 12525296268, 12540719597, 12555538740, 12569751864, 12583357076, 12596352424, 12608736093, 12620506110,
  12631660133, 12642196068, 12652111680, 12661404531, 12670072348, 12678112520, 12685522658, 12692299954, 12698441740, 12703945195,
  12708807393, 12713025333, 12716595890, 12719515809, 12721781744, 12723390229, 12724337678, 12724620387, 12724234484, 12723176097,
  12721441054, 12719025022, 12715923497, 12712131795, 12707645035, 12702458133, 12696565780, 12689962435, 12682642300, 12674599370,
  12665827257, 12656319248, 12646068279, 12635066899, 12623307229, 12610780921, 12597479100, 12583392327, 12568510453, 12552822564,
  12536316863, 12518980514, 12500799454, 12481758108, 12461839043, 12441022441, 12419284462, 12397162118, 12374653704, 12351757490,
  12328471734, 12304856276, 12280938362, 12256623571, 12231910100, 12206791860, 12181271276, 12155346489, 12129015619, 12102276765,
  12075123620, 12047558635, 12019579850, 11991185282, 11962372930, 11933136249, 11903468608, 11873377051, 11842868703, 11811922954,
  11780532945, 11748715224, 11716462898, 11683778507, 11650683741, 11617142824, 11583148612, 11548703596, 11513815205, 11478471233,
  11442669250, 11406406787, 11369681367, 11332490471, 11294836652, 11256717362, 11218124847, 11179056451, 11139514762, 11099497091,
  11059011358, 11018044182, 10976576575, 10934616477, 10892161004, 10849300848, 10805861706, 10761923861, 10717484299, 10672539963,
  10627087756, 10581124536, 10534647118, 10487652272, 10440130821, 10392085348, 10343512482, 10294408802, 10244770838, 10194595066,
  10143871721, 10092603371, 10040786331, 9988416872, 9935491182, 9881998934, 9827942684, 9773318463, 9718122212, 9662349818,
  9605997101, 9549059814, 9491533635, 9433407246, 9374683115, 9315356699, 9255423374, 9194878435, 9133717096, 9072022257,
  9009862290, 8947055852, 8883612549, 8819512097, 8754748989, 8689333006, 8623243054, 8556473333, 8489112953, 8421060715,
  8352310431, 8282855817, 8212690430, 8141807705, 8070200958, 7997880478, 7924822095, 7851018679, 7776462905, 7701165319,
  7625100231, 7548259842, 7470654851, 7392258310, 7313119401, 7233191255, 7152445605, 7070873435, 6988465455, 6905212156,
  6821124636, 6736171971, 6650343866, 6563629766, 6476018777, 6387522195, 6298105990, 6207758290, 6116466890, 6024253514,
  5931088993, 5836907926, 5741750841, 5645591244, 5548392000, 5450178944, 5350891893, 5250566246, 5149127581, 5046597072,
  4942945898, 4838153206, 4732203054, 4625071134, 4516731933, 4407166515, 4296351205, 4184261460, 4070873509, 3956154993,
  3840101822, 3722658608, 3603793461, 3483472757, 3361660690, 3238318988, 3113407786, 2986883436, 2858700410, 2728809256,
  2597168402, 2463705845, 2328359627, 2191062541, 2051740861, 1910313661, 1766692240, 1620777712, 1472464125, 1321619907,
  1168103497, 1011752024, 852374880, 689748111, 523597909, 353588913, 179293495, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 407 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 277 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 76749969 77344930 1000000 tailC_130_1024 277 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 163248601195 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    163248601195 * 594961 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 407, (runPrimalTours 407 130 1024 60 (gsInitList180 407)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 407) (b := 130) (epsP := 1024) (s_sub_b := 277) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 76749969) (bp := 77344930) (p := 594961) (q := 1000000)
    (D := 1000000000) (A := 163248601195) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 407 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 235) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 407 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 235) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 407 172 44000 18 u130 = c172_out := by
  have ha0 : runPrimalTours 407 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 407 172 44000 18 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 407 172 44000 t u130) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 407 172 44000 14 4 u130).trans
        ((congrArg (runPrimalTours 407 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 407 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 407 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 122327199 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 407 W14_D_FIN W14_EPS_172 (runCone 407 w14OuterCone c172_out) = 122327199 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 122327199 D24 (383071 * 383071) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 407 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 407 407 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 407 407 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 407, (gsSchedUQ24_180 407 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 407 w14OuterStages = (runPrimalTours 407 172 W14_EPS_172 18 (runPrimalTours 407 130 W14_EPS_PRE 60 (gsInitList180 407))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 407 w14OuterStages = (runPrimalTours 407 172 44000 18 (runPrimalTours 407 130 1024 60 (gsInitList180 407))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 407 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 407) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 407) (le_refl 407)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 407) (le_refl 407)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 122327199 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 407 W14_D_FIN W14_EPS_172
            (runCone 407 w14OuterCone (gsSchedUQ24_180 407 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 407 W14_D_FIN W14_EPS_172 (runCone 407 w14OuterCone c172_out) := hmono_n
      _ = 122327199 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((122327199 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((383071 * 383071 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
