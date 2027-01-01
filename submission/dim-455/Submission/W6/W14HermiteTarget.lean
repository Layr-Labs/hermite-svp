import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 455` Hermite Multiplier (`gamma = 578419 / 10000 = 57.841900`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `136154234` (`gamma_exact = 57.841839 <= 57.841900`).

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
def W14_GAMMA_NUM : Nat := 578419
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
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
[0, 1146753152, 2288454528, 3425104128, 4556701952, 5683248000, 6804742272, 7921184768, 9032575488, 10138914432,
  11240201600, 12336436992, 13427620608, 14513752448, 15594832512, 16670860800, 17741837312, 18807762048, 19868635008, 20924456192,
  21975225600, 23020943232, 24061609088, 25097223168, 26127785472, 27153296000, 28173754752, 29189161728, 30199516928, 31204820352,
  32205072000, 33200271872, 34190419968, 35175516288, 36155560832, 37130553600, 38100494592, 39065383808, 40025221248, 40980006912,
  41929740800, 42874422912, 43814053248, 44748631808, 45678158592, 46602633600, 47522056832, 48436428288, 49345747968, 50250015872,
  51149232000, 52043396352, 52932508928, 53816569728, 54695578752, 55569536000, 56438441472, 57302295168, 58161097088, 59014847232,
  59863545600, 60707192192, 61545787008, 62379330048, 63207821312, 64031260800, 64849648512, 65662984448, 66471268608, 67274500992,
  68072681600, 68865810432, 69653887488, 70436912768, 71214886272, 71987808000, 72755677952, 73518496128, 74276262528, 75028977152,
  75776640000, 76519251072, 77256810368, 77989317888, 78716773632, 79439177600, 80156529792, 80868830208, 81576078848, 82278275712,
  82975420800, 83667514112, 84354555648, 85036545408, 85713483392, 86385369600, 87052204032, 87713986688, 88370717568, 89022396672,
  89669024000, 90310599552, 90947123328, 91578595328, 92205015552, 92826384000, 93442700672, 94053965568, 94660178688, 95261340032,
  95857449600, 96448507392, 97034513408, 97615467648, 98191370112, 98762220800, 99328019712, 99888766848, 100444462208, 100995105792,
  101540697600, 102081237632, 102616725888, 103147162368, 103672547072, 104192880000, 104708161152, 105218390528, 105723568128, 106223693952,
  106718768000, 107208790272, 107693760768, 108173679488, 108648546432, 109118361600, 109583124992, 110042836608, 110497496448, 110947104512,
  111391660800, 111831165312, 112265618048, 112695019008, 113119368192, 113538665600, 113952911232, 114362105088, 114766247168, 115165337472,
  115559376000, 115948362752, 116332297728, 116711180928, 117085012352, 117453792000, 117817519872, 118176195968, 118529820288, 118878392832,
  119221913600, 119560382592, 119893799808, 120222165248, 120545478912, 120863740800, 121176950912, 121485109248, 121788215808, 122086270592,
  122379273600, 122667224832, 122950124288, 123227971968, 123500767872, 123768512000, 124031204352, 124288844928, 124541433728, 124788970752,
  125031456000, 125268889472, 125501271168, 125728601088, 125950879232, 126168105600, 126380280192, 126587403008, 126789474048, 126986493312,
  127178460800, 127365376512, 127547240448, 127724052608, 127895812992, 128062521600, 128224178432, 128380783488, 128532336768, 128678838272,
  128820288000, 128956685952, 129088032128, 129214326528, 129335569152, 129451760000, 129562899072, 129668986368, 129770021888, 129866005632,
  129956937600, 130042817792, 130123646208, 130199422848, 130270147712, 130335820800, 130396442112, 130452011648, 130502529408, 130547995392,
  130588409600, 130623772032, 130654082688, 130679341568, 130699548672, 130714704000, 130724807552, 130729859328, 130729859328, 130724807552,
  130714704000, 130699548672, 130679341568, 130654082688, 130623772032, 130588409600, 130547995392, 130502529408, 130452011648, 130396442112,
  130335820800, 130270147712, 130199422848, 130123646208, 130042817792, 129956937600, 129866005632, 129770021888, 129668986368, 129562899072,
  129451760000, 129335569152, 129214326528, 129088032128, 128956685952, 128820288000, 128678838272, 128532336768, 128380783488, 128224178432,
  128062521600, 127895812992, 127724052608, 127547240448, 127365376512, 127178460800, 126986493312, 126789474048, 126587403008, 126380280192,
  126168105600, 125950879232, 125728601088, 125501271168, 125268889472, 125031456000, 124788970752, 124541433728, 124288844928, 124031204352,
  123768512000, 123500767872, 123227971968, 122950124288, 122667224832, 122379273600, 122086270592, 121788215808, 121485109248, 121176950912,
  120863740800, 120545478912, 120222165248, 119893799808, 119560382592, 119221913600, 118878392832, 118529820288, 118176195968, 117817519872,
  117453792000, 117085012352, 116711180928, 116332297728, 115948362752, 115559376000, 115165337472, 114766247168, 114362105088, 113952911232,
  113538665600, 113119368192, 112695019008, 112265618048, 111831165312, 111391660800, 110947104512, 110497496448, 110042836608, 109583124992,
  109118361600, 108648546432, 108173679488, 107693760768, 107208790272, 106718768000, 106223693952, 105723568128, 105218390528, 104708161152,
  104192880000, 103672547072, 103147162368, 102616725888, 102081237632, 101540697600, 100995105792, 100444462208, 99888766848, 99328019712,
  98762220800, 98191370112, 97615467648, 97034513408, 96448507392, 95857449600, 95261340032, 94660178688, 94053965568, 93442700672,
  92826384000, 92205015552, 91578595328, 90947123328, 90310599552, 89669024000, 89022396672, 88370717568, 87713986688, 87052204032,
  86385369600, 85713483392, 85036545408, 84354555648, 83667514112, 82975420800, 82278275712, 81576078848, 80868830208, 80156529792,
  79439177600, 78716773632, 77989317888, 77256810368, 76519251072, 75776640000, 75028977152, 74276262528, 73518496128, 72755677952,
  71987808000, 71214886272, 70436912768, 69653887488, 68865810432, 68072681600, 67274500992, 66471268608, 65662984448, 64849648512,
  64031260800, 63207821312, 62379330048, 61545787008, 60707192192, 59863545600, 59014847232, 58161097088, 57302295168, 56438441472,
  55569536000, 54695578752, 53816569728, 52932508928, 52043396352, 51149232000, 50250015872, 49345747968, 48436428288, 47522056832,
  46602633600, 45678158592, 44748631808, 43814053248, 42874422912, 41929740800, 40980006912, 40025221248, 39065383808, 38100494592,
  37130553600, 36155560832, 35175516288, 34190419968, 33200271872, 32205072000, 31204820352, 30199516928, 29189161728, 28173754752,
  27153296000, 26127785472, 25097223168, 24061609088, 23020943232, 21975225600, 20924456192, 19868635008, 18807762048, 17741837312,
  16670860800, 15594832512, 14513752448, 13427620608, 12336436992, 11240201600, 10138914432, 9032575488, 7921184768, 6804742272,
  5683248000, 4556701952, 3425104128, 2288454528, 1146753152, 0]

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
[0, 164570688, 328421845, 491553505, 653965702, 815658471, 976631849, 1136885872, 1296420578, 1455236005,
  1613332191, 1770709175, 1927366997, 2083305697, 2238525314, 2393025888, 2546807459, 2699870067, 2852213752, 3003838553,
  3154744509, 3304931658, 3454400038, 3603149686, 3751180638, 3898492930, 4045086596, 4190961668, 4336118178, 4480556157,
  4624275632, 4767276630, 4909559176, 5051123291, 5191968997, 5332096310, 5471505246, 5610195817, 5748168032, 5885421898,
  6021957416, 6157774586, 6292873403, 6427253858, 6560915937, 6693859623, 6826084893, 6957591720, 7088380070, 7218449904,
  7347801178, 7476433841, 7604347834, 7731543094, 7858019547, 7983777114, 8108815707, 8233135228, 8356735572, 8479616622,
  8601778252, 8723220325, 8843942692, 8963945191, 9083227648, 9201789874, 9319631666, 9436752802, 9553153045, 9668832174,
  9783789988, 9898026301, 10011540946, 10124333770, 10236404636, 10347753428, 10458380041, 10568284384, 10677466381, 10785925970,
  10893663102, 11000677742, 11106969868, 11212539469, 11317386548, 11421511119, 11524913206, 11627592846, 11729550085, 11830784980,
  11931297598, 12031088014, 12130156313, 12228502589, 12326126944, 12423029488, 12519210339, 12614669621, 12709407466, 12803424012,
  12896719404, 12989293793, 13081147334, 13172280188, 13262692521, 13352384503, 13441356308, 13529608115, 13617140104, 13703952466,
  13790045402, 13875419116, 13960073813, 14044009698, 14127226977, 14209725856, 14291506541, 14372569238, 14452914156, 14532541503,
  14611451484, 14689644304, 14767120163, 14843879259, 14919921786, 14995247936, 15069857897, 15143751851, 15216929976, 15289392446,
  15361139429, 15432171087, 15502487576, 15572089046, 15640975643, 15709147506, 15776604767, 15843347547, 15909375961, 15974690112,
  16039290096, 16103175997, 16166347890, 16228805838, 16290549892, 16351580092, 16411896466, 16471499028, 16530387779, 16588562707,
  16646023786, 16702770974, 16758804213, 16814123428, 16868728528, 16922619404, 16975795929, 17028257957, 17080005323, 17131037840,
  17181355301, 17230957477, 17279844116, 17328014944, 17375469659, 17422207937, 17468229425, 17513533743, 17558120484, 17601989209,
  17645139451, 17687570709, 17729282449, 17770274102, 17810545062, 17850094684, 17888922284, 17927027135, 17964408465, 18001065458,
  18036997248, 18072202918, 18106681497, 18140431957, 18173453208, 18205744097, 18237303401, 18268129825, 18298221994, 18327578448,
  18356197637, 18384077909, 18411217503, 18437614538, 18463266997, 18488172710, 18512329333, 18535734311, 18558389768, 18580297871,
  18601460668, 18621880045, 18641557936, 18660496236, 18678697524, 18696163018, 18712894545, 18728893894, 18744162817, 18758703029,
  18772516207, 18785603992, 18797967986, 18809609708, 18820530687, 18830732413, 18840216338, 18848983877, 18857036407, 18864375219,
  18871001614, 18876916854, 18882122163, 18886618727, 18890407643, 18893490019, 18895866924, 18897539388, 18898508402, 18898774916,
  18898339840, 18897204045, 18895368307, 18892833416, 18889600121, 18885669129, 18881041106, 18875716676, 18869697095, 18862984137,
  18855578167, 18847479620, 18838688772, 18829205856, 18819031177, 18808164876, 18796607048, 18784358474, 18771419148, 18757789019,
  18743467988, 18728455906, 18712752574, 18696357746, 18679271255, 18661492749, 18643021826, 18623858029, 18604000987, 18583450133,
  18562204845, 18540264589, 18517628626, 18494296603, 18470267809, 18445541320, 18420116150, 18393991250, 18367165506, 18339637898,
  18311407175, 18282472018, 18252831036, 18222482765, 18191425840, 18159658645, 18127179484, 18093986582, 18060078343, 18025452961,
  17990108139, 17954041911, 17917252121, 17879736346, 17841492380, 17802517570, 17762809557, 17722365428, 17681182455, 17639257709,
  17596588125, 17553170537, 17509001619, 17464077872, 17418395681, 17371951276, 17324740727, 17276759953, 17228004654, 17178470534,
  17128152903, 17077046863, 17025147295, 16972448845, 16918945906, 16864632609, 16809502794, 16753550000, 16696767435, 16639148040,
  16580684260, 16521368121, 16461191194, 16400144551, 16338218711, 16275403587, 16211688409, 16147061680, 16081510982, 16015022909,
  15947582910, 15879175088, 15809781957, 15739384076, 15667959601, 15595483621, 15521926440, 15447893610, 15373393055, 15298411394,
  15222929644, 15146955746, 15070486820, 14993613560, 14916161667, 14838211426, 14759759826, 14680803813, 14601340293, 14521366127,
  14440878134, 14359873087, 14278341811, 14196286894, 14113704968, 14030592615, 13946946369, 13862762709, 13778031874, 13692756435,
  13606932712, 13520556979, 13433625428, 13346127737, 13258066465, 13169437648, 13080237230, 12990461103, 12900105092, 12809164953,
  12717636371, 12625508031, 12532782406, 12439454958, 12345521069, 12250976038, 12155815084, 12060121113, 11963962503, 11867157915,
  11769716962, 11671619365, 11572859624, 11473447526, 11373361983, 11272597201, 11171242297, 11069196079, 10966452366, 10863004882,
  10758847190, 10653972734, 10548374836, 10442063794, 10335015446, 10227222670, 10118678149, 10009392439, 9899339860, 9788512621,
  9676921431, 9564539352, 9451415577, 9337503247, 9222774106, 9107219149, 8990829099, 8873594459, 8755526339, 8636593827,
  8516786643, 8396094245, 8274505754, 8152032480, 8028640410, 7904317688, 7779052125, 7652865463, 7525728551, 7397576007,
  7268448380, 7138319196, 7007151341, 6874970675, 6741717036, 6607425850, 6472022720, 6335528848, 6197915442, 6059161679,
  5919251650, 5778161081, 5635864494, 5492342993, 5347572943, 5201529844, 5054189972, 4905521017, 4755518941, 4604128414,
  4451317607, 4297052962, 4141298745, 3984016761, 3825167230, 3664706598, 3502589439, 3338766414, 3173196076, 3005806563,
  2836536075, 2665317584, 2492077569, 2316735340, 2139202471, 1959380401, 1777163570, 1592420883, 1405011376, 1214772945,
  1021516006, 825018037, 625007378, 421152250, 213032188, 0]

private def eVec130 : List Nat :=
[0, 10655199, 21264246, 31826795, 42342507, 52811042, 63232069, 73605256, 83930279, 94206816,
  104434548, 114613162, 124742347, 134821796, 144851208, 154830282, 164758724, 174636243, 184462551, 194237363,
  203960401, 213631388, 223250051, 232816121, 242329333, 251789425, 261196140, 270549223, 279848424, 289093495,
  298284193, 307420279, 316501515, 325527671, 334498515, 343413823, 352273373, 361076946, 369824326, 378515303,
  387149668, 395727216, 404247746, 412711060, 421116963, 429465264, 437755776, 445988313, 454162695, 462278744,
  470336284, 478335145, 486275158, 494156159, 501977985, 509740479, 517443485, 525086850, 532670427, 540194067,
  547657630, 555060975, 562403965, 569686467, 576908350, 584069486, 591169751, 598209024, 605187184, 612104120,
  618959723, 625753891, 632486526, 639157536, 645766833, 652314335, 658799966, 665223652, 671585326, 677884924,
  684122389, 690297667, 696410708, 702461467, 708449905, 714375984, 720239673, 726040944, 731779774, 737456143,
  743070035, 748621438, 754110346, 759536754, 764900661, 770202072, 775440993, 780617436, 785731414, 790782945,
  795772051, 800698755, 805563087, 810365076, 815104758, 819782169, 824397351, 828950347, 833441204, 837869971,
  842236701, 846541449, 850784274, 854965237, 859084401, 863141832, 867137601, 871071777, 874944437, 878755656,
  882505513, 886194090, 889821471, 893387743, 896892993, 900337313, 903720796, 907043536, 910305632, 913507182,
  916648289, 919729055, 922749587, 925709991, 928610377, 931450857, 934231542, 936952549, 939613994, 942215996,
  944758673, 947242149, 949666546, 952031990, 954338607, 956586526, 958775875, 960906786, 962979392, 964993826,
  966950224, 968848723, 970689460, 972472576, 974198210, 975866505, 977477603, 979031649, 980528789, 981969169,
  983352936, 984680240, 985951230, 987166057, 988324874, 989427832, 990475086, 991466791, 992403102, 993284176,
  994110170, 994881243, 995597554, 996259262, 996866529, 997419516, 997918385, 998363298, 998754421, 999091916,
  999375949, 999606686, 999784292, 999908935, 999980782, 1000000000, 999966759, 999881226, 999743573, 999553968,
  999312582, 999019587, 998675153, 998279452, 997832656, 997334938, 996786471, 996187428, 995538198, 994839167,
  994090719, 993293233, 992447086, 991552654, 990610306, 989620413, 988583339, 987499448, 986369099, 985192651,
  983970457, 982702870, 981390239, 980032909, 978631226, 977185530, 975696160, 974163452, 972587739, 970969351,
  969308618, 967605865, 965861416, 964075590, 962248706, 960381080, 958473026, 956524854, 954536873, 952509389,
  950442707, 948337127, 946192949, 944010469, 941789983, 939531783, 937236159, 934903398, 932533787, 930127609,
  927685144, 925206673, 922692473, 920142817, 917557979, 914938230, 912283837, 909595068, 906872187, 904115457,
  901325137, 898501486, 895644760, 892755215, 889833101, 886878671, 883892172, 880873851, 877823953, 874742721,
  871630396, 868487217, 865313421, 862109245, 858874920, 855610681, 852316755, 848993373, 845640761, 842259142,
  838848742, 835409780, 831942477, 828447050, 824923717, 821372691, 817794185, 814188412, 810555581, 806895899,
  803209574, 799496811, 795757812, 791992780, 788201914, 784385415, 780543478, 776676299, 772784073, 768866993,
  764925248, 760959030, 756968527, 752953925, 748915409, 744853164, 740767372, 736658214, 732525870, 728370519,
  724192337, 719991500, 715768182, 711522556, 707254794, 702965066, 698653540, 694320386, 689965769, 685589853,
  681192804, 676774783, 672335952, 667876471, 663396499, 658896193, 654375710, 649835205, 645274832, 640694744,
  636095093, 631476028, 626837700, 622180256, 617503844, 612808609, 608094697, 603380785, 598666873, 593952961,
  589239049, 584525137, 579811225, 575097313, 570383401, 565669489, 560955577, 556241665, 551527753, 546813841,
  542099929, 537386017, 532672105, 527958193, 523244281, 518530369, 513816457, 509102545, 504388633, 499674721,
  494960809, 490246897, 485532985, 480819073, 476105161, 471391249, 466677337, 461963425, 457249513, 452535601,
  447821689, 443107777, 438393865, 433679953, 428966041, 424252129, 419538217, 414824305, 410110393, 405396481,
  400682569, 395968657, 391254745, 386540833, 381826921, 377113009, 372399097, 367685185, 362971273, 358257361,
  353543449, 348829537, 344115625, 339401713, 334687801, 329973889, 325259977, 320546065, 315832153, 311118241,
  306404329, 301690417, 296976505, 292262593, 287548681, 282834769, 278120857, 273406945, 268693033, 263979121,
  259265209, 254551297, 249837385, 245123473, 240409561, 235695649, 230981737, 226267824, 221553911, 216839998,
  212126085, 207412172, 202698259, 197984346, 193270433, 188556520, 183842607, 179128694, 174414781, 169700868,
  164986955, 160273042, 155559129, 150845216, 146131303, 141417390, 136703477, 131989564, 127275651, 122561738,
  117847825, 113133912, 108419999, 103706086, 98992173, 94278260, 89564347, 84850434, 80136521, 75422608,
  70708695, 65994782, 61280869, 56566956, 51853043, 47139130, 42425217, 37711304, 32997391, 28283478,
  23569565, 18855652, 14141739, 9427826, 4713913, 0]

private def u130 : List Nat :=
[0, 164570689, 328421846, 491553506, 653965703, 815658472, 976631850, 1136885873, 1296420579, 1455236006,
  1613332192, 1770709176, 1927366998, 2083305698, 2238525315, 2393025889, 2546807460, 2699870068, 2852213753, 3003838554,
  3154744510, 3304931659, 3454400039, 3603149687, 3751180639, 3898492932, 4045086598, 4190961670, 4336118180, 4480556159,
  4624275634, 4767276632, 4909559178, 5051123293, 5191968999, 5332096312, 5471505248, 5610195819, 5748168034, 5885421900,
  6021957418, 6157774588, 6292873405, 6427253860, 6560915939, 6693859625, 6826084895, 6957591722, 7088380072, 7218449906,
  7347801180, 7476433843, 7604347836, 7731543096, 7858019550, 7983777117, 8108815710, 8233135231, 8356735575, 8479616625,
  8601778255, 8723220328, 8843942695, 8963945194, 9083227651, 9201789877, 9319631669, 9436752805, 9553153048, 9668832177,
  9783789991, 9898026304, 10011540949, 10124333773, 10236404639, 10347753431, 10458380044, 10568284387, 10677466384, 10785925973,
  10893663105, 11000677745, 11106969871, 11212539472, 11317386551, 11421511122, 11524913209, 11627592849, 11729550088, 11830784983,
  11931297601, 12031088017, 12130156317, 12228502593, 12326126948, 12423029492, 12519210343, 12614669625, 12709407470, 12803424016,
  12896719408, 12989293797, 13081147338, 13172280192, 13262692525, 13352384507, 13441356312, 13529608119, 13617140108, 13703952470,
  13790045406, 13875419120, 13960073817, 14044009702, 14127226981, 14209725860, 14291506545, 14372569242, 14452914160, 14532541507,
  14611451488, 14689644308, 14767120167, 14843879263, 14919921790, 14995247940, 15069857901, 15143751855, 15216929980, 15289392450,
  15361139433, 15432171091, 15502487580, 15572089050, 15640975647, 15709147510, 15776604771, 15843347551, 15909375965, 15974690116,
  16039290100, 16103176001, 16166347894, 16228805842, 16290549896, 16351580096, 16411896470, 16471499032, 16530387783, 16588562711,
  16646023790, 16702770978, 16758804217, 16814123432, 16868728532, 16922619408, 16975795933, 17028257961, 17080005327, 17131037844,
  17181355305, 17230957481, 17279844120, 17328014948, 17375469663, 17422207941, 17468229429, 17513533747, 17558120488, 17601989213,
  17645139455, 17687570713, 17729282453, 17770274106, 17810545066, 17850094688, 17888922288, 17927027139, 17964408469, 18001065462,
  18036997252, 18072202922, 18106681501, 18140431961, 18173453212, 18205744101, 18237303405, 18268129829, 18298221998, 18327578452,
  18356197641, 18384077913, 18411217507, 18437614542, 18463267001, 18488172714, 18512329337, 18535734315, 18558389772, 18580297875,
  18601460672, 18621880049, 18641557940, 18660496240, 18678697528, 18696163022, 18712894549, 18728893898, 18744162821, 18758703033,
  18772516211, 18785603996, 18797967990, 18809609712, 18820530691, 18830732417, 18840216342, 18848983881, 18857036411, 18864375223,
  18871001618, 18876916858, 18882122167, 18886618731, 18890407647, 18893490023, 18895866928, 18897539392, 18898508406, 18898774920,
  18898339844, 18897204049, 18895368311, 18892833420, 18889600125, 18885669133, 18881041110, 18875716680, 18869697099, 18862984141,
  18855578171, 18847479624, 18838688776, 18829205860, 18819031181, 18808164880, 18796607052, 18784358478, 18771419152, 18757789023,
  18743467992, 18728455910, 18712752578, 18696357750, 18679271259, 18661492753, 18643021830, 18623858033, 18604000991, 18583450137,
  18562204849, 18540264593, 18517628630, 18494296607, 18470267813, 18445541324, 18420116154, 18393991254, 18367165510, 18339637902,
  18311407179, 18282472022, 18252831040, 18222482769, 18191425844, 18159658649, 18127179488, 18093986586, 18060078347, 18025452965,
  17990108143, 17954041915, 17917252125, 17879736350, 17841492384, 17802517574, 17762809561, 17722365432, 17681182459, 17639257713,
  17596588129, 17553170541, 17509001623, 17464077876, 17418395684, 17371951279, 17324740730, 17276759956, 17228004657, 17178470537,
  17128152906, 17077046866, 17025147298, 16972448848, 16918945909, 16864632612, 16809502797, 16753550003, 16696767438, 16639148043,
  16580684263, 16521368124, 16461191197, 16400144554, 16338218714, 16275403590, 16211688412, 16147061683, 16081510985, 16015022912,
  15947582913, 15879175091, 15809781960, 15739384079, 15667959604, 15595483624, 15521926443, 15447893613, 15373393058, 15298411397,
  15222929647, 15146955749, 15070486823, 14993613563, 14916161670, 14838211429, 14759759829, 14680803816, 14601340296, 14521366130,
  14440878137, 14359873090, 14278341814, 14196286897, 14113704971, 14030592618, 13946946372, 13862762712, 13778031877, 13692756437,
  13606932714, 13520556981, 13433625430, 13346127739, 13258066467, 13169437650, 13080237232, 12990461105, 12900105094, 12809164955,
  12717636373, 12625508033, 12532782408, 12439454960, 12345521071, 12250976040, 12155815086, 12060121115, 11963962505, 11867157917,
  11769716964, 11671619367, 11572859626, 11473447528, 11373361985, 11272597203, 11171242299, 11069196081, 10966452368, 10863004884,
  10758847192, 10653972736, 10548374838, 10442063796, 10335015448, 10227222672, 10118678151, 10009392441, 9899339862, 9788512623,
  9676921433, 9564539354, 9451415579, 9337503249, 9222774108, 9107219151, 8990829101, 8873594461, 8755526341, 8636593829,
  8516786645, 8396094247, 8274505755, 8152032481, 8028640411, 7904317689, 7779052126, 7652865464, 7525728552, 7397576008,
  7268448381, 7138319197, 7007151342, 6874970676, 6741717037, 6607425851, 6472022721, 6335528849, 6197915443, 6059161680,
  5919251651, 5778161082, 5635864495, 5492342994, 5347572944, 5201529845, 5054189973, 4905521018, 4755518942, 4604128415,
  4451317608, 4297052963, 4141298746, 3984016762, 3825167231, 3664706599, 3502589440, 3338766415, 3173196077, 3005806564,
  2836536076, 2665317585, 2492077570, 2316735341, 2139202472, 1959380402, 1777163571, 1592420884, 1405011377, 1214772946,
  1021516007, 825018038, 625007379, 421152251, 213032189, 0]

private def c172_m0 : List Nat :=
[0, 136155832, 271720514, 406694171, 541076927, 674868907, 808070236, 940681039, 1072701441, 1204131567,
  1334971541, 1465221487, 1594881528, 1723951786, 1852432384, 1980323442, 2107625080, 2234337417, 2360460569, 2485994653,
  2610939781, 2735296066, 2859063618, 2982242545, 3104832953, 3226834948, 3348248640, 3469074135, 3589311536, 3708960943,
  3828022452, 3946496156, 4064382144, 4181680500, 4298391308, 4414514647, 4530050591, 4644999210, 4759360569, 4873134727,
  4986321738, 5098921652, 5210934512, 5322360356, 5433199215, 5543451116, 5653116078, 5762194115, 5870685233, 5978589433,
  6085906709, 6192637049, 6298780433, 6404336834, 6509306216, 6613688535, 6717483739, 6820691768, 6923312552, 7025346012,
  7126792059, 7227650596, 7327921515, 7427604698, 7526700017, 7625207332, 7723126495, 7820457344, 7917199706, 8013353395,
  8108918213, 8203893950, 8298280382, 8392077272, 8485284367, 8577901403, 8669928098, 8761364156, 8852209266, 8942463099,
  9032125311, 9121195538, 9209673400, 9297558498, 9384850413, 9471548706, 9557652919, 9643162572, 9728077163, 9812396165,
  9896119028, 9979245178, 10061774013, 10143704904, 10225037194, 10305770196, 10385903191, 10465435429, 10544366123, 10622694452,
  10700419555, 10777540530, 10854056432, 10929966271, 11005269006, 11079963544, 11154048735, 11227523367, 11300386160, 11372635761,
  11444270733, 11515289546, 11585690564, 11655472022, 11724635288, 11793181711, 11861112622, 11928429336, 11995133506, 12061226936,
  12126710869, 12191586530, 12255855103, 12319517778, 12382575727, 12445030106, 12506882051, 12568132657, 12628783025, 12688834239,
  12748287366, 12807143453, 12865403505, 12923068481, 12980139377, 13036617223, 13092502924, 13147797340, 13202501422, 13256616076,
  13310142216, 13363080878, 13415432884, 13467199009, 13518380038, 13568976796, 13618990030, 13668420471, 13717268829, 13765535797,
  13813222049, 13860328270, 13906855126, 13952803233, 13998173190, 14042965607, 14087181074, 14130820224, 14173883609, 14216371667,
  14258284879, 14299623707, 14340389138, 14380581140, 14420200147, 14459246573, 14497720813, 14535623240, 14572954208, 14609714050,
  14645903078, 14681521549, 14716569734, 14751047882, 14784956221, 14818294958, 14851064277, 14883264306, 14914895185, 14945957034,
  14976449949, 15006374004, 15035729213, 15064515603, 15092733180, 15120381925, 15147461795, 15173972724, 15199914621, 15225287370,
  15250090791, 15274324719, 15297988963, 15321083306, 15343607506, 15365561294, 15386944885, 15407758890, 15428002861, 15447676410,
  15466779033, 15485310197, 15503269428, 15520656133, 15537469688, 15553709992, 15569376355, 15584468055, 15598984339, 15612924420,
  15626287477, 15639072655, 15651279165, 15662906081, 15673952441, 15684417246, 15694299564, 15703598320, 15712312399, 15720440755,
  15727982191, 15734935803, 15741300421, 15747074716, 15752257314, 15756846797, 15760841698, 15764240624, 15767042010, 15769244240,
  15770845646, 15771844508, 15772239179, 15772027826, 15771208556, 15769779418, 15767738596, 15765084117, 15761813639, 15757925068,
  15753416170, 15748284506, 15742527804, 15736143452, 15729129062, 15721481826, 15713199075, 15704277988, 15694715640, 15684509030,
  15673655032, 15662150392, 15649991763, 15637175681, 15623698558, 15609556690, 15594746206, 15579263234, 15563103602, 15546262977,
  15528736855, 15510520552, 15491609186, 15471997674, 15451680708, 15430652746, 15408907990, 15386440435, 15363243692, 15339311049,
  15314635443, 15289209422, 15263025107, 15236074150, 15208347677, 15179836248, 15150529714, 15120417161, 15089486793, 15057725773,
  15025120038, 14991654013, 14957310266, 14922068978, 14885906310, 14849359277, 14812426174, 14775105270, 14737394825, 14699354678,
  14661012075, 14622272595, 14583134435, 14543591506, 14503646233, 14463296757, 14422541198, 14381377655, 14339799821, 14297810147,
  14255406672, 14212587415, 14169350374, 14125689003, 14081596673, 14037080426, 13992147389, 13946776951, 13900962253, 13854719842,
  13808042827, 13760933747, 13713414292, 13665448685, 13617029783, 13568160078, 13518846997, 13469078335, 13418851663, 13368164511,
  13317014402, 13265398816, 13213320308, 13160776329, 13107759125, 13054266040, 13000299661, 12945857301, 12890946879, 12835555014,
  12779662718, 12723277931, 12666397768, 12609112923, 12551249092, 12492886558, 12434022307, 12374653282, 12314776385, 12254388475,
  12193486368, 12132066833, 12070120693, 12007650531, 11944652976, 11881124607, 11817061954, 11752461493, 11687313459, 11621620420,
  11555378691, 11488584543, 11421234163, 11353317226, 11284836287, 11215787377, 11146166437, 11075969354, 11005191948, 10933829971,
  10861879103, 10789328025, 10716179205, 10642428100, 10568070086, 10493100458, 10417514429, 10341394901, 10264810245, 10187579118,
  10109711126, 10031185985, 9951998188, 9872157516, 9791642875, 9710448465, 9628663396, 9546186468, 9463011494, 9379132191,
  9294542114, 9209234700, 9123203264, 9036458095, 8948975023, 8860746918, 8771766455, 8682044179, 8591554402, 8500289324,
  8408259644, 8315438414, 8221874816, 8127521981, 8032351642, 7936354783, 7839522114, 7741844126, 7643331917, 7543954563,
  7443701769, 7342562980, 7240527302, 7137606031, 7033765137, 6928992748, 6823276659, 6716638593, 6609049383, 6500443627,
  6390861853, 6280277567, 6168653633, 6056015888, 5942304148, 5827553812, 5711690458, 5594735260, 5476659397, 5357442016,
  5237067175, 5115510566, 4992746675, 4868756568, 4743516569, 4617002135, 4489189495, 4360046290, 4229568430, 4097700527,
  3964410691, 3829665298, 3693428542, 3555662151, 3416326260, 3275377221, 3132769505, 2988453662, 2842388119, 2694500872,
  2544729965, 2393008190, 2239261821, 2083409932, 1925363822, 1765024605, 1602286329, 1437017422, 1269076323, 1098300161,
  924498328, 747446870, 566871978, 382438292, 193718184, 0]

private def c172_out : List Nat :=
[0, 136154236, 271717332, 406689412, 541070601, 674861023, 808060803, 940670067, 1072688939, 1204117544,
  1334956007, 1465204451, 1594863000, 1723931776, 1852410901, 1980300496, 2107600681, 2234311574, 2360433293, 2485965953,
  2610909667, 2735264548, 2859030705, 2982208247, 3104797280, 3226797910, 3348210247, 3469034396, 3589270461, 3708918542,
  3827978735, 3946451133, 4064335825, 4181632895, 4298342427, 4414464500, 4529999188, 4644946561, 4759306684, 4873079616,
  4986265411, 5098864119, 5210875783, 5322300441, 5433138124, 5543388859, 5653052665, 5762129556, 5870619539, 5978522613,
  6085838773, 6192568007, 6298710296, 6404265612, 6509233919, 6613615173, 6717409322, 6820616306, 6923236055, 7025268490,
  7126713522, 7227571054, 7327840979, 7427523178, 7526617522, 7625123873, 7723042082, 7820371987, 7917113415, 8013266180,
  8108830084, 8203804917, 8298190455, 8391986461, 8485192683, 8577808855, 8669834697, 8761269912, 8852114189, 8942367199,
  9032028597, 9121098021, 9209575090, 9297459405, 9384750547, 9471448077, 9557551537, 9643060447, 9727974304, 9812292583,
  9896014733, 9979140180, 10061668322, 10143598530, 10224930147, 10305662485, 10385794827, 10465326421, 10544256482, 10622584187,
  10700308676, 10777429047, 10853944355, 10929853609, 11005155769, 11079849742, 11153934378, 11227408465, 11300270723, 11372519798,
  11444154254, 11515172561, 11585573083, 11655354055, 11724516844, 11793062799, 11860993253, 11928309519, 11995013251, 12061106251,
  12126589764, 12191465014, 12255733185, 12319395467, 12382453033, 12444907038, 12506758618, 12568008868, 12628658889, 12688709765,
  12748162562, 12807018328, 12865278068, 12922942741, 12980013342, 13036490902, 13092376326, 13147670473, 13202374295, 13256488696,
  13310014592, 13362953018, 13415304796, 13467070701, 13518251519, 13568848073, 13618861112, 13668291365, 13717139544, 13765406340,
  13813092428, 13860198493, 13906725200, 13952673167, 13998042991, 14042835283, 14087050632, 14130689672, 14173752954, 14216240916,
  14258154040, 14299492788, 14340258146, 14380450082, 14420069030, 14459115404, 14497589599, 14535491989, 14572822927, 14609582746,
  14645771758, 14681390220, 14716438402, 14750916554, 14784824904, 14818163659, 14850933003, 14883133063, 14914763980, 14945825874,
  14976318840, 15006242953, 15035598226, 15064384687, 15092602341, 15120251169, 15147331129, 15173842154, 15199784153, 15225157011,
  15249960547, 15274194596, 15297858967, 15320953444, 15343477784, 15365431718, 15386815461, 15407629623, 15427873758, 15447547477,
  15466650275, 15485181620, 15503141037, 15520527934, 15537341687, 15553582195, 15569248767, 15584340682, 15598857187, 15612797494,
  15626160782, 15638946197, 15651152949, 15662780113, 15673826726, 15684291790, 15694174372, 15703473397, 15712187751, 15720316387,
  15727858108, 15734812011, 15741176924, 15746951520, 15752134424, 15756724218, 15760719435, 15764118682, 15766920394, 15769122955,
  15770724697, 15771723899, 15772118916, 15771907913, 15771088999, 15769660221, 15767619764, 15764965655, 15761695551, 15757807359,
  15753298844, 15748167569, 15742411259, 15736027305, 15729013317, 15721366487, 15713084146, 15704163474, 15694601546, 15684395360,
  15673541791, 15662037584, 15649879392, 15637063751, 15623587074, 15609445656, 15594635626, 15579153112, 15562993942, 15546153783,
  15528628132, 15510412303, 15491501416, 15471890387, 15451573908, 15430546437, 15408802176, 15386335120, 15363138880, 15339206744,
  15314531648, 15289106141, 15262922345, 15235971911, 15208245964, 15179735065, 15150429064, 15120317048, 15089387221, 15057626746,
  15025021559, 14991556086, 14957212895, 14921972167, 14885810061, 14849263591, 14812331051, 14775010710, 14737300828, 14699261244,
  14660919204, 14622180287, 14583042690, 14543500324, 14503555614, 14463206701, 14422451705, 14381288725, 14339711454, 14297722343,
  14255319431, 14212500737, 14169264259, 14125603451, 14081511684, 14036996000, 13992063526, 13946693651, 13900879516, 13854637668,
  13807961216, 13760852699, 13713333806, 13665368762, 13616950423, 13568081281, 13518768763, 13469000664, 13418774554, 13368087965,
  13316938419, 13265323396, 13213245451, 13160702034, 13107685392, 13054192869, 13000227053, 12945785256, 12890875397, 12835484095,
  12779592362, 12723208138, 12666328538, 12609044256, 12551180988, 12492819017, 12433955328, 12374586866, 12314710532, 12254323185,
  12193421640, 12132002668, 12070057090, 12007587491, 11944590499, 11881062693, 11817000603, 11752400705, 11687253233, 11621560757,
  11555319591, 11488526006, 11421176189, 11353259815, 11284779439, 11215731092, 11146110715, 11075914195, 11005137352, 10933775938,
  10861825633, 10789275118, 10716126861, 10642376319, 10568018868, 10493049803, 10417464337, 10341345371, 10264761278, 10187530714,
  10109663285, 10031138706, 9951951472, 9872111363, 9791597285, 9710403437, 9628618931, 9546142566, 9462968155, 9379089415,
  9294499901, 9209193050, 9123162177, 9036417571, 8948935062, 8860707520, 8771727619, 8682005906, 8591516692, 8500252177,
  8408223060, 8315402393, 8221839358, 8127487086, 8032317310, 7936321014, 7839488908, 7741811483, 7643299837, 7543923046,
  7443670815, 7342532589, 7240497474, 7137576766, 7033736435, 6928964609, 6823249082, 6716611579, 6609022932, 6500417738,
  6390836526, 6280252803, 6168629432, 6055992250, 5942281073, 5827531300, 5711668509, 5594713874, 5476638574, 5357421756,
  5237047477, 5115491431, 4992728103, 4868738558, 4743499122, 4616985251, 4489173174, 4360030532, 4229553234, 4097685894,
  3964396621, 3829651791, 3693415598, 3555649770, 3416314441, 3275365964, 3132758811, 2988443531, 2842378551, 2694491867,
  2544721523, 2393000311, 2239254505, 2083403179, 1925357632, 1765018977, 1602281264, 1437012920, 1269072383, 1098296784,
  924495513, 747444618, 566870289, 382437166, 193717621, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 455 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 325 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 85369749 86031530 1000000 tailC_130_1024 325 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 198077682809 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    198077682809 * 661781 ^ 60 ≤ 4 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 455, (runPrimalTours 455 130 1024 60 (gsInitList180 455)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 455) (b := 130) (epsP := 1024) (s_sub_b := 325) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 85369749) (bp := 86031530) (p := 661781) (q := 1000000)
    (D := 1000000000) (A := 198077682809) (B := 4) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 455 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 283) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 455 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 283) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 455 172 44000 23 u130 = c172_out := by
  have ha0 : runPrimalTours 455 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 455 172 44000 23 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 455 172 44000 t u130) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 455 172 44000 14 9 u130).trans
        ((congrArg (runPrimalTours 455 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 455 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 455 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 136154234 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 455 W14_D_FIN W14_EPS_172 (runCone 455 w14OuterCone c172_out) = 136154234 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 136154234 D24 (578419 * 578419) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 455 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 455 455 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 455 455 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 455, (gsSchedUQ24_180 455 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 455 w14OuterStages = (runPrimalTours 455 172 W14_EPS_172 23 (runPrimalTours 455 130 W14_EPS_PRE 60 (gsInitList180 455))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 455 w14OuterStages = (runPrimalTours 455 172 44000 23 (runPrimalTours 455 130 1024 60 (gsInitList180 455))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 455 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 455) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 455) (le_refl 455)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 455) (le_refl 455)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 136154234 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 455 W14_D_FIN W14_EPS_172
            (runCone 455 w14OuterCone (gsSchedUQ24_180 455 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 455 W14_D_FIN W14_EPS_172 (runCone 455 w14OuterCone c172_out) := hmono_n
      _ = 136154234 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((136154234 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((578419 * 578419 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
