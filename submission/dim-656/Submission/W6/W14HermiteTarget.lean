import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 656` Hermite Multiplier (`gamma = 3352911 / 10000 = 335.291100`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x10 -> 171x2 -> 172x16` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `195118919` (`gamma_exact = 335.290368 <= 335.291100`).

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
def W14_GAMMA_NUM : Nat := 3352911
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 10 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 16 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨343, 172, W14_EPS_172⟩
  , ⟨172, 172, W14_EPS_172⟩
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
[0, 1654456640, 3303861504, 4948214592, 6587515904, 8221765440, 9850963200, 11475109184, 13094203392, 14708245824,
  16317236480, 17921175360, 19520062464, 21113897792, 22702681344, 24286413120, 25865093120, 27438721344, 29007297792, 30570822464,
  32129295360, 33682716480, 35231085824, 36774403392, 38312669184, 39845883200, 41374045440, 42897155904, 44415214592, 45928221504,
  47436176640, 48939080000, 50436931584, 51929731392, 53417479424, 54900175680, 56377820160, 57850412864, 59317953792, 60780442944,
  62237880320, 63690265920, 65137599744, 66579881792, 68017112064, 69449290560, 70876417280, 72298492224, 73715515392, 75127486784,
  76534406400, 77936274240, 79333090304, 80724854592, 82111567104, 83493227840, 84869836800, 86241393984, 87607899392, 88969353024,
  90325754880, 91677104960, 93023403264, 94364649792, 95700844544, 97031987520, 98358078720, 99679118144, 100995105792, 102306041664,
  103611925760, 104912758080, 106208538624, 107499267392, 108784944384, 110065569600, 111341143040, 112611664704, 113877134592, 115137552704,
  116392919040, 117643233600, 118888496384, 120128707392, 121363866624, 122593974080, 123819029760, 125039033664, 126253985792, 127463886144,
  128668734720, 129868531520, 131063276544, 132252969792, 133437611264, 134617200960, 135791738880, 136961225024, 138125659392, 139285041984,
  140439372800, 141588651840, 142732879104, 143872054592, 145006178304, 146135250240, 147259270400, 148378238784, 149492155392, 150601020224,
  151704833280, 152803594560, 153897304064, 154985961792, 156069567744, 157148121920, 158221624320, 159290074944, 160353473792, 161411820864,
  162465116160, 163513359680, 164556551424, 165594691392, 166627779584, 167655816000, 168678800640, 169696733504, 170709614592, 171717443904,
  172720221440, 173717947200, 174710621184, 175698243392, 176680813824, 177658332480, 178630799360, 179598214464, 180560577792, 181517889344,
  182470149120, 183417357120, 184359513344, 185296617792, 186228670464, 187155671360, 188077620480, 188994517824, 189906363392, 190813157184,
  191714899200, 192611589440, 193503227904, 194389814592, 195271349504, 196147832640, 197019264000, 197885643584, 198746971392, 199603247424,
  200454471680, 201300644160, 202141764864, 202977833792, 203808850944, 204634816320, 205455729920, 206271591744, 207082401792, 207888160064,
  208688866560, 209484521280, 210275124224, 211060675392, 211841174784, 212616622400, 213387018240, 214152362304, 214912654592, 215667895104,
  216418083840, 217163220800, 217903305984, 218638339392, 219368321024, 220093250880, 220813128960, 221527955264, 222237729792, 222942452544,
  223642123520, 224336742720, 225026310144, 225710825792, 226390289664, 227064701760, 227734062080, 228398370624, 229057627392, 229711832384,
  230360985600, 231005087040, 231644136704, 232278134592, 232907080704, 233530975040, 234149817600, 234763608384, 235372347392, 235976034624,
  236574670080, 237168253760, 237756785664, 238340265792, 238918694144, 239492070720, 240060395520, 240623668544, 241181889792, 241735059264,
  242283176960, 242826242880, 243364257024, 243897219392, 244425129984, 244947988800, 245465795840, 245978551104, 246486254592, 246988906304,
  247486506240, 247979054400, 248466550784, 248948995392, 249426388224, 249898729280, 250366018560, 250828256064, 251285441792, 251737575744,
  252184657920, 252626688320, 253063666944, 253495593792, 253922468864, 254344292160, 254761063680, 255172783424, 255579451392, 255981067584,
  256377632000, 256769144640, 257155605504, 257537014592, 257913371904, 258284677440, 258650931200, 259012133184, 259368283392, 259719381824,
  260065428480, 260406423360, 260742366464, 261073257792, 261399097344, 261719885120, 262035621120, 262346305344, 262651937792, 262952518464,
  263248047360, 263538524480, 263823949824, 264104323392, 264379645184, 264649915200, 264915133440, 265175299904, 265430414592, 265680477504,
  265925488640, 266165448000, 266400355584, 266630211392, 266855015424, 267074767680, 267289468160, 267499116864, 267703713792, 267903258944,
  268097752320, 268287193920, 268471583744, 268650921792, 268825208064, 268994442560, 269158625280, 269317756224, 269471835392, 269620862784,
  269764838400, 269903762240, 270037634304, 270166454592, 270290223104, 270408939840, 270522604800, 270631217984, 270734779392, 270833289024,
  270926746880, 271015152960, 271098507264, 271176809792, 271250060544, 271318259520, 271381406720, 271439502144, 271492545792, 271540537664,
  271583477760, 271621366080, 271654202624, 271681987392, 271704720384, 271722401600, 271735031040, 271742608704, 271745134592, 271742608704,
  271735031040, 271722401600, 271704720384, 271681987392, 271654202624, 271621366080, 271583477760, 271540537664, 271492545792, 271439502144,
  271381406720, 271318259520, 271250060544, 271176809792, 271098507264, 271015152960, 270926746880, 270833289024, 270734779392, 270631217984,
  270522604800, 270408939840, 270290223104, 270166454592, 270037634304, 269903762240, 269764838400, 269620862784, 269471835392, 269317756224,
  269158625280, 268994442560, 268825208064, 268650921792, 268471583744, 268287193920, 268097752320, 267903258944, 267703713792, 267499116864,
  267289468160, 267074767680, 266855015424, 266630211392, 266400355584, 266165448000, 265925488640, 265680477504, 265430414592, 265175299904,
  264915133440, 264649915200, 264379645184, 264104323392, 263823949824, 263538524480, 263248047360, 262952518464, 262651937792, 262346305344,
  262035621120, 261719885120, 261399097344, 261073257792, 260742366464, 260406423360, 260065428480, 259719381824, 259368283392, 259012133184,
  258650931200, 258284677440, 257913371904, 257537014592, 257155605504, 256769144640, 256377632000, 255981067584, 255579451392, 255172783424,
  254761063680, 254344292160, 253922468864, 253495593792, 253063666944, 252626688320, 252184657920, 251737575744, 251285441792, 250828256064,
  250366018560, 249898729280, 249426388224, 248948995392, 248466550784, 247979054400, 247486506240, 246988906304, 246486254592, 245978551104,
  245465795840, 244947988800, 244425129984, 243897219392, 243364257024, 242826242880, 242283176960, 241735059264, 241181889792, 240623668544,
  240060395520, 239492070720, 238918694144, 238340265792, 237756785664, 237168253760, 236574670080, 235976034624, 235372347392, 234763608384,
  234149817600, 233530975040, 232907080704, 232278134592, 231644136704, 231005087040, 230360985600, 229711832384, 229057627392, 228398370624,
  227734062080, 227064701760, 226390289664, 225710825792, 225026310144, 224336742720, 223642123520, 222942452544, 222237729792, 221527955264,
  220813128960, 220093250880, 219368321024, 218638339392, 217903305984, 217163220800, 216418083840, 215667895104, 214912654592, 214152362304,
  213387018240, 212616622400, 211841174784, 211060675392, 210275124224, 209484521280, 208688866560, 207888160064, 207082401792, 206271591744,
  205455729920, 204634816320, 203808850944, 202977833792, 202141764864, 201300644160, 200454471680, 199603247424, 198746971392, 197885643584,
  197019264000, 196147832640, 195271349504, 194389814592, 193503227904, 192611589440, 191714899200, 190813157184, 189906363392, 188994517824,
  188077620480, 187155671360, 186228670464, 185296617792, 184359513344, 183417357120, 182470149120, 181517889344, 180560577792, 179598214464,
  178630799360, 177658332480, 176680813824, 175698243392, 174710621184, 173717947200, 172720221440, 171717443904, 170709614592, 169696733504,
  168678800640, 167655816000, 166627779584, 165594691392, 164556551424, 163513359680, 162465116160, 161411820864, 160353473792, 159290074944,
  158221624320, 157148121920, 156069567744, 154985961792, 153897304064, 152803594560, 151704833280, 150601020224, 149492155392, 148378238784,
  147259270400, 146135250240, 145006178304, 143872054592, 142732879104, 141588651840, 140439372800, 139285041984, 138125659392, 136961225024,
  135791738880, 134617200960, 133437611264, 132252969792, 131063276544, 129868531520, 128668734720, 127463886144, 126253985792, 125039033664,
  123819029760, 122593974080, 121363866624, 120128707392, 118888496384, 117643233600, 116392919040, 115137552704, 113877134592, 112611664704,
  111341143040, 110065569600, 108784944384, 107499267392, 106208538624, 104912758080, 103611925760, 102306041664, 100995105792, 99679118144,
  98358078720, 97031987520, 95700844544, 94364649792, 93023403264, 91677104960, 90325754880, 88969353024, 87607899392, 86241393984,
  84869836800, 83493227840, 82111567104, 80724854592, 79333090304, 77936274240, 76534406400, 75127486784, 73715515392, 72298492224,
  70876417280, 69449290560, 68017112064, 66579881792, 65137599744, 63690265920, 62237880320, 60780442944, 59317953792, 57850412864,
  56377820160, 54900175680, 53417479424, 51929731392, 50436931584, 48939080000, 47436176640, 45928221504, 44415214592, 42897155904,
  41374045440, 39845883200, 38312669184, 36774403392, 35231085824, 33682716480, 32129295360, 30570822464, 29007297792, 27438721344,
  25865093120, 24286413120, 22702681344, 21113897792, 19520062464, 17921175360, 16317236480, 14708245824, 13094203392, 11475109184,
  9850963200, 8221765440, 6587515904, 4948214592, 3303861504, 1654456640, 0]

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

private def tailC_170_44000 : List Nat :=
[50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283,
  49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360,
  48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974,
  47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144,
  46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797,
  45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117,
  43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142,
  42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010,
  41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069,
  39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796,
  37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036,
  35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574,
  32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911,
  29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229,
  26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163,
  21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857,
  13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 236507459, 472295434, 707363927, 941712940, 1175342474, 1408252530, 1640443110, 1871914215, 2102665846,
  2332698004, 2562010691, 2790603907, 3018477653, 3245631930, 3472066738, 3697782077, 3922777948, 4147054351, 4370611286,
  4593448752, 4815566749, 5036965276, 5257644333, 5477603919, 5696844032, 5915364671, 6133165835, 6350247522, 6566609731,
  6782252460, 6997175706, 7211379468, 7424863743, 7637628528, 7849673822, 8060999621, 8271605923, 8481492725, 8690660023,
  8899107815, 9106836098, 9313844869, 9520134124, 9725703861, 9930554075, 10134684764, 10338095925, 10540787554, 10742759647,
  10944012202, 11144545215, 11344358684, 11543452605, 11741826975, 11939481791, 12136417050, 12332632749, 12528128886, 12722905458,
  12916962463, 13110299898, 13302917761, 13494816051, 13685994765, 13876453902, 14066193461, 14255213440, 14443513838, 14631094655,
  14817955890, 15004097542, 15189519612, 15374222100, 15558205006, 15741468330, 15924012074, 16105836239, 16286940826, 16467325837,
  16646991274, 16825937139, 17004163435, 17181670164, 17358457330, 17534524936, 17709872986, 17884501484, 18058410434, 18231599840,
  18404069707, 18575820041, 18746850846, 18917162128, 19086753893, 19255626147, 19423778896, 19591212147, 19757925906, 19923920181,
  20089194978, 20253750305, 20417586169, 20580702578, 20743099539, 20904777060, 21065735149, 21225973815, 21385493065, 21544292907,
  21702373349, 21859734400, 22016376067, 22172298359, 22327501283, 22481984847, 22635749059, 22788793926, 22941119455, 23092725653,
  23243612527, 23393780083, 23543228326, 23691957262, 23839966896, 23987257233, 24133828276, 24279680028, 24424812492, 24569225669,
  24712919560, 24855894165, 24998149483, 25139685512, 25280502249, 25420599690, 25559977828, 25698636657, 25836576168, 25973796350,
  26110297192, 26246078680, 26381140798, 26515483531, 26649106861, 26782010769, 26914195236, 27045660241, 27176405764, 27306431783,
  27435738276, 27564325221, 27692192596, 27819340378, 27945768545, 28071477074, 28196465944, 28320735132, 28444284617, 28567114377,
  28689224392, 28810614642, 28931285108, 29051235771, 29170466614, 29288977619, 29406768770, 29523840053, 29640191453, 29755822957,
  29870734554, 29984926232, 30098397983, 30211149798, 30323181670, 30434493593, 30545085563, 30654957576, 30764109632, 30872541729,
  30980253869, 31087246055, 31193518290, 31299070580, 31403902932, 31508015355, 31611407859, 31714080456, 31816033159, 31917265982,
  32017778942, 32117572056, 32216645344, 32314998826, 32412632523, 32509546460, 32605740660, 32701215150, 32795969956, 32890005107,
  32983320632, 33075916562, 33167792928, 33258949763, 33349387101, 33439104976, 33528103423, 33616382479, 33703942180, 33790782564,
  33876903668, 33962305532, 34046988194, 34130951694, 34214196072, 34296721367, 34378527619, 34459614868, 34539983154, 34619632517,
  34698562996, 34776774629, 34854267456, 34931041514, 35007096840, 35082433470, 35157051440, 35230950784, 35304131534, 35376593722,
  35448337378, 35519362531, 35589669207, 35659257430, 35728127223, 35796278606, 35863711597, 35930426211, 35996422460, 36061700353,
  36126259896, 36190101092, 36253223940, 36315628435, 36377314568, 36438282325, 36498531689, 36558062637, 36616875142, 36674969170,
  36732344682, 36789001634, 36844939975, 36900159646, 36954660583, 37008442714, 37061505959, 37113850230, 37165475429, 37216381450,
  37266568178, 37316035486, 37364783237, 37412811281, 37460119458, 37506707593, 37552575497, 37597722966, 37642149780, 37685855701,
  37728840508, 37771104000, 37812645991, 37853466314, 37893564815, 37932941359, 37971595829, 38009528120, 38046738141, 38083225816,
  38118991082, 38154033892, 38188354210, 38221952013, 38254827292, 38286980049, 38318410298, 38349118063, 38379103381, 38408366298,
  38436906871, 38464725167, 38491821261, 38518195238, 38543847192, 38568777225, 38592985447, 38616471976, 38639236936, 38661280459,
  38682602683, 38703203753, 38723083819, 38742243038, 38760681570, 38778399581, 38795397241, 38811674724, 38827232209, 38842069876,
  38856187916, 38869586530, 38882265922, 38894226297, 38905467860, 38915990817, 38925795374, 38934881737, 38943250112, 38950900708,
  38957833733, 38964049392, 38969547890, 38974329427, 38978394201, 38981742406, 38984374234, 38986289873, 38987489505, 38987973308,
  38987741456, 38986794117, 38985131452, 38982753619, 38979660767, 38975853042, 38971330583, 38966093522, 38960141980, 38953476071,
  38946095900, 38938001561, 38929193140, 38919670711, 38909434337, 38898484069, 38886819947, 38874441999, 38861350239, 38847544668,
  38833025274, 38817792031, 38801844897, 38785183813, 38767808706, 38749719484, 38730916038, 38711398241, 38691165947, 38670218991,
  38648557186, 38626180325, 38603088179, 38579280496, 38554757001, 38529517394, 38503561350, 38476888516, 38449498512, 38421390930,
  38392565333, 38363021252, 38332758188, 38301775606, 38270072937, 38237649575, 38204504875, 38170638153, 38136048681, 38100735689,
  38064698359, 38027935827, 37990447175, 37952231432, 37913287570, 37873614499, 37833211066, 37792076048, 37750208150, 37707605997,
  37664268129, 37620192996, 37575378946, 37529824218, 37483526931, 37436485067, 37388696458, 37340158759, 37290869415, 37240830550,
  37190044331, 37138512806, 37086237861, 37033221429, 36979465407, 36924972373, 36869743545, 36813780750, 36757085777, 36699660378,
  36641506268, 36582625124, 36523018586, 36462688257, 36401635657, 36339862314, 36277369718, 36214159321, 36150232538, 36085590746,
  36020235236, 35954167308, 35887388226, 35819899213, 35751701455, 35682796049, 35613184103, 35542866686, 35471844828, 35400119520,
  35327691711, 35254562313, 35180732196, 35106202136, 35030972923, 34955045306, 34878419992, 34801097647, 34723078894, 34644364991,
  34564957711, 34484857418, 34404064549, 34322579379, 34240402141, 34157533140, 34073972517, 33989720367, 33904777470, 33819143822,
  33732819371, 33645804018, 33558097613, 33469699959, 33380610809, 33290829996, 33200357168, 33109191923, 33017333804, 32924782439,
  32831537263, 32737597653, 32642963074, 32547632789, 32451606444, 32354883327, 32257462515, 32159343023, 32060523801, 31961003735,
  31860781804, 31759856759, 31658227280, 31555891976, 31452849383, 31349098136, 31244636619, 31139463136, 31033575912, 30926973351,
  30819653646, 30711614502, 30602853952, 30493369840, 30383159743, 30272221455, 30160552323, 30048149988, 29935011537, 29821134242,
  29706515174, 29591151268, 29475039358, 29358176118, 29240558049, 29122181536, 29003042809, 28883137938, 28762462841, 28641013220,
  28518784778, 28395772825, 28271972463, 28147378573, 28021985801, 27895788540, 27768780921, 27640956784, 27512309667, 27382832779,
  27252519062, 27121360960, 26989350499, 26856479250, 26722738285, 26588118123, 26452608677, 26316199177, 26178878126, 26040633106,
  25901450711, 25761316390, 25620214246, 25478126793, 25335034590, 25190915793, 25045745491, 24899493988, 24752766836, 24605571959,
  24457895976, 24309719904, 24161051684, 24011888435, 23862320853, 23712174638, 23561530075, 23410384153, 23258733818, 23106575976,
  22953907488, 22800725173, 22647025804, 22492800206, 22338050967, 22182774719, 22026968044, 21870627475, 21713749493, 21556324335,
  21398354574, 21239836529, 21080766474, 20921140601, 20760948588, 20600192994, 20438869855, 20276975115, 20114504666, 19951454333,
  19787819872, 19623596968, 19458774306, 19293354359, 19127332589, 18960704377, 18793465024, 18625609747, 18457221453, 18288368521,
  18118869611, 17948734336, 17777942417, 17606488354, 17434381934, 17261602069, 17088142965, 16914093739, 16739353199, 16563915164,
  16387773358, 16210921344, 16033352566, 15855060346, 15676054982, 15496312312, 15315825214, 15134586371, 14952606339, 14769859438,
  14586337877, 14402052365, 14216975964, 14031157867, 13844551215, 13657127752, 13468878473, 13279794101, 13089865139, 12899102696,
  12707475862, 12514974356, 12321587636, 12127304823, 11932137227, 11736050835, 11539033791, 11341073906, 11142192922, 10942361688,
  10741514822, 10539692873, 10336869367, 10133007190, 9928132201, 9722184240, 9515198732, 9307101280, 9097913086, 8887605358,
  8676157273, 8463552922, 8249768031, 8034777122, 7818561299, 7601096927, 7382359506, 7162325312, 6940962035, 6718265637,
  6494180788, 6268675659, 6041716692, 5813268153, 5583291847, 5351747994, 5118593040, 4883781558, 4647264211, 4408999551,
  4168915716, 3926950906, 3683038093, 3437103756, 3189067205, 2938840014, 2686323622, 2431412469, 2173975460, 1913871631,
  1650938878, 1384987617, 1115795326, 843090345, 566540895, 285726510, 0]

private def eVec130 : List Nat :=
[0, 6510023, 13006733, 19490003, 25959705, 32415713, 38857900, 45286142, 51700312, 58100287,
  64485942, 70857156, 77213804, 83555765, 89882917, 96195140, 102492313, 108774317, 115041033, 121292342,
  127528126, 133748268, 139952651, 146141160, 152313679, 158470093, 164610288, 170734150, 176841567, 182932425,
  189006614, 195064022, 201104538, 207128054, 213134458, 219123644, 225095503, 231049927, 236986810, 242906045,
  248807528, 254691153, 260556817, 266404415, 272233845, 278045004, 283837792, 289612106, 295367847, 301104914,
  306823210, 312522635, 318203091, 323864483, 329506712, 335129684, 340733303, 346317476, 351882107, 357427104,
  362952374, 368457827, 373943369, 379408912, 384854365, 390279639, 395684645, 401069296, 406433505, 411777184,
  417100249, 422402614, 427684194, 432944907, 438184668, 443403395, 448601006, 453777421, 458932559, 464066340,
  469178685, 474269515, 479338754, 484386323, 489412147, 494416150, 499398256, 504358392, 509296483, 514212458,
  519106243, 523977766, 528826958, 533653747, 538458064, 543239840, 547999007, 552735498, 557449245, 562140182,
  566808244, 571453366, 576075483, 580674533, 585250452, 589803179, 594332651, 598838808, 603321590, 607780938,
  612216793, 616629096, 621017790, 625382819, 629724126, 634041657, 638335355, 642605168, 646851042, 651072924,
  655270761, 659444504, 663594100, 667719501, 671820656, 675897516, 679950034, 683978163, 687981855, 691961064,
  695915745, 699845854, 703751345, 707632176, 711488304, 715319686, 719126282, 722908049, 726664948, 730396940,
  734103985, 737786045, 741443083, 745075061, 748681943, 752263693, 755820277, 759351660, 762857808, 766338689,
  769794270, 773224519, 776629405, 780008899, 783362970, 786691589, 789994729, 793272361, 796524458, 799750996,
  802951947, 806127286, 809276991, 812401037, 815499402, 818572063, 821618998, 824640188, 827635612, 830605251,
  833549086, 836467098, 839359272, 842225589, 845066034, 847880592, 850669247, 853431987, 856168798, 858879667,
  861564582, 864223532, 866856507, 869463496, 872044490, 874599482, 877128461, 879631423, 882108359, 884559265,
  886984134, 889382962, 891755745, 894102480, 896423164, 898717795, 900986372, 903228893, 905445359, 907635770,
  909800128, 911938433, 914050690, 916136899, 918197066, 920231194, 922239288, 924221354, 926177397, 928107425,
  930011444, 931889463, 933741490, 935567534, 937367604, 939141712, 940889867, 942612081, 944308366, 945978735,
  947623200, 949241776, 950834476, 952401315, 953942309, 955457473, 956946825, 958410380, 959848156, 961260172,
  962646446, 964006997, 965341845, 966651009, 967934511, 969192371, 970424612, 971631255, 972812324, 973967840,
  975097829, 976202314, 977281319, 978334871, 979362994, 980365714, 981343059, 982295055, 983221729, 984123110,
  984999226, 985850106, 986675778, 987476274, 988251622, 989001854, 989727000, 990427093, 991102163, 991752243,
  992377367, 992977566, 993552875, 994103327, 994628957, 995129800, 995605890, 996057263, 996483956, 996886003,
  997263444, 997616314, 997944654, 998248504, 998527903, 998782894, 999013518, 999219819, 999401840, 999559626,
  999693223, 999802676, 999888032, 999949340, 999986646, 1000000000, 999989452, 999955051, 999896848, 999814896,
  999709246, 999579951, 999427063, 999250638, 999050729, 998827391, 998580681, 998310653, 998017365, 997700874,
  997361237, 996998512, 996612758, 996204035, 995772401, 995317916, 994840641, 994340636, 993817963, 993272684,
  992704859, 992114553, 991501827, 990866744, 990209369, 989529764, 988827994, 988104124, 987358218, 986590342,
  985800560, 984988939, 984155544, 983300442, 982423700, 981525383, 980605560, 979664298, 978701663, 977717724,
  976712549, 975686206, 974638763, 973570290, 972480854, 971370525, 970239372, 969087464, 967914871, 966721662,
  965507908, 964273678, 963019042, 961744071, 960448835, 959133405, 957797850, 956442242, 955066652, 953671150,
  952255808, 950820696, 949365886, 947891449, 946397456, 944883978, 943351088, 941798856, 940227355, 938636654,
  937026828, 935397946, 933750081, 932083304, 930397687, 928693302, 926970220, 925228514, 923468255, 921689514,
  919892365, 918076877, 916243124, 914391176, 912521106, 910632985, 908726884, 906802876, 904861032, 902901423,
  900924121, 898929198, 896916724, 894886771, 892839410, 890774713, 888692750, 886593593, 884477313, 882343980,
  880193666, 878026441, 875842375, 873641541, 871424007, 869189844, 866939123, 864671914, 862388287, 860088368,
  857772282, 855440155, 853092109, 850728267, 848348750, 845953678, 843543173, 841117352, 838676332, 836220232,
  833749167, 831263251, 828762600, 826247327, 823717544, 821173363, 818614894, 816042248, 813455533, 810854858,
  808240329, 805612055, 802970140, 800314689, 797645807, 794963596, 792268160, 789559600, 786838017, 784103511,
  781356181, 778596127, 775823446, 773038235, 770240590, 767430608, 764608383, 761774009, 758927580, 756069189,
  753198927, 750316886, 747423156, 744517828, 741600990, 738672732, 735733140, 732782303, 729820306, 726847235,
  723863177, 720868214, 717862432, 714845913, 711818739, 708780994, 705732758, 702674111, 699605135, 696525908,
  693436509, 690337017, 687227509, 684108062, 680978753, 677839657, 674690850, 671532407, 668364401, 665186906,
  661999996, 658803742, 655598216, 652383491, 649159636, 645926721, 642684817, 639433993, 636174317, 632905857,
  629628682, 626342857, 623048449, 619745526, 616434151, 613114390, 609786308, 606449968, 603105434, 599752769,
  596392036, 593023297, 589646613, 586262045, 582869654, 579469501, 576061644, 572646144, 569223059, 565792447,
  562354366, 558908874, 555456027, 551995883, 548528497, 545053926, 541572223, 538083445, 534587646, 531084879,
  527575198, 524058657, 520535308, 517005204, 513468396, 509924936, 506374876, 502818266, 499255156, 495685596,
  492109637, 488527327, 484938715, 481343849, 477742779, 474135551, 470522212, 466902811, 463283410, 459664009,
  456044608, 452425207, 448805806, 445186405, 441567004, 437947603, 434328202, 430708801, 427089400, 423469999,
  419850598, 416231197, 412611796, 408992395, 405372994, 401753593, 398134192, 394514791, 390895390, 387275989,
  383656588, 380037187, 376417786, 372798385, 369178984, 365559583, 361940182, 358320781, 354701380, 351081979,
  347462578, 343843177, 340223776, 336604375, 332984974, 329365573, 325746172, 322126771, 318507370, 314887969,
  311268568, 307649167, 304029766, 300410365, 296790964, 293171562, 289552160, 285932758, 282313356, 278693954,
  275074552, 271455150, 267835748, 264216346, 260596944, 256977542, 253358140, 249738738, 246119336, 242499934,
  238880532, 235261130, 231641728, 228022326, 224402924, 220783522, 217164120, 213544718, 209925316, 206305914,
  202686512, 199067110, 195447708, 191828306, 188208904, 184589502, 180970100, 177350698, 173731296, 170111894,
  166492492, 162873090, 159253688, 155634286, 152014884, 148395482, 144776080, 141156678, 137537276, 133917874,
  130298472, 126679070, 123059668, 119440266, 115820864, 112201462, 108582060, 104962658, 101343256, 97723854,
  94104452, 90485050, 86865648, 83246246, 79626844, 76007442, 72388040, 68768638, 65149236, 61529834,
  57910432, 54291030, 50671628, 47052226, 43432824, 39813422, 36194020, 32574618, 28955216, 25335814,
  21716412, 18097010, 14477608, 10858206, 7238804, 3619402, 0]

private def u130 : List Nat :=
[0, 236507460, 472295435, 707363928, 941712941, 1175342475, 1408252531, 1640443112, 1871914217, 2102665848,
  2332698006, 2562010693, 2790603909, 3018477656, 3245631933, 3472066741, 3697782080, 3922777951, 4147054354, 4370611290,
  4593448756, 4815566753, 5036965280, 5257644337, 5477603923, 5696844036, 5915364676, 6133165840, 6350247527, 6566609736,
  6782252465, 6997175711, 7211379474, 7424863749, 7637628534, 7849673828, 8060999627, 8271605929, 8481492731, 8690660030,
  8899107822, 9106836105, 9313844876, 9520134131, 9725703868, 9930554082, 10134684772, 10338095933, 10540787562, 10742759655,
  10944012210, 11144545223, 11344358692, 11543452614, 11741826984, 11939481800, 12136417059, 12332632758, 12528128895, 12722905467,
  12916962473, 13110299908, 13302917771, 13494816061, 13685994775, 13876453912, 14066193471, 14255213451, 14443513849, 14631094666,
  14817955901, 15004097553, 15189519623, 15374222111, 15558205017, 15741468342, 15924012086, 16105836251, 16286940838, 16467325849,
  16646991286, 16825937151, 17004163447, 17181670177, 17358457343, 17534524949, 17709872999, 17884501497, 18058410447, 18231599853,
  18404069720, 18575820055, 18746850860, 18917162142, 19086753907, 19255626161, 19423778910, 19591212161, 19757925920, 19923920196,
  20089194993, 20253750320, 20417586184, 20580702593, 20743099554, 20904777075, 21065735164, 21225973830, 21385493081, 21544292923,
  21702373365, 21859734416, 22016376083, 22172298375, 22327501299, 22481984863, 22635749075, 22788793943, 22941119472, 23092725670,
  23243612544, 23393780100, 23543228343, 23691957279, 23839966913, 23987257250, 24133828293, 24279680046, 24424812510, 24569225687,
  24712919578, 24855894183, 24998149501, 25139685530, 25280502267, 25420599708, 25559977846, 25698636676, 25836576187, 25973796369,
  26110297211, 26246078699, 26381140817, 26515483550, 26649106880, 26782010788, 26914195255, 27045660260, 27176405784, 27306431803,
  27435738296, 27564325241, 27692192616, 27819340398, 27945768565, 28071477094, 28196465964, 28320735152, 28444284637, 28567114397,
  28689224413, 28810614663, 28931285129, 29051235792, 29170466635, 29288977640, 29406768791, 29523840074, 29640191474, 29755822978,
  29870734575, 29984926253, 30098398004, 30211149820, 30323181692, 30434493615, 30545085585, 30654957598, 30764109654, 30872541751,
  30980253891, 31087246077, 31193518312, 31299070602, 31403902954, 31508015377, 31611407881, 31714080478, 31816033182, 31917266005,
  32017778965, 32117572079, 32216645367, 32314998849, 32412632546, 32509546483, 32605740683, 32701215173, 32795969979, 32890005130,
  32983320655, 33075916585, 33167792951, 33258949786, 33349387124, 33439105000, 33528103447, 33616382503, 33703942204, 33790782588,
  33876903692, 33962305556, 34046988218, 34130951718, 34214196096, 34296721391, 34378527643, 34459614892, 34539983178, 34619632541,
  34698563020, 34776774653, 34854267480, 34931041538, 35007096864, 35082433494, 35157051464, 35230950808, 35304131558, 35376593747,
  35448337403, 35519362556, 35589669232, 35659257455, 35728127248, 35796278631, 35863711622, 35930426236, 35996422485, 36061700378,
  36126259921, 36190101117, 36253223965, 36315628460, 36377314593, 36438282350, 36498531714, 36558062662, 36616875167, 36674969195,
  36732344707, 36789001659, 36844940000, 36900159671, 36954660608, 37008442739, 37061505984, 37113850255, 37165475454, 37216381475,
  37266568203, 37316035511, 37364783262, 37412811306, 37460119483, 37506707618, 37552575522, 37597722991, 37642149805, 37685855726,
  37728840533, 37771104025, 37812646016, 37853466339, 37893564840, 37932941384, 37971595854, 38009528145, 38046738166, 38083225841,
  38118991107, 38154033917, 38188354235, 38221952038, 38254827317, 38286980074, 38318410323, 38349118088, 38379103406, 38408366323,
  38436906896, 38464725192, 38491821286, 38518195263, 38543847217, 38568777250, 38592985472, 38616472001, 38639236961, 38661280484,
  38682602708, 38703203778, 38723083844, 38742243063, 38760681595, 38778399606, 38795397266, 38811674749, 38827232234, 38842069901,
  38856187941, 38869586555, 38882265947, 38894226322, 38905467885, 38915990842, 38925795399, 38934881762, 38943250137, 38950900733,
  38957833758, 38964049417, 38969547915, 38974329452, 38978394226, 38981742431, 38984374259, 38986289898, 38987489530, 38987973333,
  38987741481, 38986794142, 38985131477, 38982753644, 38979660792, 38975853067, 38971330608, 38966093547, 38960142005, 38953476096,
  38946095925, 38938001586, 38929193165, 38919670736, 38909434362, 38898484093, 38886819971, 38874442023, 38861350263, 38847544692,
  38833025298, 38817792055, 38801844921, 38785183837, 38767808730, 38749719508, 38730916062, 38711398265, 38691165971, 38670219015,
  38648557210, 38626180349, 38603088203, 38579280520, 38554757025, 38529517418, 38503561374, 38476888540, 38449498536, 38421390954,
  38392565356, 38363021275, 38332758211, 38301775629, 38270072960, 38237649598, 38204504898, 38170638176, 38136048704, 38100735712,
  38064698382, 38027935850, 37990447198, 37952231455, 37913287593, 37873614522, 37833211089, 37792076071, 37750208173, 37707606020,
  37664268152, 37620193018, 37575378968, 37529824240, 37483526953, 37436485089, 37388696480, 37340158781, 37290869437, 37240830572,
  37190044353, 37138512828, 37086237883, 37033221451, 36979465429, 36924972395, 36869743567, 36813780772, 36757085798, 36699660399,
  36641506289, 36582625145, 36523018607, 36462688278, 36401635678, 36339862335, 36277369739, 36214159342, 36150232559, 36085590767,
  36020235257, 35954167329, 35887388247, 35819899234, 35751701475, 35682796069, 35613184123, 35542866706, 35471844848, 35400119540,
  35327691731, 35254562333, 35180732216, 35106202156, 35030972943, 34955045326, 34878420012, 34801097667, 34723078913, 34644365010,
  34564957730, 34484857437, 34404064568, 34322579398, 34240402160, 34157533159, 34073972536, 33989720386, 33904777489, 33819143841,
  33732819390, 33645804037, 33558097631, 33469699977, 33380610827, 33290830014, 33200357186, 33109191941, 33017333822, 32924782457,
  32831537281, 32737597671, 32642963092, 32547632807, 32451606462, 32354883344, 32257462532, 32159343040, 32060523818, 31961003752,
  31860781821, 31759856776, 31658227297, 31555891993, 31452849400, 31349098153, 31244636636, 31139463152, 31033575928, 30926973367,
  30819653662, 30711614518, 30602853968, 30493369856, 30383159759, 30272221471, 30160552339, 30048150004, 29935011553, 29821134257,
  29706515189, 29591151283, 29475039373, 29358176133, 29240558064, 29122181551, 29003042824, 28883137953, 28762462856, 28641013235,
  28518784793, 28395772839, 28271972477, 28147378587, 28021985815, 27895788554, 27768780935, 27640956798, 27512309681, 27382832793,
  27252519076, 27121360974, 26989350513, 26856479263, 26722738298, 26588118136, 26452608690, 26316199190, 26178878139, 26040633119,
  25901450724, 25761316403, 25620214259, 25478126806, 25335034602, 25190915805, 25045745503, 24899494000, 24752766848, 24605571971,
  24457895988, 24309719916, 24161051696, 24011888447, 23862320865, 23712174649, 23561530086, 23410384164, 23258733829, 23106575987,
  22953907499, 22800725184, 22647025815, 22492800217, 22338050978, 22182774730, 22026968054, 21870627485, 21713749503, 21556324345,
  21398354584, 21239836539, 21080766484, 20921140611, 20760948598, 20600193004, 20438869865, 20276975124, 20114504675, 19951454342,
  19787819881, 19623596977, 19458774315, 19293354368, 19127332598, 18960704386, 18793465033, 18625609756, 18457221461, 18288368529,
  18118869619, 17948734344, 17777942425, 17606488362, 17434381942, 17261602077, 17088142973, 16914093747, 16739353207, 16563915171,
  16387773365, 16210921351, 16033352573, 15855060353, 15676054989, 15496312319, 15315825221, 15134586378, 14952606346, 14769859445,
  14586337883, 14402052371, 14216975970, 14031157873, 13844551221, 13657127758, 13468878479, 13279794107, 13089865145, 12899102702,
  12707475868, 12514974361, 12321587641, 12127304828, 11932137232, 11736050840, 11539033796, 11341073911, 11142192927, 10942361693,
  10741514827, 10539692878, 10336869371, 10133007194, 9928132205, 9722184244, 9515198736, 9307101284, 9097913090, 8887605362,
  8676157277, 8463552926, 8249768035, 8034777125, 7818561302, 7601096930, 7382359509, 7162325315, 6940962038, 6718265640,
  6494180791, 6268675662, 6041716695, 5813268156, 5583291849, 5351747996, 5118593042, 4883781560, 4647264213, 4408999553,
  4168915718, 3926950908, 3683038095, 3437103758, 3189067207, 2938840015, 2686323623, 2431412470, 2173975461, 1913871632,
  1650938879, 1384987618, 1115795327, 843090346, 566540896, 285726511, 0]

private def c170_out : List Nat :=
[0, 198490989, 396380353, 593668047, 790354026, 986438246, 1181920664, 1376801237, 1571079922, 1764756677,
  1957831461, 2150304232, 2342174951, 2533443578, 2724110074, 2914174400, 3103636520, 3292496396, 3480753992, 3668409273,
  3855462205, 4041912754, 4227760887, 4413006572, 4597649777, 4781690473, 4965128629, 5147964217, 5330197210, 5511827580,
  5692855301, 5873280348, 6053102697, 6232322325, 6410939209, 6588953328, 6766364662, 6943173190, 7119378894, 7294981756,
  7469981760, 7644378889, 7818173128, 7991364464, 8163952883, 8335938373, 8507320922, 8678100520, 8848277157, 9017850825,
  9186821516, 9355189223, 9522953940, 9690115661, 9856674382, 10022630100, 10187982811, 10352732514, 10516879207, 10680422890,
  10843363563, 11005701227, 11167435884, 11328567536, 11489096187, 11649021841, 11808344502, 11967064175, 12125180866, 12282694582,
  12439605330, 12595913117, 12751617952, 12906719843, 13061218799, 13215114830, 13368407946, 13521098157, 13673185473, 13824669906,
  13975551467, 14125830167, 14275506017, 14424579030, 14573049217, 14720916591, 14868181163, 15014842945, 15160901949, 15306358188,
  15451211672, 15595462414, 15739110424, 15882155714, 16024598294, 16166438174, 16307675365, 16448309875, 16588341714, 16727770890,
  16866597410, 17004821281, 17142442509, 17279461099, 17415877056, 17551690383, 17686901082, 17821509154, 17955514599, 18088917416,
  18221717602, 18353915153, 18485510063, 18616502325, 18746891931, 18876678870, 19005863129, 19134444694, 19262423549, 19389799675,
  19516573051, 19642743654, 19768311459, 19893276438, 20017638559, 20141397790, 20264554093, 20387107429, 20509057756, 20630405027,
  20751149192, 20871290198, 20990827988, 21109762501, 21228093672, 21345821431, 21462945703, 21579466410, 21695383467, 21810696785,
  21925406269, 22039511819, 22153013327, 22265910680, 22378203758, 22489892434, 22600976572, 22711456029, 22821330653, 22930600282,
  23039264764, 23147323956, 23254777726, 23361625955, 23467868531, 23573505352, 23678536323, 23782961357, 23886780377, 23989993311,
  24092600097, 24194600680, 24295995011, 24396783050, 24496964762, 24596540121, 24695509107, 24793871705, 24891627908, 24988777715,
  25085321132, 25181258169, 25276588842, 25371313174, 25465431193, 25558942933, 25651848435, 25744147742, 25835840905, 25926927977,
  26017409018, 26107284091, 26196553264, 26285216609, 26373274202, 26460726122, 26547572454, 26633813285, 26719448706, 26804478812,
  26888903700, 26972723472, 27055938232, 27138548087, 27220553146, 27301953522, 27382749332, 27462940693, 27542527725, 27621510550,
  27699889291, 27777664073, 27854835024, 27931402272, 28007365948, 28082726183, 28157483110, 28231636862, 28305187574, 28378135382,
  28450480422, 28522222830, 28593362743, 28663900298, 28733835632, 28803168882, 28871900185, 28940029678, 29007557497, 29074483777,
  29140808653, 29206532259, 29271654728, 29336176191, 29400096779, 29463416621, 29526135844, 29588254574, 29649772934, 29710691047,
  29771009034, 29830727022, 29889845134, 29948363489, 30006282204, 30063601392, 30120321163, 30176441624, 30231962876, 30286885020,
  30341208153, 30394932368, 30448057751, 30500584385, 30552512348, 30603841712, 30654572544, 30704704906, 30754238855, 30803174440,
  30851511705, 30899250689, 30946391423, 30992933932, 31038878235, 31084224345, 31128972269, 31173122005, 31216673544, 31259626869,
  31301981954, 31343738766, 31384897263, 31425457393, 31465419095, 31504782299, 31543546926, 31581712885, 31619280077, 31656248391,
  31692617706, 31728387891, 31763558801, 31798130281, 31832102162, 31865474264, 31898246393, 31930418342, 31961989890, 31992960802,
  32023330829, 32053099706, 32082267152, 32110832872, 32138796552, 32166157863, 32192916456, 32219071966, 32244624008, 32269572177,
  32293916048, 32317655176, 32340789093, 32363317310, 32385239313, 32406554564, 32427262498, 32447362526, 32466854029, 32485736359,
  32504008839, 32521670759, 32538721376, 32555159912, 32570985552, 32586197440, 32600794681, 32614776333, 32628141410, 32640888873,
  32653017631, 32664526534, 32675414369, 32685679854, 32695321632, 32704338259, 32712728199, 32720489806, 32727621301, 32734124111,
  32739999642, 32745249644, 32749876018, 32753880098, 32757263199, 32760026593, 32762171558, 32763699355, 32764611225, 32764908392,
  32764592034, 32763663338, 32762123472, 32759973585, 32757214807, 32753848225, 32749874879, 32745295844, 32740112231, 32734325024,
  32727935160, 32720943669, 32713351532, 32705159742, 32696369411, 32686981437, 32676996668, 32666415963, 32655240219, 32643470257,
  32631106878, 32618150864, 32604602978, 32590463963, 32575734574, 32560415545, 32544507561, 32528011287, 32510927400, 32493256556,
  32474999454, 32456156712, 32436728830, 32416716353, 32396119807, 32374940246, 32353177694, 32330832647, 32307905580, 32284396948,
  32260307184, 32235636700, 32210385888, 32184555118, 32158144703, 32131154971, 32103586227, 32075438755, 32046712816, 32017408650,
  31987526436, 31957066369, 31926028621, 31894413340, 31862220652, 31829450620, 31796103323, 31762178815, 31727677127, 31692598265,
  31656942211, 31620708921, 31583898326, 31546510292, 31508544699, 31470001402, 31430880230, 31391180983, 31350903436, 31310047853,
  31268614898, 31226604165, 31184015306, 31140847856, 31097101320, 31052775265, 31007869135, 30962382343, 30916314831, 30869665945,
  30822434998, 30774621272, 30726224013, 30677242435, 30627675715, 30577523097, 30526783687, 30475456555, 30423540731, 30371035315,
  30317939261, 30264251482, 30209970962, 30155096531, 30099627315, 30043562171, 29986899795, 29929638839, 29871777907, 29813315556,
  29754250417, 29694580946, 29634305548, 29573422577, 29511930330, 29449827182, 29387111316, 29323780858, 29259833872, 29195268561,
  29130082967, 29064274759, 28997841858, 28930782042, 28863092883, 28794772120, 28725817150, 28656225595, 28585994652, 28515121659,
  28443603801, 28371438156, 28298621727, 28225151390, 28151023890, 28076235879, 28000783891, 27924664334, 27847873499, 27770407508,
  27692262482, 27613434238, 27533918430, 27453710541, 27372805870, 27291199517, 27208886378, 27125861120, 27042118176, 26957651720,
  26872455716, 26786523738, 26699849036, 26612424503, 26524242641, 26435295519, 26345574731, 26255071340, 26163775836, 26071677994,
  25978766814, 25885030404, 25790455819, 25695028875, 25598733860, 25501553181, 25403466834, 25304450746, 25205046857, 25105253427,
  25005130295, 24904704706, 24803882240, 24702661094, 24601035179, 24499006921, 24396574460, 24293735915, 24190489387, 24086828567,
  23982755907, 23878269447, 23773367204, 23668047177, 23562302821, 23456127505, 23349528273, 23242512251, 23135058827, 23027161143,
  22918835747, 22810075746, 22700883680, 22591281239, 22481232647, 22370730760, 22259778070, 22148382004, 22036530357, 21924220699,
  21811450561, 21698217467, 21584518896, 21470357402, 21355730437, 21240630247, 21125054176, 21009004812, 20892479466, 20775486059,
  20658011208, 20540035927, 20421568154, 20302605006, 20183237175, 20063290358, 19942844838, 19821897601, 19700445590, 19578485708,
  19456014813, 19333029720, 19209527200, 19085498074, 18960944926, 18835864385, 18710253031, 18584107392, 18457423945, 18330192925,
  18202416900, 18074092185, 17945215051, 17815781686, 17685781763, 17555217838, 17424085942, 17292382016, 17160101947, 17027241555,
  16893796593, 16759762740, 16625128676, 16489896870, 16354062779, 16217621780, 16080569167, 15942900153, 15804697639, 15666029998,
  15526715885, 15386764908, 15246156781, 15104885998, 14962962340, 14820364713, 14677087317, 14533219262, 14388659349, 14243401390,
  14097439102, 13950766040, 13803375641, 13655261219, 13506433065, 13356867007, 13206555916, 13055492467, 12903687206, 12751114444,
  12597766381, 12443653715, 12288749499, 12133102916, 11976667095, 11819413771, 11661333926, 11502418271, 11342657298, 11182062104,
  11020601764, 10858265984, 10695044210, 10530925546, 10365921289, 10199997409, 10033142034, 9865342959, 9696621908, 9526949712,
  9356260970, 9184596210, 9011928938, 8838222019, 8663501289, 8487706563, 8310873241, 8132926901, 7953888717, 7773729869,
  7592429502, 7409971675, 7226332080, 7041485204, 6855412111, 6668089126, 6479491706, 6289596081, 6098369890, 5905809044,
  5711858155, 5516485333, 5319656954, 5121337212, 4921487835, 4720068958, 4517036933, 4312346232, 4105947403, 3897798874,
  3687828642, 3475974749, 3262169989, 3046340634, 2828405760, 2608276664, 2385854461, 2161033199, 1933681307, 1703657222,
  1470798074, 1234913255, 995778811, 753120934, 506604263, 255801170, 0]

private def c171_out : List Nat :=
[0, 197262634, 393927555, 589994727, 785464115, 980335684, 1174609400, 1368285230, 1561363140, 1753843097,
  1945725069, 2137009025, 2327694933, 2517782763, 2707272485, 2896164070, 3084457490, 3272152716, 3459249722, 3645748480,
  3831648966, 4016951154, 4201655019, 4385760539, 4569267690, 4752176450, 4934486799, 5116198715, 5297312180, 5477827174,
  5657743679, 5837061679, 6015781156, 6193902096, 6371424483, 6548348304, 6724673546, 6900400196, 7075528243, 7250057677,
  7423988488, 7597320667, 7770054205, 7942189096, 8113725333, 8284662910, 8455001823, 8624742068, 8793883641, 8962426540,
  9130370762, 9297716307, 9464463175, 9630611366, 9796160882, 9961111724, 10125463895, 10289217398, 10452372237, 10614928417,
  10776885943, 10938244821, 11099005057, 11259166659, 11418729634, 11577693991, 11736059738, 11893826885, 12050995441, 12207565417,
  12363536824, 12518909673, 12673683975, 12827859743, 12981436988, 13134415723, 13286795961, 13438577715, 13589760998, 13740345824,
  13890332206, 14039720157, 14188509691, 14336700821, 14484293561, 14631287925, 14777683926, 14923481577, 15068680890, 15213281879,
  15357284556, 15500688933, 15643495022, 15785702834, 15927312379, 16068323668, 16208736710, 16348551514, 16487768088, 16626386440,
  16764406576, 16901828501, 17038652221, 17174877738, 17310505056, 17445534175, 17579965096, 17713797817, 17847032336, 17979668648,
  18111706748, 18243146629, 18373988281, 18504231694, 18633876855, 18762923750, 18891372361, 19019222670, 19146474656, 19273128294,
  19399183559, 19524640422, 19649498852, 19773758815, 19897420273, 20020483186, 20142947511, 20264813201, 20386080205, 20506748469,
  20626817936, 20746288543, 20865160224, 20983432909, 21101106522, 21218180984, 21334656210, 21450532109, 21565808586, 21680485539,
  21794562860, 21908040435, 22020918143, 22133195856, 22244873437, 22355950743, 22466427621, 22576303909, 22685579453, 22794254109,
  22902327744, 23009800237, 23116671474, 23222941351, 23328609771, 23433676645, 23538141892, 23642005438, 23745267218, 23847927172,
  23949985249, 24051441404, 24152295600, 24252547806, 24352197997, 24451246154, 24549692266, 24647536327, 24744778337, 24841418301,
  24937456231, 25032892143, 25127726061, 25221958013, 25315588033, 25408616159, 25501042435, 25592866909, 25684089634, 25774710666,
  25864730067, 25954147901, 26042964238, 26131179151, 26218792716, 26305805014, 26392216128, 26478026145, 26563235155, 26647843252,
  26731850533, 26815257097, 26898063045, 26980268482, 27061873517, 27142878259, 27223282819, 27303087310, 27382291847, 27460896547,
  27538901529, 27616306913, 27693112821, 27769319375, 27844926699, 27919934918, 27994344158, 28068154545, 28141366206, 28213979268,
  28285993859, 28357410107, 28428228140, 28498448086, 28568070072, 28637094225, 28705520673, 28773349541, 28840580954, 28907215038,
  28973251915, 29038691708, 29103534538, 29167780524, 29231429783, 29294482432, 29356938585, 29418798354, 29480061853, 29540729197,
  29600800499, 29660275870, 29719155417, 29777439243, 29835127449, 29892220131, 29948717382, 30004619293, 30059925951, 30114637439,
  30168753835, 30222275212, 30275201638, 30327533176, 30379269884, 30430411814, 30480959013, 30530911522, 30580269376, 30629032604,
  30677201229, 30724775267, 30771754727, 30818139614, 30863929925, 30909125650, 30953726771, 30997733263, 31041145091, 31083962213,
  31126184579, 31167812129, 31208844794, 31249282495, 31289125145, 31328372646, 31367024891, 31405081760, 31442543126, 31479408849,
  31515678777, 31551352747, 31586430584, 31620912100, 31654797095, 31688085354, 31720776651, 31752870743, 31784367375, 31815266276,
  31845567159, 31875269722, 31904373647, 31932878598, 31960784222, 31988090147, 32014795983, 32040901321, 32066405732, 32091308765,
  32115609950, 32139308792, 32162404774, 32184897354, 32206785966, 32228070015, 32248748881, 32268821914, 32288288434, 32307147729,
  32325399056, 32343041635, 32360074650, 32376497245, 32392308525, 32407507550, 32422093334, 32436064840, 32449420979, 32462160605,
  32474282507, 32485785408, 32496667955, 32506928712, 32516566149, 32525578627, 32533964379, 32541724812, 32548861315, 32555375259,
  32561268356, 32566542468, 32571198894, 32575238915, 32578663768, 32581474698, 32583672932, 32585259678, 32586236125, 32586603420,
  32586362717, 32585515152, 32584061842, 32582003886, 32579342339, 32576078210, 32572212544, 32567746421, 32562680795, 32557016574,
  32550754757, 32543896298, 32536442158, 32528393422, 32519750957, 32510515585, 32500688137, 32490269482, 32479260414, 32467661707,
  32455474116, 32442698377, 32429335208, 32415385337, 32400849473, 32385728275, 32370022384, 32353732451, 32336859108, 32319403029,
  32301364807, 32282744920, 32263543889, 32243762216, 32223400929, 32202460033, 32180940000, 32158841283, 32136164315, 32112909507,
  32089077250, 32064667914, 32039681847, 32014119343, 31987980708, 31961266227, 31933976164, 31906110760, 31877670235, 31848654749,
  31819064478, 31788899575, 31758160169, 31726846367, 31694958215, 31662495774, 31629459081, 31595848148, 31561662964, 31526903494,
  31491569678, 31455661431, 31419178602, 31382121055, 31344488630, 31306281139, 31267498368, 31228140077, 31188206511, 31147698315,
  31106615068, 31064956409, 31022721860, 30979910914, 30936523123, 30892557920, 30848014706, 30802893406, 30757193356, 30710913858,
  30664054181, 30616613562, 30568591204, 30519986274, 30470798005, 30421025493, 30370667798, 30319723943, 30268193017, 30216073965,
  30163365692, 30110067173, 30056177230, 30001694981, 29946619274, 29890948799, 29834682201, 29777818078, 29720354981, 29662291534,
  29603626189, 29544357346, 29484483353, 29424002504, 29362913169, 29301213528, 29238901703, 29175975756, 29112433886, 29048274132,
  28983494164, 28918091900, 28852065117, 28785411388, 28718128450, 28650213702, 28581664765, 28512478839, 28442653264, 28372185227,
  28301071810, 28229310018, 28156896732, 28083828701, 28010102584, 27935714920, 27860662124, 27784940495, 27708546162, 27631475255,
  27553723601, 27475286866, 27396160544, 27316339946, 27235820187, 27154596178, 27072662603, 26990013912, 26906644298, 26822547745,
  26737717850, 26652147887, 26565830775, 26478759043, 26390924791, 26302319647, 26212934709, 26122760508, 26031786860, 25940002813,
  25847396528, 25753955118, 25659664464, 25564508927, 25468471000, 25371530775, 25273664300, 25175411756, 25076771411, 24977741525,
  24878381937, 24778719893, 24678660972, 24578203370, 24477341000, 24376076286, 24274407369, 24172332368, 24069849384, 23966952109,
  23863642994, 23759920078, 23655781380, 23551224897, 23446244085, 23340832314, 23234996626, 23128744148, 23022054269, 22914920130,
  22807358278, 22699361822, 22590933301, 22482094404, 22372809356, 22263071013, 22152881867, 22042249345, 21931161242, 21819615128,
  21707608535, 21595138985, 21482203958, 21368806009, 21254942588, 21140605942, 21025793415, 20910507595, 20794745793, 20678515930,
  20561804623, 20444592886, 20326888657, 20208689053, 20090084767, 19970901495, 19851219520, 19731035827, 19610347361, 19489151023,
  19367443672, 19245222123, 19122483147, 18999217565, 18875427962, 18751110966, 18626263156, 18500881061, 18374961159, 18248493683,
  18121481203, 17993920033, 17865806444, 17737136623, 17607900245, 17478099865, 17347731514, 17216791132, 17085274607, 16953177760,
  16820496342, 16687226033, 16553355514, 16418887253, 16283816707, 16148139252, 16011850183, 15874944713, 15737505743, 15599601646,
  15461051077, 15321863644, 15182019061, 15041511822, 14900351708, 14758517625, 14616003773, 14472899262, 14329102893, 14184608478,
  14039409734, 13893500216, 13746873361, 13599522484, 13451457874, 13302655361, 13153107814, 13002807909, 12851766192, 12699956974,
  12547372455, 12394023334, 12239882662, 12084999623, 11929327347, 11772837567, 11615521266, 11457369155, 11298371726, 11138540076,
  10977843281, 10816271046, 10653812816, 10490457697, 10326216984, 10161056649, 9994964819, 9827929288, 9659971781, 9491063129,
  9321137931, 9150236715, 8978332988, 8805389613, 8631432427, 8456401246, 8280331469, 8103148674, 7924874035, 7745478731,
  7564941908, 7383247625, 7200371574, 7016288242, 6830978693, 6644419252, 6456585377, 6267453296, 6076990649, 5885193347,
  5692006003, 5497396726, 5301331891, 5103775694, 4904689861, 4704034528, 4501766047, 4297838890, 4092203606, 3884818622,
  3675611934, 3464521586, 3251480370, 3036414560, 2819243230, 2599877679, 2378219020, 2154161302, 1927572954, 1698312413,
  1466216809, 1231095534, 992724635, 750830302, 505077175, 255037626, 0]

private def c172_m0 : List Nat :=
[0, 195134847, 389677663, 583628436, 776987155, 969753808, 1161928385, 1353510876, 1544501270, 1734899559,
  1924705734, 2113919787, 2302541710, 2490571495, 2678009137, 2864854629, 3051107966, 3236769143, 3421838156, 3606315002,
  3790199678, 3973492181, 4156192510, 4338300665, 4519816645, 4700740450, 4881072082, 5060811542, 5239958833, 5418513958,
  5596476922, 5773847728, 5950626382, 6126812890, 6302407259, 6477409496, 6651819609, 6825637607, 6998863499, 7171497296,
  7343539008, 7514988646, 7685846223, 7856111751, 8025785243, 8194866714, 8363356178, 8531253650, 8698559146, 8865272682,
  9031394276, 9196923944, 9361861705, 9526207578, 9689961581, 9853123734, 10015694057, 10177672570, 10339059295, 10499854253,
  10660057466, 10819668957, 10978688748, 11137116862, 11294953323, 11452198155, 11608851381, 11764913026, 11920383115, 12075261672,
  12229548723, 12383244292, 12536348405, 12688861087, 12840782363, 12992112259, 13142850800, 13292998011, 13442553918, 13591518545,
  13739891917, 13887674059, 14034864995, 14181464749, 14327473345, 14472890806, 14617717155, 14761952415, 14905596607, 15048649752,
  15191111871, 15332982984, 15474263111, 15614952269, 15755050477, 15894557750, 16033474105, 16171799556, 16309534117, 16446677800,
  16583230616, 16719192576, 16854563687, 16989343957, 17123533392, 17257131995, 17390139769, 17522556714, 17654382830, 17785618113,
  17916262558, 18046316158, 18175778904, 18304650784, 18432931784, 18560621888, 18687721077, 18814229329, 18940146620, 19065472922,
  19190208205, 19314352435, 19437905576, 19560867587, 19683238424, 19805018040, 19926206383, 20046803397, 20166809023, 20286223196,
  20405045848, 20523276905, 20640916288, 20757963912, 20874419689, 20990283522, 21105555310, 21220234945, 21334322312, 21447817289,
  21560719747, 21673029547, 21784746543, 21895870579, 22006401507, 22116339190, 22225683497, 22334434307, 22442591509, 22550155002,
  22657124695, 22763500503, 22869282349, 22974470162, 23079063881, 23183063450, 23286468820, 23389279950, 23491496804, 23593119353,
  23694147575, 23794581454, 23894420980, 23993666148, 24092316959, 24190373420, 24287835544, 24384703349, 24480976857, 24576656096,
  24671741099, 24766231905, 24860128557, 24953431104, 25046139597, 25138254093, 25229774652, 25320701339, 25411034222, 25500773372,
  25589918865, 25678470780, 25766429200, 25853794209, 25940565896, 26026744353, 26112329673, 26197321955, 26281721298, 26365527804,
  26448741578, 26531362726, 26613391359, 26694827588, 26775671526, 26855923287, 26935582987, 27014650743, 27093126674, 27171010900,
  27248303542, 27325004722, 27401114563, 27476633188, 27551560722, 27625897289, 27699643014, 27772798023, 27845362440, 27917336390,
  27988719999, 28059513390, 28129716688, 28199330017, 28268353498, 28336787254, 28404631406, 28471886074, 28538551376, 28604627430,
  28670114351, 28735012253, 28799321248, 28863041446, 28926172956, 28988715883, 29050670334, 29112036419, 29172814244, 29233003912,
  29292605524, 29351619175, 29410044959, 29467882964, 29525133276, 29581795978, 29637871149, 29693358864, 29748259192, 29802572198,
  29856297942, 29909436479, 29961987857, 30013952121, 30065329308, 30116119450, 30166322573, 30215938698, 30264967837, 30313409998,
  30361265181, 30408533380, 30455214584, 30501308773, 30546815919, 30591735988, 30636068935, 30679814708, 30722973247, 30765544483,
  30807528337, 30848924720, 30889733535, 30929954674, 30969588020, 31008633444, 31047090807, 31084959961, 31122240744, 31158932982,
  31195036491, 31230551073, 31265476517, 31299812600, 31333559084, 31366715719, 31399282238, 31431258361, 31462643792, 31493438219,
  31523641314, 31553252732, 31582272111, 31610699070, 31638533211, 31665774114, 31692421342, 31718474435, 31743932914, 31768796277,
  31793063998, 31816735527, 31839810289, 31862287683, 31884167080, 31905447823, 31926129225, 31946210568, 31965691101, 31984570039,
  32002846559, 32020519801, 32037588864, 32054052802, 32069910625, 32085161293, 32099803713, 32113836735, 32127259147, 32140069670,
  32152266950, 32163849550, 32174815941, 32185164487, 32194893424, 32204004119, 32212497921, 32220376163, 32227640159, 32234291563,
  32240332178, 32245763248, 32250585999, 32254801614, 32258411284, 32261416182, 32263817463, 32265616264, 32266813680, 32267410812,
  32267408745, 32266808545, 32265611261, 32263817897, 32261429413, 32258446804, 32254871101, 32250703210, 32245943991, 32240594395,
  32234655327, 32228127703, 32221012559, 32213310716, 32205022950, 32196150047, 32186692831, 32176652050, 32166028435, 32154822696,
  32143035527, 32130667602, 32117719605, 32104192204, 32090086015, 32075401637, 32060139679, 32044300732, 32027885430, 32010894324,
  31993327853, 31975186498, 31956470722, 31937181511, 31917318833, 31896883123, 31875874796, 31854294246, 31832141847, 31809417953,
  31786122896, 31762256990, 31737820491, 31712813671, 31687236779, 31661090043, 31634373670, 31607087844, 31579232694, 31550808360,
  31521814962, 31492252596, 31462121337, 31431421198, 31400152207, 31368314370, 31335907668, 31302932059, 31269387476, 31235273829,
  31200591002, 31165338815, 31129517103, 31093125676, 31056164317, 31018632784, 30980530808, 30941858604, 30902616783, 30862804898,
  30822422561, 30781469268, 30739944485, 30697847740, 30655178439, 30611935959, 30568120199, 30523730469, 30478766047, 30433226180,
  30387110082, 30340416931, 30293145874, 30245296120, 30196866744, 30147856784, 30098265242, 30048091186, 29997333541, 29945991192,
  29894063093, 29841548047, 29788445151, 29734753234, 29680470968, 29625596979, 29570129849, 29514068111, 29457410372, 29400155067,
  29342300581, 29283845247, 29224787343, 29165125223, 29104857054, 29043980944, 28982494941, 28920397230, 28857685838, 28794358422,
  28730412890, 28665847007, 28600658335, 28534844600, 28468403193, 28401331724, 28333627386, 28265287510, 28196309275, 28126689756,
  28056425953, 27985514740, 27913952862, 27841736973, 27768863609, 27695329182, 27621129988, 27546262157, 27470721816, 27394504793,
  27317606756, 27240023201, 27161749444, 27082780603, 27003111595, 26922737112, 26841651613, 26759849299, 26677324166, 26594069825,
  26510079564, 26425346320, 26339862641, 26253620649, 26166611995, 26078827805, 25990258640, 25900894350, 25810724022, 25719735860,
  25627917027, 25535253460, 25441729585, 25347327969, 25252028794, 25155808220, 25059203281, 24962212272, 24864833462, 24767065111,
  24668967058, 24570566549, 24471769163, 24372573097, 24272972262, 24172969083, 24072561701, 23971748236, 23870526787, 23768891047,
  23666843467, 23564382086, 23461504923, 23358209976, 23254490699, 23150340463, 23045766310, 22940775367, 22835347023, 22729474419,
  22623174103, 22516439182, 22409272196, 22301694835, 22193671323, 22085194515, 21976266904, 21866895917, 21757069350, 21646784772,
  21536039714, 21424831699, 21313158207, 21201021793, 21088419908, 20975344798, 20861793807, 20747769523, 20633269257, 20518300929,
  20402851158, 20286900956, 20170458263, 20053520195, 19936177444, 19818255707, 19699835267, 19580913110, 19461486179, 19341551377,
  19221105562, 19100145549, 18978668108, 18856664062, 18734135994, 18611080533, 18487494258, 18363373699, 18238715332, 18113509392,
  17987758447, 17861458812, 17734606758, 17607198473, 17479223630, 17350684785, 17221577969, 17091899123, 16961644134, 16830808822,
  16699388939, 16567380165, 16434771181, 16301564455, 16167755444, 16033339524, 15898311990, 15762668055, 15626490621, 15489848059,
  15352559026, 15214633128, 15076050081, 14936804378, 14796905800, 14656333253, 14515080937, 14373237962, 14230703128, 14087470249,
  13943533040, 13798885057, 13653519737, 13507430395, 13360627320, 13213086342, 13064800331, 12915761962, 12765981781, 12615434098,
  12464111114, 12312023528, 12159144392, 12005522888, 11851112147, 11695883902, 11539829137, 11382938562, 11225202668, 11066632553,
  10907197293, 10746886593, 10585689898, 10423596314, 10260617137, 10096718337, 9931888042, 9766114047, 9599418076, 9431770960,
  9263107298, 9093467618, 8922825426, 8751143587, 8578447936, 8404678290, 8229870048, 8053948788, 7876935684, 7698801915,
  7519526628, 7339093881, 7157479366, 6974657569, 6790609556, 6605311651, 6418739311, 6230868765, 6041667654, 5851131888,
  5659206079, 5465858337, 5271055038, 5074760376, 4876936079, 4677542282, 4476535337, 4273869716, 4069495967, 3863372518,
  3655427366, 3445598553, 3233818872, 3020014597, 2804104802, 2586000786, 2365603663, 2142807481, 1917480668, 1689481663,
  1458647595, 1224787856, 987678492, 747045694, 502554103, 253776090, 0]

private def c172_out : List Nat :=
[0, 195125170, 389658336, 583599486, 776948608, 969705692, 1161870727, 1353443703, 1544424610, 1734813439,
  1924610182, 2113814831, 2302427378, 2490447816, 2677876139, 2864712341, 3050956416, 3236608360, 3421668170, 3606135841,
  3790011371, 3973294758, 4155986001, 4338085099, 4519592052, 4700506861, 4880829526, 5060560050, 5239698436, 5418244686,
  5596198805, 5773560798, 5950330670, 6126508427, 6302094076, 6477087624, 6651489080, 6825298452, 6998515750, 7171140984,
  7343174165, 7514615305, 7685464416, 7855721510, 8025386601, 8194459703, 8362940831, 8530830000, 8698127226, 8864832525,
  9030945915, 9196467413, 9361397037, 9525734806, 9689480739, 9852634855, 10015197175, 10177167719, 10338546509, 10499333566,
  10659528913, 10819132571, 10978144564, 11136564915, 11294393647, 11451630784, 11608276351, 11764330372, 11919792871, 12074663874,
  12228943405, 12382631490, 12535728154, 12688233422, 12840147320, 12991469874, 13142201108, 13292341048, 13441889719, 13590847147,
  13739213356, 13886988370, 14034172215, 14180764914, 14326766491, 14472176969, 14616996372, 14761224722, 14904862040, 15047908349,
  15190363668, 15332228018, 15473501418, 15614183887, 15754275442, 15893776100, 16032685876, 16171004786, 16308732842, 16445870058,
  16582416444, 16718372011, 16853736767, 16988510719, 17122693873, 17256286233, 17389287802, 17521698580, 17653518566, 17784747757,
  17915386148, 18045433732, 18174890500, 18303756440, 18432031538, 18559715778, 18686809141, 18813311605, 18939223146, 19064543736,
  19189273346, 19313411941, 19436959485, 19559915938, 19682281255, 19804055389, 19925238289, 20045829899, 20165830159, 20285239005,
  20404056368, 20522282174, 20639916345, 20756958797, 20873409439, 20989268177, 21104534909, 21219209526, 21333291914, 21446781951,
  21559679507, 21671984444, 21783696616, 21894815867, 22005342049, 22115275025, 22224614664, 22333360845, 22441513457, 22549072399,
  22656037580, 22762408915, 22868186326, 22973369744, 23077959107, 23181954359, 23285355451, 23388162342, 23490374996, 23591993384,
  23693017484, 23793447280, 23893282762, 23992523925, 24091170770, 24189223304, 24286681540, 24383545495, 24479815192, 24575490659,
  24670571929, 24765059041, 24858952039, 24952250970, 25044955886, 25137066843, 25228583903, 25319507129, 25409836590, 25499572357,
  25588714506, 25677263115, 25765218267, 25852580048, 25939348545, 26025523850, 26111106057, 26196095264, 26280491571, 26364295079,
  26447505893, 26530124120, 26612149870, 26693583255, 26774424387, 26854673380, 26934330349, 27013395413, 27091868690, 27169750300,
  27247040364, 27323739004, 27399846342, 27475362503, 27550287610, 27624621788, 27698365162, 27771517857, 27844079998, 27916051709,
  27987433116, 28058224343, 28128425515, 28198036754, 28267058183, 28335489924, 28403332098, 28470584825, 28537248223, 28603322410,
  28668807501, 28733703609, 28798010847, 28861729325, 28924859151, 28987400432, 29049353273, 29110717784, 29171494072, 29231682240,
  29291282387, 29350294610, 29408719002, 29466555651, 29523804643, 29580466061, 29636539984, 29692026486, 29746925638, 29801237504,
  29854962143, 29908099610, 29960649954, 30012613219, 30063989442, 30114778656, 30164980886, 30214596153, 30263624469, 30312065842,
  30359920272, 30407187753, 30453868273, 30499961813, 30545468346, 30590387835, 30634720237, 30678465500, 30721623563, 30764194357,
  30806177803, 30847573812, 30888382287, 30928603121, 30968236195, 31007281381, 31045738540, 31083607523, 31120888168, 31157580303,
  31193683742, 31229198287, 31264123728, 31298459840, 31332206387, 31365363117, 31397929765, 31429906049, 31461291674, 31492086328,
  31522289683, 31551901394, 31580921098, 31609348414, 31637182944, 31664424269, 31691071950, 31717125529, 31742584526, 31767448438,
  31791716740, 31815388882, 31838464289, 31860942359, 31882822464, 31904103946, 31924786119, 31944868264, 31964349630, 31983229432,
  32001506847, 32019181015, 32036251034, 32052715960, 32068574801, 32083826518, 32098470018, 32112504150, 32125927703, 32138739396,
  32150937877, 32162521708, 32173489360, 32183839197, 32193569454, 32202681499, 32211176681, 32219056332, 32226321766, 32232974637,
  32239016748, 32244449342, 32249273646, 32253490842, 32257102121, 32260108656, 32262511602, 32264312096, 32265511232, 32266110112,
  32266109820, 32265511422, 32264315966, 32262524457, 32260137855, 32257157154, 32253583386, 32249417456, 32244660223, 32239312639,
  32233375609, 32226850048, 32219736992, 32212037263, 32203751636, 32194880897, 32185425870, 32175387303, 32164765926, 32153562450,
  32141777567, 32129411952, 32116466290, 32102941247, 32088837440, 32074155467, 32058895938, 32043059443, 32026646616, 32009658008,
  31992094057, 31973955245, 31955242035, 31935955412, 31916095345, 31895662268, 31874656596, 31853078722, 31830929021, 31808207847,
  31784915532, 31761052389, 31736618675, 31711614660, 31686040594, 31659896705, 31633183200, 31605900263, 31578048022, 31549626618,
  31520636170, 31491076775, 31460948506, 31430251377, 31398985416, 31367150629, 31334746996, 31301774476, 31268233001, 31234122481,
  31199442801, 31164193780, 31128375253, 31091987029, 31055028892, 31017500600, 30979401883, 30940732957, 30901494432, 30861685861,
  30821306856, 30780356913, 30738835499, 30696742140, 30654076243, 30610837184, 30567024862, 30522638588, 30477677640, 30432141264,
  30386028673, 30339339047, 30292071531, 30244225335, 30195799534, 30146793166, 30097205232, 30047034800, 29996280795, 29944942102,
  29893017675, 29840506317, 29787407125, 29733718928, 29679440397, 29624570160, 29569106797, 29513048841, 29456394900, 29399143408,
  29341292750, 29282841259, 29223787213, 29164128967, 29103864686, 29042992479, 28981510393, 28919416614, 28856709168, 28793385713,
  28729444156, 28664882262, 28599697593, 28533887876, 28467450500, 28400383077, 28332682798, 28264346995, 28195372847, 28125757429,
  28055497739, 27984590653, 27913032915, 27840821180, 27767951982, 27694421735, 27620226734, 27545363109, 27469826987, 27393614196,
  27316720403, 27239141105, 27160871617, 27081907059, 27002242346, 26921872170, 26840790990, 26758993008, 26676472219, 26593222234,
  26509236341, 26424507476, 26339028188, 26252790599, 26165786360, 26078006597, 25989441870, 25900082030, 25809916164, 25718932475,
  25627118127, 25534459056, 25440939688, 25346542590, 25251247944, 25155031909, 25058431510, 24961445041, 24864070771, 24766306960,
  24668213447, 24569817478, 24471024632, 24371833106, 24272236811, 24172238172, 24071835330, 23971026405, 23869809496, 23768178296,
  23666135256, 23563678415, 23460805792, 23357515385, 23253800648, 23149654952, 23045085339, 22940098936, 22834675132, 22728807068,
  22622511291, 22515780910, 22408618464, 22301045642, 22193026669, 22084554401, 21975631330, 21866264883, 21756442855, 21646162816,
  21535422298, 21424218823, 21312549871, 21200417997, 21087820651, 20974750080, 20861203628, 20747183883, 20632688157, 20517724369,
  20402279138, 20286333476, 20169895323, 20052961794, 19935623583, 19817706386, 19699290486, 19580372868, 19460950477, 19341020214,
  19220578938, 19099623464, 18978150563, 18856151057, 18733627529, 18610576608, 18486994873, 18362878854, 18238225027, 18113023627,
  17987277222, 17860982127, 17734134613, 17606730867, 17478760564, 17350226259, 17221123983, 17091449677, 16961199228, 16830368456,
  16698953113, 16566948879, 16434344435, 16301142249, 16167337778, 16032926398, 15897903404, 15762264009, 15626091115, 15489453093,
  15352168600, 15214247242, 15075668734, 14936427571, 14796533533, 14655965526, 14514717749, 14372879314, 14230349020, 14087120680,
  13943188011, 13798544568, 13653183788, 13507098986, 13360300451, 13212764013, 13064482542, 12915448713, 12765673071, 12615129928,
  12463811484, 12311728438, 12158853842, 12005236878, 11850830677, 11695606972, 11539556747, 11382670712, 11224939358, 11066373783,
  10906943063, 10746636903, 10585444748, 10423355704, 10260381067, 10096486807, 9931661052, 9765891596, 9599200164, 9431557588,
  9262898465, 9093263325, 8922625673, 8750948373, 8578257262, 8404492156, 8229688454, 8053771734, 7876763170, 7698633941,
  7519363194, 7338934987, 7157325012, 6974507755, 6790464282, 6605170917, 6418603117, 6230737111, 6041540540, 5851009313,
  5659088044, 5465744842, 5270946083, 5074655961, 4876836204, 4677446947, 4476444542, 4273783460, 4069414251, 3863295342,
  3655354729, 3445530456, 3233755315, 3019955580, 2804050325, 2585950849, 2365558266, 2142766624, 1917444351, 1689449886,
  1458620358, 1224765158, 987660334, 747032076, 502545024, 253771550, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 656 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 526 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 106080054 106902380 1000000 tailC_130_1024 526 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 378164716161 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    378164716161 * 822326 ^ 120 ≤ 25 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 25 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 656, (runPrimalTours 656 130 1024 120 (gsInitList180 656)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 656) (b := 130) (epsP := 1024) (s_sub_b := 526) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 106080054) (bp := 106902380) (p := 822326) (q := 1000000)
    (D := 1000000000) (A := 378164716161) (B := 25) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 656 170 44000 10 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 486) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 656 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 485) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 656 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 484) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 656 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 484) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 656 172 44000 16 c171_out = c172_out := by
  have ha0 : runPrimalTours 656 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 656 172 44000 16 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 656 172 44000 t c171_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 656 172 44000 14 2 c171_out).trans
        ((congrArg (runPrimalTours 656 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 656 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 656 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 195118919 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 656 W14_D_FIN W14_EPS_172 (runCone 656 w14OuterCone c172_out) = 195118919 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 195118919 D24 (3352911 * 3352911) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 656 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 656 656 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 656 656 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 656, (gsSchedUQ24_180 656 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 656 w14OuterStages = (runPrimalTours 656 172 W14_EPS_172 16 (runPrimalTours 656 171 W14_EPS_172 2 (runPrimalTours 656 170 W14_EPS_172 10 (runPrimalTours 656 130 W14_EPS_PRE 120 (gsInitList180 656))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 656 w14OuterStages = (runPrimalTours 656 172 44000 16 (runPrimalTours 656 171 44000 2 (runPrimalTours 656 170 44000 10 (runPrimalTours 656 130 1024 120 (gsInitList180 656))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 656, (runPrimalTours 656 170 44000 10 (runPrimalTours 656 130 1024 120 (gsInitList180 656))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 10 h_stage0_le r hr
  have h2 : ∀ r ≤ 656, (runPrimalTours 656 171 44000 2 (runPrimalTours 656 170 44000 10 (runPrimalTours 656 130 1024 120 (gsInitList180 656)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 656 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 656) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 656) (le_refl 656)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 656) (le_refl 656)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 195118919 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 656 W14_D_FIN W14_EPS_172
            (runCone 656 w14OuterCone (gsSchedUQ24_180 656 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 656 W14_D_FIN W14_EPS_172 (runCone 656 w14OuterCone c172_out) := hmono_n
      _ = 195118919 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((195118919 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3352911 * 3352911 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
