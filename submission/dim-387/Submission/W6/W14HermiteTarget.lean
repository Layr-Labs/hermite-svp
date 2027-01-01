import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 387` Hermite Multiplier (`gamma = 32307025 / 1000000 = 32.307025`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x16` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `116610421` (`gamma_exact = 32.306271 <= 32.307025`).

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
def W14_GAMMA_NUM : Nat := 32307025
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 16 W14_EPS_172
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
[0, 974992768, 1944933760, 2909822976, 3869660416, 4824446080, 5774179968, 6718862080, 7658492416, 8593070976,
  9522597760, 10447072768, 11366496000, 12280867456, 13190187136, 14094455040, 14993671168, 15887835520, 16776948096, 17661008896,
  18540017920, 19413975168, 20282880640, 21146734336, 22005536256, 22859286400, 23707984768, 24551631360, 25390226176, 26223769216,
  27052260480, 27875699968, 28694087680, 29507423616, 30315707776, 31118940160, 31917120768, 32710249600, 33498326656, 34281351936,
  35059325440, 35832247168, 36600117120, 37362935296, 38120701696, 38873416320, 39621079168, 40363690240, 41101249536, 41833757056,
  42561212800, 43283616768, 44000968960, 44713269376, 45420518016, 46122714880, 46819859968, 47511953280, 48198994816, 48880984576,
  49557922560, 50229808768, 50896643200, 51558425856, 52215156736, 52866835840, 53513463168, 54155038720, 54791562496, 55423034496,
  56049454720, 56670823168, 57287139840, 57898404736, 58504617856, 59105779200, 59701888768, 60292946560, 60878952576, 61459906816,
  62035809280, 62606659968, 63172458880, 63733206016, 64288901376, 64839544960, 65385136768, 65925676800, 66461165056, 66991601536,
  67516986240, 68037319168, 68552600320, 69062829696, 69568007296, 70068133120, 70563207168, 71053229440, 71538199936, 72018118656,
  72492985600, 72962800768, 73427564160, 73887275776, 74341935616, 74791543680, 75236099968, 75675604480, 76110057216, 76539458176,
  76963807360, 77383104768, 77797350400, 78206544256, 78610686336, 79009776640, 79403815168, 79792801920, 80176736896, 80555620096,
  80929451520, 81298231168, 81661959040, 82020635136, 82374259456, 82722832000, 83066352768, 83404821760, 83738238976, 84066604416,
  84389918080, 84708179968, 85021390080, 85329548416, 85632654976, 85930709760, 86223712768, 86511664000, 86794563456, 87072411136,
  87345207040, 87612951168, 87875643520, 88133284096, 88385872896, 88633409920, 88875895168, 89113328640, 89345710336, 89573040256,
  89795318400, 90012544768, 90224719360, 90431842176, 90633913216, 90830932480, 91022899968, 91209815680, 91391679616, 91568491776,
  91740252160, 91906960768, 92068617600, 92225222656, 92376775936, 92523277440, 92664727168, 92801125120, 92932471296, 93058765696,
  93180008320, 93296199168, 93407338240, 93513425536, 93614461056, 93710444800, 93801376768, 93887256960, 93968085376, 94043862016,
  94114586880, 94180259968, 94240881280, 94296450816, 94346968576, 94392434560, 94432848768, 94468211200, 94498521856, 94523780736,
  94543987840, 94559143168, 94569246720, 94574298496, 94574298496, 94569246720, 94559143168, 94543987840, 94523780736, 94498521856,
  94468211200, 94432848768, 94392434560, 94346968576, 94296450816, 94240881280, 94180259968, 94114586880, 94043862016, 93968085376,
  93887256960, 93801376768, 93710444800, 93614461056, 93513425536, 93407338240, 93296199168, 93180008320, 93058765696, 92932471296,
  92801125120, 92664727168, 92523277440, 92376775936, 92225222656, 92068617600, 91906960768, 91740252160, 91568491776, 91391679616,
  91209815680, 91022899968, 90830932480, 90633913216, 90431842176, 90224719360, 90012544768, 89795318400, 89573040256, 89345710336,
  89113328640, 88875895168, 88633409920, 88385872896, 88133284096, 87875643520, 87612951168, 87345207040, 87072411136, 86794563456,
  86511664000, 86223712768, 85930709760, 85632654976, 85329548416, 85021390080, 84708179968, 84389918080, 84066604416, 83738238976,
  83404821760, 83066352768, 82722832000, 82374259456, 82020635136, 81661959040, 81298231168, 80929451520, 80555620096, 80176736896,
  79792801920, 79403815168, 79009776640, 78610686336, 78206544256, 77797350400, 77383104768, 76963807360, 76539458176, 76110057216,
  75675604480, 75236099968, 74791543680, 74341935616, 73887275776, 73427564160, 72962800768, 72492985600, 72018118656, 71538199936,
  71053229440, 70563207168, 70068133120, 69568007296, 69062829696, 68552600320, 68037319168, 67516986240, 66991601536, 66461165056,
  65925676800, 65385136768, 64839544960, 64288901376, 63733206016, 63172458880, 62606659968, 62035809280, 61459906816, 60878952576,
  60292946560, 59701888768, 59105779200, 58504617856, 57898404736, 57287139840, 56670823168, 56049454720, 55423034496, 54791562496,
  54155038720, 53513463168, 52866835840, 52215156736, 51558425856, 50896643200, 50229808768, 49557922560, 48880984576, 48198994816,
  47511953280, 46819859968, 46122714880, 45420518016, 44713269376, 44000968960, 43283616768, 42561212800, 41833757056, 41101249536,
  40363690240, 39621079168, 38873416320, 38120701696, 37362935296, 36600117120, 35832247168, 35059325440, 34281351936, 33498326656,
  32710249600, 31917120768, 31118940160, 30315707776, 29507423616, 28694087680, 27875699968, 27052260480, 26223769216, 25390226176,
  24551631360, 23707984768, 22859286400, 22005536256, 21146734336, 20282880640, 19413975168, 18540017920, 17661008896, 16776948096,
  15887835520, 14993671168, 14094455040, 13190187136, 12280867456, 11366496000, 10447072768, 9522597760, 8593070976, 7658492416,
  6718862080, 5774179968, 4824446080, 3869660416, 2909822976, 1944933760, 974992768, 0]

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
[0, 140364279, 280007243, 418928706, 557128501, 694606475, 831362491, 967396433, 1102708196, 1237297689,
  1371164836, 1504309575, 1636731857, 1768431647, 1899408923, 2029663674, 2159195903, 2288005624, 2416092861, 2543457651,
  2670100040, 2796020085, 2921217853, 3045693419, 3169446868, 3292478294, 3414787799, 3536375493, 3657241494, 3777385926,
  3896808921, 4015510617, 4133491159, 4250750698, 4367289389, 4483107393, 4598204876, 4712582008, 4826238963, 4939175920,
  5051393059, 5162890571, 5273668657, 5383727521, 5493067368, 5601688403, 5709590832, 5816774861, 5923240696, 6028988543,
  6134018611, 6238331108, 6341926239, 6444804209, 6546965218, 6648409464, 6749137141, 6849148441, 6948443552, 7047022656,
  7144885931, 7242033551, 7338465684, 7434182492, 7529184131, 7623470751, 7717042498, 7809899511, 7902041922, 7993469852,
  8084183416, 8174182717, 8263467851, 8352038902, 8439895945, 8527039043, 8613468247, 8699183597, 8784185121, 8868472833,
  8952046734, 9034906812, 9117053041, 9198485379, 9279203768, 9359208133, 9438498383, 9517074409, 9594936084, 9672083262,
  9748515778, 9824233445, 9899236056, 9973523382, 10047095171, 10119951148, 10192091013, 10263514441, 10334221079, 10404210547,
  10473482438, 10542036313, 10609871705, 10676988113, 10743385003, 10809061806, 10874017916, 10938252688, 11001765438, 11064555439,
  11126621919, 11187964062, 11248581002, 11308471822, 11367635551, 11426071161, 11483777562, 11540753601, 11596998055, 11652509629,
  11707286948, 11761328552, 11814632891, 11867198313, 11919023057, 11970105242, 12020442851, 12070033714, 12118875487, 12166965615,
  12214306222, 12260899475, 12306747422, 12351851949, 12396214990, 12439838440, 12482724878, 12524875522, 12566292199, 12606976698,
  12646930771, 12686156133, 12724654461, 12762427396, 12799476540, 12835803412, 12871409541, 12906296417, 12940465492, 12973918181,
  13006655861, 13038679823, 13069991368, 13100591758, 13130482217, 13159663931, 13188137997, 13215905523, 13242967578, 13269325192,
  13294979356, 13319931020, 13344181094, 13367730449, 13390579861, 13412730120, 13434181975, 13454936133, 13474993260, 13494353980,
  13513019549, 13530991741, 13548270921, 13564857524, 13580751826, 13595954060, 13610464531, 13624283380, 13637410702, 13649847278,
  13661593102, 13672648123, 13683012242, 13692685309, 13701667127, 13709957449, 13717556108, 13724462752, 13730676979, 13736198332,
  13741026440, 13745160736, 13748600598, 13751345492, 13753394679, 13754747806, 13755404161, 13755362822, 13754622802, 13753183052,
  13751042458, 13748200000, 13744654427, 13740404420, 13735448588, 13729785467, 13723413692, 13716331647, 13708537636, 13700029884,
  13690806795, 13680866563, 13670206891, 13658825813, 13646721173, 13633890548, 13620331732, 13606042072, 13591019209, 13575260230,
  13558762407, 13541522811, 13523538377, 13504805939, 13485322171, 13465083574, 13444086533, 13422327278, 13399801879, 13376506255,
  13352436106, 13327587136, 13301954655, 13275533765, 13248319347, 13220306047, 13191488258, 13161860111, 13131415446, 13100147802,
  13068050387, 13035116142, 13001337512, 12966706523, 12931214746, 12894853253, 12857612563, 12819482589, 12780452561, 12740510982,
  12699645434, 12657842511, 12615087662, 12571364990, 12526657009, 12480944278, 12434204953, 12386414123, 12337542092, 12288194412,
  12238379007, 12188082496, 12137285896, 12085997148, 12034213372, 11982025262, 11929258519, 11875993428, 11822226978, 11767956115,
  11713177745, 11657888729, 11602085886, 11545765989, 11488919863, 11431550096, 11373653320, 11315226117, 11256265021, 11196766511,
  11136720825, 11076130536, 11014991963, 10953301380, 10891054979, 10828242438, 10764866316, 10700922649, 10636407381, 10571316404,
  10505645543, 10439390554, 10372547122, 10305103932, 10237063457, 10168421159, 10099172420, 10029312539, 9958836734, 9887827913,
  9816354453, 9744235015, 9671479212, 9598066765, 9523992174, 9449265226, 9373864833, 9297785201, 9221115447, 9143754379,
  9065695816, 8986933482, 8907460940, 8827271634, 8746358886, 8664732994, 8582369796, 8499262170, 8415402799, 8330802239,
  8245434810, 8159292721, 8072386681, 7984689752, 7896251127, 7807023947, 7716979956, 7626110149, 7534405249, 7441855759,
  7348472789, 7254225427, 7159103393, 7063096145, 6966192804, 6868404680, 6769697760, 6670060188, 6569479775, 6467978263,
  6365526501, 6262059107, 6157616630, 6052172596, 5945689891, 5838194375, 5729625886, 5620019850, 5509301870, 5397493148,
  5284564892, 5170496279, 5055271400, 4938865981, 4821254544, 4702418193, 4582333293, 4460975344, 4338320622, 4214336817,
  4089019891, 3962314514, 3834188857, 3704609362, 3573540295, 3440943461, 3306779080, 3171003598, 3033571589, 2894433714,
  2753548526, 2610844163, 2466258825, 2319725484, 2171170619, 2020513540, 1867665821, 1712528901, 1554997220, 1394939683,
  1232215326, 1066662045, 898090256, 726277437, 550951928, 371781950, 188347038, 0]

private def eVec130 : List Nat :=
[0, 13466093, 26850086, 40151460, 53369711, 66504345, 79554881, 92520851, 105401799, 118197281,
  130906866, 143530132, 156066671, 168516085, 180877988, 193152005, 205337771, 217434934, 229443151, 241362089,
  253191426, 264930851, 276580063, 288138769, 299606689, 310983549, 322269089, 333463053, 344565200, 355575294,
  366493109, 377318430, 388051048, 398690764, 409237387, 419690735, 430050635, 440316921, 450489434, 460568026,
  470552555, 480442886, 490238894, 499940458, 509547469, 519059821, 528477418, 537800170, 547027993, 556160812,
  565198558, 574141168, 582988585, 591740762, 600397654, 608959224, 617425443, 625796286, 634071734, 642251774,
  650336401, 658325613, 666219414, 674017816, 681720834, 689328489, 696840808, 704257822, 711579569, 718806089,
  725937431, 732973647, 739914792, 746760928, 753512122, 760168443, 766729969, 773196777, 779568953, 785846585,
  792029765, 798118590, 804113162, 810013584, 815819967, 821532423, 827151068, 832676023, 838107412, 843445363,
  848690007, 853841478, 858899917, 863865463, 868738262, 873518462, 878206214, 882801674, 887304998, 891716349,
  896035888, 900263784, 904400204, 908445323, 912399315, 916262357, 920034630, 923716317, 927307605, 930808680,
  934219733, 937540958, 940772550, 943914705, 946967626, 949931512, 952806570, 955593004, 958291024, 960900840,
  963422665, 965856713, 968203200, 970462346, 972634369, 974719491, 976717938, 978629932, 980455702, 982195477,
  983849917, 985419679, 986905414, 988307769, 989627386, 990864900, 992020943, 993096142, 994091119, 995006491,
  995842869, 996600863, 997281075, 997884102, 998410540, 998860976, 999235996, 999536180, 999762103, 999914337,
  999993449, 1000000000, 999934549, 999797651, 999589854, 999311704, 998963742, 998546505, 998060527, 997506335,
  996884454, 996195406, 995439707, 994617869, 993730402, 992777810, 991760594, 990679251, 989534275, 988326155,
  987055376, 985722422, 984327769, 982871893, 981355265, 979778351, 978141616, 976445520, 974690519, 972877067,
  971005613, 969076603, 967090480, 965047684, 962948650, 960793811, 958583596, 956318431, 953998739, 951624940,
  949197449, 946716679, 944183041, 941596941, 938958783, 936268966, 933527889, 930735946, 927893528, 925001023,
  922058816, 919067290, 916026825, 912937796, 909800578, 906615541, 903383052, 900103477, 896777178, 893404515,
  889985844, 886521519, 883011891, 879457308, 875858117, 872214661, 868527279, 864796311, 861022091, 857204952,
  853345224, 849443235, 845499310, 841513771, 837486938, 833419130, 829310661, 825161844, 820972990, 816744406,
  812476398, 808169270, 803823322, 799438853, 795016158, 790555534, 786057270, 781521657, 776948981, 772339529,
  767693582, 763011422, 758293327, 753539574, 748750436, 743926187, 739067096, 734173430, 729245457, 724283440,
  719287641, 714258319, 709195734, 704100139, 698971790, 693810939, 688617834, 683392726, 678135859, 672878992,
  667622125, 662365258, 657108391, 651851524, 646594657, 641337790, 636080923, 630824056, 625567189, 620310322,
  615053455, 609796588, 604539721, 599282854, 594025987, 588769120, 583512253, 578255386, 572998519, 567741652,
  562484785, 557227918, 551971051, 546714184, 541457317, 536200450, 530943583, 525686716, 520429849, 515172982,
  509916115, 504659248, 499402381, 494145514, 488888647, 483631780, 478374913, 473118046, 467861179, 462604312,
  457347445, 452090578, 446833711, 441576844, 436319977, 431063110, 425806243, 420549376, 415292509, 410035642,
  404778775, 399521908, 394265041, 389008174, 383751307, 378494440, 373237573, 367980706, 362723839, 357466972,
  352210105, 346953238, 341696371, 336439504, 331182637, 325925770, 320668903, 315412036, 310155169, 304898302,
  299641435, 294384568, 289127701, 283870834, 278613967, 273357100, 268100233, 262843366, 257586499, 252329632,
  247072765, 241815898, 236559031, 231302164, 226045297, 220788430, 215531563, 210274696, 205017829, 199760962,
  194504095, 189247228, 183990361, 178733494, 173476627, 168219760, 162962893, 157706026, 152449159, 147192292,
  141935425, 136678558, 131421691, 126164824, 120907957, 115651090, 110394223, 105137356, 99880489, 94623622,
  89366755, 84109888, 78853020, 73596152, 68339284, 63082416, 57825548, 52568680, 47311812, 42054944,
  36798076, 31541208, 26284340, 21027472, 15770604, 10513736, 5256868, 0]

private def u130 : List Nat :=
[0, 140364280, 280007244, 418928707, 557128502, 694606476, 831362493, 967396435, 1102708198, 1237297691,
  1371164838, 1504309578, 1636731860, 1768431650, 1899408926, 2029663677, 2159195907, 2288005628, 2416092865, 2543457655,
  2670100044, 2796020089, 2921217858, 3045693424, 3169446873, 3292478299, 3414787804, 3536375499, 3657241500, 3777385932,
  3896808927, 4015510623, 4133491165, 4250750704, 4367289396, 4483107400, 4598204883, 4712582015, 4826238970, 4939175927,
  5051393067, 5162890579, 5273668665, 5383727529, 5493067376, 5601688411, 5709590840, 5816774870, 5923240705, 6028988552,
  6134018620, 6238331117, 6341926248, 6444804218, 6546965228, 6648409474, 6749137151, 6849148451, 6948443562, 7047022666,
  7144885941, 7242033561, 7338465694, 7434182503, 7529184142, 7623470762, 7717042509, 7809899522, 7902041933, 7993469863,
  8084183427, 8174182728, 8263467863, 8352038914, 8439895957, 8527039055, 8613468259, 8699183609, 8784185133, 8868472845,
  8952046746, 9034906824, 9117053054, 9198485392, 9279203781, 9359208146, 9438498396, 9517074422, 9594936097, 9672083275,
  9748515791, 9824233458, 9899236069, 9973523395, 10047095185, 10119951162, 10192091027, 10263514455, 10334221093, 10404210561,
  10473482452, 10542036327, 10609871719, 10676988127, 10743385017, 10809061820, 10874017930, 10938252702, 11001765452, 11064555453,
  11126621934, 11187964077, 11248581017, 11308471837, 11367635566, 11426071176, 11483777577, 11540753616, 11596998070, 11652509644,
  11707286963, 11761328567, 11814632906, 11867198328, 11919023072, 11970105257, 12020442866, 12070033729, 12118875502, 12166965630,
  12214306237, 12260899490, 12306747437, 12351851964, 12396215005, 12439838455, 12482724893, 12524875537, 12566292214, 12606976713,
  12646930786, 12686156148, 12724654476, 12762427411, 12799476555, 12835803427, 12871409556, 12906296432, 12940465507, 12973918196,
  13006655876, 13038679838, 13069991383, 13100591773, 13130482232, 13159663946, 13188138012, 13215905538, 13242967593, 13269325207,
  13294979371, 13319931035, 13344181109, 13367730464, 13390579876, 13412730135, 13434181990, 13454936148, 13474993275, 13494353995,
  13513019564, 13530991756, 13548270936, 13564857539, 13580751841, 13595954075, 13610464546, 13624283395, 13637410717, 13649847293,
  13661593117, 13672648138, 13683012257, 13692685324, 13701667142, 13709957464, 13717556123, 13724462767, 13730676994, 13736198347,
  13741026455, 13745160751, 13748600613, 13751345507, 13753394694, 13754747821, 13755404176, 13755362836, 13754622816, 13753183066,
  13751042472, 13748200014, 13744654441, 13740404434, 13735448602, 13729785481, 13723413706, 13716331661, 13708537650, 13700029898,
  13690806809, 13680866577, 13670206905, 13658825827, 13646721187, 13633890562, 13620331746, 13606042085, 13591019222, 13575260243,
  13558762420, 13541522824, 13523538390, 13504805952, 13485322184, 13465083587, 13444086546, 13422327291, 13399801892, 13376506268,
  13352436119, 13327587149, 13301954668, 13275533777, 13248319359, 13220306059, 13191488270, 13161860123, 13131415458, 13100147814,
  13068050399, 13035116154, 13001337524, 12966706535, 12931214758, 12894853265, 12857612575, 12819482601, 12780452572, 12740510993,
  12699645445, 12657842522, 12615087673, 12571365001, 12526657020, 12480944289, 12434204964, 12386414134, 12337542103, 12288194423,
  12238379018, 12188082506, 12137285906, 12085997158, 12034213382, 11982025272, 11929258529, 11875993438, 11822226988, 11767956125,
  11713177755, 11657888739, 11602085896, 11545765998, 11488919872, 11431550105, 11373653329, 11315226126, 11256265030, 11196766520,
  11136720834, 11076130545, 11014991972, 10953301389, 10891054988, 10828242447, 10764866324, 10700922657, 10636407389, 10571316412,
  10505645551, 10439390562, 10372547130, 10305103940, 10237063465, 10168421167, 10099172428, 10029312547, 9958836742, 9887827920,
  9816354460, 9744235022, 9671479219, 9598066772, 9523992181, 9449265233, 9373864840, 9297785208, 9221115454, 9143754386,
  9065695823, 8986933488, 8907460946, 8827271640, 8746358892, 8664733000, 8582369802, 8499262176, 8415402805, 8330802245,
  8245434816, 8159292727, 8072386687, 7984689758, 7896251132, 7807023952, 7716979961, 7626110154, 7534405254, 7441855764,
  7348472794, 7254225432, 7159103398, 7063096150, 6966192809, 6868404685, 6769697765, 6670060192, 6569479779, 6467978267,
  6365526505, 6262059111, 6157616634, 6052172600, 5945689895, 5838194379, 5729625890, 5620019854, 5509301874, 5397493151,
  5284564895, 5170496282, 5055271403, 4938865984, 4821254547, 4702418196, 4582333296, 4460975347, 4338320625, 4214336820,
  4089019894, 3962314517, 3834188859, 3704609364, 3573540297, 3440943463, 3306779082, 3171003600, 3033571591, 2894433716,
  2753548528, 2610844165, 2466258827, 2319725486, 2171170621, 2020513541, 1867665822, 1712528902, 1554997221, 1394939684,
  1232215327, 1066662046, 898090257, 726277438, 550951929, 371781951, 188347039, 0]

private def c172_m0 : List Nat :=
[0, 116610446, 232632031, 348064545, 462907763, 577161449, 690825351, 803899203, 916382724, 1028275618,
  1139577574, 1250288263, 1360407340, 1469934443, 1578869190, 1687211183, 1794960003, 1902115211, 2008676349, 2114642936,
  2220014471, 2324790427, 2428970254, 2532553377, 2635539195, 2737927079, 2839716371, 2940906385, 3041496402, 3141485671,
  3240873407, 3339658787, 3437840951, 3535418996, 3632391978, 3728758906, 3824518740, 3919670387, 4014212697, 4108144457,
  4201464388, 4294171136, 4386263265, 4477739244, 4568597438, 4658836082, 4748456543, 4837460170, 4925848295, 5013622232,
  5100783635, 5187334306, 5273275489, 5358608410, 5443334251, 5527454203, 5610969439, 5693881113, 5776190363, 5857898282,
  5939005972, 6019514517, 6099424983, 6178738418, 6257455826, 6335578167, 6413106436, 6490041664, 6566384755, 6642136570,
  6717298059, 6791870128, 6865853691, 6939249784, 7012059229, 7084282801, 7155921285, 7226975506, 7297446211, 7367334130,
  7436639974, 7505364436, 7573508190, 7641071920, 7708056292, 7774461924, 7840289413, 7905539369, 7970212383, 8034309087,
  8097830033, 8160775659, 8223146447, 8284942858, 8346165879, 8406815478, 8466892089, 8526396126, 8585327984, 8643688036,
  8701476636, 8758694117, 8815340791, 8871416915, 8926922759, 8981858573, 9036224585, 9090021001, 9143248006, 9195905727,
  9247994306, 9299513861, 9350464488, 9400846262, 9450659196, 9499903318, 9548578632, 9596685121, 9644222741, 9691191426,
  9737591085, 9783421603, 9828682799, 9873374507, 9917496537, 9961048673, 10004030672, 10046442265, 10088283666, 10129555487,
  10170257280, 10210388657, 10249949114, 10288938117, 10327355193, 10365199748, 10402471159, 10439169324, 10475293554, 10510843127,
  10545817289, 10580215253, 10614036199, 10647279272, 10679943682, 10712028503, 10743532773, 10774455493, 10804795732, 10834552414,
  10863724424, 10892310716, 10920310093, 10947721652, 10974544221, 11000776472, 11026417032, 11051464481, 11075917353, 11099774255,
  11123033622, 11145693838, 11167753235, 11189210092, 11210062764, 11230309416, 11249948156, 11268977032, 11287394230, 11305197775,
  11322385325, 11338954787, 11354903926, 11370230305, 11384931649, 11399005348, 11412449014, 11425259838, 11437435151, 11448972133,
  11459867858, 11470119325, 11479723409, 11488676855, 11496976316, 11504618328, 11511599304, 11517915539, 11523563162, 11528538301,
  11532836784, 11536454278, 11539386279, 11541628103, 11543174868, 11544021491, 11544162664, 11543592844, 11542306235, 11540296831,
  11537558243, 11534083759, 11529866315, 11524898460, 11519172315, 11512679532, 11505411236, 11497357988, 11488509638, 11478855273,
  11468383097, 11457080273, 11444932737, 11431924915, 11418039374, 11403256296, 11387551841, 11371463021, 11354988132, 11338125442,
  11320873211, 11303291278, 11285406888, 11267125621, 11248445674, 11229360958, 11209873899, 11189982637, 11169685291, 11148979961,
  11127860340, 11106328879, 11084383618, 11062022574, 11039243746, 11016040589, 10992406472, 10968348439, 10943873616, 10918961391,
  10893604906, 10867820709, 10841601907, 10814951040, 10787889798, 10760382405, 10732421717, 10704010225, 10675155358, 10645844910,
  10616076451, 10585847512, 10555155616, 10523998244, 10492377949, 10460292183, 10427733192, 10394698320, 10361190155, 10327206008,
  10292753800, 10257820148, 10222386065, 10186459491, 10150037542, 10113210910, 10075805292, 10037900971, 9999494933, 9960584121,
  9921165438, 9881235742, 9840791848, 9799830526, 9758342599, 9716330650, 9673791308, 9630721152, 9587116712, 9542974464,
  9498284643, 9453049817, 9407266301, 9360930366, 9314038200, 9266579476, 9218556750, 9169966053, 9120803326, 9071064456,
  9020745263, 8969841500, 8918348846, 8866255981, 8813565374, 8760272482, 8706372681, 8651861266, 8596733451, 8541072136,
  8484945694, 8428172780, 8370763001, 8312696073, 8253966489, 8194584030, 8134527602, 8073791405, 8012464549, 7950445835,
  7887729075, 7824307986, 7760176123, 7695326923, 7629753700, 7563466745, 7496441886, 7428671994, 7360149744, 7290885682,
  7220854118, 7150047253, 7078475786, 7006112769, 6933007384, 6859112762, 6784400636, 6708861990, 6632487534, 6555267760,
  6477213765, 6398294624, 6318500043, 6237819468, 6156242003, 6073778945, 5990396264, 5906082088, 5820824212, 5734644360,
  5647513363, 5559365820, 5470242259, 5380116186, 5288950466, 5196770934, 5103517407, 5009225284, 4913820143, 4817323158,
  4719705508, 4620946340, 4521029712, 4419931316, 4317625639, 4214093745, 4109311959, 4003255738, 3895901312, 3787216320,
  3677196673, 3565786983, 3452955360, 3338668180, 3222889637, 3105581459, 2986703781, 2866212955, 2744063453, 2620205823,
  2494598493, 2367169460, 2237856766, 2106593204, 1973305048, 1837911372, 1700323475, 1560442471, 1418162408, 1273351715,
  1125868829, 975550880, 822207260, 665614015, 505497337, 341521865, 173259971, 0]

private def c172_out : List Nat :=
[0, 116610424, 232631987, 348064479, 462907676, 577161341, 690825222, 803899053, 916382554, 1028275428,
  1139577364, 1250288033, 1360407090, 1469934173, 1578868901, 1687210875, 1794959676, 1902114865, 2008675984, 2114642553,
  2220014069, 2324790007, 2428969816, 2532552921, 2635538721, 2737926588, 2839715863, 2940905860, 3041495860, 3141485113,
  3240872833, 3339658197, 3437840345, 3535418375, 3632391342, 3728758255, 3824518074, 3919669706, 4014212001, 4108143747,
  4201463664, 4294170398, 4386262512, 4477738477, 4568596657, 4658835287, 4748455734, 4837459348, 4925847460, 5013621384,
  5100782774, 5187333433, 5273274604, 5358607513, 5443333342, 5527453283, 5610968507, 5693880170, 5776189409, 5857897317,
  5939004996, 6019513530, 6099423985, 6178737410, 6257454808, 6335577139, 6413105398, 6490040616, 6566383698, 6642135503,
  6717296983, 6791869042, 6865852596, 6939248680, 7012058116, 7084281680, 7155920156, 7226974368, 7297445065, 7367332976,
  7436638813, 7505363267, 7573507013, 7641070736, 7708055101, 7774460726, 7840288208, 7905538158, 7970211165, 8034307863,
  8097828803, 8160774423, 8223145205, 8284941610, 8346164626, 8406814219, 8466890825, 8526394857, 8585326710, 8643686757,
  8701475352, 8758692828, 8815339497, 8871415617, 8926921457, 8981857267, 9036223275, 9090019687, 9143246688, 9195904406,
  9247992981, 9299512532, 9350463156, 9400844927, 9450657858, 9499901977, 9548577289, 9596683775, 9644221392, 9691190075,
  9737589732, 9783420247, 9828681440, 9873373146, 9917495174, 9961047308, 10004029305, 10046440896, 10088282296, 10129554116,
  10170255908, 10210387284, 10249947740, 10288936742, 10327353817, 10365198372, 10402469783, 10439167948, 10475292178, 10510841751,
  10545815913, 10580213877, 10614034823, 10647277896, 10679942306, 10712027127, 10743531398, 10774454119, 10804794359, 10834551042,
  10863723053, 10892309346, 10920308725, 10947720285, 10974542856, 11000775109, 11026415671, 11051463122, 11075915996, 11099772900,
  11123032269, 11145692487, 11167751887, 11189208747, 11210061421, 11230308076, 11249946819, 11268975698, 11287392898, 11305196446,
  11322383999, 11338953464, 11354902606, 11370228988, 11384930335, 11399004038, 11412447707, 11425258534, 11437433850, 11448970835,
  11459866564, 11470118035, 11479722123, 11488675573, 11496975038, 11504617054, 11511598034, 11517914273, 11523561900, 11528537043,
  11532835530, 11536453028, 11539385034, 11541626862, 11543173632, 11544020260, 11544161438, 11543591624, 11542305020, 11540295621,
  11537557038, 11534082559, 11529865120, 11524897270, 11519171131, 11512678354, 11505410064, 11497356822, 11488508478, 11478854119,
  11468381949, 11457079131, 11444931601, 11431923785, 11418038251, 11403255180, 11387550731, 11371461918, 11354987035, 11338124351,
  11320872126, 11303290199, 11285405816, 11267124556, 11248444615, 11229359906, 11209872853, 11189981597, 11169684258, 11148978935,
  11127859321, 11106327867, 11084382612, 11062021575, 11039242754, 11016039603, 10992405493, 10968347466, 10943872649, 10918960431,
  10893603953, 10867819762, 10841600967, 10814950107, 10787888871, 10760381484, 10732420802, 10704009317, 10675154456, 10645844014,
  10616075561, 10585846629, 10555154740, 10523997374, 10492377086, 10460291326, 10427732341, 10394697475, 10361189316, 10327205175,
  10292752973, 10257819327, 10222385251, 10186458683, 10150036740, 10113210115, 10075804504, 10037900190, 9999494158, 9960583353,
  9921164676, 9881234986, 9840791098, 9799829783, 9758341862, 9716329920, 9673790585, 9630720436, 9587116003, 9542973762,
  9498283947, 9453049128, 9407265619, 9360929691, 9314037531, 9266578814, 9218556095, 9169965405, 9120802684, 9071063820,
  9020744634, 8969840877, 8918348229, 8866255371, 8813564771, 8760271886, 8706372092, 8651860684, 8596732875, 8541071566,
  8484945130, 8428172223, 8370762451, 8312695529, 8253965951, 8194583499, 8134527077, 8073790886, 8012464036, 7950445328,
  7887728574, 7824307491, 7760175634, 7695326440, 7629753224, 7563466275, 7496441423, 7428671537, 7360149293, 7290885237,
  7220853680, 7150046822, 7078475362, 7006112352, 6933006974, 6859112359, 6784400240, 6708861600, 6632487150, 6555267382,
  6477213393, 6398294259, 6318499685, 6237819116, 6156241658, 6073778607, 5990395933, 5906081764, 5820823894, 5734644048,
  5647513057, 5559365520, 5470241965, 5380115899, 5288950185, 5196770660, 5103517140, 5009225024, 4913819890, 4817322912,
  4719705269, 4620946108, 4521029486, 4419931096, 4317625425, 4214093537, 4109311757, 4003255543, 3895901123, 3787216137,
  3677196496, 3565786813, 3452955197, 3338668024, 3222889488, 3105581317, 2986703645, 2866212825, 2744063329, 2620205706,
  2494598383, 2367169356, 2237856669, 2106593114, 1973304965, 1837911296, 1700323406, 1560442408, 1418162352, 1273351665,
  1125868785, 975550843, 822207229, 665613991, 505497319, 341521853, 173259965, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 387 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 257 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 72502515 73064550 1000000 tailC_130_1024 257 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 149641522291 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    149641522291 * 562035 ^ 40 ≤ 15 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 15 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 387, (runPrimalTours 387 130 1024 40 (gsInitList180 387)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 387) (b := 130) (epsP := 1024) (s_sub_b := 257) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 72502515) (bp := 73064550) (p := 562035) (q := 1000000)
    (D := 1000000000) (A := 149641522291) (B := 15) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 387 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 215) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 387 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 215) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 387 172 44000 16 u130 = c172_out := by
  have ha0 : runPrimalTours 387 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 387 172 44000 16 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 387 172 44000 t u130) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 387 172 44000 14 2 u130).trans
        ((congrArg (runPrimalTours 387 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 387 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 387 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 116610421 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 387 W14_D_FIN W14_EPS_172 (runCone 387 w14OuterCone c172_out) = 116610421 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 116610421 D24 (32307025 * 32307025) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 387 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 387 387 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 387 387 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 387, (gsSchedUQ24_180 387 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 387 w14OuterStages = (runPrimalTours 387 172 W14_EPS_172 16 (runPrimalTours 387 130 W14_EPS_PRE 40 (gsInitList180 387))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 387 w14OuterStages = (runPrimalTours 387 172 44000 16 (runPrimalTours 387 130 1024 40 (gsInitList180 387))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 387 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 387) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 387) (le_refl 387)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 387) (le_refl 387)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 116610421 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 387 W14_D_FIN W14_EPS_172
            (runCone 387 w14OuterCone (gsSchedUQ24_180 387 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 387 W14_D_FIN W14_EPS_172 (runCone 387 w14OuterCone c172_out) := hmono_n
      _ = 116610421 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((116610421 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((32307025 * 32307025 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
