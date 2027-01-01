import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 383` Hermite Multiplier (`gamma = 31220022 / 1000000 = 31.220022`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x16` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `115462298` (`gamma_exact = 31.219554 <= 31.220022`).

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
def W14_GAMMA_NUM : Nat := 31220022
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
[0, 964889216, 1924726656, 2879512320, 3829246208, 4773928320, 5713558656, 6648137216, 7577664000, 8502139008,
  9421562240, 10335933696, 11245253376, 12149521280, 13048737408, 13942901760, 14832014336, 15716075136, 16595084160, 17469041408,
  18337946880, 19201800576, 20060602496, 20914352640, 21763051008, 22606697600, 23445292416, 24278835456, 25107326720, 25930766208,
  26749153920, 27562489856, 28370774016, 29174006400, 29972187008, 30765315840, 31553392896, 32336418176, 33114391680, 33887313408,
  34655183360, 35418001536, 36175767936, 36928482560, 37676145408, 38418756480, 39156315776, 39888823296, 40616279040, 41338683008,
  42056035200, 42768335616, 43475584256, 44177781120, 44874926208, 45567019520, 46254061056, 46936050816, 47612988800, 48284875008,
  48951709440, 49613492096, 50270222976, 50921902080, 51568529408, 52210104960, 52846628736, 53478100736, 54104520960, 54725889408,
  55342206080, 55953470976, 56559684096, 57160845440, 57756955008, 58348012800, 58934018816, 59514973056, 60090875520, 60661726208,
  61227525120, 61788272256, 62343967616, 62894611200, 63440203008, 63980743040, 64516231296, 65046667776, 65572052480, 66092385408,
  66607666560, 67117895936, 67623073536, 68123199360, 68618273408, 69108295680, 69593266176, 70073184896, 70548051840, 71017867008,
  71482630400, 71942342016, 72397001856, 72846609920, 73291166208, 73730670720, 74165123456, 74594524416, 75018873600, 75438171008,
  75852416640, 76261610496, 76665752576, 77064842880, 77458881408, 77847868160, 78231803136, 78610686336, 78984517760, 79353297408,
  79717025280, 80075701376, 80429325696, 80777898240, 81121419008, 81459888000, 81793305216, 82121670656, 82444984320, 82763246208,
  83076456320, 83384614656, 83687721216, 83985776000, 84278779008, 84566730240, 84849629696, 85127477376, 85400273280, 85668017408,
  85930709760, 86188350336, 86440939136, 86688476160, 86930961408, 87168394880, 87400776576, 87628106496, 87850384640, 88067611008,
  88279785600, 88486908416, 88688979456, 88885998720, 89077966208, 89264881920, 89446745856, 89623558016, 89795318400, 89962027008,
  90123683840, 90280288896, 90431842176, 90578343680, 90719793408, 90856191360, 90987537536, 91113831936, 91235074560, 91351265408,
  91462404480, 91568491776, 91669527296, 91765511040, 91856443008, 91942323200, 92023151616, 92098928256, 92169653120, 92235326208,
  92295947520, 92351517056, 92402034816, 92447500800, 92487915008, 92523277440, 92553588096, 92578846976, 92599054080, 92614209408,
  92624312960, 92629364736, 92629364736, 92624312960, 92614209408, 92599054080, 92578846976, 92553588096, 92523277440, 92487915008,
  92447500800, 92402034816, 92351517056, 92295947520, 92235326208, 92169653120, 92098928256, 92023151616, 91942323200, 91856443008,
  91765511040, 91669527296, 91568491776, 91462404480, 91351265408, 91235074560, 91113831936, 90987537536, 90856191360, 90719793408,
  90578343680, 90431842176, 90280288896, 90123683840, 89962027008, 89795318400, 89623558016, 89446745856, 89264881920, 89077966208,
  88885998720, 88688979456, 88486908416, 88279785600, 88067611008, 87850384640, 87628106496, 87400776576, 87168394880, 86930961408,
  86688476160, 86440939136, 86188350336, 85930709760, 85668017408, 85400273280, 85127477376, 84849629696, 84566730240, 84278779008,
  83985776000, 83687721216, 83384614656, 83076456320, 82763246208, 82444984320, 82121670656, 81793305216, 81459888000, 81121419008,
  80777898240, 80429325696, 80075701376, 79717025280, 79353297408, 78984517760, 78610686336, 78231803136, 77847868160, 77458881408,
  77064842880, 76665752576, 76261610496, 75852416640, 75438171008, 75018873600, 74594524416, 74165123456, 73730670720, 73291166208,
  72846609920, 72397001856, 71942342016, 71482630400, 71017867008, 70548051840, 70073184896, 69593266176, 69108295680, 68618273408,
  68123199360, 67623073536, 67117895936, 66607666560, 66092385408, 65572052480, 65046667776, 64516231296, 63980743040, 63440203008,
  62894611200, 62343967616, 61788272256, 61227525120, 60661726208, 60090875520, 59514973056, 58934018816, 58348012800, 57756955008,
  57160845440, 56559684096, 55953470976, 55342206080, 54725889408, 54104520960, 53478100736, 52846628736, 52210104960, 51568529408,
  50921902080, 50270222976, 49613492096, 48951709440, 48284875008, 47612988800, 46936050816, 46254061056, 45567019520, 44874926208,
  44177781120, 43475584256, 42768335616, 42056035200, 41338683008, 40616279040, 39888823296, 39156315776, 38418756480, 37676145408,
  36928482560, 36175767936, 35418001536, 34655183360, 33887313408, 33114391680, 32336418176, 31553392896, 30765315840, 29972187008,
  29174006400, 28370774016, 27562489856, 26749153920, 25930766208, 25107326720, 24278835456, 23445292416, 22606697600, 21763051008,
  20914352640, 20060602496, 19201800576, 18337946880, 17469041408, 16595084160, 15716075136, 14832014336, 13942901760, 13048737408,
  12149521280, 11245253376, 10335933696, 9421562240, 8502139008, 7577664000, 6648137216, 5713558656, 4773928320, 3829246208,
  2879512320, 1924726656, 964889216, 0]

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
[0, 138932617, 277143276, 414631862, 551398268, 687442404, 822764194, 957363576, 1091240501, 1224394934,
  1356826853, 1488536248, 1619523121, 1749787485, 1879329366, 2008148800, 2136245833, 2263620522, 2390272933, 2516203143,
  2641411236, 2765897306, 2889661455, 3012703793, 3135024437, 3256623513, 3377501152, 3497657492, 3617092678, 3735806860,
  3853800195, 3971072843, 4087624970, 4203456746, 4318568345, 4432959945, 4546631728, 4659583884, 4771816614, 4883330122,
  4994124612, 5104200290, 5213557362, 5322196035, 5430116514, 5537319004, 5643803715, 5749570855, 5854620630, 5958953243,
  6062568896, 6165467786, 6267650107, 6369116051, 6469865805, 6569899552, 6669217471, 6767819734, 6865706510, 6962877961,
  7059334244, 7155075508, 7250101899, 7344413556, 7438010610, 7530893184, 7623061391, 7714515335, 7805255112, 7895280807,
  7984592494, 8073190235, 8161074082, 8248244076, 8334700244, 8420442600, 8505471145, 8589785867, 8673386740, 8756273721,
  8838446753, 8919905762, 9000650655, 9080681325, 9159997643, 9238599465, 9316486624, 9393658935, 9470116190, 9545858160,
  9620884593, 9695195214, 9768789723, 9841667794, 9913829075, 9985273187, 10055999721, 10126008240, 10195298275, 10263869326,
  10331720860, 10398852307, 10465263061, 10530952477, 10595919871, 10660164515, 10723685639, 10786482425, 10848554008, 10909899471,
  10970517844, 11030408097, 11089569142, 11147999825, 11205698923, 11262665140, 11318897102, 11374393350, 11429152332, 11483172397,
  11536451785, 11588988613, 11640780865, 11691826372, 11742122789, 11791667561, 11840462811, 11888510707, 11935813298, 11982372469,
  12028190153, 12073268246, 12117609327, 12161214615, 12204085935, 12246225078, 12287633795, 12328313801, 12368266773, 12407494351,
  12445998138, 12483779654, 12520840427, 12557181946, 12592805665, 12627712998, 12661905322, 12695383927, 12728150115, 12760205148,
  12791550251, 12822186609, 12852115319, 12881337489, 12909854188, 12937666446, 12964775253, 12991181560, 13016886278, 13041890276,
  13066194332, 13089799235, 13112705733, 13134914534, 13156426304, 13177241667, 13197361880, 13216788716, 13235522539, 13253563785,
  13270912731, 13287569609, 13303534724, 13318808217, 13333390183, 13347281402, 13360481870, 13372991535, 13384810297, 13395938008,
  13406374470, 13416119435, 13425172737, 13433534025, 13441202896, 13448178893, 13454461644, 13460050583, 13464945089, 13469144626,
  13472648457, 13475456228, 13477567227, 13478980531, 13479695155, 13479710049, 13479024099, 13477636284, 13475545355, 13472749991,
  13469248802, 13465040325, 13460123194, 13454495793, 13448156426, 13441103317, 13433334872, 13424849283, 13415644254, 13405717819,
  13395067823, 13383691842, 13371587669, 13358752653, 13345184434, 13330880099, 13315836920, 13300051968, 13283522177, 13266244383,
  13248215258, 13229431305, 13209888908, 13189584297, 13168513542, 13146672561, 13124057056, 13100662729, 13076484892, 13051518645,
  13025758871, 12999200215, 12971837070, 12943663567, 12914673546, 12884860545, 12854217773, 12822738172, 12790414186, 12757237840,
  12723200707, 12688293858, 12652507812, 12615832481, 12578257097, 12539770162, 12500359258, 12460010978, 12418710772, 12376442744,
  12333189407, 12288931320, 12243646639, 12197310453, 12149893065, 12102000029, 12053639267, 12004797400, 11955455444, 11905621340,
  11855292207, 11804558741, 11753246641, 11701436194, 11649124387, 11596308168, 11542984441, 11489150069, 11434801869, 11379936616,
  11324545134, 11268630011, 11212187879, 11155215320, 11097708867, 11039665001, 10981073959, 10921938314, 10862254385, 10802018446,
  10741226689, 10679868791, 10617947312, 10555458288, 10492397664, 10428761331, 10364545114, 10299744769, 10234355980, 10168367434,
  10101781603, 10034593949, 9966799853, 9898394615, 9829373454, 9759819276, 9689800459, 9619135665, 9547834506, 9475876703,
  9403256755, 9329984450, 9256038700, 9181413712, 9106198602, 9030292178, 8953688259, 8876380569, 8798362670, 8719628007,
  8640169903, 8559998655, 8479090100, 8397437117, 8315032390, 8231886474, 8147973688, 8063286243, 7977834847, 7891592562,
  7804608581, 7716836045, 7628246698, 7538831535, 7448581278, 7357486431, 7265558104, 7172765386, 7079097995, 6984545391,
  6889096693, 6792763213, 6695510937, 6597328008, 6498202238, 6398155369, 6297158251, 6195145501, 6092157667, 5988168277,
  5883140216, 5777099343, 5669985498, 5561834105, 5452570769, 5342216691, 5230743079, 5118129110, 5004358874, 4889408098,
  4773251305, 4655869598, 4537239342, 4417336037, 4296135959, 4173606797, 4049744515, 3924493782, 3797822769, 3669697918,
  3540083495, 3408941305, 3276231568, 3141910729, 3005933363, 2868250131, 2728819587, 2587569867, 2444439173, 2299360476,
  2152260254, 2003057818, 1851664743, 1697982467, 1541905430, 1383302537, 1222032823, 1057934186, 890817040, 720458864,
  546587998, 368872664, 186892395, 0]

private def eVec130 : List Nat :=
[0, 13673357, 27261407, 40763638, 54179548, 67508651, 80750471, 93904545, 106970424, 119947668,
  132835853, 145634563, 158343395, 170961959, 183489875, 195926773, 208272296, 220526097, 232687841, 244757200,
  256733862, 268617520, 280407880, 292104658, 303707579, 315216379, 326630801, 337950601, 349175542, 360305396,
  371339946, 382278983, 393122307, 403869726, 414521056, 425076125, 435534766, 445896821, 456162140, 466330582,
  476402014, 486376309, 496253349, 506033023, 515715229, 525299870, 534786858, 544176112, 553467556, 562661124,
  571756754, 580754393, 589653994, 598455515, 607158922, 615764188, 624271290, 632680213, 640990946, 649203488,
  657317838, 665334007, 673252006, 681071857, 688793582, 696417213, 703942785, 711370339, 718699921, 725931582,
  733065378, 740101370, 747039624, 753880210, 760623204, 767268686, 773816741, 780267457, 786620927, 792877250,
  799036527, 805098865, 811064373, 816933166, 822705363, 828381084, 833960458, 839443612, 844830681, 850121801,
  855317114, 860416763, 865420897, 870329665, 875143223, 879861729, 884485342, 889014227, 893448552, 897788485,
  902034201, 906185875, 910243687, 914207817, 918078450, 921855774, 925539978, 929131255, 932629800, 936035809,
  939349484, 942571026, 945700640, 948738533, 951684914, 954539994, 957303988, 959977111, 962559580, 965051616,
  967453440, 969765276, 971987350, 974119889, 976163122, 978117280, 979983049, 981761109, 983452134, 985056793,
  986575752, 988009669, 989359198, 990624989, 991807686, 992907927, 993926348, 994863577, 995720240, 996496955,
  997194339, 997813000, 998353545, 998816575, 999202685, 999512468, 999746511, 999905395, 999989701, 1000000000,
  999936863, 999800854, 999592533, 999312458, 998961180, 998539247, 998047202, 997485584, 996854929, 996155768,
  995388627, 994554031, 993652497, 992684540, 991650672, 990551399, 989387225, 988158648, 986866165, 985510266,
  984091440, 982610171, 981066939, 979462220, 977796488, 976070212, 974283857, 972437886, 970532758, 968568927,
  966546845, 964466960, 962329716, 960135556, 957884916, 955578232, 953215934, 950798450, 948326205, 945799619,
  943219112, 940585097, 937897986, 935158188, 932366108, 929522148, 926626707, 923680182, 920682964, 917635445,
  914538011, 911391046, 908194931, 904950043, 901656760, 898315451, 894926488, 891490236, 888007060, 884477320,
  880901374, 877279578, 873612285, 869899844, 866142603, 862340906, 858495096, 854605512, 850672490, 846696365,
  842677468, 838616128, 834512672, 830367423, 826180704, 821952832, 817684125, 813374898, 809025460, 804636123,
  800207192, 795738972, 791231766, 786685874, 782101592, 777479217, 772819041, 768121355, 763386447, 758614605,
  753806112, 748961249, 744080298, 739163535, 734211236, 729223674, 724201120, 719143844, 714052113, 708926191,
  703766342, 698572827, 693345905, 688085832, 682792865, 677499898, 672206931, 666913964, 661620997, 656328030,
  651035063, 645742096, 640449128, 635156160, 629863192, 624570224, 619277256, 613984288, 608691320, 603398352,
  598105384, 592812416, 587519448, 582226480, 576933512, 571640544, 566347576, 561054608, 555761640, 550468672,
  545175704, 539882736, 534589768, 529296800, 524003832, 518710864, 513417896, 508124928, 502831960, 497538992,
  492246024, 486953056, 481660088, 476367120, 471074152, 465781184, 460488216, 455195248, 449902280, 444609312,
  439316344, 434023376, 428730408, 423437440, 418144472, 412851504, 407558536, 402265568, 396972600, 391679632,
  386386664, 381093696, 375800728, 370507760, 365214792, 359921824, 354628856, 349335888, 344042920, 338749952,
  333456984, 328164016, 322871048, 317578080, 312285112, 306992144, 301699176, 296406208, 291113240, 285820272,
  280527304, 275234336, 269941368, 264648400, 259355432, 254062464, 248769496, 243476528, 238183560, 232890592,
  227597624, 222304656, 217011688, 211718720, 206425752, 201132784, 195839816, 190546848, 185253880, 179960912,
  174667944, 169374976, 164082008, 158789040, 153496072, 148203104, 142910136, 137617168, 132324200, 127031232,
  121738264, 116445296, 111152328, 105859360, 100566392, 95273424, 89980456, 84687488, 79394520, 74101552,
  68808584, 63515616, 58222648, 52929680, 47636712, 42343744, 37050776, 31757808, 26464840, 21171872,
  15878904, 10585936, 5292968, 0]

private def u130 : List Nat :=
[0, 138932618, 277143277, 414631863, 551398269, 687442405, 822764195, 957363577, 1091240502, 1224394936,
  1356826855, 1488536250, 1619523123, 1749787487, 1879329368, 2008148802, 2136245835, 2263620524, 2390272936, 2516203146,
  2641411239, 2765897309, 2889661458, 3012703796, 3135024440, 3256623516, 3377501155, 3497657496, 3617092682, 3735806864,
  3853800199, 3971072847, 4087624974, 4203456750, 4318568349, 4432959949, 4546631732, 4659583889, 4771816619, 4883330127,
  4994124617, 5104200295, 5213557367, 5322196040, 5430116519, 5537319009, 5643803720, 5749570860, 5854620635, 5958953249,
  6062568902, 6165467792, 6267650113, 6369116057, 6469865811, 6569899558, 6669217477, 6767819740, 6865706516, 6962877967,
  7059334250, 7155075514, 7250101906, 7344413563, 7438010617, 7530893191, 7623061398, 7714515342, 7805255119, 7895280814,
  7984592501, 8073190242, 8161074089, 8248244083, 8334700251, 8420442607, 8505471152, 8589785875, 8673386748, 8756273729,
  8838446761, 8919905770, 9000650663, 9080681333, 9159997651, 9238599473, 9316486632, 9393658943, 9470116198, 9545858168,
  9620884601, 9695195222, 9768789731, 9841667802, 9913829083, 9985273195, 10055999729, 10126008249, 10195298284, 10263869335,
  10331720869, 10398852316, 10465263070, 10530952486, 10595919880, 10660164524, 10723685648, 10786482434, 10848554017, 10909899480,
  10970517853, 11030408106, 11089569151, 11147999834, 11205698932, 11262665149, 11318897111, 11374393359, 11429152341, 11483172406,
  11536451794, 11588988622, 11640780874, 11691826381, 11742122798, 11791667570, 11840462820, 11888510716, 11935813307, 11982372478,
  12028190162, 12073268255, 12117609336, 12161214624, 12204085944, 12246225087, 12287633804, 12328313810, 12368266782, 12407494360,
  12445998147, 12483779663, 12520840436, 12557181955, 12592805674, 12627713007, 12661905331, 12695383936, 12728150124, 12760205157,
  12791550260, 12822186618, 12852115328, 12881337498, 12909854197, 12937666455, 12964775262, 12991181569, 13016886287, 13041890285,
  13066194341, 13089799244, 13112705742, 13134914543, 13156426313, 13177241676, 13197361889, 13216788725, 13235522548, 13253563794,
  13270912740, 13287569618, 13303534733, 13318808226, 13333390192, 13347281411, 13360481879, 13372991544, 13384810306, 13395938017,
  13406374479, 13416119444, 13425172746, 13433534034, 13441202905, 13448178902, 13454461653, 13460050592, 13464945098, 13469144635,
  13472648466, 13475456237, 13477567236, 13478980540, 13479695164, 13479710058, 13479024108, 13477636293, 13475545364, 13472750000,
  13469248811, 13465040334, 13460123203, 13454495802, 13448156435, 13441103326, 13433334881, 13424849292, 13415644262, 13405717827,
  13395067831, 13383691850, 13371587677, 13358752661, 13345184442, 13330880107, 13315836928, 13300051976, 13283522185, 13266244391,
  13248215266, 13229431313, 13209888916, 13189584305, 13168513550, 13146672569, 13124057064, 13100662737, 13076484900, 13051518653,
  13025758879, 12999200223, 12971837078, 12943663575, 12914673554, 12884860552, 12854217780, 12822738179, 12790414193, 12757237847,
  12723200714, 12688293865, 12652507819, 12615832488, 12578257104, 12539770169, 12500359265, 12460010985, 12418710779, 12376442751,
  12333189414, 12288931327, 12243646646, 12197310460, 12149893072, 12102000036, 12053639274, 12004797407, 11955455450, 11905621346,
  11855292213, 11804558747, 11753246647, 11701436200, 11649124393, 11596308174, 11542984447, 11489150075, 11434801875, 11379936622,
  11324545140, 11268630017, 11212187885, 11155215326, 11097708873, 11039665007, 10981073965, 10921938320, 10862254391, 10802018451,
  10741226694, 10679868796, 10617947317, 10555458293, 10492397669, 10428761336, 10364545119, 10299744774, 10234355985, 10168367439,
  10101781608, 10034593954, 9966799858, 9898394620, 9829373459, 9759819281, 9689800464, 9619135670, 9547834511, 9475876708,
  9403256759, 9329984454, 9256038704, 9181413716, 9106198606, 9030292182, 8953688263, 8876380573, 8798362674, 8719628011,
  8640169907, 8559998659, 8479090104, 8397437121, 8315032394, 8231886478, 8147973692, 8063286247, 7977834851, 7891592566,
  7804608585, 7716836048, 7628246701, 7538831538, 7448581281, 7357486434, 7265558107, 7172765389, 7079097998, 6984545394,
  6889096696, 6792763216, 6695510940, 6597328011, 6498202241, 6398155372, 6297158254, 6195145504, 6092157670, 5988168280,
  5883140219, 5777099346, 5669985500, 5561834107, 5452570771, 5342216693, 5230743081, 5118129112, 5004358876, 4889408100,
  4773251307, 4655869600, 4537239344, 4417336039, 4296135961, 4173606799, 4049744517, 3924493784, 3797822771, 3669697920,
  3540083497, 3408941307, 3276231570, 3141910730, 3005933364, 2868250132, 2728819588, 2587569868, 2444439174, 2299360477,
  2152260255, 2003057819, 1851664744, 1697982468, 1541905431, 1383302538, 1222032824, 1057934187, 890817041, 720458865,
  546587999, 368872665, 186892396, 0]

private def c172_m0 : List Nat :=
[0, 115462316, 230334848, 344617330, 458309482, 571411007, 683921593, 795840913, 907168621, 1017904354,
  1128047732, 1237598356, 1346555807, 1454919646, 1562689415, 1669864633, 1776444799, 1882429386, 1987817844, 2092609598,
  2196804047, 2300400562, 2403398486, 2505797131, 2607595780, 2708793681, 2809390049, 2909384061, 3008774856, 3107561533,
  3205743147, 3303318707, 3400287173, 3496647452, 3592398394, 3687538786, 3782067349, 3875982729, 3969283490, 4061968102,
  4154034928, 4245482204, 4336311297, 4426523557, 4516120315, 4605102885, 4693472920, 4781232224, 4868382040, 4954923594,
  5040858068, 5126186653, 5210910522, 5295030829, 5378548712, 5461465264, 5543781587, 5625498765, 5706617864, 5787139932,
  5867065974, 5946396949, 6025133852, 6103277713, 6180829438, 6257789886, 6334160009, 6409940711, 6485132908, 6559737635,
  6633755714, 6707187920, 6780035038, 6852297893, 6923977232, 6995073785, 7065588263, 7135521359, 7204873747, 7273646111,
  7341839118, 7409453384, 7476489508, 7542948099, 7608829747, 7674135086, 7738864667, 7803018928, 7866598350, 7929603396,
  7992035052, 8053893286, 8115178532, 8175891204, 8236031697, 8295600384, 8354597619, 8413023735, 8470879044, 8528163803,
  8584878283, 8641022732, 8696597379, 8751602430, 8806038071, 8859904428, 8913201642, 8965929832, 9018089095, 9069679504,
  9120701073, 9171153830, 9221037780, 9270352904, 9319099160, 9367276481, 9414884776, 9461923929, 9508393760, 9554294104,
  9599624770, 9644385542, 9688576177, 9732196406, 9775246443, 9817726900, 9859637329, 9900977342, 9941746435, 9981944074,
  10021569786, 10060622977, 10099103024, 10137009826, 10174342692, 10211100901, 10247283699, 10282890300, 10317919882, 10352371591,
  10386244637, 10419538094, 10452251001, 10484382358, 10515931234, 10546896553, 10577277200, 10607072129, 10636280143, 10664900339,
  10692931545, 10720372433, 10747221630, 10773477716, 10799139225, 10824204764, 10848672768, 10872541621, 10895809655, 10918475149,
  10940536458, 10961991747, 10982839124, 11003076637, 11022702472, 11041714654, 11060110842, 11077888942, 11095046719, 11111581735,
  11127491716, 11142774053, 11157426356, 11171445817, 11184829767, 11197575386, 11209679748, 11221139853, 11231952575, 11242114658,
  11251622757, 11260473407, 11268663020, 11276187893, 11283044154, 11289227930, 11294735050, 11299561181, 11303701820, 11307152281,
  11309907684, 11311962945, 11313312756, 11313951574, 11313873603, 11313072837, 11311542887, 11309277041, 11306268235, 11302509018,
  11297991511, 11292707366, 11286647708, 11279803098, 11272163386, 11263717660, 11254454122, 11244359936, 11233421038, 11221621854,
  11208944951, 11195370511, 11180874694, 11165994512, 11150728261, 11135074209, 11119030616, 11102657321, 11085981570, 11068908941,
  11051437632, 11033561555, 11015283134, 10996600510, 10977511802, 10958015111, 10938104128, 10917781305, 10897044682, 10875892276,
  10854322086, 10832327567, 10809902089, 10787052694, 10763786509, 10740082923, 10715935077, 10691359518, 10666349355, 10640907126,
  10615054522, 10588755767, 10562003717, 10534800864, 10507154635, 10479052825, 10450493004, 10421472704, 10391989447, 10362040713,
  10331629056, 10300751928, 10269401575, 10237575341, 10205275814, 10172500305, 10139256735, 10105531721, 10071306277, 10036588341,
  10001375030, 9965757036, 9929560056, 9892864374, 9855666974, 9817964801, 9779754756, 9741033698, 9701798442, 9662045759,
  9621766470, 9580963160, 9539632457, 9497770940, 9455375138, 9412441529, 9368960346, 9324934158, 9280359281, 9235231984,
  9189548456, 9143298370, 9096484282, 9049102224, 9001148135, 8952617903, 8903507349, 8853812224, 8803528208, 8752643982,
  8701162014, 8649077761, 8596386599, 8543083823, 8489164646, 8434711969, 8379794165, 8324229889, 8268028749, 8211170459,
  8153649513, 8095475692, 8036627902, 7977100343, 7916982125, 7856172049, 7794663927, 7732451476, 7669528251, 7605887689,
  7541523104, 7476444787, 7410628567, 7344067313, 7276753701, 7208698277, 7139875352, 7070277126, 6999914297, 6928759918,
  6856863172, 6784177189, 6710673702, 6636343694, 6561177876, 6485166740, 6408321383, 6330610881, 6252024939, 6172553002,
  6092184175, 6010929755, 5928755713, 5845650175, 5761600937, 5676629723, 5590707364, 5503768459, 5415853536, 5326936102,
  5236979020, 5146008127, 5053963238, 4960879753, 4866683251, 4771394904, 4674985893, 4577435363, 4478727373, 4378837615,
  4277740576, 4175417320, 4071844172, 3966996589, 3860850801, 3753374447, 3644563438, 3534362386, 3422739402, 3309660860,
  3195090956, 3078991416, 2961322376, 2842040188, 2721099324, 2598450333, 2474051642, 2347831247, 2219727192, 2089672269,
  1957592752, 1823407715, 1687028457, 1548356091, 1407284666, 1263682611, 1117408363, 968299052, 816164070, 660779463,
  501871423, 339104589, 172051333, 0]

private def c172_out : List Nat :=
[0, 115462300, 230334816, 344617283, 458309419, 571410928, 683921499, 795840804, 907168497, 1017904215,
  1128047578, 1237598187, 1346555623, 1454919448, 1562689203, 1669864407, 1776444559, 1882429132, 1987817577, 2092609318,
  2196803754, 2300400256, 2403398167, 2505796799, 2607595435, 2708793323, 2809389678, 2909383678, 3008774461, 3107561126,
  3205742728, 3303318277, 3400286732, 3496647000, 3592397930, 3687538311, 3782066863, 3875982233, 3969282983, 4061967584,
  4154034400, 4245481666, 4336310749, 4426522999, 4516119747, 4605102307, 4693472333, 4781231628, 4868381435, 4954922979,
  5040857444, 5126186020, 5210909880, 5295030179, 5378548053, 5461464597, 5543780912, 5625498082, 5706617173, 5787139233,
  5867065267, 5946396234, 6025133129, 6103276983, 6180828701, 6257789142, 6334159257, 6409939952, 6485132142, 6559736862,
  6633754934, 6707187133, 6780034245, 6852297093, 6923976426, 6995072973, 7065587445, 7135520535, 7204872917, 7273645276,
  7341838277, 7409452538, 7476488656, 7542947241, 7608828884, 7674134218, 7738863794, 7803018050, 7866597468, 7929602509,
  7992034161, 8053892390, 8115177632, 8175890300, 8236030789, 8295599472, 8354596703, 8413022815, 8470878120, 8528162876,
  8584877352, 8641021798, 8696596442, 8751601490, 8806037128, 8859903482, 8913200693, 8965928880, 9018088140, 9069678547,
  9120700114, 9171152869, 9221036817, 9270351939, 9319098193, 9367275512, 9414883805, 9461922957, 9508392787, 9554293129,
  9599623794, 9644384564, 9688575197, 9732195425, 9775245461, 9817725917, 9859636345, 9900976357, 9941745449, 9981943087,
  10021568798, 10060621989, 10099102036, 10137008837, 10174341703, 10211099912, 10247282710, 10282889310, 10317918892, 10352370601,
  10386243647, 10419537104, 10452250011, 10484381368, 10515930244, 10546895563, 10577276210, 10607071139, 10636279154, 10664899350,
  10692930557, 10720371446, 10747220644, 10773476731, 10799138241, 10824203781, 10848671786, 10872540640, 10895808676, 10918474172,
  10940535482, 10961990773, 10982838152, 11003075667, 11022701504, 11041713688, 11060109878, 11077887980, 11095045759, 11111580777,
  11127490761, 11142773100, 11157425405, 11171444868, 11184828821, 11197574443, 11209678808, 11221138915, 11231951639, 11242113725,
  11251621827, 11260472480, 11268662096, 11276186972, 11283043236, 11289227016, 11294734140, 11299560275, 11303700917, 11307151382,
  11309906789, 11311962054, 11313311868, 11313950690, 11313872722, 11313071960, 11311542014, 11309276172, 11306267370, 11302508157,
  11297990654, 11292706513, 11286646859, 11279802253, 11272162546, 11263716824, 11254453290, 11244359108, 11233420215, 11221621036,
  11208944138, 11195369703, 11180873891, 11165993714, 11150727468, 11135073421, 11119029833, 11102656543, 11085980796, 11068908172,
  11051436868, 11033560795, 11015282379, 10996599760, 10977511057, 10958014370, 10938103392, 10917780574, 10897043956, 10875891555,
  10854321370, 10832326856, 10809901382, 10787051992, 10763785812, 10740082230, 10715934388, 10691358834, 10666348675, 10640906451,
  10615053852, 10588755102, 10562003057, 10534800208, 10507153984, 10479052179, 10450492363, 10421472067, 10391988814, 10362040085,
  10331628433, 10300751310, 10269400962, 10237574733, 10205275211, 10172499707, 10139256142, 10105531133, 10071305693, 10036587762,
  10001374456, 9965756467, 9929559492, 9892863814, 9855666419, 9817964250, 9779754210, 9741033157, 9701797906, 9662045227,
  9621765943, 9580962637, 9539631938, 9497770425, 9455374628, 9412441023, 9368959845, 9324933662, 9280358789, 9235231497,
  9189547974, 9143297893, 9096483810, 9049101756, 9001147672, 8952617445, 8903506895, 8853811775, 8803527764, 8752643542,
  8701161578, 8649077329, 8596386171, 8543083399, 8489164227, 8434711555, 8379793756, 8324229485, 8268028349, 8211170064,
  8153649123, 8095475307, 8036627522, 7977099968, 7916981755, 7856171684, 7794663567, 7732451121, 7669527901, 7605887343,
  7541522763, 7476444450, 7410628234, 7344066985, 7276753378, 7208697959, 7139875038, 7070276816, 6999913992, 6928759618,
  6856862876, 6784176897, 6710673414, 6636343411, 6561177598, 6485166467, 6408321115, 6330610617, 6252024679, 6172552747,
  6092183925, 6010929510, 5928755472, 5845649939, 5761600706, 5676629497, 5590707143, 5503768243, 5415853325, 5326935895,
  5236978818, 5146007929, 5053963045, 4960879565, 4866683067, 4771394725, 4674985718, 4577435193, 4478727208, 4378837455,
  4277740421, 4175417170, 4071844027, 3966996449, 3860850666, 3753374317, 3644563313, 3534362266, 3422739286, 3309660749,
  3195090849, 3078991314, 2961322279, 2842040096, 2721099237, 2598450250, 2474051563, 2347831173, 2219727122, 2089672203,
  1957592690, 1823407657, 1687028403, 1548356042, 1407284622, 1263682571, 1117408328, 968299022, 816164045, 660779443,
  501871408, 339104579, 172051328, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 383 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 253 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 71601450 72156500 1000000 tailC_130_1024 253 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 146986874095 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    146986874095 * 555050 ^ 40 ≤ 9 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 9 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 383, (runPrimalTours 383 130 1024 40 (gsInitList180 383)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 383) (b := 130) (epsP := 1024) (s_sub_b := 253) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 71601450) (bp := 72156500) (p := 555050) (q := 1000000)
    (D := 1000000000) (A := 146986874095) (B := 9) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 383 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 211) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 383 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 211) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 383 172 44000 16 u130 = c172_out := by
  have ha0 : runPrimalTours 383 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 383 172 44000 16 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 383 172 44000 t u130) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 383 172 44000 14 2 u130).trans
        ((congrArg (runPrimalTours 383 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 383 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 383 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 115462298 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 383 W14_D_FIN W14_EPS_172 (runCone 383 w14OuterCone c172_out) = 115462298 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 115462298 D24 (31220022 * 31220022) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 383 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 383 383 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 383 383 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 383, (gsSchedUQ24_180 383 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 383 w14OuterStages = (runPrimalTours 383 172 W14_EPS_172 16 (runPrimalTours 383 130 W14_EPS_PRE 40 (gsInitList180 383))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 383 w14OuterStages = (runPrimalTours 383 172 44000 16 (runPrimalTours 383 130 1024 40 (gsInitList180 383))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 383 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 383) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 383) (le_refl 383)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 383) (le_refl 383)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 115462298 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 383 W14_D_FIN W14_EPS_172
            (runCone 383 w14OuterCone (gsSchedUQ24_180 383 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 383 W14_D_FIN W14_EPS_172 (runCone 383 w14OuterCone c172_out) := hmono_n
      _ = 115462298 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((115462298 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((31220022 * 31220022 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
