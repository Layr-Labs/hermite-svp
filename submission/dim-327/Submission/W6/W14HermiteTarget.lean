import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 327` Hermite Multiplier (`gamma = 18927743 / 1000000 = 18.927743`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x12` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `98670627` (`gamma_exact = 18.927461 <= 18.927743`).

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
def W14_GAMMA_NUM : Nat := 18927743
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 12 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  []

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
[0, 823439488, 1641827200, 2455163136, 3263447296, 4066679680, 4864860288, 5657989120, 6446066176, 7229091456,
  8007064960, 8779986688, 9547856640, 10310674816, 11068441216, 11821155840, 12568818688, 13311429760, 14048989056, 14781496576,
  15508952320, 16231356288, 16948708480, 17661008896, 18368257536, 19070454400, 19767599488, 20459692800, 21146734336, 21828724096,
  22505662080, 23177548288, 23844382720, 24506165376, 25162896256, 25814575360, 26461202688, 27102778240, 27739302016, 28370774016,
  28997194240, 29618562688, 30234879360, 30846144256, 31452357376, 32053518720, 32649628288, 33240686080, 33826692096, 34407646336,
  34983548800, 35554399488, 36120198400, 36680945536, 37236640896, 37787284480, 38332876288, 38873416320, 39408904576, 39939341056,
  40464725760, 40985058688, 41500339840, 42010569216, 42515746816, 43015872640, 43510946688, 44000968960, 44485939456, 44965858176,
  45440725120, 45910540288, 46375303680, 46835015296, 47289675136, 47739283200, 48183839488, 48623344000, 49057796736, 49487197696,
  49911546880, 50330844288, 50745089920, 51154283776, 51558425856, 51957516160, 52351554688, 52740541440, 53124476416, 53503359616,
  53877191040, 54245970688, 54609698560, 54968374656, 55321998976, 55670571520, 56014092288, 56352561280, 56685978496, 57014343936,
  57337657600, 57655919488, 57969129600, 58277287936, 58580394496, 58878449280, 59171452288, 59459403520, 59742302976, 60020150656,
  60292946560, 60560690688, 60823383040, 61081023616, 61333612416, 61581149440, 61823634688, 62061068160, 62293449856, 62520779776,
  62743057920, 62960284288, 63172458880, 63379581696, 63581652736, 63778672000, 63970639488, 64157555200, 64339419136, 64516231296,
  64687991680, 64854700288, 65016357120, 65172962176, 65324515456, 65471016960, 65612466688, 65748864640, 65880210816, 66006505216,
  66127747840, 66243938688, 66355077760, 66461165056, 66562200576, 66658184320, 66749116288, 66834996480, 66915824896, 66991601536,
  67062326400, 67127999488, 67188620800, 67244190336, 67294708096, 67340174080, 67380588288, 67415950720, 67446261376, 67471520256,
  67491727360, 67506882688, 67516986240, 67522038016, 67522038016, 67516986240, 67506882688, 67491727360, 67471520256, 67446261376,
  67415950720, 67380588288, 67340174080, 67294708096, 67244190336, 67188620800, 67127999488, 67062326400, 66991601536, 66915824896,
  66834996480, 66749116288, 66658184320, 66562200576, 66461165056, 66355077760, 66243938688, 66127747840, 66006505216, 65880210816,
  65748864640, 65612466688, 65471016960, 65324515456, 65172962176, 65016357120, 64854700288, 64687991680, 64516231296, 64339419136,
  64157555200, 63970639488, 63778672000, 63581652736, 63379581696, 63172458880, 62960284288, 62743057920, 62520779776, 62293449856,
  62061068160, 61823634688, 61581149440, 61333612416, 61081023616, 60823383040, 60560690688, 60292946560, 60020150656, 59742302976,
  59459403520, 59171452288, 58878449280, 58580394496, 58277287936, 57969129600, 57655919488, 57337657600, 57014343936, 56685978496,
  56352561280, 56014092288, 55670571520, 55321998976, 54968374656, 54609698560, 54245970688, 53877191040, 53503359616, 53124476416,
  52740541440, 52351554688, 51957516160, 51558425856, 51154283776, 50745089920, 50330844288, 49911546880, 49487197696, 49057796736,
  48623344000, 48183839488, 47739283200, 47289675136, 46835015296, 46375303680, 45910540288, 45440725120, 44965858176, 44485939456,
  44000968960, 43510946688, 43015872640, 42515746816, 42010569216, 41500339840, 40985058688, 40464725760, 39939341056, 39408904576,
  38873416320, 38332876288, 37787284480, 37236640896, 36680945536, 36120198400, 35554399488, 34983548800, 34407646336, 33826692096,
  33240686080, 32649628288, 32053518720, 31452357376, 30846144256, 30234879360, 29618562688, 28997194240, 28370774016, 27739302016,
  27102778240, 26461202688, 25814575360, 25162896256, 24506165376, 23844382720, 23177548288, 22505662080, 21828724096, 21146734336,
  20459692800, 19767599488, 19070454400, 18368257536, 17661008896, 16948708480, 16231356288, 15508952320, 14781496576, 14048989056,
  13311429760, 12568818688, 11821155840, 11068441216, 10310674816, 9547856640, 8779986688, 8007064960, 7229091456, 6446066176,
  5657989120, 4864860288, 4066679680, 3263447296, 2455163136, 1641827200, 823439488, 0]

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
[0, 118997424, 237279361, 354845973, 471697416, 587833840, 703255391, 817962208, 931954423, 1045232158,
  1157795526, 1269644631, 1380779569, 1491200424, 1600907271, 1709900173, 1818179181, 1925744335, 2032595663, 2138733179,
  2244156884, 2348866766, 2452862800, 2556144942, 2658713135, 2760567304, 2861707358, 2962133188, 3061844667, 3160841650,
  3259123970, 3356691441, 3453543856, 3549680986, 3645102580, 3739808362, 3833798031, 3927071263, 4019627705, 4111466977,
  4202588672, 4292992351, 4382677547, 4471643759, 4559890453, 4647417060, 4734222974, 4820307551, 4905670105, 4990309910,
  5074226194, 5157418141, 5239884885, 5321625509, 5402639042, 5482924456, 5562480661, 5641306504, 5719400762, 5796762140,
  5873389263, 5949280671, 6024434814, 6098850040, 6172524588, 6245456577, 6317643990, 6389084657, 6459776234, 6529716166,
  6598906577, 6667349634, 6735047385, 6802001716, 6868214561, 6933687815, 6998424057, 7062424505, 7125690986, 7188225289,
  7250029166, 7311104332, 7371452464, 7431075203, 7489974151, 7548150827, 7605606760, 7662343440, 7718362319, 7773664812,
  7828252296, 7882126062, 7935287411, 7987737605, 8039477868, 8090509386, 8140833256, 8190450586, 8239362445, 8287569864,
  8335073832, 8381875300, 8427975178, 8473374337, 8518073553, 8562073616, 8605375275, 8647979237, 8689886168, 8731096692,
  8771612065, 8811434061, 8850563045, 8888999452, 8926743559, 8963795597, 9000155872, 9035824525, 9070801651, 9105088031,
  9138683660, 9171588486, 9203802409, 9235325281, 9266156904, 9296297030, 9325745493, 9354501941, 9382565972, 9409937129,
  9436615041, 9462599141, 9487888807, 9512483505, 9536382496, 9559585427, 9582091587, 9603900052, 9625009836, 9645419890,
  9665129100, 9684136446, 9702440677, 9720040474, 9736934446, 9753121129, 9768599158, 9783366917, 9797422710, 9810764762,
  9823391477, 9835301049, 9846491181, 9856959907, 9866705072, 9875724251, 9884015239, 9891575383, 9898402324, 9904493149,
  9909845130, 9914455338, 9918320708, 9921438074, 9923804110, 9925415318, 9926268081, 9926358630, 9925683035, 9924237215,
  9922016870, 9919017704, 9915235027, 9910663941, 9905299327, 9899135831, 9892167847, 9884389504, 9875794643, 9866376803,
  9856129192, 9845044752, 9833115926, 9820334741, 9806692768, 9792181079, 9776790194, 9760510024, 9743329800, 9725238025,
  9706222281, 9686269162, 9665364117, 9643491249, 9620633072, 9596770145, 9571880624, 9545939598, 9518917371, 9491419495,
  9463453894, 9435007187, 9406060391, 9376621447, 9346687475, 9316349169, 9285432230, 9254016943, 9222100297, 9189679238,
  9156750672, 9123311460, 9089358421, 9054888328, 9019892007, 8984372044, 8948325072, 8911747673, 8874636381, 8836987675,
  8798791794, 8760051309, 8720762540, 8680921761, 8640525164, 8599562427, 8558036109, 8515942246, 8473276782, 8430035609,
  8386214552, 8341809367, 8296815739, 8251222353, 8205031682, 8158239188, 8110840253, 8062830176, 8014204176, 7965045159,
  7915421503, 7865151869, 7814245870, 7762683227, 7710458440, 7657581296, 7604030707, 7549800879, 7494980929, 7439469665,
  7383260906, 7326348376, 7268725638, 7210386136, 7151323192, 7091547104, 7031033710, 6969775888, 6907766322, 6845015566,
  6781497941, 6717205656, 6652149420, 6586302295, 6519713474, 6452336098, 6384141911, 6315121908, 6245266812, 6174567126,
  6103033960, 6030636402, 5957364172, 5883206728, 5808153191, 5732214871, 5655357755, 5577569987, 5498839378, 5419187670,
  5338585712, 5256968122, 5174375449, 5090781219, 5006148318, 4920502606, 4833783922, 4746027690, 4657159514, 4567200596,
  4476122144, 4383903335, 4290528260, 4195972645, 4100211012, 4003224465, 3904989369, 3805481224, 3704676306, 3602542305,
  3499075183, 3394219610, 3287943757, 3180214066, 3070994803, 2960247773, 2847933196, 2734007518, 2618425313, 2501137242,
  2382101858, 2261247299, 2138511765, 2013828228, 1887123167, 1758315892, 1627317977, 1494030861, 1358348984, 1220141251,
  1079266698, 935563221, 788841236, 638878221, 485402516, 328082342, 166497234, 0]

private def eVec130 : List Nat :=
[0, 17353001, 34557846, 51614012, 68520996, 85278310, 101885484, 118342062, 134647606, 150801691,
  166803910, 182653870, 198351193, 213895517, 229286492, 244523786, 259607078, 274536063, 289310448, 303929957,
  318394323, 332703296, 346856636, 360854118, 374695530, 388380670, 401909351, 415281396, 428496642, 441554935,
  454456137, 467200117, 479786757, 492215951, 504487602, 516601627, 528557949, 540356507, 551997245, 563480120,
  574805100, 585972159, 596981285, 607832473, 618525729, 629061065, 639438507, 649658086, 659719844, 669623830,
  679370104, 688958731, 698389789, 707663359, 716779534, 725738413, 734540103, 743184719, 751672384, 760003227,
  768177385, 776195003, 784056231, 791761229, 799310162, 806703200, 813940523, 821022315, 827948767, 834720077,
  841337439, 847802037, 854115045, 860277630, 866290949, 872156150, 877874372, 883446747, 888874395, 894158431,
  899299959, 904300075, 909159866, 913880414, 918462787, 922908050, 927217258, 931391455, 935431682, 939338969,
  943114338, 946758804, 950273374, 953659048, 956916816, 960047663, 963052565, 965932490, 968688401, 971321250,
  973831986, 976221546, 978490864, 980640864, 982672463, 984586574, 986384099, 988065935, 989632972, 991086094,
  992426176, 993654088, 994770693, 995776847, 996673400, 997461195, 998141068, 998713850, 999180364, 999541429,
  999797854, 999950444, 1000000000, 999947313, 999793169, 999538350, 999183629, 998729775, 998177551, 997527712,
  996781012, 995938193, 994999996, 993967154, 992840396, 991620443, 990308013, 988903817, 987408561, 985822945,
  984147665, 982383410, 980530864, 978590707, 976563613, 974450251, 972251283, 969967369, 967599162, 965147310,
  962612457, 959995241, 957296296, 954516251, 951655729, 948715349, 945695726, 942597470, 939421184, 936167470,
  932836923, 929430133, 925947689, 922390170, 918758156, 915052218, 911272927, 907420845, 903496532, 899500546,
  895433436, 891295750, 887088030, 882810816, 878464642, 874050039, 869567532, 865017645, 860400895, 855717797,
  850968862, 846154595, 841275499, 836332073, 831324812, 826254206, 821120744, 815924908, 810667179, 805348032,
  799967940, 794527372, 789026792, 783466664, 777847443, 772169586, 766433543, 760639762, 754788687, 748937612,
  743086537, 737235462, 731384387, 725533312, 719682237, 713831162, 707980087, 702129012, 696277937, 690426862,
  684575787, 678724712, 672873637, 667022562, 661171487, 655320412, 649469337, 643618262, 637767187, 631916112,
  626065037, 620213962, 614362887, 608511812, 602660737, 596809662, 590958587, 585107512, 579256437, 573405362,
  567554287, 561703212, 555852137, 550001062, 544149987, 538298912, 532447837, 526596762, 520745687, 514894612,
  509043537, 503192462, 497341387, 491490312, 485639237, 479788162, 473937087, 468086012, 462234937, 456383862,
  450532787, 444681712, 438830637, 432979562, 427128487, 421277412, 415426337, 409575262, 403724187, 397873112,
  392022037, 386170962, 380319887, 374468812, 368617737, 362766662, 356915587, 351064512, 345213437, 339362362,
  333511287, 327660212, 321809137, 315958062, 310106987, 304255912, 298404837, 292553762, 286702687, 280851612,
  275000537, 269149462, 263298387, 257447312, 251596237, 245745162, 239894087, 234043012, 228191937, 222340862,
  216489787, 210638712, 204787637, 198936562, 193085487, 187234412, 181383337, 175532262, 169681187, 163830112,
  157979037, 152127962, 146276887, 140425812, 134574737, 128723662, 122872587, 117021512, 111170437, 105319362,
  99468287, 93617212, 87766137, 81915062, 76063987, 70212912, 64361836, 58510760, 52659684, 46808608,
  40957532, 35106456, 29255380, 23404304, 17553228, 11702152, 5851076, 0]

private def u130 : List Nat :=
[0, 118997425, 237279362, 354845974, 471697417, 587833841, 703255392, 817962209, 931954424, 1045232159,
  1157795527, 1269644632, 1380779570, 1491200425, 1600907272, 1709900174, 1818179182, 1925744336, 2032595664, 2138733180,
  2244156885, 2348866767, 2452862801, 2556144943, 2658713136, 2760567305, 2861707359, 2962133189, 3061844668, 3160841651,
  3259123971, 3356691442, 3453543857, 3549680987, 3645102581, 3739808363, 3833798032, 3927071264, 4019627706, 4111466978,
  4202588673, 4292992352, 4382677548, 4471643760, 4559890454, 4647417061, 4734222975, 4820307552, 4905670106, 4990309911,
  5074226195, 5157418142, 5239884886, 5321625510, 5402639043, 5482924457, 5562480662, 5641306505, 5719400763, 5796762141,
  5873389264, 5949280672, 6024434815, 6098850041, 6172524589, 6245456578, 6317643991, 6389084658, 6459776235, 6529716167,
  6598906578, 6667349635, 6735047386, 6802001717, 6868214562, 6933687816, 6998424058, 7062424506, 7125690987, 7188225290,
  7250029167, 7311104333, 7371452465, 7431075204, 7489974152, 7548150828, 7605606761, 7662343441, 7718362320, 7773664813,
  7828252297, 7882126063, 7935287412, 7987737606, 8039477869, 8090509387, 8140833257, 8190450587, 8239362446, 8287569865,
  8335073833, 8381875301, 8427975179, 8473374338, 8518073554, 8562073617, 8605375276, 8647979238, 8689886169, 8731096693,
  8771612066, 8811434062, 8850563046, 8888999453, 8926743560, 8963795598, 9000155873, 9035824526, 9070801652, 9105088032,
  9138683661, 9171588487, 9203802410, 9235325282, 9266156905, 9296297031, 9325745494, 9354501942, 9382565973, 9409937130,
  9436615042, 9462599142, 9487888808, 9512483506, 9536382497, 9559585428, 9582091588, 9603900053, 9625009837, 9645419891,
  9665129101, 9684136447, 9702440678, 9720040475, 9736934447, 9753121130, 9768599159, 9783366918, 9797422711, 9810764763,
  9823391478, 9835301050, 9846491182, 9856959908, 9866705073, 9875724252, 9884015240, 9891575384, 9898402325, 9904493150,
  9909845131, 9914455339, 9918320709, 9921438075, 9923804111, 9925415319, 9926268082, 9926358631, 9925683036, 9924237216,
  9922016871, 9919017705, 9915235028, 9910663942, 9905299328, 9899135832, 9892167848, 9884389505, 9875794644, 9866376804,
  9856129193, 9845044753, 9833115927, 9820334742, 9806692769, 9792181080, 9776790195, 9760510025, 9743329801, 9725238026,
  9706222282, 9686269163, 9665364118, 9643491250, 9620633073, 9596770146, 9571880625, 9545939599, 9518917372, 9491419496,
  9463453895, 9435007188, 9406060392, 9376621448, 9346687476, 9316349170, 9285432231, 9254016944, 9222100298, 9189679239,
  9156750673, 9123311461, 9089358422, 9054888329, 9019892008, 8984372045, 8948325073, 8911747674, 8874636382, 8836987676,
  8798791795, 8760051310, 8720762541, 8680921762, 8640525165, 8599562428, 8558036110, 8515942247, 8473276783, 8430035610,
  8386214553, 8341809368, 8296815740, 8251222354, 8205031683, 8158239189, 8110840254, 8062830177, 8014204177, 7965045160,
  7915421504, 7865151870, 7814245871, 7762683228, 7710458441, 7657581297, 7604030708, 7549800880, 7494980930, 7439469666,
  7383260907, 7326348377, 7268725639, 7210386137, 7151323193, 7091547105, 7031033711, 6969775889, 6907766323, 6845015567,
  6781497942, 6717205657, 6652149421, 6586302296, 6519713475, 6452336099, 6384141912, 6315121909, 6245266813, 6174567127,
  6103033961, 6030636403, 5957364173, 5883206729, 5808153192, 5732214872, 5655357756, 5577569988, 5498839379, 5419187671,
  5338585713, 5256968123, 5174375450, 5090781220, 5006148319, 4920502607, 4833783923, 4746027691, 4657159515, 4567200597,
  4476122145, 4383903336, 4290528261, 4195972646, 4100211013, 4003224466, 3904989370, 3805481225, 3704676307, 3602542306,
  3499075184, 3394219611, 3287943758, 3180214067, 3070994804, 2960247774, 2847933197, 2734007519, 2618425314, 2501137243,
  2382101859, 2261247300, 2138511766, 2013828229, 1887123168, 1758315893, 1627317978, 1494030862, 1358348985, 1220141252,
  1079266699, 935563222, 788841237, 638878222, 485402517, 328082343, 166497235, 0]

private def c172_out : List Nat :=
[0, 98670628, 196743177, 294218695, 391098187, 487382612, 583072965, 678170277, 772675453, 866589352,
  959912926, 1052647079, 1144792727, 1236350905, 1327322435, 1417708092, 1507508662, 1596724968, 1685357759, 1773407764,
  1860875695, 1947762243, 2034068083, 2119793900, 2204940359, 2289508078, 2373497654, 2456909698, 2539744799, 2622003591,
  2703686625, 2784794339, 2865327215, 2945285715, 3024670825, 3103482513, 3181721213, 3259387339, 3336481286, 3413003428,
  3488954118, 3564333689, 3639142453, 3713380667, 3787048601, 3860146505, 3932674607, 4004633114, 4076022210, 4146842022,
  4217092691, 4286774337, 4355887055, 4424430920, 4492405945, 4559812158, 4626649564, 4692918144, 4758617856, 4823748633,
  4888310384, 4952302994, 5015726282, 5078580083, 5140864206, 5202578435, 5263722527, 5324296213, 5384299708, 5443733622,
  5502597509, 5560890980, 5618613530, 5675764626, 5732343795, 5788350444, 5843783949, 5898644209, 5952930533, 6006642200,
  6059778457, 6112338516, 6164321556, 6215726723, 6266553227, 6316800143, 6366466508, 6415551324, 6464053658, 6511972435,
  6559306541, 6606054929, 6652216402, 6697790057, 6742774722, 6787169069, 6830971725, 6874181271, 6916796240, 6958815239,
  7000236703, 7041059016, 7081280510, 7120899464, 7159914233, 7198322982, 7236123820, 7273314794, 7309894089, 7345859732,
  7381209380, 7415940940, 7450052177, 7483540653, 7516404095, 7548639893, 7580245657, 7611218579, 7641555990, 7671255070,
  7700312893, 7728726459, 7756492642, 7783608187, 7810069747, 7835873858, 7861016933, 7885495267, 7909304989, 7932442227,
  7954902809, 7976682402, 7997776503, 8018180426, 8037889291, 8056898014, 8075201287, 8092793568, 8109669059, 8125821755,
  8141245267, 8155932883, 8169877539, 8183071784, 8195507740, 8207177058, 8218070863, 8228179716, 8237493467, 8246001203,
  8253691128, 8260550405, 8266564970, 8271719249, 8275995810, 8279374834, 8281832480, 8283905762, 8285592974, 8286892385,
  8287802255, 8288382423, 8288660135, 8288540970, 8288023125, 8287100511, 8285775553, 8284046392, 8281911148, 8279367920,
  8276410401, 8273041042, 8269257882, 8265058940, 8260442214, 8255401158, 8249929143, 8244033211, 8237720489, 8230970366,
  8223775983, 8216153887, 8208097187, 8199608422, 8190709281, 8181363989, 8171565402, 8161316012, 8150623246, 8139474899,
  8127868541, 8115801704, 8103271910, 8090276639, 8076818446, 8062894781, 8048497891, 8033625120, 8018279056, 8002457011,
  7986166904, 7969395354, 7952123373, 7934358901, 7916099053, 7897434523, 7878191007, 7858448788, 7838204851, 7817456141,
  7796199559, 7774431964, 7752150171, 7729350951, 7706025125, 7682175278, 7657798038, 7632889984, 7607447646, 7581467500,
  7554939780, 7527867056, 7500245642, 7472071809, 7443341744, 7414045122, 7384184498, 7353755903, 7322755277, 7291178508,
  7259021417, 7226279755, 7192949202, 7159018439, 7124489934, 7089359144, 7053621445, 7017272132, 6980306418, 6942807204,
  6904842863, 6866232051, 6826984374, 6787079547, 6746512064, 6705291707, 6663397380, 6620823284, 6577658529, 6533801916,
  6489247257, 6443988269, 6398018507, 6351331408, 6303920287, 6255795433, 6206932676, 6157324886, 6106964737, 6055862776,
  6003993314, 5951348551, 5897939186, 5843738271, 5788794988, 5733062468, 5676512444, 5619135899, 5560923545, 5501865872,
  5441973978, 5381216939, 5319584460, 5257065986, 5193650623, 5129349667, 5064129088, 4997977014, 4930881239, 4862863488,
  4793894592, 4723909150, 4652947690, 4580983719, 4507980100, 4433962670, 4358871245, 4282741224, 4205498185, 4127163302,
  4047707754, 3967110688, 3885356161, 3802419866, 3718276290, 3632906497, 3546286812, 3458392693, 3369200368, 3278677477,
  3186819931, 3093572343, 2998902822, 2902777744, 2805161303, 2706015227, 2605299650, 2502970925, 2398983524, 2293287996,
  2185842768, 2076575836, 1965425244, 1852323784, 1737197730, 1619966156, 1500540361, 1378821458, 1254703497, 1128054905,
  998734120, 866578273, 731396754, 592965611, 451011034, 305197663, 155097870, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 327 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 197 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 57002907 57444790 1000000 tailC_130_1024 197 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 112277169875 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    112277169875 * 441883 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 327, (runPrimalTours 327 130 1024 40 (gsInitList180 327)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 327) (b := 130) (epsP := 1024) (s_sub_b := 197) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 57002907) (bp := 57444790) (p := 441883) (q := 1000000)
    (D := 1000000000) (A := 112277169875) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 327 172 44000 12 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 155) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 327 W14_D_FIN W14_EPS_172 (runCone 327 w14OuterCone c172_out) = 98670627 := by
  change gsClosingVal 327 172 44000 c172_out = 98670627
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 98670627 D24 (18927743 * 18927743) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 327 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 327 327 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 327 327 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 327, (gsSchedUQ24_180 327 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 327 w14OuterStages = (runPrimalTours 327 172 W14_EPS_172 12 (runPrimalTours 327 130 W14_EPS_PRE 40 (gsInitList180 327))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 327 w14OuterStages = (runPrimalTours 327 172 44000 12 (runPrimalTours 327 130 1024 40 (gsInitList180 327))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 12 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 327 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 327) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 327) (le_refl 327)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 327) (le_refl 327)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 98670627 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 327 W14_D_FIN W14_EPS_172
            (runCone 327 w14OuterCone (gsSchedUQ24_180 327 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 327 W14_D_FIN W14_EPS_172 (runCone 327 w14OuterCone c172_out) := hmono_n
      _ = 98670627 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((98670627 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((18927743 * 18927743 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
