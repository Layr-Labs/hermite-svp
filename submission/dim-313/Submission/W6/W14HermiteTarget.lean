import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 313` Hermite Multiplier (`gamma = 16778289 / 1000000 = 16.778289`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x12` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `94626303` (`gamma_exact = 16.778253 <= 16.778289`).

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
def W14_GAMMA_NUM : Nat := 16778289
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
[0, 788077056, 1571102336, 2349075840, 3121997568, 3889867520, 4652685696, 5410452096, 6163166720, 6910829568,
  7653440640, 8390999936, 9123507456, 9850963200, 10573367168, 11290719360, 12003019776, 12710268416, 13412465280, 14109610368,
  14801703680, 15488745216, 16170734976, 16847672960, 17519559168, 18186393600, 18848176256, 19504907136, 20156586240, 20803213568,
  21444789120, 22081312896, 22712784896, 23339205120, 23960573568, 24576890240, 25188155136, 25794368256, 26395529600, 26991639168,
  27582696960, 28168702976, 28749657216, 29325559680, 29896410368, 30462209280, 31022956416, 31578651776, 32129295360, 32674887168,
  33215427200, 33750915456, 34281351936, 34806736640, 35327069568, 35842350720, 36352580096, 36857757696, 37357883520, 37852957568,
  38342979840, 38827950336, 39307869056, 39782736000, 40252551168, 40717314560, 41177026176, 41631686016, 42081294080, 42525850368,
  42965354880, 43399807616, 43829208576, 44253557760, 44672855168, 45087100800, 45496294656, 45900436736, 46299527040, 46693565568,
  47082552320, 47466487296, 47845370496, 48219201920, 48587981568, 48951709440, 49310385536, 49664009856, 50012582400, 50356103168,
  50694572160, 51027989376, 51356354816, 51679668480, 51997930368, 52311140480, 52619298816, 52922405376, 53220460160, 53513463168,
  53801414400, 54084313856, 54362161536, 54634957440, 54902701568, 55165393920, 55423034496, 55675623296, 55923160320, 56165645568,
  56403079040, 56635460736, 56862790656, 57085068800, 57302295168, 57514469760, 57721592576, 57923663616, 58120682880, 58312650368,
  58499566080, 58681430016, 58858242176, 59030002560, 59196711168, 59358368000, 59514973056, 59666526336, 59813027840, 59954477568,
  60090875520, 60222221696, 60348516096, 60469758720, 60585949568, 60697088640, 60803175936, 60904211456, 61000195200, 61091127168,
  61177007360, 61257835776, 61333612416, 61404337280, 61470010368, 61530631680, 61586201216, 61636718976, 61682184960, 61722599168,
  61757961600, 61788272256, 61813531136, 61833738240, 61848893568, 61858997120, 61864048896, 61864048896, 61858997120, 61848893568,
  61833738240, 61813531136, 61788272256, 61757961600, 61722599168, 61682184960, 61636718976, 61586201216, 61530631680, 61470010368,
  61404337280, 61333612416, 61257835776, 61177007360, 61091127168, 61000195200, 60904211456, 60803175936, 60697088640, 60585949568,
  60469758720, 60348516096, 60222221696, 60090875520, 59954477568, 59813027840, 59666526336, 59514973056, 59358368000, 59196711168,
  59030002560, 58858242176, 58681430016, 58499566080, 58312650368, 58120682880, 57923663616, 57721592576, 57514469760, 57302295168,
  57085068800, 56862790656, 56635460736, 56403079040, 56165645568, 55923160320, 55675623296, 55423034496, 55165393920, 54902701568,
  54634957440, 54362161536, 54084313856, 53801414400, 53513463168, 53220460160, 52922405376, 52619298816, 52311140480, 51997930368,
  51679668480, 51356354816, 51027989376, 50694572160, 50356103168, 50012582400, 49664009856, 49310385536, 48951709440, 48587981568,
  48219201920, 47845370496, 47466487296, 47082552320, 46693565568, 46299527040, 45900436736, 45496294656, 45087100800, 44672855168,
  44253557760, 43829208576, 43399807616, 42965354880, 42525850368, 42081294080, 41631686016, 41177026176, 40717314560, 40252551168,
  39782736000, 39307869056, 38827950336, 38342979840, 37852957568, 37357883520, 36857757696, 36352580096, 35842350720, 35327069568,
  34806736640, 34281351936, 33750915456, 33215427200, 32674887168, 32129295360, 31578651776, 31022956416, 30462209280, 29896410368,
  29325559680, 28749657216, 28168702976, 27582696960, 26991639168, 26395529600, 25794368256, 25188155136, 24576890240, 23960573568,
  23339205120, 22712784896, 22081312896, 21444789120, 20803213568, 20156586240, 19504907136, 18848176256, 18186393600, 17519559168,
  16847672960, 16170734976, 15488745216, 14801703680, 14109610368, 13412465280, 12710268416, 12003019776, 11290719360, 10573367168,
  9850963200, 9123507456, 8390999936, 7653440640, 6910829568, 6163166720, 5410452096, 4652685696, 3889867520, 3121997568,
  2349075840, 1571102336, 788077056, 0]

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
[0, 114107622, 227501350, 340181224, 452147272, 563399508, 673937933, 783762535, 892873288, 1001270150,
  1108953062, 1215921951, 1322176725, 1427717275, 1532543474, 1636655176, 1740052215, 1842734406, 1944701541, 2045953391,
  2146489704, 2246310205, 2345414594, 2443802545, 2541473707, 2638427699, 2734664113, 2830182512, 2924982427, 3019063359,
  3112424773, 3205066100, 3296986734, 3388186030, 3478663304, 3568417828, 3657448832, 3745755498, 3833336961, 3920192305,
  4006320558, 4091720691, 4176391616, 4260332179, 4343541157, 4426017254, 4507759096, 4588765224, 4669034086, 4748564032,
  4827353300, 4905400009, 4982702141, 5059257528, 5135063825, 5210118477, 5284423607, 5357981384, 5430793855, 5502862906,
  5574190470, 5644778443, 5714629404, 5783744572, 5852125773, 5919774796, 5986693393, 6052883279, 6118346131, 6183083589,
  6247097256, 6310388652, 6372959305, 6434810705, 6495944304, 6556361517, 6616063721, 6675052207, 6733328275, 6790893189,
  6847748172, 6903894410, 6959333000, 7014065050, 7068091629, 7121413767, 7174032455, 7225948642, 7277163240, 7327677118,
  7377491054, 7426605837, 7475022215, 7522740897, 7569762548, 7616087791, 7661717884, 7706654600, 7750898303, 7794449430,
  7837308256, 7879475014, 7920950009, 7961733382, 8001825228, 8041226327, 8079936675, 8117956220, 8155284863, 8191922454,
  8227868796, 8263123642, 8297686824, 8331557992, 8364736743, 8397222620, 8429015251, 8460114071, 8490518457, 8520227874,
  8549241585, 8577559236, 8605180115, 8632103299, 8658327803, 8683852577, 8708676507, 8732798572, 8756217523, 8778932039,
  8800940730, 8822242133, 8842834882, 8862717361, 8881887874, 8900344646, 8918086081, 8935110372, 8951415224, 8966998669,
  8981858553, 8995992452, 9009398160, 9022073024, 9034014685, 9045220230, 9055686931, 9065411859, 9074391948, 9082624034,
  9090104789, 9096830716, 9102798199, 9108003468, 9112442593, 9116111492, 9119005867, 9121121420, 9122453463, 9122997097,
  9122747203, 9121698427, 9119845162, 9117181539, 9113701398, 9109398277, 9104265385, 9098295664, 9091481558, 9083815092,
  9075287839, 9065890870, 9055614704, 9044449253, 9032383749, 9019406694, 9005505670, 8990667270, 8974876945, 8958118797,
  8940375340, 8921627133, 8901852332, 8881026026, 8859118519, 8836735363, 8813884481, 8790552494, 8766720418, 8742396194,
  8717576941, 8692353355, 8666551135, 8640250568, 8613448641, 8586142302, 8558328456, 8530003964, 8501165645, 8471810272,
  8441928670, 8411523427, 8380591175, 8349128496, 8317131923, 8284597937, 8251516775, 8217891010, 8183716961, 8148990902,
  8113709025, 8077861007, 8041449409, 8004470266, 7966919522, 7928793069, 7890086732, 7850796267, 7810917359, 7770438693,
  7729362742, 7687684968, 7645400752, 7602505395, 7558994114, 7514949816, 7470440879, 7425285965, 7379494686, 7333046763,
  7285936696, 7238174272, 7189738403, 7140623295, 7090918065, 7040521521, 6989427482, 6937629672, 6885121654, 6831896871,
  6777948647, 6723287279, 6667888604, 6611745501, 6554850654, 6497214618, 6438811713, 6379634148, 6319692632, 6258960227,
  6197486126, 6135223470, 6072144003, 6008238720, 5943498343, 5877913376, 5811494929, 5744212091, 5676054581, 5607011857,
  5537073040, 5466249440, 5394507044, 5321833996, 5248218107, 5173681118, 5098193880, 5021691010, 4944213057, 4865733547,
  4786215366, 4705684373, 4624080408, 4541438895, 4457685439, 4372841241, 4286877509, 4199773420, 4111513065, 4022072170,
  3931425257, 3839553430, 3746433054, 3652039629, 3556349431, 3459330149, 3360977747, 3261236894, 3160075761, 3057460790,
  2953356247, 2847723937, 2740524080, 2631713122, 2521245636, 2409072285, 2295151621, 2179411782, 2061790968, 1942222151,
  1820631810, 1696939255, 1571056060, 1442883664, 1312316507, 1179223494, 1043463661, 904874904, 763267638, 618419343,
  470058357, 317852903, 161382514, 0]

private def eVec130 : List Nat :=
[0, 18599994, 37026556, 55279128, 73357169, 91260156, 108987588, 126538977, 143913858, 161111780,
  178132310, 194975033, 211639551, 228125482, 244432460, 260560137, 276508179, 292276268, 307864102, 323271396,
  338497876, 353543287, 368407386, 383089946, 397590752, 411909607, 426046323, 440000730, 453772668, 467361992,
  480768570, 493992283, 507033023, 519890696, 532565221, 545056527, 557364556, 569489262, 581430610, 593188577,
  604763150, 616154329, 627362123, 638386552, 649227648, 659885452, 670360016, 680651400, 690759677, 700684928,
  710427244, 719986724, 729363479, 738557627, 747569296, 756398622, 765047008, 773515846, 781806517, 789920391,
  797858829, 805623179, 813214782, 820634965, 827885049, 834966340, 841880137, 848627729, 855210395, 861629402,
  867886010, 873981469, 879917017, 885693884, 891313293, 896776452, 902084566, 907238825, 912240415, 917090508,
  921790271, 926340859, 930743421, 934999095, 939109010, 943074289, 946896044, 950575378, 954113387, 957511159,
  960769772, 963890297, 966873795, 969721321, 972433922, 975012633, 977458486, 979772503, 981955698, 984009077,
  985933638, 987730372, 989400264, 990944288, 992363413, 993658599, 994830800, 995880962, 996810024, 997618917,
  998308565, 998879887, 999333791, 999671182, 999892955, 1000000000, 999993199, 999873429, 999641558, 999298448,
  998844956, 998281929, 997610212, 996830639, 995944041, 994951240, 993853055, 992650295, 991343764, 989934262,
  988422580, 986809504, 985095814, 983282285, 981369683, 979358772, 977250306, 975045038, 972743711, 970347065,
  967855832, 965270740, 962592511, 959821862, 956959504, 954006141, 950962475, 947829199, 944607003, 941296571,
  937898582, 934413709, 930842620, 927185979, 923444444, 919618668, 915709299, 911716980, 907642349, 903486039,
  899248678, 894930890, 890533294, 886056503, 881501127, 876867771, 872157033, 867369509, 862505791, 857566463,
  852552109, 847463304, 842300621, 837064629, 831755892, 826374970, 820922416, 815398784, 809804618, 804140463,
  798406856, 792604331, 786733419, 780794645, 774788533, 768782421, 762776309, 756770197, 750764085, 744757973,
  738751861, 732745749, 726739637, 720733525, 714727413, 708721301, 702715189, 696709077, 690702965, 684696853,
  678690741, 672684629, 666678517, 660672405, 654666293, 648660181, 642654069, 636647957, 630641845, 624635733,
  618629621, 612623509, 606617397, 600611285, 594605173, 588599061, 582592949, 576586837, 570580725, 564574613,
  558568501, 552562389, 546556277, 540550165, 534544053, 528537941, 522531829, 516525717, 510519605, 504513492,
  498507379, 492501266, 486495153, 480489040, 474482927, 468476814, 462470701, 456464588, 450458475, 444452362,
  438446249, 432440136, 426434023, 420427910, 414421797, 408415684, 402409571, 396403458, 390397345, 384391232,
  378385119, 372379006, 366372893, 360366780, 354360667, 348354554, 342348441, 336342328, 330336215, 324330102,
  318323989, 312317876, 306311763, 300305650, 294299537, 288293424, 282287311, 276281198, 270275085, 264268972,
  258262859, 252256746, 246250633, 240244520, 234238407, 228232294, 222226181, 216220068, 210213955, 204207842,
  198201729, 192195616, 186189503, 180183390, 174177277, 168171164, 162165051, 156158938, 150152825, 144146712,
  138140599, 132134486, 126128373, 120122260, 114116147, 108110034, 102103921, 96097808, 90091695, 84085582,
  78079469, 72073356, 66067243, 60061130, 54055017, 48048904, 42042791, 36036678, 30030565, 24024452,
  18018339, 12012226, 6006113, 0]

private def u130 : List Nat :=
[0, 114107623, 227501351, 340181225, 452147273, 563399509, 673937934, 783762536, 892873289, 1001270151,
  1108953063, 1215921952, 1322176726, 1427717276, 1532543475, 1636655177, 1740052216, 1842734407, 1944701542, 2045953392,
  2146489705, 2246310206, 2345414595, 2443802546, 2541473708, 2638427700, 2734664114, 2830182513, 2924982428, 3019063360,
  3112424774, 3205066101, 3296986735, 3388186031, 3478663305, 3568417829, 3657448833, 3745755499, 3833336962, 3920192306,
  4006320559, 4091720692, 4176391617, 4260332180, 4343541158, 4426017255, 4507759097, 4588765225, 4669034087, 4748564033,
  4827353301, 4905400010, 4982702142, 5059257529, 5135063826, 5210118478, 5284423608, 5357981385, 5430793856, 5502862907,
  5574190471, 5644778444, 5714629405, 5783744573, 5852125774, 5919774797, 5986693394, 6052883280, 6118346132, 6183083590,
  6247097257, 6310388653, 6372959306, 6434810706, 6495944305, 6556361518, 6616063722, 6675052208, 6733328276, 6790893190,
  6847748173, 6903894411, 6959333001, 7014065051, 7068091630, 7121413768, 7174032456, 7225948643, 7277163241, 7327677119,
  7377491055, 7426605838, 7475022216, 7522740898, 7569762549, 7616087792, 7661717885, 7706654601, 7750898304, 7794449431,
  7837308257, 7879475015, 7920950010, 7961733383, 8001825229, 8041226328, 8079936676, 8117956221, 8155284864, 8191922455,
  8227868797, 8263123643, 8297686825, 8331557993, 8364736744, 8397222621, 8429015252, 8460114072, 8490518458, 8520227875,
  8549241586, 8577559237, 8605180116, 8632103300, 8658327804, 8683852578, 8708676508, 8732798573, 8756217524, 8778932040,
  8800940731, 8822242134, 8842834883, 8862717362, 8881887875, 8900344647, 8918086082, 8935110373, 8951415225, 8966998670,
  8981858554, 8995992453, 9009398161, 9022073025, 9034014686, 9045220231, 9055686932, 9065411860, 9074391949, 9082624035,
  9090104790, 9096830717, 9102798200, 9108003469, 9112442594, 9116111493, 9119005868, 9121121421, 9122453464, 9122997098,
  9122747204, 9121698428, 9119845163, 9117181540, 9113701399, 9109398278, 9104265386, 9098295665, 9091481559, 9083815093,
  9075287840, 9065890871, 9055614705, 9044449254, 9032383750, 9019406695, 9005505671, 8990667271, 8974876946, 8958118798,
  8940375341, 8921627134, 8901852333, 8881026027, 8859118520, 8836735364, 8813884482, 8790552495, 8766720419, 8742396195,
  8717576942, 8692353356, 8666551136, 8640250569, 8613448642, 8586142303, 8558328457, 8530003965, 8501165646, 8471810273,
  8441928671, 8411523428, 8380591176, 8349128497, 8317131924, 8284597938, 8251516776, 8217891011, 8183716962, 8148990903,
  8113709026, 8077861008, 8041449410, 8004470267, 7966919523, 7928793070, 7890086733, 7850796268, 7810917360, 7770438694,
  7729362743, 7687684969, 7645400753, 7602505396, 7558994115, 7514949817, 7470440880, 7425285966, 7379494687, 7333046764,
  7285936697, 7238174273, 7189738404, 7140623296, 7090918066, 7040521522, 6989427483, 6937629673, 6885121655, 6831896872,
  6777948648, 6723287280, 6667888605, 6611745502, 6554850655, 6497214619, 6438811714, 6379634149, 6319692633, 6258960228,
  6197486127, 6135223471, 6072144004, 6008238721, 5943498344, 5877913377, 5811494930, 5744212092, 5676054582, 5607011858,
  5537073041, 5466249441, 5394507045, 5321833997, 5248218108, 5173681119, 5098193881, 5021691011, 4944213058, 4865733548,
  4786215367, 4705684374, 4624080409, 4541438896, 4457685440, 4372841242, 4286877510, 4199773421, 4111513066, 4022072171,
  3931425258, 3839553431, 3746433055, 3652039630, 3556349432, 3459330150, 3360977748, 3261236895, 3160075762, 3057460791,
  2953356248, 2847723938, 2740524081, 2631713123, 2521245637, 2409072286, 2295151622, 2179411783, 2061790969, 1942222152,
  1820631811, 1696939256, 1571056061, 1442883665, 1312316508, 1179223495, 1043463662, 904874905, 763267639, 618419344,
  470058358, 317852904, 161382515, 0]

private def c172_out : List Nat :=
[0, 94626304, 188667520, 282124472, 374997909, 467288560, 558997137, 650124332, 740670818, 830637281,
  920024386, 1008832751, 1097062974, 1184715664, 1271791411, 1358290849, 1444214529, 1529562889, 1614336411, 1698535557,
  1782161313, 1865213647, 1947692993, 2029599766, 2110934359, 2191697147, 2271888483, 2351508700, 2430558110, 2509036970,
  2586945551, 2664284102, 2741052850, 2817252003, 2892881745, 2967942203, 3042433519, 3116355811, 3189709176, 3262493687,
  3334709358, 3406356217, 3477434269, 3547943496, 3617883854, 3687255277, 3756057675, 3824290931, 3891954865, 3959049312,
  4025574081, 4091528956, 4156913694, 4221728026, 4285972167, 4349646728, 4412751261, 4475285378, 4537248575, 4598640318,
  4659460134, 4719707430, 4779381582, 4838482488, 4897009459, 4954961773, 5012338676, 5069139381, 5125363068, 5181008882,
  5236076033, 5290563595, 5344470607, 5397796069, 5450539050, 5502698474, 5554273226, 5605262260, 5655664380, 5705478682,
  5754703994, 5803338988, 5851382291, 5898832483, 5945688099, 5991947744, 6037609854, 6082672813, 6127134954, 6170994555,
  6214249971, 6256899367, 6298940851, 6340372471, 6381192413, 6421398702, 6460988997, 6499961204, 6538313088, 6576042211,
  6613146300, 6649622744, 6685469155, 6720682724, 6755260782, 6789200509, 6822498979, 6855153191, 6887160021, 6918516212,
  6949218419, 6979263177, 7008646899, 7037365880, 7065416249, 7092794134, 7119495363, 7145515603, 7170850351, 7195494921,
  7219444433, 7242693803, 7265237723, 7287070650, 7308186788, 7328580131, 7348244290, 7367172553, 7385357856, 7402792748,
  7419469351, 7435379315, 7450513767, 7464863266, 7478417664, 7491166047, 7503096619, 7514196543, 7524451755, 7533846681,
  7542363888, 7549983559, 7556681852, 7562995781, 7568923640, 7574463698, 7579614215, 7584435030, 7588953389, 7593074871,
  7596797672, 7600115705, 7603031394, 7605542880, 7607648282, 7609345701, 7610628829, 7611500117, 7611957604, 7611999309,
  7611623230, 7610822821, 7609591453, 7607936168, 7605864093, 7603354617, 7600400881, 7597019432, 7593203379, 7588955261,
  7584296767, 7579192122, 7573634182, 7567625439, 7561173320, 7554265620, 7546899909, 7539073719, 7530784572, 7522029948,
  7512812402, 7503129384, 7492973141, 7482341017, 7471235600, 7459654201, 7447604741, 7435073837, 7422042503, 7408518677,
  7394499476, 7380075593, 7365072724, 7349571152, 7333567862, 7317059799, 7300043864, 7282516916, 7264475770, 7245917197,
  7226832018, 7207222818, 7187086225, 7166418818, 7145217127, 7123477628, 7101190555, 7078358478, 7054977711, 7031044525,
  7006555107, 6981499132, 6955879155, 6929691207, 6902931228, 6875595106, 6847678662, 6819177647, 6790087741, 6760397625,
  6730109767, 6699219624, 6667722572, 6635613906, 6602888839, 6569630272, 6535906578, 6501536413, 6466529383, 6430865203,
  6394538367, 6357558657, 6319904977, 6281571528, 6242647420, 6203031454, 6162717442, 6121699101, 6079969986, 6037523534,
  5994353060, 5950468853, 5905846743, 5860479599, 5814360097, 5767498783, 5719869968, 5671465852, 5622297134, 5572336866,
  5521634230, 5470142357, 5417832980, 5364697082, 5310725374, 5255908348, 5200257101, 5143740709, 5086348877, 5028071050,
  4968896334, 4908836024, 4847856092, 4785944665, 4723089537, 4659312433, 4594584184, 4528839389, 4462118576, 4394395252,
  4325632280, 4255855497, 4185004719, 4113115345, 4040112953, 3966018717, 3890803816, 3814447397, 3736933517, 3658237869,
  3578334940, 3497205794, 3414826756, 3331173284, 3246221606, 3159939362, 3072322463, 2983315522, 2892886648, 2801002217,
  2707626423, 2612720994, 2516246064, 2418157986, 2318411232, 2216956351, 2113751770, 2008725485, 1901815540, 1792954727,
  1682069320, 1569078393, 1453893245, 1336414989, 1216537675, 1094129730, 969049592, 841134391, 710193519, 576003023,
  438289093, 296716369, 150857223, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 313 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 183 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 52735587 53144390 1000000 tailC_130_1024 183 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 104342782429 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    104342782429 * 408803 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 313, (runPrimalTours 313 130 1024 40 (gsInitList180 313)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 313) (b := 130) (epsP := 1024) (s_sub_b := 183) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 52735587) (bp := 53144390) (p := 408803) (q := 1000000)
    (D := 1000000000) (A := 104342782429) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 313 172 44000 12 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 141) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 313 W14_D_FIN W14_EPS_172 (runCone 313 w14OuterCone c172_out) = 94626303 := by
  change gsClosingVal 313 172 44000 c172_out = 94626303
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 94626303 D24 (16778289 * 16778289) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 313 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 313 313 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 313 313 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 313, (gsSchedUQ24_180 313 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 313 w14OuterStages = (runPrimalTours 313 172 W14_EPS_172 12 (runPrimalTours 313 130 W14_EPS_PRE 40 (gsInitList180 313))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 313 w14OuterStages = (runPrimalTours 313 172 44000 12 (runPrimalTours 313 130 1024 40 (gsInitList180 313))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 12 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 313 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 313) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 313) (le_refl 313)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 313) (le_refl 313)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 94626303 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 313 W14_D_FIN W14_EPS_172
            (runCone 313 w14OuterCone (gsSchedUQ24_180 313 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 313 W14_D_FIN W14_EPS_172 (runCone 313 w14OuterCone c172_out) := hmono_n
      _ = 94626303 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((94626303 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((16778289 * 16778289 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
