import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 331` Hermite Multiplier (`gamma = 19612746 / 1000000 = 19.612746`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x13` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `99863227` (`gamma_exact = 19.612284 <= 19.612746`).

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
def W14_GAMMA_NUM : Nat := 19612746
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 13 W14_EPS_172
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
[0, 833543040, 1662034304, 2485473792, 3303861504, 4117197440, 4925481600, 5728713984, 6526894592, 7320023424,
  8108100480, 8891125760, 9669099264, 10442020992, 11209890944, 11972709120, 12730475520, 13483190144, 14230852992, 14973464064,
  15711023360, 16443530880, 17170986624, 17893390592, 18610742784, 19323043200, 20030291840, 20732488704, 21429633792, 22121727104,
  22808768640, 23490758400, 24167696384, 24839582592, 25506417024, 26168199680, 26824930560, 27476609664, 28123236992, 28764812544,
  29401336320, 30032808320, 30659228544, 31280596992, 31896913664, 32508178560, 33114391680, 33715553024, 34311662592, 34902720384,
  35488726400, 36069680640, 36645583104, 37216433792, 37782232704, 38342979840, 38898675200, 39449318784, 39994910592, 40535450624,
  41070938880, 41601375360, 42126760064, 42647092992, 43162374144, 43672603520, 44177781120, 44677906944, 45172980992, 45663003264,
  46147973760, 46627892480, 47102759424, 47572574592, 48037337984, 48497049600, 48951709440, 49401317504, 49845873792, 50285378304,
  50719831040, 51149232000, 51573581184, 51992878592, 52407124224, 52816318080, 53220460160, 53619550464, 54013588992, 54402575744,
  54786510720, 55165393920, 55539225344, 55908004992, 56271732864, 56630408960, 56984033280, 57332605824, 57676126592, 58014595584,
  58348012800, 58676378240, 58999691904, 59317953792, 59631163904, 59939322240, 60242428800, 60540483584, 60833486592, 61121437824,
  61404337280, 61682184960, 61954980864, 62222724992, 62485417344, 62743057920, 62995646720, 63243183744, 63485668992, 63723102464,
  63955484160, 64182814080, 64405092224, 64622318592, 64834493184, 65041616000, 65243687040, 65440706304, 65632673792, 65819589504,
  66001453440, 66178265600, 66350025984, 66516734592, 66678391424, 66834996480, 66986549760, 67133051264, 67274500992, 67410898944,
  67542245120, 67668539520, 67789782144, 67905972992, 68017112064, 68123199360, 68224234880, 68320218624, 68411150592, 68497030784,
  68577859200, 68653635840, 68724360704, 68790033792, 68850655104, 68906224640, 68956742400, 69002208384, 69042622592, 69077985024,
  69108295680, 69133554560, 69153761664, 69168916992, 69179020544, 69184072320, 69184072320, 69179020544, 69168916992, 69153761664,
  69133554560, 69108295680, 69077985024, 69042622592, 69002208384, 68956742400, 68906224640, 68850655104, 68790033792, 68724360704,
  68653635840, 68577859200, 68497030784, 68411150592, 68320218624, 68224234880, 68123199360, 68017112064, 67905972992, 67789782144,
  67668539520, 67542245120, 67410898944, 67274500992, 67133051264, 66986549760, 66834996480, 66678391424, 66516734592, 66350025984,
  66178265600, 66001453440, 65819589504, 65632673792, 65440706304, 65243687040, 65041616000, 64834493184, 64622318592, 64405092224,
  64182814080, 63955484160, 63723102464, 63485668992, 63243183744, 62995646720, 62743057920, 62485417344, 62222724992, 61954980864,
  61682184960, 61404337280, 61121437824, 60833486592, 60540483584, 60242428800, 59939322240, 59631163904, 59317953792, 58999691904,
  58676378240, 58348012800, 58014595584, 57676126592, 57332605824, 56984033280, 56630408960, 56271732864, 55908004992, 55539225344,
  55165393920, 54786510720, 54402575744, 54013588992, 53619550464, 53220460160, 52816318080, 52407124224, 51992878592, 51573581184,
  51149232000, 50719831040, 50285378304, 49845873792, 49401317504, 48951709440, 48497049600, 48037337984, 47572574592, 47102759424,
  46627892480, 46147973760, 45663003264, 45172980992, 44677906944, 44177781120, 43672603520, 43162374144, 42647092992, 42126760064,
  41601375360, 41070938880, 40535450624, 39994910592, 39449318784, 38898675200, 38342979840, 37782232704, 37216433792, 36645583104,
  36069680640, 35488726400, 34902720384, 34311662592, 33715553024, 33114391680, 32508178560, 31896913664, 31280596992, 30659228544,
  30032808320, 29401336320, 28764812544, 28123236992, 27476609664, 26824930560, 26168199680, 25506417024, 24839582592, 24167696384,
  23490758400, 22808768640, 22121727104, 21429633792, 20732488704, 20030291840, 19323043200, 18610742784, 17893390592, 17170986624,
  16443530880, 15711023360, 14973464064, 14230852992, 13483190144, 12730475520, 11972709120, 11209890944, 10442020992, 9669099264,
  8891125760, 8108100480, 7320023424, 6526894592, 5728713984, 4925481600, 4117197440, 3303861504, 2485473792, 1662034304,
  833543040, 0]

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
[0, 120401443, 240086696, 359055942, 477309359, 594847121, 711669396, 827776346, 943168127, 1057844890,
  1171806780, 1285053936, 1397586489, 1509404562, 1620508268, 1730897711, 1840572987, 1949534181, 2057781366, 2165314606,
  2272133952, 2378239445, 2483631111, 2588308966, 2692273009, 2795523229, 2898059601, 2999882081, 3100990612, 3201385120,
  3301065512, 3400031681, 3498283498, 3595820819, 3692643477, 3788751286, 3884144039, 3978821508, 4072783440, 4166029560,
  4258559568, 4350373138, 4441469918, 4531849529, 4621511562, 4710455579, 4798681113, 4886187663, 4972974696, 5059041642,
  5144387895, 5229012810, 5312915702, 5396095845, 5478552468, 5560284753, 5641291835, 5721572797, 5801126668, 5879952420,
  5958048964, 6035415145, 6112049742, 6187951458, 6263118919, 6337550666, 6411245147, 6484200711, 6556415598, 6627887925,
  6698615676, 6768596681, 6837828596, 6906308867, 6974039616, 7041023011, 7107261100, 7172755770, 7237508953, 7301522545,
  7364799125, 7427339911, 7489146730, 7550221371, 7610565586, 7670181090, 7729069561, 7787232638, 7844671924, 7901388939,
  7957385210, 8012662228, 8067221446, 8121064278, 8174192101, 8226606205, 8278307892, 8329298424, 8379579026, 8429150883,
  8478015091, 8526172760, 8573624958, 8620372715, 8666417021, 8711758827, 8756399043, 8800338540, 8843578094, 8886118495,
  8927960492, 8969104792, 9009552061, 9049302923, 9088358635, 9126720970, 9164390292, 9201367037, 9237651482, 9273243859,
  9308144473, 9342353465, 9375870930, 9408697648, 9440833615, 9472278779, 9503033040, 9533096250, 9562468211, 9591148675,
  9619137476, 9646434263, 9673038632, 9698950128, 9724168378, 9748692816, 9772522820, 9795657856, 9818097186, 9839840456,
  9860886954, 9881235757, 9900885879, 9919836272, 9938085820, 9955633504, 9972478073, 9988618208, 10004052518, 10018779540,
  10032797908, 10046106005, 10058702137, 10070584527, 10081751581, 10092201491, 10101931961, 10110941025, 10119226528, 10126786046,
  10133617372, 10139717855, 10145085135, 10149716299, 10153608618, 10156759165, 10159164873, 10160822578, 10161728952, 10161880498,
  10161273600, 10159904487, 10157769231, 10154863749, 10151183743, 10146724915, 10141482576, 10135451828, 10128627553, 10121004396,
  10112576750, 10103338746, 10093284224, 10082406722, 10070699449, 10058155347, 10044766859, 10030526012, 10015424378, 9999453028,
  9982602481, 9964862649, 9946222764, 9926671327, 9906195922, 9884783141, 9862418434, 9839085905, 9814768067, 9789445479,
  9763096296, 9735695609, 9707213720, 9678256183, 9648830920, 9618924552, 9588518094, 9557619489, 9526225855, 9494427888,
  9462051287, 9429176339, 9395800031, 9361919311, 9327531083, 9292632210, 9257219509, 9221289755, 9184833772, 9147854148,
  9110347514, 9072310454, 9033739500, 8994631132, 8954975589, 8914775443, 8874027012, 8832726572, 8790870313, 8748447914,
  8705461934, 8661908409, 8617783283, 8573082448, 8527801729, 8481936883, 8435483593, 8388430545, 8340780213, 8292528058,
  8243669461, 8194199722, 8144114060, 8093495381, 8042412063, 7990682768, 7938317108, 7885294804, 7831610355, 7777273549,
  7722263298, 7666573809, 7610294198, 7553323273, 7495654853, 7437282662, 7378200262, 7318401098, 7257878492, 7196642742,
  7134669686, 7071952202, 7008482974, 6944272556, 6879295269, 6813543323, 6747027426, 6679720640, 6611672157, 6542835119,
  6473181271, 6402701607, 6331386849, 6259227501, 6186234673, 6112377454, 6037645562, 5962028457, 5885515258, 5808117277,
  5729800499, 5650553069, 5570362798, 5489251428, 5407189809, 5324112558, 5240060223, 5155006332, 5068913770, 4981808396,
  4893630050, 4804414156, 4714086319, 4622667739, 4530129625, 4436451155, 4341616418, 4245601141, 4148379847, 4049933638,
  3950238880, 3849271074, 3747006495, 3643412832, 3538486049, 3432170815, 3324435301, 3215245948, 3104567023, 2992360332,
  2878586094, 2763200754, 2646158887, 2527411154, 2406916109, 2284601888, 2160406692, 2034263494, 1906098771, 1775831834,
  1643374257, 1508627480, 1371485941, 1231818547, 1089484332, 944321193, 796139546, 644716869, 489781502, 331001666,
  167956896, 0]

private def eVec130 : List Nat :=
[0, 17026720, 33911481, 50653770, 67253088, 83708955, 100020906, 116188491, 132211275, 148088841,
  163820783, 179406713, 194846256, 210139052, 225284755, 240283034, 255133569, 269836057, 284390206, 298795739,
  313052391, 327159909, 341118056, 354926603, 368585336, 382094054, 395452566, 408660693, 421718269, 434625139,
  447381157, 459986192, 472440121, 484742833, 496894228, 508894215, 520742716, 532439659, 543984987, 555378649,
  566620606, 577710827, 588649291, 599435988, 610070914, 620554076, 630885490, 641065181, 651093180, 660969529,
  670694279, 680267487, 689689218, 698959547, 708078556, 717046334, 725862978, 734528593, 743043290, 751407189,
  759620415, 767683102, 775595390, 783357425, 790969361, 798431358, 805743582, 812906206, 819919408, 826783375,
  833498295, 840064368, 846481794, 852750783, 858872476, 864848006, 870678498, 876365067, 881908820, 887310857,
  892572267, 897694131, 902677524, 907523510, 912233147, 916807483, 921247558, 925554407, 929729054, 933772514,
  937685799, 941469909, 945125837, 948654570, 952057086, 955334356, 958487344, 961517005, 964424288, 967210135,
  969875480, 972421249, 974848362, 977157733, 979350266, 981426861, 983388409, 985235796, 986969899, 988591591,
  990101735, 991501190, 992790806, 993971430, 995043900, 996009047, 996867697, 997620669, 998268777, 998812826,
  999253617, 999591945, 999828598, 999964358, 1000000000, 999936295, 999774008, 999513897, 999156713, 998703204,
  998154111, 997510169, 996772108, 995940651, 995016518, 994000420, 992893065, 991695156, 990407389, 989030455,
  987565040, 986011825, 984371485, 982644690, 980832105, 978934391, 976952201, 974886187, 972736992, 970505256,
  968191615, 965796698, 963321131, 960765534, 958130523, 955416709, 952624697, 949755089, 946808482, 943785469,
  940686637, 937512570, 934263845, 930941038, 927544719, 924075452, 920533799, 916920316, 913235557, 909480070,
  905654398, 901759081, 897794656, 893761654, 889660602, 885492023, 881256438, 876954362, 872586305, 868152777,
  863654279, 859091313, 854464374, 849773953, 845020540, 840204619, 835326671, 830387173, 825386598, 820325417,
  815204094, 810023094, 804782875, 799483892, 794126598, 788711441, 783238867, 777709316, 772123228, 766481037,
  760783175, 755030069, 749222146, 743414223, 737606300, 731798377, 725990454, 720182531, 714374608, 708566685,
  702758762, 696950839, 691142916, 685334993, 679527070, 673719147, 667911224, 662103301, 656295378, 650487455,
  644679532, 638871609, 633063686, 627255763, 621447840, 615639917, 609831994, 604024071, 598216148, 592408225,
  586600302, 580792379, 574984456, 569176533, 563368610, 557560687, 551752764, 545944841, 540136918, 534328995,
  528521072, 522713149, 516905226, 511097303, 505289380, 499481457, 493673534, 487865611, 482057688, 476249765,
  470441842, 464633919, 458825996, 453018072, 447210148, 441402224, 435594300, 429786376, 423978452, 418170528,
  412362604, 406554680, 400746756, 394938832, 389130908, 383322984, 377515060, 371707136, 365899212, 360091288,
  354283364, 348475440, 342667516, 336859592, 331051668, 325243744, 319435820, 313627896, 307819972, 302012048,
  296204124, 290396200, 284588276, 278780352, 272972428, 267164504, 261356580, 255548656, 249740732, 243932808,
  238124884, 232316960, 226509036, 220701112, 214893188, 209085264, 203277340, 197469416, 191661492, 185853568,
  180045644, 174237720, 168429796, 162621872, 156813948, 151006024, 145198100, 139390176, 133582252, 127774328,
  121966404, 116158480, 110350556, 104542632, 98734708, 92926784, 87118860, 81310936, 75503012, 69695088,
  63887164, 58079240, 52271316, 46463392, 40655468, 34847544, 29039620, 23231696, 17423772, 11615848,
  5807924, 0]

private def u130 : List Nat :=
[0, 120401444, 240086697, 359055943, 477309360, 594847122, 711669397, 827776347, 943168128, 1057844891,
  1171806781, 1285053937, 1397586490, 1509404563, 1620508269, 1730897712, 1840572988, 1949534182, 2057781367, 2165314607,
  2272133953, 2378239446, 2483631112, 2588308967, 2692273010, 2795523230, 2898059602, 2999882082, 3100990613, 3201385121,
  3301065513, 3400031682, 3498283499, 3595820820, 3692643478, 3788751287, 3884144040, 3978821509, 4072783441, 4166029561,
  4258559569, 4350373139, 4441469919, 4531849530, 4621511563, 4710455580, 4798681114, 4886187664, 4972974697, 5059041643,
  5144387896, 5229012811, 5312915703, 5396095846, 5478552469, 5560284754, 5641291836, 5721572798, 5801126669, 5879952421,
  5958048965, 6035415146, 6112049743, 6187951459, 6263118920, 6337550667, 6411245148, 6484200712, 6556415599, 6627887926,
  6698615677, 6768596682, 6837828597, 6906308868, 6974039617, 7041023012, 7107261101, 7172755771, 7237508954, 7301522546,
  7364799126, 7427339912, 7489146731, 7550221372, 7610565587, 7670181091, 7729069562, 7787232639, 7844671925, 7901388940,
  7957385211, 8012662229, 8067221447, 8121064279, 8174192102, 8226606206, 8278307893, 8329298425, 8379579027, 8429150884,
  8478015092, 8526172761, 8573624959, 8620372716, 8666417022, 8711758828, 8756399044, 8800338541, 8843578095, 8886118496,
  8927960493, 8969104793, 9009552062, 9049302924, 9088358636, 9126720971, 9164390293, 9201367038, 9237651483, 9273243860,
  9308144474, 9342353466, 9375870931, 9408697649, 9440833616, 9472278780, 9503033041, 9533096251, 9562468212, 9591148676,
  9619137477, 9646434264, 9673038633, 9698950129, 9724168379, 9748692817, 9772522821, 9795657857, 9818097187, 9839840457,
  9860886955, 9881235758, 9900885880, 9919836273, 9938085821, 9955633505, 9972478074, 9988618209, 10004052519, 10018779541,
  10032797909, 10046106006, 10058702138, 10070584528, 10081751582, 10092201492, 10101931962, 10110941026, 10119226529, 10126786047,
  10133617373, 10139717856, 10145085136, 10149716300, 10153608619, 10156759166, 10159164874, 10160822579, 10161728953, 10161880499,
  10161273601, 10159904488, 10157769232, 10154863750, 10151183744, 10146724916, 10141482577, 10135451829, 10128627554, 10121004397,
  10112576751, 10103338747, 10093284225, 10082406723, 10070699450, 10058155348, 10044766860, 10030526013, 10015424379, 9999453029,
  9982602482, 9964862650, 9946222765, 9926671328, 9906195923, 9884783142, 9862418435, 9839085906, 9814768068, 9789445480,
  9763096297, 9735695610, 9707213721, 9678256184, 9648830921, 9618924553, 9588518095, 9557619490, 9526225856, 9494427889,
  9462051288, 9429176340, 9395800032, 9361919312, 9327531084, 9292632211, 9257219510, 9221289756, 9184833773, 9147854149,
  9110347515, 9072310455, 9033739501, 8994631133, 8954975590, 8914775444, 8874027013, 8832726573, 8790870314, 8748447915,
  8705461935, 8661908410, 8617783284, 8573082449, 8527801730, 8481936884, 8435483594, 8388430546, 8340780214, 8292528059,
  8243669462, 8194199723, 8144114061, 8093495382, 8042412064, 7990682769, 7938317109, 7885294805, 7831610356, 7777273550,
  7722263299, 7666573810, 7610294199, 7553323274, 7495654854, 7437282663, 7378200263, 7318401099, 7257878493, 7196642743,
  7134669687, 7071952203, 7008482975, 6944272557, 6879295270, 6813543324, 6747027427, 6679720641, 6611672158, 6542835120,
  6473181272, 6402701608, 6331386850, 6259227502, 6186234674, 6112377455, 6037645563, 5962028458, 5885515259, 5808117278,
  5729800500, 5650553070, 5570362799, 5489251429, 5407189810, 5324112559, 5240060224, 5155006333, 5068913771, 4981808397,
  4893630051, 4804414157, 4714086320, 4622667740, 4530129626, 4436451156, 4341616419, 4245601142, 4148379848, 4049933639,
  3950238881, 3849271075, 3747006496, 3643412833, 3538486050, 3432170816, 3324435302, 3215245949, 3104567024, 2992360333,
  2878586095, 2763200755, 2646158888, 2527411155, 2406916110, 2284601889, 2160406693, 2034263495, 1906098772, 1775831835,
  1643374258, 1508627481, 1371485942, 1231818548, 1089484333, 944321194, 796139547, 644716870, 489781503, 331001667,
  167956897, 0]

private def c172_out : List Nat :=
[0, 99863228, 199124031, 297783504, 395842748, 493302847, 590164867, 686429856, 782098819, 877172715,
  971652539, 1065539322, 1158833969, 1251537339, 1343650384, 1435174009, 1526109128, 1616456777, 1706217778, 1795392907,
  1883982948, 1971988726, 2059410988, 2146250464, 2232507866, 2318183886, 2403279197, 2487794485, 2571730415, 2655087605,
  2737866653, 2820068168, 2901692741, 2982741004, 3063213509, 3143110695, 3222433042, 3301181013, 3379355594, 3456956753,
  3533984924, 3610440522, 3686323940, 3761635553, 3836375714, 3910544756, 3984142991, 4057170676, 4129628082, 4201515458,
  4272833032, 4343581010, 4413759577, 4483368860, 4552409001, 4620880118, 4688782308, 4756115644, 4822880140, 4889075824,
  4954702701, 5019760753, 5084249936, 5148170184, 5211521407, 5274303488, 5336516247, 5398159519, 5459233113, 5519736813,
  5579670376, 5639033533, 5697826499, 5756049885, 5813703243, 5870786185, 5927298207, 5983238775, 6038607416, 6093403537,
  6147626514, 6201276245, 6254352041, 6306853180, 6358778908, 6410128438, 6460900950, 6511095589, 6560711565, 6609747952,
  6658203789, 6706078076, 6753369882, 6800078131, 6846201708, 6891739567, 6936690512, 6981053639, 7024827776, 7068011595,
  7110603723, 7152602740, 7194007181, 7234815651, 7275026586, 7314638370, 7353649336, 7392057762, 7429862003, 7467060224,
  7503650533, 7539630978, 7574999745, 7609754859, 7643893979, 7677415011, 7710315720, 7742593668, 7774246582, 7805271851,
  7835667087, 7865429481, 7894556364, 7923044916, 7950892211, 7978095248, 8004650903, 8030555919, 8055806951, 8080400534,
  8104333081, 8127600887, 8150200081, 8172126791, 8193376845, 8213945910, 8233829483, 8253022878, 8271521215, 8289319410,
  8306412155, 8322793907, 8338458870, 8353401038, 8367614022, 8381091110, 8393825238, 8405808955, 8417034383, 8427493172,
  8437176449, 8446074773, 8454177996, 8461475204, 8467954601, 8473603350, 8478407387, 8482351138, 8485417170, 8487585665,
  8488832783, 8489695537, 8490172221, 8490261104, 8489960446, 8489330086, 8488397270, 8487067577, 8485339203, 8483206061,
  8480670575, 8477730886, 8474385113, 8470631357, 8466463310, 8461883423, 8456889735, 8451480265, 8445653011, 8439401427,
  8432718884, 8425612424, 8418089174, 8410128523, 8401723612, 8392890988, 8383623760, 8373924467, 8363814798, 8353258978,
  8342249863, 8330789945, 8318886651, 8306527776, 8293710890, 8280433525, 8266693203, 8252487404, 8237818683, 8222684490,
  8207077072, 8190993773, 8174437181, 8157404607, 8139903972, 8121921893, 8103439384, 8084464383, 8064994007, 8045118949,
  8024664905, 8003712158, 7982257693, 7960298455, 7937831345, 7914853222, 7891360901, 7867351153, 7842814799, 7817754424,
  7792166656, 7766048074, 7739395207, 7712204533, 7684466285, 7656183033, 7627351091, 7597966730, 7568026137, 7537518987,
  7506447835, 7474808712, 7442597558, 7409810261, 7376442642, 7342490452, 7307949371, 7272808080, 7237069047, 7200727729,
  7163779502, 7126219661, 7088043419, 7049333677, 7010158808, 6970337467, 6929879262, 6888763907, 6846985896, 6804555011,
  6761450156, 6717665532, 6673290249, 6628223108, 6582457921, 6535988405, 6488808115, 6440910488, 6392288839, 6342953457,
  6292880172, 6242061853, 6190491176, 6138178687, 6085098697, 6031243406, 5976623513, 5921212069, 5865058258, 5808115210,
  5750354658, 5691767585, 5632344702, 5572076501, 5510974079, 5449006512, 5386163505, 5322434503, 5257808612, 5192297127,
  5125866020, 5058503418, 4990197115, 4920968836, 4850789412, 4779593442, 4707421454, 4634246955, 4560032808, 4484804850,
  4408502897, 4331162348, 4252708781, 4173163370, 4092497294, 4010689700, 3927724645, 3843577822, 3758223718, 3671643397,
  3583813184, 3494708537, 3404305684, 3312572265, 3219504191, 3125046075, 3029166026, 2931830419, 2833003450, 2732646845,
  2630720740, 2527181487, 2421983558, 2315077502, 2206421746, 2095944286, 1983583166, 1869271178, 1752934596, 1634492494,
  1513856171, 1390926740, 1265598250, 1137739130, 1007207817, 873841441, 737449394, 597807723, 454642618, 307618719,
  156308398, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 331 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 201 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 58175130 58626100 1000000 tailC_130_1024 201 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 114599664872 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    114599664872 * 450970 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 331, (runPrimalTours 331 130 1024 40 (gsInitList180 331)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 331) (b := 130) (epsP := 1024) (s_sub_b := 201) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 58175130) (bp := 58626100) (p := 450970) (q := 1000000)
    (D := 1000000000) (A := 114599664872) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 331 172 44000 13 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 159) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 331 W14_D_FIN W14_EPS_172 (runCone 331 w14OuterCone c172_out) = 99863227 := by
  change gsClosingVal 331 172 44000 c172_out = 99863227
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 99863227 D24 (19612746 * 19612746) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 331 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 331 331 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 331 331 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 331, (gsSchedUQ24_180 331 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 331 w14OuterStages = (runPrimalTours 331 172 W14_EPS_172 13 (runPrimalTours 331 130 W14_EPS_PRE 40 (gsInitList180 331))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 331 w14OuterStages = (runPrimalTours 331 172 44000 13 (runPrimalTours 331 130 1024 40 (gsInitList180 331))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 13 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 331 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 331) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 331) (le_refl 331)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 331) (le_refl 331)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 99863227 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 331 W14_D_FIN W14_EPS_172
            (runCone 331 w14OuterCone (gsSchedUQ24_180 331 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 331 W14_D_FIN W14_EPS_172 (runCone 331 w14OuterCone c172_out) := hmono_n
      _ = 99863227 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((99863227 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((19612746 * 19612746 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
