import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 418` Hermite Multiplier (`gamma = 420715 / 10000 = 42.071500`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x21` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `125472433` (`gamma_exact = 42.071473 <= 42.071500`).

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
def W14_GAMMA_NUM : Nat := 420715
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 21 W14_EPS_172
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
[0, 1053295296, 2101538816, 3144730560, 4182870528, 5215958720, 6243995136, 7266979776, 8284912640, 9297793728,
  10305623040, 11308400576, 12306126336, 13298800320, 14286422528, 15268992960, 16246511616, 17218978496, 18186393600, 19148756928,
  20106068480, 21058328256, 22005536256, 22947692480, 23884796928, 24816849600, 25743850496, 26665799616, 27582696960, 28494542528,
  29401336320, 30303078336, 31199768576, 32091407040, 32977993728, 33859528640, 34736011776, 35607443136, 36473822720, 37335150528,
  38191426560, 39042650816, 39888823296, 40729944000, 41566012928, 42397030080, 43222995456, 44043909056, 44859770880, 45670580928,
  46476339200, 47277045696, 48072700416, 48863303360, 49648854528, 50429353920, 51204801536, 51975197376, 52740541440, 53500833728,
  54256074240, 55006262976, 55751399936, 56491485120, 57226518528, 57956500160, 58681430016, 59401308096, 60116134400, 60825908928,
  61530631680, 62230302656, 62924921856, 63614489280, 64299004928, 64978468800, 65652880896, 66322241216, 66986549760, 67645806528,
  68300011520, 68949164736, 69593266176, 70232315840, 70866313728, 71495259840, 72119154176, 72737996736, 73351787520, 73960526528,
  74564213760, 75162849216, 75756432896, 76344964800, 76928444928, 77506873280, 78080249856, 78648574656, 79211847680, 79770068928,
  80323238400, 80871356096, 81414422016, 81952436160, 82485398528, 83013309120, 83536167936, 84053974976, 84566730240, 85074433728,
  85577085440, 86074685376, 86567233536, 87054729920, 87537174528, 88014567360, 88486908416, 88954197696, 89416435200, 89873620928,
  90325754880, 90772837056, 91214867456, 91651846080, 92083772928, 92510648000, 92932471296, 93349242816, 93760962560, 94167630528,
  94569246720, 94965811136, 95357323776, 95743784640, 96125193728, 96501551040, 96872856576, 97239110336, 97600312320, 97956462528,
  98307560960, 98653607616, 98994602496, 99330545600, 99661436928, 99987276480, 100308064256, 100623800256, 100934484480, 101240116928,
  101540697600, 101836226496, 102126703616, 102412128960, 102692502528, 102967824320, 103238094336, 103503312576, 103763479040, 104018593728,
  104268656640, 104513667776, 104753627136, 104988534720, 105218390528, 105443194560, 105662946816, 105877647296, 106087296000, 106291892928,
  106491438080, 106685931456, 106875373056, 107059762880, 107239100928, 107413387200, 107582621696, 107746804416, 107905935360, 108060014528,
  108209041920, 108353017536, 108491941376, 108625813440, 108754633728, 108878402240, 108997118976, 109110783936, 109219397120, 109322958528,
  109421468160, 109514926016, 109603332096, 109686686400, 109764988928, 109838239680, 109906438656, 109969585856, 110027681280, 110080724928,
  110128716800, 110171656896, 110209545216, 110242381760, 110270166528, 110292899520, 110310580736, 110323210176, 110330787840, 110333313728,
  110330787840, 110323210176, 110310580736, 110292899520, 110270166528, 110242381760, 110209545216, 110171656896, 110128716800, 110080724928,
  110027681280, 109969585856, 109906438656, 109838239680, 109764988928, 109686686400, 109603332096, 109514926016, 109421468160, 109322958528,
  109219397120, 109110783936, 108997118976, 108878402240, 108754633728, 108625813440, 108491941376, 108353017536, 108209041920, 108060014528,
  107905935360, 107746804416, 107582621696, 107413387200, 107239100928, 107059762880, 106875373056, 106685931456, 106491438080, 106291892928,
  106087296000, 105877647296, 105662946816, 105443194560, 105218390528, 104988534720, 104753627136, 104513667776, 104268656640, 104018593728,
  103763479040, 103503312576, 103238094336, 102967824320, 102692502528, 102412128960, 102126703616, 101836226496, 101540697600, 101240116928,
  100934484480, 100623800256, 100308064256, 99987276480, 99661436928, 99330545600, 98994602496, 98653607616, 98307560960, 97956462528,
  97600312320, 97239110336, 96872856576, 96501551040, 96125193728, 95743784640, 95357323776, 94965811136, 94569246720, 94167630528,
  93760962560, 93349242816, 92932471296, 92510648000, 92083772928, 91651846080, 91214867456, 90772837056, 90325754880, 89873620928,
  89416435200, 88954197696, 88486908416, 88014567360, 87537174528, 87054729920, 86567233536, 86074685376, 85577085440, 85074433728,
  84566730240, 84053974976, 83536167936, 83013309120, 82485398528, 81952436160, 81414422016, 80871356096, 80323238400, 79770068928,
  79211847680, 78648574656, 78080249856, 77506873280, 76928444928, 76344964800, 75756432896, 75162849216, 74564213760, 73960526528,
  73351787520, 72737996736, 72119154176, 71495259840, 70866313728, 70232315840, 69593266176, 68949164736, 68300011520, 67645806528,
  66986549760, 66322241216, 65652880896, 64978468800, 64299004928, 63614489280, 62924921856, 62230302656, 61530631680, 60825908928,
  60116134400, 59401308096, 58681430016, 57956500160, 57226518528, 56491485120, 55751399936, 55006262976, 54256074240, 53500833728,
  52740541440, 51975197376, 51204801536, 50429353920, 49648854528, 48863303360, 48072700416, 47277045696, 46476339200, 45670580928,
  44859770880, 44043909056, 43222995456, 42397030080, 41566012928, 40729944000, 39888823296, 39042650816, 38191426560, 37335150528,
  36473822720, 35607443136, 34736011776, 33859528640, 32977993728, 32091407040, 31199768576, 30303078336, 29401336320, 28494542528,
  27582696960, 26665799616, 25743850496, 24816849600, 23884796928, 22947692480, 22005536256, 21058328256, 20106068480, 19148756928,
  18186393600, 17218978496, 16246511616, 15268992960, 14286422528, 13298800320, 12306126336, 11308400576, 10305623040, 9297793728,
  8284912640, 7266979776, 6243995136, 5215958720, 4182870528, 3144730560, 2101538816, 1053295296, 0]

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
[0, 151393736, 302069123, 452026162, 601264853, 749785191, 897587167, 1044670767, 1191035974, 1336682765,
  1481611113, 1625820984, 1769312339, 1912085134, 2054139318, 2195474833, 2336091614, 2475989588, 2615168676, 2753628790,
  2891369832, 3028391697, 3164694268, 3300277419, 3435141013, 3569284901, 3702708921, 3835412899, 3967396646, 4098659959,
  4229202617, 4359024381, 4488125031, 4616504366, 4744162201, 4871098367, 4997312712, 5122805099, 5247575412, 5371623546,
  5494949410, 5617552928, 5739434038, 5860592691, 5981028852, 6100742499, 6219733622, 6338002222, 6455548314, 6572371923,
  6688473084, 6803851844, 6918508260, 7032442399, 7145654336, 7258144156, 7369911953, 7480957830, 7591281895, 7700884267,
  7809765070, 7917924436, 8025362503, 8132079416, 8238075326, 8343350388, 8447904763, 8551738617, 8654852120, 8757245446,
  8858918774, 8959872285, 9060106168, 9159620626, 9258415861, 9356492079, 9453849485, 9550488285, 9646408685, 9741610891,
  9836095109, 9929861548, 10022910416, 10115241919, 10206856260, 10297753640, 10387934257, 10477398305, 10566145976, 10654177458,
  10741492933, 10828092579, 10913976570, 10999145074, 11083598253, 11167336263, 11250359254, 11332667372, 11414260756, 11495139538,
  11575303840, 11654753775, 11733489447, 11811510952, 11888818374, 11965411788, 12041291257, 12116456832, 12190908553, 12264646448,
  12337670531, 12409980803, 12481577252, 12552459853, 12622628562, 12692083322, 12760824058, 12828850679, 12896163076, 12962761122,
  13028644672, 13093813559, 13158267597, 13222006579, 13285030276, 13347338437, 13408930786, 13469807022, 13529966821, 13589409830,
  13648135669, 13706143931, 13763434177, 13820005940, 13875858719, 13930991980, 13985405154, 14039097635, 14092068779, 14144317900,
  14195844272, 14246647123, 14296725637, 14346078948, 14394706139, 14442606239, 14489778220, 14536220992, 14581933402, 14626914227,
  14671162172, 14714675862, 14757453837, 14799494547, 14840796340, 14881357455, 14921176011, 14960249991, 14998577225, 15036155369,
  15072981868, 15109058846, 15144388470, 15178972788, 15212813686, 15245913098, 15278272919, 15309895728, 15340782743, 15370935791,
  15400356661, 15429047105, 15457008838, 15484243537, 15510752843, 15536538358, 15561601601, 15585944101, 15609567348, 15632472794,
  15654661854, 15676135905, 15696896238, 15716944154, 15736280915, 15754907745, 15772825830, 15790036267, 15806540164, 15822338591,
  15837432577, 15851823112, 15865511147, 15878497592, 15890783318, 15902369101, 15913255731, 15923443957, 15932934486, 15941727984,
  15949825075, 15957227015, 15963935578, 15969951129, 15975274103, 15979904777, 15983843382, 15987090224, 15989645444, 15991509137,
  15992682084, 15993164280, 15992955673, 15992056163, 15990465602, 15988183792, 15985210485, 15981545515, 15977188530, 15972139128,
  15966396852, 15959961331, 15952831998, 15945008231, 15936489496, 15927275054, 15917364552, 15906757279, 15895452311, 15883448662,
  15870745283, 15857341060, 15843234973, 15828425771, 15812912135, 15796692674, 15779765924, 15762130520, 15743784846, 15724727206,
  15704955825, 15684469107, 15663265246, 15641341945, 15618697238, 15595328970, 15571234716, 15546412271, 15520858982, 15494572490,
  15467549882, 15439788430, 15411285205, 15382037142, 15352041075, 15321293678, 15289791453, 15257530783, 15224507899, 15190718871,
  15156159618, 15120825840, 15084713241, 15047817131, 15010132612, 14971654565, 14932377636, 14892296219, 14851404443, 14809696149,
  14767164876, 14723803832, 14679605959, 14634563700, 14588669082, 14541913676, 14494288554, 14445784236, 14396390633, 14346096976,
  14294891768, 14242762591, 14189696039, 14135677561, 14080691260, 14024719651, 13967743291, 13909740337, 13850685879, 13790550219,
  13729938910, 13668859876, 13607299737, 13545239508, 13482687131, 13419639726, 13356187987, 13292157615, 13227628895, 13162598816,
  13097064324, 13031022325, 12964469680, 12897403208, 12829819682, 12761709928, 12693076532, 12623916127, 12554225295, 12484000570,
  12413238431, 12341929117, 12270075200, 12197672998, 12124718786, 12051208756, 11977132586, 11902492835, 11827285539, 11751506642,
  11675152036, 11598217546, 11520698928, 11442591867, 11363885048, 11284580944, 11204675017, 11124162649, 11043039139, 10961299706,
  10879027256, 10796290167, 10712907100, 10628887668, 10544211592, 10458873372, 10372882795, 10286218773, 10198875512, 10110942130,
  10022317433, 9932995241, 9842969278, 9752233107, 9660780172, 9568603795, 9475714274, 9382087447, 9287716192, 9192593193,
  9096729004, 9000097946, 8902692228, 8804522559, 8705562001, 8605859747, 8505368938, 8404061319, 8301927883, 8198959354,
  8095146235, 7990499636, 7884988645, 7778602982, 7671332105, 7563165135, 7454113383, 7344142834, 7233241633, 7121397591,
  7008632450, 6894917059, 6780186037, 6664479931, 6547772268, 6430025934, 6311266789, 6191434672, 6070565007, 5948583398,
  5825511047, 5701319162, 5575986920, 5449498412, 5321829364, 5192954298, 5062854318, 4931505789, 4798884212, 4664965861,
  4529718427, 4393137872, 4255168866, 4115779580, 3974936456, 3832603760, 3688743297, 3543315288, 3396276177, 3247580539,
  3097179035, 2945030218, 2791062226, 2635213259, 2477416289, 2317597795, 2155677087, 1991565739, 1825165191, 1656369881,
  1485048715, 1311060729, 1134243819, 954408401, 771331953, 584742815, 394309208, 199610667, 0]

private def eVec130 : List Nat :=
[0, 12028391, 23994803, 35898809, 47739986, 59517920, 71232199, 82882419, 94468179, 105989085,
  117444748, 128834784, 140158814, 151416465, 162607369, 173731162, 184787487, 195775991, 206696327, 217548152,
  228331129, 239044925, 249689214, 260263672, 270767983, 281201834, 291564918, 301856931, 312077577, 322226562,
  332303599, 342308404, 352240702, 362100227, 371886721, 381599936, 391239629, 400805567, 410297525, 419715286,
  429058639, 438327382, 447521321, 456640269, 465684044, 474652476, 483545397, 492362650, 501104083, 509769550,
  518358913, 526872042, 535308810, 543669100, 551952799, 560159800, 568290005, 576343319, 584319654, 592218929,
  600041067, 607785999, 615453659, 623043988, 630556933, 637992445, 645350482, 652631005, 659833982, 666959387,
  674007195, 680977390, 687869960, 694684896, 701422195, 708081858, 714663892, 721168308, 727595120, 733944348,
  740216015, 746410149, 752526782, 758565951, 764527696, 770412060, 776219092, 781948843, 787601370, 793176732,
  798674991, 804096215, 809440473, 814707840, 819898391, 825012209, 830049375, 835009978, 839894108, 844701857,
  849433323, 854088604, 858667804, 863171027, 867598382, 871949980, 876225935, 880426363, 884551383, 888601119,
  892575693, 896475233, 900299869, 904049732, 907724957, 911325681, 914852043, 918304184, 921682247, 924986379,
  928216727, 931373440, 934456673, 937466577, 940403309, 943267028, 946057893, 948776065, 951421709, 953994989,
  956496073, 958925130, 961282329, 963567844, 965781847, 967924514, 969996023, 971996550, 973926276, 975785383,
  977574052, 979292468, 980940816, 982519283, 984028056, 985467326, 986837281, 988138114, 989370017, 990533185,
  991627811, 992654093, 993612227, 994502411, 995324844, 996079726, 996767258, 997387643, 997941082, 998427779,
  998847939, 999202073, 999490689, 999714292, 999873381, 999968453, 1000000000, 999968511, 999874470, 999718359,
  999500655, 999221833, 998882361, 998482707, 998023334, 997504701, 996927264, 996291475, 995597784, 994846634,
  994038469, 993173728, 992252844, 991276251, 990244376, 989157645, 988016480, 986821300, 985572520, 984270552,
  982915806, 981508687, 980049599, 978538941, 976977109, 975364498, 973701499, 971988498, 970225880, 968414027,
  966553318, 964644129, 962686832, 960681798, 958629393, 956529983, 954383928, 952191588, 949953318, 947669472,
  945340401, 942966452, 940547970, 938085299, 935578778, 933028744, 930435532, 927799474, 925120900, 922400137,
  919637509, 916833339, 913987945, 911101646, 908174755, 905207586, 902200447, 899153646, 896067489, 892942277,
  889778313, 886575892, 883335313, 880056867, 876740846, 873387540, 869997235, 866570215, 863106764, 859607160,
  856071684, 852500609, 848894211, 845252761, 841576528, 837865781, 834120784, 830341801, 826529094, 822682921,
  818803541, 814891209, 810946178, 806968700, 802959024, 798917398, 794844068, 790739278, 786603270, 782436283,
  778238557, 774010327, 769751828, 765463294, 761144954, 756797039, 752419776, 748013391, 743578107, 739114148,
  734621732, 730101081, 725552410, 720975935, 716371870, 711740427, 707081818, 702396250, 697683931, 692945068,
  688179863, 683388521, 678571241, 673728224, 668859667, 663965767, 659046719, 654102716, 649133950, 644140612,
  639147274, 634153936, 629160598, 624167260, 619173922, 614180584, 609187246, 604193908, 599200570, 594207232,
  589213894, 584220556, 579227218, 574233880, 569240542, 564247204, 559253866, 554260528, 549267190, 544273852,
  539280514, 534287176, 529293838, 524300500, 519307162, 514313824, 509320486, 504327148, 499333810, 494340472,
  489347134, 484353796, 479360458, 474367120, 469373782, 464380444, 459387106, 454393768, 449400430, 444407092,
  439413754, 434420416, 429427078, 424433740, 419440402, 414447064, 409453726, 404460388, 399467050, 394473712,
  389480374, 384487036, 379493698, 374500360, 369507022, 364513684, 359520346, 354527008, 349533670, 344540332,
  339546994, 334553656, 329560318, 324566980, 319573642, 314580304, 309586966, 304593628, 299600290, 294606952,
  289613614, 284620276, 279626938, 274633600, 269640262, 264646924, 259653586, 254660248, 249666910, 244673572,
  239680234, 234686896, 229693558, 224700220, 219706882, 214713544, 209720206, 204726868, 199733530, 194740192,
  189746854, 184753516, 179760178, 174766840, 169773502, 164780164, 159786826, 154793488, 149800150, 144806812,
  139813474, 134820136, 129826798, 124833460, 119840122, 114846784, 109853446, 104860108, 99866770, 94873432,
  89880094, 84886756, 79893418, 74900080, 69906742, 64913404, 59920066, 54926728, 49933390, 44940051,
  39946712, 34953373, 29960034, 24966695, 19973356, 14980017, 9986678, 4993339, 0]

private def u130 : List Nat :=
[0, 151393737, 302069124, 452026163, 601264854, 749785192, 897587168, 1044670768, 1191035975, 1336682766,
  1481611114, 1625820985, 1769312340, 1912085135, 2054139319, 2195474834, 2336091615, 2475989589, 2615168677, 2753628791,
  2891369833, 3028391698, 3164694269, 3300277420, 3435141014, 3569284902, 3702708922, 3835412900, 3967396647, 4098659960,
  4229202618, 4359024382, 4488125032, 4616504367, 4744162202, 4871098368, 4997312713, 5122805100, 5247575413, 5371623547,
  5494949411, 5617552929, 5739434039, 5860592692, 5981028853, 6100742500, 6219733623, 6338002223, 6455548315, 6572371924,
  6688473085, 6803851845, 6918508261, 7032442400, 7145654337, 7258144157, 7369911954, 7480957831, 7591281896, 7700884268,
  7809765071, 7917924437, 8025362504, 8132079417, 8238075327, 8343350389, 8447904764, 8551738618, 8654852121, 8757245447,
  8858918775, 8959872286, 9060106169, 9159620627, 9258415862, 9356492080, 9453849486, 9550488286, 9646408686, 9741610892,
  9836095110, 9929861549, 10022910417, 10115241920, 10206856261, 10297753641, 10387934258, 10477398306, 10566145977, 10654177459,
  10741492934, 10828092580, 10913976571, 10999145075, 11083598254, 11167336264, 11250359255, 11332667373, 11414260757, 11495139539,
  11575303841, 11654753776, 11733489448, 11811510953, 11888818375, 11965411789, 12041291258, 12116456833, 12190908554, 12264646449,
  12337670532, 12409980804, 12481577253, 12552459854, 12622628563, 12692083323, 12760824059, 12828850680, 12896163077, 12962761123,
  13028644673, 13093813560, 13158267598, 13222006580, 13285030277, 13347338438, 13408930787, 13469807023, 13529966822, 13589409831,
  13648135670, 13706143932, 13763434178, 13820005941, 13875858720, 13930991981, 13985405155, 14039097636, 14092068780, 14144317901,
  14195844273, 14246647124, 14296725638, 14346078949, 14394706140, 14442606240, 14489778221, 14536220993, 14581933403, 14626914228,
  14671162173, 14714675863, 14757453838, 14799494548, 14840796341, 14881357456, 14921176012, 14960249992, 14998577226, 15036155370,
  15072981869, 15109058847, 15144388471, 15178972789, 15212813687, 15245913099, 15278272920, 15309895729, 15340782744, 15370935792,
  15400356662, 15429047106, 15457008839, 15484243538, 15510752844, 15536538359, 15561601602, 15585944102, 15609567349, 15632472795,
  15654661855, 15676135906, 15696896239, 15716944155, 15736280916, 15754907746, 15772825831, 15790036268, 15806540165, 15822338592,
  15837432578, 15851823113, 15865511148, 15878497593, 15890783319, 15902369102, 15913255732, 15923443958, 15932934487, 15941727985,
  15949825076, 15957227016, 15963935579, 15969951130, 15975274104, 15979904778, 15983843383, 15987090225, 15989645445, 15991509138,
  15992682085, 15993164281, 15992955674, 15992056164, 15990465603, 15988183793, 15985210486, 15981545516, 15977188531, 15972139129,
  15966396853, 15959961332, 15952831999, 15945008232, 15936489497, 15927275055, 15917364553, 15906757280, 15895452312, 15883448663,
  15870745284, 15857341061, 15843234974, 15828425772, 15812912136, 15796692675, 15779765925, 15762130521, 15743784847, 15724727207,
  15704955826, 15684469108, 15663265247, 15641341946, 15618697239, 15595328971, 15571234717, 15546412272, 15520858983, 15494572491,
  15467549883, 15439788431, 15411285206, 15382037143, 15352041076, 15321293679, 15289791454, 15257530784, 15224507900, 15190718872,
  15156159619, 15120825841, 15084713242, 15047817132, 15010132613, 14971654566, 14932377637, 14892296220, 14851404444, 14809696150,
  14767164877, 14723803833, 14679605960, 14634563701, 14588669083, 14541913677, 14494288555, 14445784237, 14396390634, 14346096977,
  14294891769, 14242762592, 14189696040, 14135677562, 14080691261, 14024719652, 13967743292, 13909740338, 13850685880, 13790550220,
  13729938911, 13668859877, 13607299738, 13545239509, 13482687132, 13419639727, 13356187988, 13292157616, 13227628896, 13162598817,
  13097064325, 13031022326, 12964469681, 12897403209, 12829819683, 12761709929, 12693076533, 12623916128, 12554225296, 12484000571,
  12413238432, 12341929118, 12270075201, 12197672999, 12124718787, 12051208757, 11977132587, 11902492836, 11827285540, 11751506643,
  11675152037, 11598217547, 11520698929, 11442591868, 11363885049, 11284580945, 11204675018, 11124162650, 11043039140, 10961299707,
  10879027257, 10796290168, 10712907101, 10628887669, 10544211593, 10458873373, 10372882796, 10286218774, 10198875513, 10110942131,
  10022317434, 9932995242, 9842969279, 9752233108, 9660780173, 9568603796, 9475714275, 9382087448, 9287716193, 9192593194,
  9096729005, 9000097947, 8902692229, 8804522560, 8705562002, 8605859748, 8505368939, 8404061320, 8301927884, 8198959355,
  8095146236, 7990499637, 7884988646, 7778602983, 7671332106, 7563165136, 7454113384, 7344142835, 7233241634, 7121397592,
  7008632451, 6894917060, 6780186038, 6664479932, 6547772269, 6430025935, 6311266790, 6191434673, 6070565008, 5948583399,
  5825511048, 5701319163, 5575986921, 5449498413, 5321829365, 5192954299, 5062854319, 4931505790, 4798884213, 4664965862,
  4529718428, 4393137873, 4255168867, 4115779581, 3974936457, 3832603761, 3688743298, 3543315289, 3396276178, 3247580540,
  3097179036, 2945030219, 2791062227, 2635213260, 2477416290, 2317597796, 2155677088, 1991565740, 1825165192, 1656369882,
  1485048716, 1311060730, 1134243820, 954408402, 771331954, 584742816, 394309209, 199610668, 0]

private def c172_m0 : List Nat :=
[0, 125472648, 250358104, 374656422, 498367651, 621491834, 744029010, 865979210, 987342460, 1108118780,
  1228308183, 1347910676, 1466926259, 1585354927, 1703196667, 1820451460, 1937119279, 2053200087, 2168693841, 2283600489,
  2397919970, 2511652214, 2624797143, 2737354668, 2849324691, 2960707105, 3071501791, 3181708621, 3291327457, 3400358149,
  3508800535, 3616654443, 3723919687, 3830596068, 3936683377, 4042181389, 4147089867, 4251408560, 4355137201, 4458275510,
  4560823191, 4662779932, 4764145405, 4864919265, 4965101149, 5064690676, 5163687447, 5262091044, 5359901028, 5457116940,
  5553738301, 5649764607, 5745195333, 5840029929, 5934267820, 6027908404, 6120951053, 6213395109, 6305239885, 6396484663,
  6487128692, 6577171186, 6666611323, 6755448242, 6843681042, 6931308777, 7018330457, 7104745041, 7190551437, 7275748494,
  7360335000, 7444309676, 7527671168, 7610418039, 7692548759, 7774061692, 7854955074, 7935230271, 8014888633, 8093931492,
  8172360162, 8250176296, 8327381697, 8403977609, 8479965257, 8555345825, 8630120502, 8704290462, 8777856859, 8850820830,
  8923183469, 8994945878, 9066109140, 9136674322, 9206642472, 9276014594, 9344791648, 9412974629, 9480564567, 9547562367,
  9613968890, 9679785086, 9745011860, 9809650128, 9873700925, 9937165072, 10000043345, 10062336529, 10124045448, 10185170851,
  10245713467, 10305674007, 10365053163, 10423851610, 10482070032, 10539709095, 10596769417, 10653251595, 10709156239, 10764483940,
  10819235330, 10873410961, 10927011271, 10980036742, 11032487835, 11084365537, 11135669816, 11186401106, 11236559821, 11286146356,
  11335161084, 11383604359, 11431476514, 11478777861, 11525508657, 11571669172, 11617259656, 11662280337, 11706731421, 11750613094,
  11793925482, 11836668726, 11878842945, 11920448236, 11961484672, 12001952267, 12041851049, 12081181023, 12119942171, 12158134449,
  12195757791, 12232812107, 12269297280, 12305213130, 12340559492, 12375336175, 12409542963, 12443179613, 12476245856, 12508741907,
  12540668377, 12572024818, 12602810842, 12633025945, 12662669593, 12691741313, 12720240512, 12748166566, 12775519374, 12802298246,
  12828502460, 12854131262, 12879183865, 12903659449, 12927557159, 12950876206, 12973615663, 12995774568, 13017351923, 13038346796,
  13058758111, 13078584754, 13097825678, 13116479687, 13134545876, 13152023075, 13168909955, 13185205143, 13200907220, 13216014719,
  13230526247, 13244440239, 13257755080, 13270469102, 13282580583, 13294087878, 13304989152, 13315282514, 13324966011, 13334037829,
  13342495994, 13350338163, 13357562244, 13364166001, 13370146996, 13375502956, 13380231271, 13384329551, 13387794989, 13390624916,
  13392816511, 13394366848, 13395272927, 13395531622, 13395139678, 13394093749, 13392390370, 13390025955, 13386996798, 13383299029,
  13378928775, 13373881864, 13368153964, 13361740571, 13354636999, 13346838369, 13338339596, 13329135372, 13319220155, 13308588148,
  13297233345, 13285149358, 13272329474, 13258766630, 13244453374, 13229381828, 13213543643, 13196929945, 13179531294, 13161337541,
  13142337773, 13122520192, 13101871963, 13080379022, 13058025794, 13034794847, 13010666362, 12985616499, 12960182272, 12934361975,
  12908153877, 12881556238, 12854628897, 12827399100, 12799772426, 12771747072, 12743316949, 12714484482, 12685247812, 12655605059,
  12625554322, 12595089294, 12564212426, 12532921757, 12501215306, 12469091071, 12436542506, 12403562982, 12370159541, 12336339310,
  12302081678, 12267379786, 12232250181, 12196685972, 12160689698, 12124283048, 12087430247, 12050124151, 12012367252, 11974166977,
  11935511121, 11896397254, 11856822908, 11816785605, 11776282825, 11735317123, 11693885949, 11651981550, 11609601270, 11566747697,
  11523418143, 11479620527, 11435341468, 11390561978, 11345289997, 11299522640, 11253350601, 11206599576, 11159349848, 11111598402,
  11063342183, 11014578092, 10965302988, 10915513686, 10865206957, 10814373623, 10763016267, 10711131518, 10658715955, 10605766108,
  10552278453, 10498243225, 10443662992, 10388534069, 10332852727, 10276615153, 10219811022, 10162442889, 10104506785, 10045998651,
  9986914374, 9927249774, 9867000603, 9806162541, 9744724269, 9682688255, 9620049956, 9556804748, 9492947926, 9428474703,
  9363467980, 9297996130, 9231877809, 9165122623, 9097710287, 9029635296, 8960907430, 8891505595, 8821423990, 8750751727,
  8679387605, 8607325437, 8534558940, 8461081669, 8386887061, 8311968431, 8236336068, 8159965802, 8082850503, 8004982846,
  7926373376, 7846996405, 7766844133, 7685927259, 7604218835, 7521768043, 7438528014, 7354470481, 7269586428, 7183866565,
  7097301383, 7009901980, 6921637432, 6832497444, 6742471461, 6651548589, 6559740124, 6467012036, 6373352453, 6278749169,
  6183223909, 6086747505, 5989254554, 5890785586, 5791314106, 5690802978, 5589278039, 5486679105, 5383041575, 5278291027,
  5172448635, 5065485578, 4957381003, 4848118968, 4737675165, 4626024080, 4513146779, 4399019586, 4283617958, 4166918124,
  4048887725, 3929522670, 3808767573, 3686590543, 3562957956, 3437834006, 3311180421, 3182957336, 3053121103, 2921626193,
  2788423156, 2653470419, 2516695978, 2378037877, 2237428908, 2094795345, 1950056262, 1803122958, 1653896547, 1502271077,
  1348114976, 1191286682, 1031623326, 868934298, 702995646, 533533560, 360212680, 182605378, 0]

private def c172_out : List Nat :=
[0, 125472434, 250357677, 374655783, 498366802, 621490777, 744027746, 865977740, 987340786, 1108116904,
  1228306106, 1347908400, 1466923785, 1585352256, 1703193802, 1820448402, 1937116029, 2053196647, 2168690212, 2283596673,
  2397915968, 2511648028, 2624792774, 2737350118, 2849319962, 2960702198, 3071496708, 3181703364, 3291322026, 3400352546,
  3508794762, 3616648501, 3723913577, 3830589793, 3936676938, 4042174787, 4147083104, 4251401637, 4355130121, 4458268274,
  4560815801, 4662772389, 4764137711, 4864911421, 4965093157, 5064682538, 5163679164, 5262082617, 5359892459, 5457108231,
  5553729453, 5649755622, 5745186212, 5840020674, 5934258432, 6027898885, 6120941404, 6213385332, 6305229982, 6396474635,
  6487118541, 6577160913, 6666600930, 6755437731, 6843670414, 6931298034, 7018319600, 7104734072, 7190540357, 7275737305,
  7360323704, 7444298274, 7527659661, 7610406429, 7692537048, 7774049881, 7854943164, 7935218265, 8014876532, 8093919298,
  8172347876, 8250163920, 8327369232, 8403965056, 8479952618, 8555333101, 8630107695, 8704277573, 8777843889, 8850807781,
  8923170343, 8994932676, 9066095864, 9136660973, 9206629051, 9276001103, 9344778088, 9412961001, 9480550873, 9547548609,
  9613955068, 9679771202, 9744997915, 9809636123, 9873686861, 9937150951, 10000029168, 10062322298, 10124031164, 10185156515,
  10245699080, 10305659571, 10365038679, 10423837079, 10482055456, 10539694475, 10596754754, 10653236891, 10709141495, 10764469156,
  10819220508, 10873396102, 10926996376, 10980021812, 11032472872, 11084350542, 11135654790, 11186386050, 11236544737, 11286131244,
  11335145946, 11383589196, 11431461327, 11478762651, 11525493425, 11571653920, 11617244384, 11662265046, 11706716113, 11750597769,
  11793910141, 11836653371, 11878827577, 11920432856, 11961469281, 12001936866, 12041835639, 12081165605, 12119926746, 12158119018,
  12195742355, 12232796666, 12269281836, 12305197684, 12340544045, 12375320728, 12409527517, 12443164169, 12476230415, 12508726470,
  12540652945, 12572009392, 12602795423, 12633010534, 12662654191, 12691725921, 12720225131, 12748151197, 12775504017, 12802282902,
  12828487130, 12854115947, 12879168566, 12903644167, 12927541895, 12950860960, 12973600436, 12995759362, 13017336738, 13038331633,
  13058742971, 13078569637, 13097810585, 13116464619, 13134530834, 13152008060, 13168894968, 13185190185, 13200892291, 13215999820,
  13230511379, 13244425403, 13257740276, 13270454331, 13282565846, 13294073175, 13304974485, 13315267883, 13324951417, 13334023273,
  13342481476, 13350323685, 13357547806, 13364151604, 13370132641, 13375488644, 13380217002, 13384315326, 13387780809, 13390610781,
  13392802422, 13394352806, 13395258932, 13395517675, 13395125780, 13394079901, 13392376573, 13390012208, 13386983103, 13383285386,
  13378915185, 13373868328, 13368140482, 13361727144, 13354623628, 13346825054, 13338326338, 13329122172, 13319207013, 13308575065,
  13297220322, 13285136395, 13272316572, 13258753789, 13244440595, 13229369111, 13213530989, 13196917354, 13179518767, 13161325079,
  13142325376, 13122507862, 13101859700, 13080366826, 13058013666, 13034782787, 13010654371, 12985604578, 12960170420, 12934350193,
  12908142165, 12881544596, 12854617325, 12827387598, 12799760993, 12771735708, 12743305655, 12714473258, 12685236658, 12655593974,
  12625543307, 12595078349, 12564201551, 12532910952, 12501204570, 12469080404, 12436531909, 12403552455, 12370149084, 12336328923,
  12302071361, 12267369539, 12232240004, 12196675865, 12160679661, 12124273081, 12087420350, 12050114324, 12012357495, 11974157290,
  11935501504, 11896387707, 11856813431, 11816776198, 11776273488, 11735307856, 11693876752, 11651972423, 11609592213, 11566738710,
  11523409225, 11479611679, 11435332689, 11390553269, 11345281357, 11299514070, 11253342100, 11206591144, 11159341486, 11111590110,
  11063333961, 11014569940, 10965294906, 10915505674, 10865199015, 10814365750, 10763008464, 10711123785, 10658708292, 10605758514,
  10552270929, 10498235770, 10443655607, 10388526754, 10332845481, 10276607977, 10219803916, 10162435852, 10104499818, 10045991753,
  9986907545, 9927243015, 9866993914, 9806155922, 9744717720, 9682681776, 9620043547, 9556798409, 9492941657, 9428468504,
  9363461851, 9297990071, 9231871819, 9165116703, 9097704437, 9029629515, 8960901718, 8891499952, 8821418417, 8750746223,
  8679382171, 8607320073, 8534553646, 8461076445, 8386881907, 8311963347, 8236331054, 8159960858, 8082845628, 8004978040,
  7926368640, 7846991739, 7766839537, 7685922733, 7604214378, 7521763656, 7438523697, 7354466234, 7269582250, 7183862456,
  7097297344, 7009898011, 6921633533, 6832493615, 6742467702, 6651544899, 6559736503, 6467008485, 6373348972, 6278745758,
  6183220568, 6086744233, 5989251352, 5890782453, 5791311043, 5690799985, 5589275116, 5486676252, 5383038791, 5278288313,
  5172445991, 5065483004, 4957378498, 4848116532, 4737672798, 4626021783, 4513144551, 4399017427, 4283615869, 4166916105,
  4048885775, 3929520790, 3808765762, 3686588802, 3562956284, 3437832404, 3311178888, 3182955872, 3053119708, 2921624868,
  2788421901, 2653469234, 2516694863, 2378036832, 2237427933, 2094794440, 1950055427, 1803122193, 1653895851, 1502270450,
  1348114419, 1191286195, 1031622908, 868933950, 702995367, 533533351, 360212541, 182605309, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 418 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 288 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 78911493 79523210 1000000 tailC_130_1024 288 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 170964684954 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    170964684954 * 611717 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 418, (runPrimalTours 418 130 1024 60 (gsInitList180 418)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 418) (b := 130) (epsP := 1024) (s_sub_b := 288) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 78911493) (bp := 79523210) (p := 611717) (q := 1000000)
    (D := 1000000000) (A := 170964684954) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 418 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 246) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 418 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 246) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 418 172 44000 21 u130 = c172_out := by
  have ha0 : runPrimalTours 418 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 418 172 44000 21 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 418 172 44000 t u130) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 418 172 44000 14 7 u130).trans
        ((congrArg (runPrimalTours 418 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 418 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 418 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 125472433 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 418 W14_D_FIN W14_EPS_172 (runCone 418 w14OuterCone c172_out) = 125472433 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 125472433 D24 (420715 * 420715) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 418 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 418 418 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 418 418 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 418, (gsSchedUQ24_180 418 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 418 w14OuterStages = (runPrimalTours 418 172 W14_EPS_172 21 (runPrimalTours 418 130 W14_EPS_PRE 60 (gsInitList180 418))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 418 w14OuterStages = (runPrimalTours 418 172 44000 21 (runPrimalTours 418 130 1024 60 (gsInitList180 418))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 418 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 418) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 418) (le_refl 418)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 418) (le_refl 418)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 125472433 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 418 W14_D_FIN W14_EPS_172
            (runCone 418 w14OuterCone (gsSchedUQ24_180 418 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 418 W14_D_FIN W14_EPS_172 (runCone 418 w14OuterCone c172_out) := hmono_n
      _ = 125472433 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((125472433 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((420715 * 420715 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
