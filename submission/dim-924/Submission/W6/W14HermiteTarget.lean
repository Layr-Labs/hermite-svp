import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 924` Hermite Multiplier (`gamma = 36119877 / 10000 = 3611.987700`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 170x19 -> 171x7 -> 172x1` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `274878357` (`gamma_exact = 3611.987351 <= 3611.987700`).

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
def W14_GAMMA_NUM : Nat := 36119877
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 170 19 W14_EPS_172
  , .primal 171 7 W14_EPS_172
  , .primal 172 1 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨685, 172, W14_EPS_172⟩
  , ⟨514, 172, W14_EPS_172⟩
  , ⟨343, 172, W14_EPS_172⟩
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
[0, 2331394624, 4657737472, 6979028544, 9295267840, 11606455360, 13912591104, 16213675072, 18509707264, 20800687680,
  23086616320, 25367493184, 27643318272, 29914091584, 32179813120, 34440482880, 36696100864, 38946667072, 41192181504, 43432644160,
  45668055040, 47898414144, 50123721472, 52343977024, 54559180800, 56769332800, 58974433024, 61174481472, 63369478144, 65559423040,
  67744316160, 69924157504, 72098947072, 74268684864, 76433370880, 78593005120, 80747587584, 82897118272, 85041597184, 87181024320,
  89315399680, 91444723264, 93568995072, 95688215104, 97802383360, 99911499840, 102015564544, 104114577472, 106208538624, 108297448000,
  110381305600, 112460111424, 114533865472, 116602567744, 118666218240, 120724816960, 122778363904, 124826859072, 126870302464, 128908694080,
  130942033920, 132970321984, 134993558272, 137011742784, 139024875520, 141032956480, 143035985664, 145033963072, 147026888704, 149014762560,
  150997584640, 152975354944, 154948073472, 156915740224, 158878355200, 160835918400, 162788429824, 164735889472, 166678297344, 168615653440,
  170547957760, 172475210304, 174397411072, 176314560064, 178226657280, 180133702720, 182035696384, 183932638272, 185824528384, 187711366720,
  189593153280, 191469888064, 193341571072, 195208202304, 197069781760, 198926309440, 200777785344, 202624209472, 204465581824, 206301902400,
  208133171200, 209959388224, 211780553472, 213596666944, 215407728640, 217213738560, 219014696704, 220810603072, 222601457664, 224387260480,
  226168011520, 227943710784, 229714358272, 231479953984, 233240497920, 234995990080, 236746430464, 238491819072, 240232155904, 241967440960,
  243697674240, 245422855744, 247142985472, 248858063424, 250568089600, 252273064000, 253972986624, 255667857472, 257357676544, 259042443840,
  260722159360, 262396823104, 264066435072, 265730995264, 267390503680, 269044960320, 270694365184, 272338718272, 273978019584, 275612269120,
  277241466880, 278865612864, 280484707072, 282098749504, 283707740160, 285311679040, 286910566144, 288504401472, 290093185024, 291676916800,
  293255596800, 294829225024, 296397801472, 297961326144, 299519799040, 301073220160, 302621589504, 304164907072, 305703172864, 307236386880,
  308764549120, 310287659584, 311805718272, 313318725184, 314826680320, 316329583680, 317827435264, 319320235072, 320807983104, 322290679360,
  323768323840, 325240916544, 326708457472, 328170946624, 329628384000, 331080769600, 332528103424, 333970385472, 335407615744, 336839794240,
  338266920960, 339688995904, 341106019072, 342517990464, 343924910080, 345326777920, 346723593984, 348115358272, 349502070784, 350883731520,
  352260340480, 353631897664, 354998403072, 356359856704, 357716258560, 359067608640, 360413906944, 361755153472, 363091348224, 364422491200,
  365748582400, 367069621824, 368385609472, 369696545344, 371002429440, 372303261760, 373599042304, 374889771072, 376175448064, 377456073280,
  378731646720, 380002168384, 381267638272, 382528056384, 383783422720, 385033737280, 386279000064, 387519211072, 388754370304, 389984477760,
  391209533440, 392429537344, 393644489472, 394854389824, 396059238400, 397259035200, 398453780224, 399643473472, 400828114944, 402007704640,
  403182242560, 404351728704, 405516163072, 406675545664, 407829876480, 408979155520, 410123382784, 411262558272, 412396681984, 413525753920,
  414649774080, 415768742464, 416882659072, 417991523904, 419095336960, 420194098240, 421287807744, 422376465472, 423460071424, 424538625600,
  425612128000, 426680578624, 427743977472, 428802324544, 429855619840, 430903863360, 431947055104, 432985195072, 434018283264, 435046319680,
  436069304320, 437087237184, 438100118272, 439107947584, 440110725120, 441108450880, 442101124864, 443088747072, 444071317504, 445048836160,
  446021303040, 446988718144, 447951081472, 448908393024, 449860652800, 450807860800, 451750017024, 452687121472, 453619174144, 454546175040,
  455468124160, 456385021504, 457296867072, 458203660864, 459105402880, 460002093120, 460893731584, 461780318272, 462661853184, 463538336320,
  464409767680, 465276147264, 466137475072, 466993751104, 467844975360, 468691147840, 469532268544, 470368337472, 471199354624, 472025320000,
  472846233600, 473662095424, 474472905472, 475278663744, 476079370240, 476875024960, 477665627904, 478451179072, 479231678464, 480007126080,
  480777521920, 481542865984, 482303158272, 483058398784, 483808587520, 484553724480, 485293809664, 486028843072, 486758824704, 487483754560,
  488203632640, 488918458944, 489628233472, 490332956224, 491032627200, 491727246400, 492416813824, 493101329472, 493780793344, 494455205440,
  495124565760, 495788874304, 496448131072, 497102336064, 497751489280, 498395590720, 499034640384, 499668638272, 500297584384, 500921478720,
  501540321280, 502154112064, 502762851072, 503366538304, 503965173760, 504558757440, 505147289344, 505730769472, 506309197824, 506882574400,
  507450899200, 508014172224, 508572393472, 509125562944, 509673680640, 510216746560, 510754760704, 511287723072, 511815633664, 512338492480,
  512856299520, 513369054784, 513876758272, 514379409984, 514877009920, 515369558080, 515857054464, 516339499072, 516816891904, 517289232960,
  517756522240, 518218759744, 518675945472, 519128079424, 519575161600, 520017192000, 520454170624, 520886097472, 521312972544, 521734795840,
  522151567360, 522563287104, 522969955072, 523371571264, 523768135680, 524159648320, 524546109184, 524927518272, 525303875584, 525675181120,
  526041434880, 526402636864, 526758787072, 527109885504, 527455932160, 527796927040, 528132870144, 528463761472, 528789601024, 529110388800,
  529426124800, 529736809024, 530042441472, 530343022144, 530638551040, 530929028160, 531214453504, 531494827072, 531770148864, 532040418880,
  532305637120, 532565803584, 532820918272, 533070981184, 533315992320, 533555951680, 533790859264, 534020715072, 534245519104, 534465271360,
  534679971840, 534889620544, 535094217472, 535293762624, 535488256000, 535677697600, 535862087424, 536041425472, 536215711744, 536384946240,
  536549128960, 536708259904, 536862339072, 537011366464, 537155342080, 537294265920, 537428137984, 537556958272, 537680726784, 537799443520,
  537913108480, 538021721664, 538125283072, 538223792704, 538317250560, 538405656640, 538489010944, 538567313472, 538640564224, 538708763200,
  538771910400, 538830005824, 538883049472, 538931041344, 538973981440, 539011869760, 539044706304, 539072491072, 539095224064, 539112905280,
  539125534720, 539133112384, 539135638272, 539133112384, 539125534720, 539112905280, 539095224064, 539072491072, 539044706304, 539011869760,
  538973981440, 538931041344, 538883049472, 538830005824, 538771910400, 538708763200, 538640564224, 538567313472, 538489010944, 538405656640,
  538317250560, 538223792704, 538125283072, 538021721664, 537913108480, 537799443520, 537680726784, 537556958272, 537428137984, 537294265920,
  537155342080, 537011366464, 536862339072, 536708259904, 536549128960, 536384946240, 536215711744, 536041425472, 535862087424, 535677697600,
  535488256000, 535293762624, 535094217472, 534889620544, 534679971840, 534465271360, 534245519104, 534020715072, 533790859264, 533555951680,
  533315992320, 533070981184, 532820918272, 532565803584, 532305637120, 532040418880, 531770148864, 531494827072, 531214453504, 530929028160,
  530638551040, 530343022144, 530042441472, 529736809024, 529426124800, 529110388800, 528789601024, 528463761472, 528132870144, 527796927040,
  527455932160, 527109885504, 526758787072, 526402636864, 526041434880, 525675181120, 525303875584, 524927518272, 524546109184, 524159648320,
  523768135680, 523371571264, 522969955072, 522563287104, 522151567360, 521734795840, 521312972544, 520886097472, 520454170624, 520017192000,
  519575161600, 519128079424, 518675945472, 518218759744, 517756522240, 517289232960, 516816891904, 516339499072, 515857054464, 515369558080,
  514877009920, 514379409984, 513876758272, 513369054784, 512856299520, 512338492480, 511815633664, 511287723072, 510754760704, 510216746560,
  509673680640, 509125562944, 508572393472, 508014172224, 507450899200, 506882574400, 506309197824, 505730769472, 505147289344, 504558757440,
  503965173760, 503366538304, 502762851072, 502154112064, 501540321280, 500921478720, 500297584384, 499668638272, 499034640384, 498395590720,
  497751489280, 497102336064, 496448131072, 495788874304, 495124565760, 494455205440, 493780793344, 493101329472, 492416813824, 491727246400,
  491032627200, 490332956224, 489628233472, 488918458944, 488203632640, 487483754560, 486758824704, 486028843072, 485293809664, 484553724480,
  483808587520, 483058398784, 482303158272, 481542865984, 480777521920, 480007126080, 479231678464, 478451179072, 477665627904, 476875024960,
  476079370240, 475278663744, 474472905472, 473662095424, 472846233600, 472025320000, 471199354624, 470368337472, 469532268544, 468691147840,
  467844975360, 466993751104, 466137475072, 465276147264, 464409767680, 463538336320, 462661853184, 461780318272, 460893731584, 460002093120,
  459105402880, 458203660864, 457296867072, 456385021504, 455468124160, 454546175040, 453619174144, 452687121472, 451750017024, 450807860800,
  449860652800, 448908393024, 447951081472, 446988718144, 446021303040, 445048836160, 444071317504, 443088747072, 442101124864, 441108450880,
  440110725120, 439107947584, 438100118272, 437087237184, 436069304320, 435046319680, 434018283264, 432985195072, 431947055104, 430903863360,
  429855619840, 428802324544, 427743977472, 426680578624, 425612128000, 424538625600, 423460071424, 422376465472, 421287807744, 420194098240,
  419095336960, 417991523904, 416882659072, 415768742464, 414649774080, 413525753920, 412396681984, 411262558272, 410123382784, 408979155520,
  407829876480, 406675545664, 405516163072, 404351728704, 403182242560, 402007704640, 400828114944, 399643473472, 398453780224, 397259035200,
  396059238400, 394854389824, 393644489472, 392429537344, 391209533440, 389984477760, 388754370304, 387519211072, 386279000064, 385033737280,
  383783422720, 382528056384, 381267638272, 380002168384, 378731646720, 377456073280, 376175448064, 374889771072, 373599042304, 372303261760,
  371002429440, 369696545344, 368385609472, 367069621824, 365748582400, 364422491200, 363091348224, 361755153472, 360413906944, 359067608640,
  357716258560, 356359856704, 354998403072, 353631897664, 352260340480, 350883731520, 349502070784, 348115358272, 346723593984, 345326777920,
  343924910080, 342517990464, 341106019072, 339688995904, 338266920960, 336839794240, 335407615744, 333970385472, 332528103424, 331080769600,
  329628384000, 328170946624, 326708457472, 325240916544, 323768323840, 322290679360, 320807983104, 319320235072, 317827435264, 316329583680,
  314826680320, 313318725184, 311805718272, 310287659584, 308764549120, 307236386880, 305703172864, 304164907072, 302621589504, 301073220160,
  299519799040, 297961326144, 296397801472, 294829225024, 293255596800, 291676916800, 290093185024, 288504401472, 286910566144, 285311679040,
  283707740160, 282098749504, 280484707072, 278865612864, 277241466880, 275612269120, 273978019584, 272338718272, 270694365184, 269044960320,
  267390503680, 265730995264, 264066435072, 262396823104, 260722159360, 259042443840, 257357676544, 255667857472, 253972986624, 252273064000,
  250568089600, 248858063424, 247142985472, 245422855744, 243697674240, 241967440960, 240232155904, 238491819072, 236746430464, 234995990080,
  233240497920, 231479953984, 229714358272, 227943710784, 226168011520, 224387260480, 222601457664, 220810603072, 219014696704, 217213738560,
  215407728640, 213596666944, 211780553472, 209959388224, 208133171200, 206301902400, 204465581824, 202624209472, 200777785344, 198926309440,
  197069781760, 195208202304, 193341571072, 191469888064, 189593153280, 187711366720, 185824528384, 183932638272, 182035696384, 180133702720,
  178226657280, 176314560064, 174397411072, 172475210304, 170547957760, 168615653440, 166678297344, 164735889472, 162788429824, 160835918400,
  158878355200, 156915740224, 154948073472, 152975354944, 150997584640, 149014762560, 147026888704, 145033963072, 143035985664, 141032956480,
  139024875520, 137011742784, 134993558272, 132970321984, 130942033920, 128908694080, 126870302464, 124826859072, 122778363904, 120724816960,
  118666218240, 116602567744, 114533865472, 112460111424, 110381305600, 108297448000, 106208538624, 104114577472, 102015564544, 99911499840,
  97802383360, 95688215104, 93568995072, 91444723264, 89315399680, 87181024320, 85041597184, 82897118272, 80747587584, 78593005120,
  76433370880, 74268684864, 72098947072, 69924157504, 67744316160, 65559423040, 63369478144, 61174481472, 58974433024, 56769332800,
  54559180800, 52343977024, 50123721472, 47898414144, 45668055040, 43432644160, 41192181504, 38946667072, 36696100864, 34440482880,
  32179813120, 29914091584, 27643318272, 25367493184, 23086616320, 20800687680, 18509707264, 16213675072, 13912591104, 11606455360,
  9295267840, 6979028544, 4657737472, 2331394624, 0]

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
[0, 332669084, 664618663, 995848736, 1326359304, 1656150366, 1985221923, 2313573974, 2641206520, 2968119560,
  3294313095, 3619787124, 3944541648, 4268576666, 4591892179, 4914488186, 5236364688, 5557521684, 5877959175, 6197677160,
  6516675640, 6834954614, 7152514083, 7469354047, 7785474505, 8100875458, 8415556905, 8729518847, 9042761284, 9355284215,
  9667087641, 9978171562, 10288535978, 10598180888, 10907106293, 11215312193, 11522798588, 11829565478, 12135612863, 12440940743,
  12745549118, 13049437988, 13352607353, 13655057214, 13956787570, 14257798421, 14558089768, 14857661610, 15156513947, 15454646780,
  15752060108, 16048753932, 16344728251, 16639983066, 16934518377, 17228334183, 17521430485, 17813807283, 18105464577, 18396402367,
  18686620652, 18976119433, 19264898710, 19552958483, 19840298752, 20126919517, 20412820778, 20698002535, 20982464788, 21266207537,
  21549230782, 21831534522, 22113118758, 22393983490, 22674128718, 22953554442, 23232260662, 23510247377, 23787514588, 24064062295,
  24339890497, 24614999195, 24889388389, 25163058078, 25436008262, 25708238942, 25979750117, 26250541787, 26520613952, 26789966612,
  27058599767, 27326513417, 27593707562, 27860182202, 28125937336, 28390972965, 28655289088, 28918885706, 29181762818, 29443920424,
  29705358524, 29966077118, 30226076206, 30485355788, 30743915863, 31001756432, 31258877494, 31515279050, 31770961099, 32025923641,
  32280166676, 32533690204, 32786494225, 33038578739, 33289943746, 33540589246, 33790515238, 34039721723, 34288208701, 34535976171,
  34783024134, 35029352589, 35274961537, 35519850977, 35764020910, 36007471335, 36250202253, 36492213663, 36733505566, 36974077961,
  37213930849, 37453064230, 37691478103, 37929172469, 38166147328, 38402402680, 38637938526, 38872754865, 39106851698, 39340229024,
  39572886844, 39804825158, 40036043966, 40266543269, 40496323066, 40725383358, 40953724145, 41181345427, 41408247205, 41634429478,
  41859892247, 42084635513, 42308659275, 42531963534, 42754548290, 42976413543, 43197559294, 43417985543, 43637692290, 43856679535,
  44074947279, 44292495521, 44509324262, 44725433503, 44940823243, 45155493483, 45369444223, 45582675463, 45795187203, 46006979444,
  46218052185, 46428405427, 46638039170, 46846953413, 47055148157, 47262623402, 47469379148, 47675415395, 47880732143, 48085329392,
  48289207141, 48492365391, 48694804142, 48896523393, 49097523144, 49297803395, 49497364146, 49696205397, 49894327147, 50091729396,
  50288412144, 50484375390, 50679619134, 50874143376, 51067948115, 51261033351, 51453399083, 51645045311, 51835972034, 52026179252,
  52215666965, 52404435172, 52592483872, 52779813065, 52966422750, 53152312927, 53337483595, 53521934754, 53705666403, 53888678542,
  54070971170, 54252544287, 54433397892, 54613531984, 54792946563, 54971641628, 55149617179, 55326873215, 55503409736, 55679226742,
  55854324232, 56028702205, 56202360662, 56375299602, 56547519024, 56719018928, 56889799314, 57059860182, 57229201532, 57397823363,
  57565725675, 57732908469, 57899371744, 58065115500, 58230139737, 58394444455, 58558029655, 58720895337, 58883041501, 59044468147,
  59205175276, 59365162888, 59524430983, 59682979562, 59840808626, 59997918175, 60154308210, 60309978732, 60464929742, 60619161240,
  60772673227, 60925465705, 61077538674, 61228892136, 61379526091, 61529440541, 61678635487, 61827110930, 61974866872, 62121903314,
  62268220257, 62413817703, 62558695653, 62702854109, 62846293072, 62989012544, 63131012526, 63272293020, 63412854028, 63552695551,
  63691817590, 63830220147, 63967903224, 64104866822, 64241110942, 64376635586, 64511440755, 64645526450, 64778892672, 64911539423,
  65043466703, 65174674513, 65305162854, 65434931726, 65563981129, 65692311064, 65819921531, 65946812530, 66072984060, 66198436121,
  66323168712, 66447181833, 66570475483, 66693049660, 66814904363, 66936039591, 67056455342, 67176151615, 67295128408, 67413385718,
  67530923544, 67647741883, 67763840732, 67879220090, 67993879953, 68107820319, 68221041185, 68333542547, 68445324403, 68556386750,
  68666729585, 68776352904, 68885256705, 68993440983, 69100905736, 69207650961, 69313676654, 69418982811, 69523569430, 69627436507,
  69730584040, 69833012025, 69934720459, 70035709339, 70135978662, 70235528425, 70334358626, 70432469262, 70529860331, 70626531830,
  70722483757, 70817716111, 70912228889, 71006022090, 71099095713, 71191449756, 71283084218, 71373999099, 71464194398, 71553670114,
  71642426248, 71730462800, 71817779770, 71904377158, 71990254966, 72075413195, 72159851846, 72243570921, 72326570422, 72408850351,
  72490410711, 72571251504, 72651372734, 72730774404, 72809456518, 72887419080, 72964662094, 73041185564, 73116989495, 73192073893,
  73266438762, 73340084108, 73413009937, 73485216255, 73556703068, 73627470383, 73697518206, 73766846545, 73835455406, 73903344797,
  73970514725, 74036965198, 74102696223, 74167707808, 74231999961, 74295572691, 74358426005, 74420559911, 74481974417, 74542669532,
  74602645263, 74661901619, 74720438607, 74778256235, 74835354511, 74891733442, 74947393035, 75002333297, 75056554235, 75110055855,
  75162838162, 75214901162, 75266244860, 75316869261, 75366774368, 75415960184, 75464426712, 75512173953, 75559201908, 75605510577,
  75651099959, 75695970052, 75740120853, 75783552358, 75826264560, 75868257453, 75909531028, 75950085274, 75989920180, 76029035732,
  76067431914, 76105108711, 76142066105, 76178304077, 76213822608, 76248621677, 76282701264, 76316061347, 76348701904, 76380622913,
  76411824352, 76442306198, 76472068429, 76501111022, 76529433956, 76557037208, 76583920757, 76610084581, 76635528660, 76660252974,
  76684257504, 76707542231, 76730107138, 76751952207, 76773077422, 76793482769, 76813168233, 76832133801, 76850379462, 76867905204,
  76884711019, 76900796898, 76916162834, 76930808821, 76944734855, 76957940932, 76970427052, 76982193213, 76993239417, 77003565667,
  77013171966, 77022058320, 77030224736, 77037671223, 77044397791, 77050404452, 77055691219, 77060258106, 77064105130, 77067232308,
  77069639660, 77071327206, 77072294967, 77072542968, 77072071232, 77070879786, 77068968656, 77066337871, 77062987460, 77058917454,
  77054127884, 77048618783, 77042390185, 77035442124, 77027774635, 77019387755, 77010281520, 77000455968, 76989911136, 76978647064,
  76966663790, 76953961354, 76940539796, 76926399155, 76911539471, 76895960784, 76879663134, 76862646561, 76844911104, 76826456801,
  76807283692, 76787391814, 76766781204, 76745451898, 76723403932, 76700637340, 76677152154, 76652948406, 76628026126, 76602385343,
  76576026083, 76548948370, 76521152227, 76492637674, 76463404729, 76433453407, 76402783720, 76371395677, 76339289284, 76306464544,
  76272921456, 76238660015, 76203680212, 76167982033, 76131565461, 76094430473, 76056577041, 76018005133, 75978714709, 75938705725,
  75897978129, 75856531864, 75814366865, 75771483060, 75727880369, 75683558704, 75638517967, 75592758052, 75546278844, 75499080216,
  75451162031, 75402524139, 75353166380, 75303088579, 75252290547, 75200772080, 75148532958, 75095572943, 75041891814, 74987489369,
  74932365424, 74876519811, 74819952376, 74762662984, 74704651518, 74645917873, 74586461958, 74526283697, 74465383027, 74403759901,
  74341414283, 74278346150, 74214555493, 74150042314, 74084806627, 74018848456, 73952167838, 73884764819, 73816639456, 73747791816,
  73678221974, 73607930015, 73536916033, 73465180130, 73392722416, 73319543009, 73245642033, 73171019620, 73095675908, 73019611042,
  72942825172, 72865318455, 72787091051, 72708143126, 72628474850, 72548086397, 72466977946, 72385149677, 72302601781, 72219334459,
  72135347915, 72050642354, 71965217981, 71879075002, 71792213623, 71704634050, 71616336489, 71527321149, 71437588237, 71347137960,
  71255970522, 71164086123, 71071484961, 70978167230, 70884133122, 70789382824, 70693916520, 70597734387, 70500836599, 70403223324,
  70304894723, 70205850954, 70106092166, 70005618505, 69904430110, 69802527112, 69699909634, 69596577789, 69492531682, 69387771407,
  69282297050, 69176108685, 69069206375, 68961590171, 68853260113, 68744216229, 68634458533, 68523987026, 68412801696, 68300902517,
  68188289447, 68074962427, 67960921384, 67846166226, 67730696844, 67614513111, 67497614881, 67380001989, 67261674248, 67142631451,
  67022873369, 66902399750, 66781210319, 66659304776, 66536682795, 66413344025, 66289288085, 66164514567, 66039023034, 65912813017,
  65785884017, 65658235499, 65529866894, 65400777596, 65270966960, 65140434302, 65009178894, 64877199966, 64744496700, 64611068232,
  64476913644, 64342031965, 64206422167, 64070083160, 63933013791, 63795212837, 63656679003, 63517410914, 63377407110, 63236666041,
  63095186055, 62952965391, 62810002168, 62666294368, 62521839823, 62376636188, 62230680908, 62083976107, 61936523952, 61788326491,
  61639385610, 61489703242, 61339281284, 61188122314, 61036227550, 60883598819, 60730237910, 60576146575, 60421326529, 60265779449,
  60109506975, 59952510710, 59794792174, 59636352895, 59477194363, 59317318030, 59156725311, 58995417583, 58833396137, 58670662273,
  58507217255, 58343062306, 58178198612, 58012627270, 57846349388, 57679366035, 57511678241, 57343286997, 57174193252, 57004397918,
  56833901865, 56662705869, 56490810720, 56318217167, 56144925917, 55970937636, 55796252947, 55620873108, 55444799892, 55268033663,
  55090574858, 54912423752, 54733580578, 54554045641, 54373819082, 54192900996, 54011292163, 53828992579, 53646002192, 53462320903,
  53277948562, 53092884972, 52907129886, 52720683136, 52533544372, 52345713191, 52157189136, 51967971835, 51778060723, 51587455177,
  51396154662, 51204158441, 51011466160, 50818077107, 50623990359, 50429204931, 50233719773, 50037533771, 49840645904, 49643054923,
  49444759508, 49245758268, 49046049739, 48845632556, 48644505103, 48442665684, 48240112524, 48036844027, 47832858386, 47628153306,
  47422726820, 47216576772, 47009700739, 46802096515, 46593761447, 46384693176, 46174888789, 45964345558, 45753060554, 45541030712,
  45328252866, 45114723690, 44900439685, 44685397236, 44469592573, 44253021766, 44035680733, 43817565176, 43598670798, 43378992909,
  43158526611, 42937266785, 42715208077, 42492344880, 42268671325, 42044181252, 41818868199, 41592725375, 41365745722, 41137921684,
  40909245287, 40679708102, 40449301201, 40218015103, 39985839721, 39752764285, 39518777298, 39283866342, 39048018011, 38811217754,
  38573449674, 38334696285, 38094938146, 37854153413, 37612317175, 37369399736, 37126006648, 36882145835, 36637803916, 36392961908,
  36147627752, 35901798567, 35655565049, 35408752898, 35161442399, 34913630540, 34665314269, 34416490491, 34167156067, 33917307816,
  33666942511, 33416050977, 33164635802, 32912693618, 32660221007, 32407214502, 32153670584, 31899579490, 31644943793, 31389759812,
  31134023821, 30877732012, 30620874063, 30363452533, 30105463458, 29846902782, 29587766397, 29328050128, 29067749731, 28806860891,
  28545372293, 28283286410, 28020598704, 27757304556, 27493399267, 27228878054, 26963823824, 26698304956, 26432140110, 26165338899,
  25897881044, 25629761045, 25360988689, 25091542888, 24821417848, 24550702686, 24279296210, 24007192239, 23734384497, 23460866547,
  23186631833, 22911673677, 22636002377, 22359593771, 22082440737, 21804535958, 21525889990, 21246477153, 20966289656, 20685338208,
  20403595871, 20121111838, 19837839250, 19553749851, 19268834636, 18983084328, 18696489429, 18409061050, 18120768280, 17831600838,
  17541548182, 17250599433, 16958765901, 16666013573, 16372330593, 16077704772, 15782157852, 15485660682, 15188147880, 14889659995,
  14590170553, 14289642440, 13988101515, 13685487618, 13381836174, 13077072786, 12771218656, 12464244992, 12156130971, 11846860684,
  11536409857, 11224753012, 10911871253, 10597740945, 10282337588, 9965637458, 9647608244, 9328245910, 9007495125, 8685324060,
  8361699157, 8036584682, 7709942440, 7381732651, 7051911761, 6720434343, 6387251060, 6052320464, 5715570693, 5376939947,
  5036361198, 4693760925, 4349058438, 4002165311, 3652982983, 3301405894, 2947302949, 2590533184, 2230934495, 1868317297,
  1502459070, 1133088153, 759872767, 382392446, 0]

private def eVec130 : List Nat :=
[0, 4241172, 8478014, 12710481, 16938528, 21162110, 25381180, 29595694, 33805607, 38010874,
  42211449, 46407288, 50598347, 54784581, 58965944, 63142394, 67313885, 71480374, 75641816, 79798167,
  83949384, 88095422, 92236239, 96371790, 100502032, 104626922, 108746417, 112860473, 116969047, 121072097,
  125169579, 129261451, 133347671, 137428195, 141502983, 145571990, 149635176, 153692497, 157743913, 161789382,
  165828861, 169862309, 173889685, 177910947, 181926054, 185934965, 189937639, 193934035, 197924112, 201907830,
  205885148, 209856025, 213820422, 217778298, 221729612, 225674326, 229612399, 233543791, 237468463, 241386376,
  245297489, 249201764, 253099162, 256989643, 260873169, 264749701, 268619200, 272481628, 276336946, 280185116,
  284026100, 287859860, 291686358, 295505556, 299317417, 303121902, 306918975, 310708598, 314490735, 318265347,
  322032398, 325791852, 329543672, 333287821, 337024262, 340752960, 344473878, 348186981, 351892232, 355589596,
  359279036, 362960518, 366634007, 370299466, 373956861, 377606157, 381247318, 384880311, 388505101, 392121653,
  395729932, 399329905, 402921538, 406504797, 410079647, 413646055, 417203988, 420753413, 424294295, 427826602,
  431350301, 434865360, 438371744, 441869422, 445358361, 448838530, 452309895, 455772424, 459226087, 462670850,
  466106683, 469533554, 472951431, 476360284, 479760081, 483150791, 486532383, 489904828, 493268094, 496622150,
  499966967, 503302515, 506628763, 509945682, 513253242, 516551413, 519840167, 523119473, 526389303, 529649627,
  532900418, 536141645, 539373281, 542595298, 545807666, 549010357, 552203345, 555386600, 558560095, 561723803,
  564877697, 568021748, 571155930, 574280215, 577394578, 580498990, 583593427, 586677860, 589752265, 592816614,
  595870882, 598915043, 601949072, 604972942, 607986629, 610990106, 613983350, 616966335, 619939036, 622901428,
  625853488, 628795190, 631726510, 634647425, 637557911, 640457943, 643347497, 646226552, 649095082, 651953065,
  654800478, 657637298, 660463503, 663279068, 666083973, 668878195, 671661711, 674434500, 677196540, 679947808,
  682688284, 685417946, 688136773, 690844743, 693541836, 696228031, 698903307, 701567644, 704221020, 706863417,
  709494814, 712115190, 714724527, 717322804, 719910003, 722486103, 725051086, 727604932, 730147624, 732679141,
  735199465, 737708578, 740206463, 742693099, 745168470, 747632558, 750085346, 752526814, 754956947, 757375727,
  759783137, 762179160, 764563779, 766936978, 769298740, 771649049, 773987889, 776315243, 778631097, 780935433,
  783228237, 785509494, 787779187, 790037302, 792283825, 794518739, 796742031, 798953687, 801153690, 803342029,
  805518688, 807683654, 809836912, 811978450, 814108254, 816226311, 818332607, 820427130, 822509867, 824580805,
  826639931, 828687234, 830722701, 832746320, 834758079, 836757967, 838745971, 840722081, 842686285, 844638572,
  846578931, 848507351, 850423821, 852328331, 854220871, 856101430, 857969999, 859826567, 861671124, 863503661,
  865324169, 867132638, 868929058, 870713422, 872485720, 874245943, 875994083, 877730132, 879454080, 881165920,
  882865645, 884553246, 886228715, 887892045, 889543229, 891182260, 892809129, 894423832, 896026360, 897616707,
  899194866, 900760832, 902314598, 903856159, 905385507, 906902638, 908407546, 909900225, 911380670, 912848877,
  914304840, 915748554, 917180014, 918599217, 920006157, 921400831, 922783234, 924153363, 925511213, 926856781,
  928190064, 929511058, 930819760, 932116167, 933400276, 934672084, 935931589, 937178788, 938413679, 939636259,
  940846528, 942044482, 943230121, 944403442, 945564444, 946713127, 947849488, 948973527, 950085243, 951184636,
  952271704, 953346447, 954408866, 955458960, 956496729, 957522174, 958535294, 959536091, 960524564, 961500715,
  962464545, 963416054, 964355244, 965282116, 966196672, 967098914, 967988843, 968866461, 969731770, 970584773,
  971425472, 972253870, 973069968, 973873771, 974665280, 975444500, 976211432, 976966082, 977708451, 978438545,
  979156366, 979861918, 980555207, 981236235, 981905008, 982561530, 983205805, 983837839, 984457636, 985065201,
  985660540, 986243658, 986814560, 987373252, 987919740, 988454030, 988976128, 989486040, 989983771, 990469330,
  990942722, 991403954, 991853033, 992289966, 992714760, 993127422, 993527960, 993916381, 994292693, 994656904,
  995009021, 995349053, 995677008, 995992893, 996296719, 996588492, 996868222, 997135918, 997391589, 997635243,
  997866890, 998086540, 998294201, 998489883, 998673597, 998845351, 999005156, 999153022, 999288959, 999412977,
  999525087, 999625300, 999713626, 999790075, 999854660, 999907391, 999948279, 999977335, 999994572, 1000000000,
  999993632, 999975478, 999945552, 999903866, 999850431, 999785259, 999708365, 999619759, 999519456, 999407467,
  999283806, 999148486, 999001520, 998842923, 998672706, 998490885, 998297472, 998092482, 997875929, 997647827,
  997408191, 997157035, 996894373, 996620220, 996334592, 996037502, 995728967, 995409002, 995077621, 994734841,
  994380677, 994015145, 993638260, 993250039, 992850498, 992439653, 992017521, 991584117, 991139459, 990683564,
  990216447, 989738127, 989248620, 988747944, 988236116, 987713153, 987179073, 986633894, 986077633, 985510308,
  984931938, 984342541, 983742134, 983130737, 982508367, 981875044, 981230786, 980575612, 979909540, 979232590,
  978544781, 977846133, 977136664, 976416394, 975685342, 974943529, 974190974, 973427696, 972653716, 971869054,
  971073731, 970267765, 969451178, 968623989, 967786221, 966937892, 966079025, 965209639, 964329755, 963439395,
  962538580, 961627330, 960705667, 959773613, 958831188, 957878415, 956915314, 955941908, 954958218, 953964266,
  952960073, 951945663, 950921056, 949886275, 948841343, 947786280, 946721111, 945645857, 944560540, 943465184,
  942359810, 941244442, 940119102, 938983812, 937838597, 936683479, 935518480, 934343625, 933158935, 931964435,
  930760146, 929546094, 928322301, 927088790, 925845585, 924592709, 923330186, 922058040, 920776295, 919484974,
  918184101, 916873702, 915553800, 914224420, 912885589, 911537329, 910179668, 908812630, 907436241, 906050527,
  904655514, 903251228, 901837695, 900414941, 898982994, 897541880, 896091626, 894632258, 893163804, 891686291,
  890199746, 888704197, 887199671, 885686196, 884163800, 882632511, 881092356, 879543364, 877985562, 876418980,
  874843644, 873259585, 871666830, 870065408, 868455347, 866836676, 865209425, 863573621, 861929294, 860276473,
  858615187, 856945464, 855267335, 853580828, 851885972, 850182797, 848471333, 846751608, 845023651, 843287494,
  841543164, 839790691, 838030106, 836261437, 834484714, 832699967, 830907225, 829106518, 827297877, 825481329,
  823656906, 821824636, 819984550, 818136678, 816281048, 814417692, 812546638, 810667916, 808781556, 806887588,
  804986042, 803076946, 801160332, 799236229, 797304665, 795365672, 793419278, 791465514, 789504409, 787535992,
  785560294, 783577343, 781587170, 779589803, 777585272, 775573608, 773554838, 771528993, 769496102, 767456195,
  765409300, 763355446, 761294664, 759226982, 757152430, 755071036, 752982830, 750887840, 748786096, 746677627,
  744562461, 742440627, 740312155, 738177072, 736035408, 733887191, 731732450, 729571214, 727403510, 725229367,
  723048815, 720861880, 718668592, 716468978, 714263066, 712050886, 709832464, 707607830, 705377009, 703140032,
  700896925, 698647716, 696392433, 694131103, 691863754, 689590413, 687311108, 685025885, 682734789, 680437866,
  678135159, 675826714, 673512576, 671192786, 668867390, 666536430, 664199949, 661857990, 659510594, 657157803,
  654799660, 652436205, 650067478, 647693521, 645314374, 642930077, 640540669, 638146189, 635746677, 633342172,
  630932711, 628518333, 626099076, 623674977, 621246073, 618812402, 616374000, 613930904, 611483149, 609030771,
  606573807, 604112290, 601646258, 599175743, 596700780, 594221405, 591737650, 589249549, 586757136, 584260444,
  581759506, 579254355, 576745022, 574231541, 571713942, 569192259, 566666521, 564136761, 561603009, 559065296,
  556523652, 553978108, 551428694, 548875439, 546318373, 543757525, 541192925, 538624601, 536052582, 533476896,
  530897572, 528314637, 525728120, 523138047, 520544446, 517947345, 515346770, 512742748, 510135306, 507524469,
  504910265, 502292718, 499671854, 497047700, 494420280, 491789619, 489155743, 486518676, 483878443, 481235068,
  478588575, 475938988, 473286331, 470630628, 467971902, 465310176, 462645473, 459977817, 457307230, 454633734,
  451957352, 449278106, 446596018, 443911111, 441223405, 438532922, 435839684, 433143712, 430445026, 427743648,
  425039598, 422332898, 419623567, 416911625, 414197093, 411479990, 408760337, 406038153, 403313457, 400586269,
  397856608, 395124493, 392389942, 389652976, 386913611, 384171867, 381427762, 378681314, 375932541, 373181460,
  370428091, 367672450, 364914555, 362154423, 359392071, 356627517, 353862963, 351098409, 348333855, 345569301,
  342804747, 340040193, 337275639, 334511085, 331746531, 328981977, 326217423, 323452869, 320688315, 317923761,
  315159207, 312394653, 309630099, 306865545, 304100991, 301336437, 298571883, 295807329, 293042775, 290278221,
  287513667, 284749113, 281984559, 279220005, 276455451, 273690897, 270926343, 268161789, 265397235, 262632681,
  259868127, 257103573, 254339019, 251574465, 248809911, 246045357, 243280803, 240516249, 237751695, 234987141,
  232222587, 229458033, 226693479, 223928925, 221164371, 218399817, 215635263, 212870709, 210106155, 207341601,
  204577047, 201812493, 199047939, 196283385, 193518831, 190754277, 187989723, 185225169, 182460615, 179696061,
  176931507, 174166953, 171402399, 168637845, 165873291, 163108737, 160344183, 157579629, 154815075, 152050521,
  149285967, 146521413, 143756859, 140992305, 138227750, 135463195, 132698640, 129934085, 127169530, 124404975,
  121640420, 118875865, 116111310, 113346755, 110582200, 107817645, 105053090, 102288535, 99523980, 96759425,
  93994870, 91230315, 88465760, 85701205, 82936650, 80172095, 77407540, 74642985, 71878430, 69113875,
  66349320, 63584765, 60820210, 58055655, 55291100, 52526545, 49761990, 46997435, 44232880, 41468325,
  38703770, 35939215, 33174660, 30410105, 27645550, 24880995, 22116440, 19351885, 16587330, 13822775,
  11058220, 8293665, 5529110, 2764555, 0]

private def u130 : List Nat :=
[0, 332669085, 664618664, 995848737, 1326359305, 1656150367, 1985221924, 2313573975, 2641206521, 2968119561,
  3294313096, 3619787125, 3944541649, 4268576667, 4591892181, 4914488188, 5236364690, 5557521686, 5877959177, 6197677162,
  6516675642, 6834954616, 7152514085, 7469354049, 7785474507, 8100875460, 8415556907, 8729518849, 9042761286, 9355284218,
  9667087644, 9978171565, 10288535981, 10598180891, 10907106296, 11215312196, 11522798591, 11829565481, 12135612866, 12440940746,
  12745549121, 13049437991, 13352607356, 13655057218, 13956787574, 14257798425, 14558089772, 14857661614, 15156513951, 15454646784,
  15752060112, 16048753936, 16344728255, 16639983070, 16934518381, 17228334187, 17521430489, 17813807287, 18105464582, 18396402372,
  18686620657, 18976119438, 19264898715, 19552958488, 19840298757, 20126919522, 20412820783, 20698002540, 20982464793, 21266207542,
  21549230787, 21831534527, 22113118763, 22393983496, 22674128724, 22953554448, 23232260668, 23510247383, 23787514594, 24064062301,
  24339890503, 24614999201, 24889388395, 25163058084, 25436008268, 25708238948, 25979750123, 26250541793, 26520613958, 26789966619,
  27058599774, 27326513424, 27593707569, 27860182209, 28125937343, 28390972972, 28655289095, 28918885713, 29181762825, 29443920431,
  29705358531, 29966077125, 30226076213, 30485355795, 30743915870, 31001756440, 31258877502, 31515279058, 31770961107, 32025923649,
  32280166684, 32533690212, 32786494233, 33038578747, 33289943754, 33540589254, 33790515246, 34039721731, 34288208709, 34535976179,
  34783024142, 35029352597, 35274961546, 35519850986, 35764020919, 36007471344, 36250202262, 36492213672, 36733505575, 36974077970,
  37213930858, 37453064239, 37691478112, 37929172478, 38166147337, 38402402689, 38637938535, 38872754874, 39106851707, 39340229034,
  39572886854, 39804825168, 40036043976, 40266543279, 40496323076, 40725383368, 40953724155, 41181345437, 41408247215, 41634429488,
  41859892257, 42084635523, 42308659285, 42531963544, 42754548300, 42976413553, 43197559304, 43417985553, 43637692301, 43856679546,
  44074947290, 44292495532, 44509324273, 44725433514, 44940823254, 45155493494, 45369444234, 45582675474, 45795187214, 46006979455,
  46218052196, 46428405438, 46638039181, 46846953424, 47055148168, 47262623413, 47469379159, 47675415406, 47880732155, 48085329404,
  48289207153, 48492365403, 48694804154, 48896523405, 49097523156, 49297803407, 49497364158, 49696205409, 49894327159, 50091729408,
  50288412156, 50484375402, 50679619146, 50874143388, 51067948127, 51261033363, 51453399095, 51645045323, 51835972046, 52026179265,
  52215666978, 52404435185, 52592483885, 52779813078, 52966422763, 53152312940, 53337483608, 53521934767, 53705666416, 53888678555,
  54070971183, 54252544300, 54433397905, 54613531997, 54792946576, 54971641641, 55149617192, 55326873228, 55503409749, 55679226755,
  55854324245, 56028702218, 56202360675, 56375299616, 56547519038, 56719018942, 56889799328, 57059860196, 57229201546, 57397823377,
  57565725689, 57732908483, 57899371758, 58065115514, 58230139751, 58394444469, 58558029669, 58720895351, 58883041515, 59044468161,
  59205175290, 59365162902, 59524430997, 59682979576, 59840808640, 59997918189, 60154308224, 60309978746, 60464929756, 60619161255,
  60772673242, 60925465720, 61077538689, 61228892151, 61379526106, 61529440556, 61678635502, 61827110945, 61974866887, 62121903329,
  62268220272, 62413817718, 62558695668, 62702854124, 62846293087, 62989012559, 63131012541, 63272293035, 63412854043, 63552695566,
  63691817605, 63830220162, 63967903239, 64104866837, 64241110957, 64376635601, 64511440770, 64645526465, 64778892687, 64911539438,
  65043466719, 65174674529, 65305162870, 65434931742, 65563981145, 65692311080, 65819921547, 65946812546, 66072984076, 66198436137,
  66323168728, 66447181849, 66570475499, 66693049676, 66814904379, 66936039607, 67056455358, 67176151631, 67295128424, 67413385734,
  67530923560, 67647741899, 67763840748, 67879220106, 67993879969, 68107820335, 68221041201, 68333542563, 68445324419, 68556386766,
  68666729601, 68776352920, 68885256721, 68993440999, 69100905752, 69207650977, 69313676670, 69418982827, 69523569446, 69627436523,
  69730584056, 69833012042, 69934720476, 70035709356, 70135978679, 70235528442, 70334358643, 70432469279, 70529860348, 70626531847,
  70722483774, 70817716128, 70912228906, 71006022107, 71099095730, 71191449773, 71283084235, 71373999116, 71464194415, 71553670131,
  71642426265, 71730462817, 71817779787, 71904377175, 71990254983, 72075413212, 72159851863, 72243570938, 72326570439, 72408850368,
  72490410728, 72571251521, 72651372751, 72730774421, 72809456535, 72887419097, 72964662111, 73041185581, 73116989512, 73192073910,
  73266438779, 73340084125, 73413009954, 73485216272, 73556703085, 73627470400, 73697518223, 73766846562, 73835455423, 73903344814,
  73970514742, 74036965215, 74102696240, 74167707825, 74231999978, 74295572708, 74358426022, 74420559928, 74481974434, 74542669549,
  74602645280, 74661901636, 74720438624, 74778256252, 74835354528, 74891733459, 74947393052, 75002333314, 75056554252, 75110055872,
  75162838179, 75214901179, 75266244877, 75316869278, 75366774385, 75415960201, 75464426729, 75512173970, 75559201925, 75605510594,
  75651099976, 75695970069, 75740120870, 75783552375, 75826264577, 75868257470, 75909531045, 75950085291, 75989920197, 76029035749,
  76067431931, 76105108728, 76142066122, 76178304094, 76213822625, 76248621694, 76282701281, 76316061364, 76348701921, 76380622930,
  76411824369, 76442306215, 76472068446, 76501111039, 76529433973, 76557037225, 76583920774, 76610084598, 76635528677, 76660252991,
  76684257521, 76707542248, 76730107155, 76751952224, 76773077439, 76793482786, 76813168250, 76832133818, 76850379479, 76867905221,
  76884711036, 76900796915, 76916162851, 76930808838, 76944734872, 76957940949, 76970427069, 76982193230, 76993239434, 77003565684,
  77013171983, 77022058337, 77030224753, 77037671240, 77044397808, 77050404469, 77055691236, 77060258123, 77064105147, 77067232325,
  77069639677, 77071327223, 77072294984, 77072542985, 77072071249, 77070879803, 77068968673, 77066337888, 77062987477, 77058917471,
  77054127901, 77048618800, 77042390202, 77035442141, 77027774652, 77019387772, 77010281537, 77000455985, 76989911153, 76978647081,
  76966663807, 76953961371, 76940539813, 76926399172, 76911539488, 76895960801, 76879663151, 76862646578, 76844911121, 76826456818,
  76807283709, 76787391831, 76766781221, 76745451915, 76723403949, 76700637357, 76677152171, 76652948423, 76628026143, 76602385360,
  76576026100, 76548948387, 76521152244, 76492637691, 76463404746, 76433453424, 76402783737, 76371395694, 76339289301, 76306464561,
  76272921473, 76238660032, 76203680229, 76167982050, 76131565478, 76094430490, 76056577058, 76018005150, 75978714726, 75938705742,
  75897978146, 75856531881, 75814366881, 75771483076, 75727880385, 75683558720, 75638517983, 75592758068, 75546278860, 75499080232,
  75451162047, 75402524155, 75353166396, 75303088595, 75252290563, 75200772096, 75148532974, 75095572959, 75041891830, 74987489385,
  74932365440, 74876519827, 74819952392, 74762663000, 74704651534, 74645917889, 74586461974, 74526283713, 74465383043, 74403759917,
  74341414299, 74278346166, 74214555509, 74150042330, 74084806643, 74018848472, 73952167854, 73884764835, 73816639472, 73747791832,
  73678221990, 73607930031, 73536916049, 73465180146, 73392722432, 73319543025, 73245642048, 73171019635, 73095675923, 73019611057,
  72942825187, 72865318470, 72787091066, 72708143141, 72628474865, 72548086412, 72466977961, 72385149692, 72302601796, 72219334474,
  72135347930, 72050642369, 71965217996, 71879075017, 71792213638, 71704634065, 71616336504, 71527321164, 71437588252, 71347137975,
  71255970537, 71164086138, 71071484976, 70978167245, 70884133137, 70789382839, 70693916535, 70597734402, 70500836614, 70403223339,
  70304894738, 70205850968, 70106092180, 70005618519, 69904430124, 69802527126, 69699909648, 69596577803, 69492531696, 69387771421,
  69282297064, 69176108699, 69069206389, 68961590185, 68853260127, 68744216243, 68634458547, 68523987040, 68412801710, 68300902531,
  68188289461, 68074962441, 67960921398, 67846166240, 67730696858, 67614513125, 67497614895, 67380002003, 67261674262, 67142631465,
  67022873383, 66902399763, 66781210332, 66659304789, 66536682808, 66413344038, 66289288098, 66164514580, 66039023047, 65912813030,
  65785884030, 65658235512, 65529866907, 65400777609, 65270966973, 65140434315, 65009178907, 64877199979, 64744496713, 64611068245,
  64476913657, 64342031978, 64206422180, 64070083173, 63933013804, 63795212850, 63656679016, 63517410927, 63377407122, 63236666053,
  63095186067, 62952965403, 62810002180, 62666294380, 62521839835, 62376636200, 62230680920, 62083976119, 61936523964, 61788326503,
  61639385622, 61489703254, 61339281296, 61188122326, 61036227562, 60883598831, 60730237922, 60576146587, 60421326541, 60265779461,
  60109506987, 59952510722, 59794792186, 59636352907, 59477194374, 59317318041, 59156725322, 58995417594, 58833396148, 58670662284,
  58507217266, 58343062317, 58178198623, 58012627281, 57846349399, 57679366046, 57511678252, 57343287008, 57174193263, 57004397929,
  56833901876, 56662705880, 56490810731, 56318217178, 56144925928, 55970937647, 55796252958, 55620873119, 55444799902, 55268033673,
  55090574868, 54912423762, 54733580588, 54554045651, 54373819092, 54192901006, 54011292173, 53828992589, 53646002202, 53462320913,
  53277948572, 53092884982, 52907129896, 52720683146, 52533544382, 52345713201, 52157189146, 51967971845, 51778060733, 51587455187,
  51396154672, 51204158450, 51011466169, 50818077116, 50623990368, 50429204940, 50233719782, 50037533780, 49840645913, 49643054932,
  49444759517, 49245758277, 49046049748, 48845632565, 48644505112, 48442665693, 48240112533, 48036844036, 47832858395, 47628153315,
  47422726829, 47216576781, 47009700748, 46802096524, 46593761455, 46384693184, 46174888797, 45964345566, 45753060562, 45541030720,
  45328252874, 45114723698, 44900439693, 44685397244, 44469592581, 44253021774, 44035680741, 43817565184, 43598670806, 43378992917,
  43158526619, 42937266793, 42715208085, 42492344888, 42268671333, 42044181259, 41818868206, 41592725382, 41365745729, 41137921691,
  40909245294, 40679708109, 40449301208, 40218015110, 39985839728, 39752764292, 39518777305, 39283866349, 39048018018, 38811217761,
  38573449681, 38334696292, 38094938153, 37854153420, 37612317182, 37369399743, 37126006655, 36882145841, 36637803922, 36392961914,
  36147627758, 35901798573, 35655565055, 35408752904, 35161442405, 34913630546, 34665314275, 34416490497, 34167156073, 33917307822,
  33666942517, 33416050983, 33164635808, 32912693624, 32660221013, 32407214508, 32153670590, 31899579496, 31644943798, 31389759817,
  31134023826, 30877732017, 30620874068, 30363452538, 30105463463, 29846902787, 29587766402, 29328050133, 29067749736, 28806860896,
  28545372298, 28283286415, 28020598709, 27757304561, 27493399272, 27228878059, 26963823829, 26698304961, 26432140115, 26165338903,
  25897881048, 25629761049, 25360988693, 25091542892, 24821417852, 24550702690, 24279296214, 24007192243, 23734384501, 23460866551,
  23186631837, 22911673681, 22636002381, 22359593775, 22082440741, 21804535962, 21525889994, 21246477157, 20966289660, 20685338212,
  20403595875, 20121111841, 19837839253, 19553749854, 19268834639, 18983084331, 18696489432, 18409061053, 18120768283, 17831600841,
  17541548185, 17250599436, 16958765904, 16666013576, 16372330596, 16077704775, 15782157855, 15485660685, 15188147883, 14889659998,
  14590170556, 14289642443, 13988101517, 13685487620, 13381836176, 13077072788, 12771218658, 12464244994, 12156130973, 11846860686,
  11536409859, 11224753014, 10911871255, 10597740947, 10282337590, 9965637460, 9647608246, 9328245912, 9007495127, 8685324062,
  8361699159, 8036584684, 7709942442, 7381732652, 7051911762, 6720434344, 6387251061, 6052320465, 5715570694, 5376939948,
  5036361199, 4693760926, 4349058439, 4002165312, 3652982984, 3301405895, 2947302950, 2590533185, 2230934496, 1868317298,
  1502459071, 1133088154, 759872768, 382392447, 0]

private def c170_m0 : List Nat :=
[0, 282322345, 564039930, 845152693, 1125660573, 1405563508, 1684861438, 1963554301, 2241642037, 2519124585,
  2796001885, 3072273876, 3347940499, 3623001694, 3897457402, 4171307563, 4444552118, 4717191008, 4989224175, 5260651560,
  5531473104, 5801688750, 6071298440, 6340302116, 6608699720, 6876491196, 7143676486, 7410255534, 7676228283, 7941594676,
  8206354658, 8470508172, 8734055163, 8996995576, 9259329355, 9521056445, 9782176791, 10042690339, 10302597034, 10561896822,
  10820589649, 11078675462, 11336154207, 11593025830, 11849290279, 12104947501, 12359997443, 12614440053, 12868275279, 13121503068,
  13374123370, 13626136132, 13877541303, 14128338833, 14378528670, 14628110764, 14877085064, 15125451521, 15373210084, 15620360704,
  15866903331, 16112837915, 16358164408, 16602882761, 16846992925, 17090494851, 17333388492, 17575673799, 17817350724, 18058419220,
  18298879239, 18538730733, 18777973656, 19016607961, 19254633600, 19492050528, 19728858697, 19965058062, 20200648577, 20435630195,
  20670002871, 20903766559, 21136921213, 21369466789, 21601403241, 21832730523, 22063448591, 22293557401, 22523056907, 22751947065,
  22980227831, 23207899160, 23434961008, 23661413331, 23887256085, 24112489226, 24337112711, 24561126496, 24784530538, 25007324793,
  25229509218, 25451083771, 25672048408, 25892403087, 26112147765, 26331282400, 26549806949, 26767721371, 26985025623, 27201719663,
  27417803450, 27633276942, 27848140098, 28062392877, 28276035237, 28489067138, 28701488539, 28913299399, 29124499678, 29335089336,
  29545068333, 29754436630, 29963194186, 30171340963, 30378876921, 30585802021, 30792116225, 30997819494, 31202911789, 31407393073,
  31611263308, 31814522456, 32017170480, 32219207343, 32420633007, 32621447437, 32821650595, 33021242446, 33220222954, 33418592084,
  33616349800, 33813496067, 34010030850, 34205954115, 34401265828, 34595965954, 34790054461, 34983531315, 35176396483, 35368649932,
  35560291630, 35751321545, 35941739645, 36131545899, 36320740276, 36509322745, 36697293275, 36884651837, 37071398400, 37257532936,
  37443055415, 37627965808, 37812264087, 37995950224, 38179024192, 38361485963, 38543335510, 38724572806, 38905197825, 39085210541,
  39264610929, 39443398963, 39621574618, 39799137870, 39976088695, 40152427070, 40328152970, 40503266373, 40677767256, 40851655597,
  41024931374, 41197594565, 41369645149, 41541083105, 41711908413, 41882121052, 42051721003, 42220708247, 42389082764, 42556844535,
  42723993542, 42890529767, 43056453192, 43221763800, 43386461574, 43550546497, 43714018553, 43876877725, 44039123998, 44200757356,
  44361777784, 44522185267, 44681979790, 44841161339, 44999729900, 45157685459, 45315028003, 45471757518, 45627873991, 45783377409,
  45938267760, 46092545031, 46246209210, 46399260284, 46551698242, 46703523072, 46854734763, 47005333303, 47155318681, 47304690886,
  47453449906, 47601595730, 47749128348, 47896047749, 48042353921, 48188046854, 48333126537, 48477592959, 48621446109, 48764685976,
  48907312550, 49049325818, 49190725770, 49331512394, 49471685678, 49611245611, 49750192181, 49888525375, 50026245180, 50163351584,
  50299844573, 50435724134, 50570990252, 50705642913, 50839682102, 50973107804, 51105920002, 51238118679, 51369703818, 51500675400,
  51631033407, 51760777820, 51889908619, 52018425784, 52146329295, 52273619131, 52400295272, 52526357696, 52651806382, 52776641309,
  52900862456, 53024469802, 53147463325, 53269843005, 53391608820, 53512760750, 53633298775, 53753222874, 53872533027, 53991229214,
  54109311416, 54226779614, 54343633789, 54459873924, 54575500001, 54690512002, 54804909911, 54918693713, 55031863391, 55144418931,
  55256360319, 55367687541, 55478400585, 55588499438, 55697984089, 55806854527, 55915110742, 56022752725, 56129780468, 56236193963,
  56341993203, 56447178182, 56551748896, 56655705340, 56759047510, 56861775404, 56963889021, 57065388359, 57166273419, 57266544202,
  57366200710, 57465242945, 57563670912, 57661484615, 57758684059, 57855269252, 57951240200, 58046596912, 58141339398, 58235467667,
  58328981731, 58421881602, 58514167292, 58605838816, 58696896188, 58787339424, 58877168541, 58966383556, 59054984487, 59142971353,
  59230344175, 59317102973, 59403247769, 59488778585, 59573695444, 59657998371, 59741687390, 59824762527, 59907223809, 59989071262,
  60070304914, 60150924794, 60230930931, 60310323354, 60389102095, 60467267184, 60544818654, 60621756537, 60698080865, 60773791673,
  60848888994, 60923372863, 60997243315, 61070500385, 61143144109, 61215174524, 61286591665, 61357395570, 61427586275, 61497163818,
  61566128236, 61634479566, 61702217846, 61769343114, 61835855408, 61901754765, 61967041223, 62031714819, 62095775590, 62159223574,
  62222058808, 62284281328, 62345891170, 62406888370, 62467272964, 62527044986, 62586204471, 62644751452, 62702685963, 62760008035,
  62816717700, 62872814989, 62928299931, 62983172555, 63037432888, 63091080957, 63144116787, 63196540401, 63248351823, 63299551073,
  63350138171, 63400113135, 63449475982, 63498226726, 63546365379, 63593891952, 63640806454, 63687108891, 63732799268, 63777877586,
  63822343845, 63866198041, 63909440169, 63952070219, 63994088180, 64035494037, 64076287773, 64116469365, 64156038789, 64194996016,
  64233341014, 64271073746, 64308194171, 64344702244, 64380597916, 64415881132, 64450551832, 64484609951, 64518055419, 64550888160,
  64583108091, 64614715122, 64645709158, 64676090096, 64705857825, 64735012226, 64763553170, 64791480521, 64818794150, 64845493938,
  64871579778, 64897051574, 64921909239, 64946152694, 64969781869, 64992796702, 65015197139, 65036983134, 65058154648, 65078711650,
  65098654116, 65117982029, 65136695380, 65154794166, 65172278391, 65189148065, 65205403205, 65221043835, 65236069983, 65250481685,
  65264278981, 65277461918, 65290030548, 65301984931, 65313325130, 65324051213, 65334163255, 65343661334, 65352545533, 65360815940,
  65368472646, 65375515748, 65381945346, 65387761543, 65392964448, 65397554172, 65401530831, 65404894542, 65407645428, 65409783614,
  65411309228, 65412222401, 65412523267, 65412211962, 65411288627, 65409753403, 65407606433, 65404847863, 65401477840, 65397496514,
  65392904035, 65387700556, 65381886231, 65375461215, 65368425664, 65360779736, 65352523588, 65343657380, 65334181272, 65324095423,
  65313399994, 65302095145, 65290181037, 65277657830, 65264525685, 65250784761, 65236435218, 65221477214, 65205910908, 65189736456,
  65172954015, 65155563739, 65137565782, 65118960296, 65099747431, 65079927336, 65059500157, 65038466039, 65016825128, 64994577572,
  64971723517, 64948263105, 64924196476, 64899523766, 64874245107, 64848360628, 64821870454, 64794774708, 64767073509, 64738766972,
  64709855207, 64680338318, 64650216406, 64619489565, 64588157884, 64556221448, 64523680334, 64490534615, 64456784357, 64422429621,
  64387470460, 64351906921, 64315739044, 64278966864, 64241590410, 64203609702, 64165024753, 64125835567, 64086042140, 64045644460,
  64004642507, 63963036250, 63920825650, 63878010659, 63834591218, 63790567258, 63745938701, 63700705457, 63654867427, 63608424500,
  63561376553, 63513723451, 63465465047, 63416601181, 63367131680, 63317056358, 63266375015, 63215087437, 63163193394, 63110692643,
  63057584924, 63003869961, 62949547462, 62894617117, 62839078599, 62782931562, 62726175641, 62668810452, 62610835590, 62552250630,
  62493055125, 62433248604, 62372830575, 62311800518, 62250157890, 62187902120, 62125032610, 62061548731, 61997449826, 61932735204,
  61867404142, 61801455882, 61734889627, 61667704542, 61599899750, 61531474329, 61462427312, 61392757680, 61322464360, 61251546222,
  61180002071, 61107830645, 61035030605, 60961600527, 60887538892, 60812844074, 60737514314, 60661551065, 60584955762, 60507730184,
  60429876259, 60351395349, 60272288797, 60192557902, 60112203970, 60031228288, 59949632125, 59867416730, 59784583310, 59701133077,
  59617067225, 59532386930, 59447093348, 59361187592, 59274670727, 59187543854, 59099808110, 59011464503, 58922513996, 58832957643,
  58742796451, 58652031437, 58560663738, 58468694275, 58376123922, 58282953561, 58189184114, 58094816425, 57999851319, 57904289601,
  57808132058, 57711379456, 57614032573, 57516092166, 57417558943, 57318433592, 57218716812, 57118409282, 57017511723, 56916024775,
  56813948960, 56711284846, 56608032979, 56504194436, 56399769262, 56294757975, 56189161071, 56082979025, 55976212292, 55868861306,
  55760926478, 55652408199, 55543306804, 55433622640, 55323356033, 55212507287, 55101076683, 54989064480, 54876470878, 54763296092,
  54649540312, 54535203707, 54420286421, 54304788538, 54188710155, 54072051346, 53954812160, 53836992622, 53718592732, 53599612466,
  53480051773, 53359910537, 53239188657, 53117886005, 52996002428, 52873537745, 52750491749, 52626864720, 52502657341, 52377869223,
  52252500035, 52126549330, 52000016631, 51872901521, 51745203461, 51616921882, 51488056741, 51358607402, 51228573195, 51097953417,
  50966747332, 50834954169, 50702573122, 50569603452, 50436044280, 50301894691, 50167153732, 50031820519, 49895894021, 49759373167,
  49622256955, 49484544232, 49346234139, 49207325548, 49067817171, 48927707674, 48786995676, 48645679749, 48503758538, 48361230515,
  48218094100, 48074347660, 47929989507, 47785018030, 47639431427, 47493227838, 47346405340, 47198962151, 47050896327, 46902205551,
  46752887758, 46602940739, 46452362079, 46301149531, 46149300506, 45996812638, 45843683138, 45689909358, 45535488496, 45380417643,
  45224693814, 45068313898, 44911274653, 44753572745, 44595204719, 44436166997, 44276455882, 44116067508, 43954998008, 43793243212,
  43630798786, 43467660226, 43303822841, 43139281745, 42974031845, 42808067821, 42641384117, 42473974918, 42305834200, 42136955550,
  41967332228, 41796957139, 41625822796, 41453921279, 41281244194, 41107782615, 40933527044, 40758467266, 40582592292, 40405890241,
  40228348180, 40049951934, 39870685803, 39690532204, 39509471144, 39327478560, 39145098175, 38962328249, 38779228621, 38595826537,
  38412027575, 38227829933, 38043227522, 37858222768, 37672813811, 37486998770, 37300775746, 37114138430, 36927089274, 36739626318,
  36551747579, 36363451056, 36174730204, 35985578392, 35796002664, 35606010146, 35415580226, 35224706047, 35033404155, 34841667659,
  34649499097, 34456920160, 34263895072, 34070416689, 33876487503, 33682114941, 33487286798, 33292000644, 33096254011, 32900044421,
  32703369354, 32506231364, 32308627903, 32110551217, 31911998650, 31712972790, 31513470948, 31313501045, 31113049698, 30912097921,
  30710653652, 30508714008, 30306369681, 30103446368, 29900024353, 29696100620, 29491672113, 29286735735, 29081288344, 28875326755,
  28668847739, 28461842117, 28254312473, 28046255436, 27837667586, 27628545451, 27418885508, 27208677992, 26997925471, 26786624260,
  26574770630, 26362360769, 26149384350, 25935843929, 25721735538, 25507055116, 25291798551, 25075961663, 24859540205, 24642529856,
  24424919296, 24206710995, 23987900408, 23768482913, 23548453804, 23327808294, 23106629284, 22884985147, 22662694538, 22439767065,
  22216182442, 21991935163, 21767035009, 21541460886, 21315206994, 21088362443, 20860826034, 20632591579, 20403652795, 20174003237,
  19943636342, 19712545424, 19480740774, 19248198220, 19014910633, 18780870688, 18546088931, 18310539673, 18074215114, 17837125952,
  17599245240, 17360622161, 17121209844, 16880980024, 16639923683, 16398031532, 16155294063, 15911722373, 15667285537, 15421973261,
  15175774991, 14928679831, 14680699078, 14431798702, 14181966831, 13931191260, 13679493713, 13426845021, 13173179783, 12918538527,
  12662894760, 12406211345, 12148514119, 11889742897, 11629933079, 11369010244, 11106995564, 10843860220, 10579583357, 10314149034,
  10047532943, 9779709571, 9510659982, 9240360501, 8968786585, 8695914464, 8421711777, 8146174435, 7869247050, 7590897732,
  7311092857, 7029796619, 6746970746, 6462575373, 6176566852, 5888899655, 5599524330, 5308399305, 5015452577, 4720622188,
  4423840932, 4125035081, 3824123711, 3521018120, 3215619421, 2907821663, 2597493275, 2284492694, 1968657050, 1649795735,
  1327684795, 1002050422, 672557255, 338777666, 0]

private def c170_out : List Nat :=
[0, 278876140, 557152133, 834827952, 1111903570, 1388378961, 1664254098, 1939528955, 2214203505, 2488277723,
  2761751582, 3034625057, 3306898121, 3578570749, 3849642915, 4120114593, 4389985758, 4659256384, 4927926446, 5195995919,
  5463464778, 5730332998, 5996600554, 6262267421, 6527333575, 6791798991, 7055663644, 7318927510, 7581590565, 7843652785,
  8105114146, 8365974623, 8626234193, 8885892833, 9144950518, 9403407226, 9661262933, 9918517615, 10175171250, 10431223814,
  10686675285, 10941525640, 11195774856, 11449422910, 11702469781, 11954915445, 12206759881, 12458003066, 12708644979, 12958685597,
  13208124899, 13456962863, 13705199467, 13952834690, 14199868510, 14446300907, 14692131859, 14937361345, 15181989344, 15426015835,
  15669440798, 15912264212, 16154486056, 16396106310, 16637124953, 16877541965, 17117357326, 17356571016, 17595183015, 17833193302,
  18070601858, 18307408663, 18543613698, 18779216942, 19014218376, 19248617981, 19482415737, 19715611624, 19948205623, 20180197715,
  20411587880, 20642376099, 20872562353, 21102146622, 21331128887, 21559509129, 21787287329, 22014463468, 22241037526, 22467009485,
  22692379325, 22917147027, 23141312571, 23364875939, 23587837112, 23810196070, 24031952794, 24253107266, 24473659466, 24693609375,
  24912956974, 25131702244, 25349845166, 25567385721, 25784323890, 26000659654, 26216392994, 26431523891, 26646052326, 26859978280,
  27073301734, 27286022670, 27498141069, 27709656912, 27920570180, 28130880855, 28340588919, 28549694352, 28758197137, 28966097254,
  29173394686, 29380089414, 29586181420, 29791670686, 29996557194, 30200840926, 30404521864, 30607599991, 30810075288, 31011947738,
  31213217324, 31413884029, 31613947835, 31813408725, 32012266682, 32210521689, 32408173729, 32605222786, 32801668844, 32997511886,
  33192751895, 33387388856, 33581422753, 33774853571, 33967681293, 34159905905, 34351527391, 34542545736, 34732960925, 34922772944,
  35111981778, 35300587413, 35488589835, 35675989029, 35862784982, 36048977681, 36234567112, 36419553262, 36603936118, 36787715668,
  36970891899, 37153464798, 37335434354, 37516800555, 37697563389, 37877722845, 38057278911, 38236231577, 38414580832, 38592326665,
  38769469066, 38946008025, 39121943533, 39297275580, 39472004156, 39646129253, 39819650861, 39992568972, 40164883578, 40336594670,
  40507702241, 40678206283, 40848106789, 41017403751, 41186097162, 41354187016, 41521673306, 41688556026, 41854835169, 42020510730,
  42185582703, 42350051083, 42513915865, 42677177043, 42839834613, 43001888570, 43163338910, 43324185628, 43484428721, 43644068184,
  43803104014, 43961536208, 44119364761, 44276589671, 44433210935, 44589228549, 44744642511, 44899452818, 45053659468, 45207262457,
  45360261784, 45512657446, 45664449441, 45815637767, 45966222422, 46116203403, 46265580709, 46414354337, 46562524286, 46710090553,
  46857053136, 47003412033, 47149167242, 47294318760, 47438866585, 47582810715, 47726151147, 47868887879, 48011020907, 48152550228,
  48293475839, 48433797737, 48573515917, 48712630376, 48851141109, 48989048112, 49126351380, 49263050907, 49399146687, 49534638714,
  49669526982, 49803811483, 49937492209, 50070569152, 50203042304, 50334911654, 50466177192, 50596838907, 50726896787, 50856350820,
  50985200992, 51113447290, 51241089698, 51368128202, 51494562787, 51620393436, 51745620134, 51870242864, 51994261609, 52117676352,
  52240487077, 52362693766, 52484296402, 52605294968, 52725689447, 52845479821, 52964666073, 53083248187, 53201226145, 53318599931,
  53435369528, 53551534921, 53667096093, 53782053029, 53896405714, 54010154133, 54123298272, 54235838116, 54347773653, 54459104869,
  54569831752, 54679954290, 54789472471, 54898386285, 55006695721, 55114400770, 55221501423, 55327997671, 55433889507, 55539176923,
  55643859914, 55747938473, 55851412596, 55954282279, 56056547518, 56158208310, 56259264654, 56359716548, 56459563992, 56558806986,
  56657445532, 56755479631, 56852909286, 56949734501, 57045955280, 57141571628, 57236583551, 57330991056, 57424794150, 57517992842,
  57610587141, 57702577056, 57793962599, 57884743781, 57974920614, 58064493111, 58153461286, 58241825154, 58329584730, 58416740030,
  58503291071, 58589237871, 58674580447, 58759318819, 58843453006, 58926983029, 59009908908, 59092230665, 59173948322, 59255061902,
  59335571429, 59415476926, 59494778419, 59573475932, 59651569492, 59729059124, 59805944856, 59882226715, 59957904728, 60032978924,
  60107449332, 60181315980, 60254578898, 60327238116, 60399293663, 60470745570, 60541593867, 60611838584, 60681479753, 60750517404,
  60818951568, 60886782276, 60954009559, 61020633448, 61086653973, 61152071166, 61216885057, 61281095676, 61344703053, 61407707218,
  61470108200, 61531906029, 61593100733, 61653692339, 61713680876, 61773066370, 61831848848, 61890028335, 61947604856, 62004578435,
  62060949095, 62116716857, 62171881743, 62226443773, 62280402965, 62333759338, 62386512907, 62438663687, 62490211692, 62541156933,
  62591499421, 62641239164, 62690376169, 62738910441, 62786841983, 62834170796, 62880896879, 62927020228, 62972540838, 63017458700,
  63061773804, 63105486136, 63148595680, 63191102417, 63233006324, 63274307376, 63315005545, 63355100798, 63394593100, 63433482411,
  63471768688, 63509451883, 63546531945, 63583008817, 63618882438, 63654152742, 63688819659, 63722883112, 63756343019, 63789199292,
  63821451837, 63853100553, 63884145332, 63914586059, 63944422612, 63973654860, 64002282662, 64030305869, 64057724340, 64084537944,
  64110746561, 64136350082, 64161348408, 64185741447, 64209529115, 64232711337, 64255288046, 64277259181, 64298624689, 64319384526,
  64339538654, 64359087041, 64378029664, 64396366505, 64414097554, 64431222806, 64447742263, 64463655934, 64478963832, 64493665977,
  64507762394, 64521253115, 64534138176, 64546417620, 64558091495, 64569159854, 64579622754, 64589480258, 64598732432, 64607379348,
  64615421081, 64622857711, 64629689320, 64635915996, 64641537830, 64646554917, 64650967354, 64654775243, 64657978688, 64660577797,
  64662572681, 64663963453, 64664750230, 64664933129, 64664512274, 64663487789, 64661859798, 64659628429, 64656793811, 64653356076,
  64649315356, 64644671785, 64639425499, 64633576635, 64627125330, 64620071723, 64612415954, 64604158163, 64595298491, 64585837079,
  64575774068, 64565109600, 64553843817, 64541976860, 64529508871, 64516439989, 64502770356, 64488500110, 64473629391, 64458158336,
  64442087082, 64425415764, 64408144517, 64390273473, 64371802762, 64352732514, 64333062856, 64312793913, 64291925810, 64270458677,
  64248392639, 64225727820, 64202464339, 64178602312, 64154141851, 64129083066, 64103426061, 64077170940, 64050317802, 64022866741,
  63994817848, 63966171207, 63936926898, 63907084996, 63876645570, 63845608684, 63813974396, 63781742758, 63748913817, 63715487612,
  63681464176, 63646843537, 63611625715, 63575810725, 63539398574, 63502389263, 63464782784, 63426579122, 63387778252, 63348380142,
  63308384751, 63267792029, 63226601916, 63184814343, 63142429232, 63099446493, 63055866028, 63011687727, 62966911470, 62921537126,
  62875564552, 62828993593, 62781824081, 62734055836, 62685688665, 62636722362, 62587156706, 62536991463, 62486226383, 62434861203,
  62382895642, 62330329405, 62277162179, 62223393634, 62169023422, 62114051178, 62058476516, 62002299033, 61945518303, 61888133881,
  61830145300, 61771552069, 61712353675, 61652549580, 61592139219, 61531122002, 61469497310, 61407264496, 61344422881, 61280971755,
  61216910375, 61152237963, 61086953702, 61021056738, 60954546173, 60887421066, 60819680429, 60751323224, 60682348359, 60612754683,
  60542540983, 60471705976, 60400248303, 60328166521, 60255459092, 60182124369, 60108160574, 60033569126, 59958351425, 59882509216,
  59806044394, 59728958286, 59651252202, 59572927407, 59493985175, 59414426760, 59334253397, 59253466304, 59172066654, 59090055628,
  59007434389, 58924204079, 58840365824, 58755920704, 58670869754, 58585214044, 58498954680, 58412092640, 58324628855, 58236564349,
  58147900100, 58058637093, 57968776437, 57878319023, 57787265695, 57695617306, 57603374749, 57510538839, 57417110372, 57323090125,
  57228478856, 57133277303, 57037486216, 56941106324, 56844138307, 56746582826, 56648440552, 56549712136, 56450398274, 56350499577,
  56250016542, 56148949709, 56047299598, 55945067260, 55842252713, 55738856449, 55634878939, 55530320632, 55425181957, 55319463323,
  55213165116, 55106287702, 54998831390, 54890796503, 54782183342, 54672992186, 54563223292, 54452876895, 54341953172, 54230452312,
  54118374483, 54005719829, 53892488471, 53778680469, 53664295897, 53549334806, 53433797222, 53317683148, 53200992560, 53083725412,
  52965881631, 52847461078, 52728463630, 52608889137, 52488737424, 52368008289, 52246701502, 52124817323, 52002356412, 51879318359,
  51755702813, 51631509305, 51506737337, 51381386471, 51255456148, 51128945778, 51001855299, 50874184053, 50745931350, 50617096468,
  50487678650, 50357677105, 50227091008, 50095919600, 49964161982, 49831817221, 49698884345, 49565362449, 49431250484, 49296547360,
  49161252057, 49025363402, 48888880518, 48751802258, 48614127316, 48475854340, 48336981931, 48197508642, 48057433101, 47916753762,
  47775469027, 47633577245, 47491076711, 47347965797, 47204242683, 47059905492, 46914952284, 46769381260, 46623190459, 46476377547,
  46328940442, 46180876919, 46032184547, 45882861062, 45732903858, 45582310554, 45431078344, 45279204564, 45126686396, 44973520915,
  44819705121, 44665235887, 44510109956, 44354323977, 44197874481, 44040757874, 43882970444, 43724508310, 43565367590, 43405544099,
  43245033489, 43083831239, 42921932645, 42759332806, 42596026614, 42432008736, 42267273600, 42101815378, 41935628031, 41768705132,
  41601039928, 41432625309, 41263453775, 41093517392, 40922807752, 40751315915, 40579032371, 40405946890, 40232048470, 40057325217,
  39881764185, 39705351186, 39528070506, 39349904550, 39170833311, 38990832714, 38810444316, 38629666377, 38448558736, 38267148639,
  38085341665, 37903136010, 37720525587, 37537512820, 37354095850, 37170272796, 36986041759, 36801396431, 36616339263, 36430868294,
  36244981543, 36058677007, 35871948142, 35684788318, 35497204577, 35309204046, 35120766114, 34931883922, 34742574017, 34552829508,
  34362652934, 34172065984, 33981032883, 33789546487, 33597609288, 33405228713, 33212392557, 33019098390, 32825343744, 32631126141,
  32436443061, 32241297059, 32045685585, 31849600886, 31653040306, 31456006433, 31258496578, 31060518662, 30862059302, 30663099512,
  30463647230, 30263699573, 30063347234, 29862415909, 29660985881, 29459054135, 29256617616, 29053673225, 28850217821, 28646248219,
  28441761190, 28236747555, 28031209899, 27825144850, 27618548987, 27411418839, 27203750884, 26995535355, 26786774822, 26577465599,
  26367603957, 26157186083, 25946201652, 25734653218, 25522536814, 25309848379, 25096583801, 24882738901, 24668309430, 24453291068,
  24237672496, 24021456182, 23804637583, 23587212075, 23369174953, 23150521430, 22931334407, 22711682257, 22491383635, 22270448149,
  22048855513, 21826600221, 21603692054, 21380109918, 21155848013, 20930995449, 20705451027, 20479208559, 20252261762, 20024604191,
  19796229283, 19567130353, 19337317690, 19106767124, 18875471524, 18643423566, 18410633796, 18177076525, 17942743953, 17707646779,
  17471758054, 17235126962, 16997706633, 16759468800, 16520404446, 16280504282, 16039758800, 15798179097, 15555734249, 15312413961,
  15068207678, 14823104506, 14577115740, 14330207352, 14082367469, 13833583885, 13583878325, 13333221620, 13081548369, 12828899100,
  12575247320, 12320555892, 12064850653, 11808071419, 11550253589, 11291322741, 11031300049, 10770156692, 10507871816, 10244429480,
  9979805376, 9713973991, 9446916389, 9178608895, 8909026967, 8638146833, 8365936133, 8092390778, 7817455381, 7541098051,
  7263285163, 6983980913, 6703147027, 6420743641, 6136727107, 5851051897, 5563668560, 5274535523, 4983580782, 4690742381,
  4395953112, 4099139249, 3800219866, 3499106262, 3195699550, 2889893779, 2581557378, 2270548784, 1956705127, 1639835799,
  1319716847, 996074461, 668573281, 336785679, 0]

private def c171_out : List Nat :=
[0, 276312346, 552028956, 827149819, 1101674923, 1375604255, 1648937804, 1921675558, 2193817506, 2465363635,
  2736313934, 3006668392, 3276426996, 3545589736, 3814156600, 4082127577, 4349502655, 4616281823, 4882465070, 5148052384,
  5413043755, 5677439172, 5941238623, 6204442098, 6467049586, 6729061076, 6990476558, 7251296021, 7511519454, 7771146846,
  8030178188, 8288613468, 8546452677, 8803695804, 9060342839, 9316393771, 9571848591, 9826707289, 10080969854, 10334636277,
  10587706548, 10840180657, 11092058595, 11343340351, 11594025916, 11844115281, 12093608436, 12342505372, 12590806079, 12838510548,
  13085618769, 13332130734, 13578046433, 13823365857, 14068088997, 14312215845, 14555746391, 14798680626, 15041018541, 15282760128,
  15523905377, 15764454280, 16004406828, 16243763013, 16482522825, 16720686256, 16958253298, 17195223942, 17431598179, 17667376000,
  17902557397, 18137142362, 18371130886, 18604522960, 18837318575, 19069517723, 19301120396, 19532126584, 19762536279, 19992349473,
  20221566156, 20450186320, 20678209956, 20905637055, 21132467608, 21358701606, 21584339040, 21809379901, 22033824180, 22257671868,
  22480922956, 22703577435, 22925635295, 23147096527, 23367961122, 23588229071, 23807900364, 24026974991, 24245452943, 24463334211,
  24680618785, 24897306656, 25113397813, 25328892248, 25543789950, 25758090910, 25971795119, 26184902566, 26397413242, 26609327137,
  26820644242, 27031364547, 27241488042, 27451014717, 27659944563, 27868277570, 28076013728, 28283153028, 28489695460, 28695641014,
  28900989681, 29105741452, 29309896317, 29513454266, 29716415290, 29918779380, 30120546526, 30321716719, 30522289951, 30722266211,
  30921645491, 31120427782, 31318613075, 31516201362, 31713192633, 31909586880, 32105384094, 32300584267, 32495187391, 32689193457,
  32882602458, 33075414385, 33267629231, 33459246987, 33650267646, 33840691201, 34030517644, 34219746968, 34408379166, 34596414231,
  34783852156, 34970692934, 35156936559, 35342583025, 35527632325, 35712084453, 35895939403, 36079197170, 36261857748, 36443921131,
  36625387314, 36806256292, 36986528061, 37166202615, 37345279950, 37523760061, 37701642945, 37878928597, 38055617013, 38231708190,
  38407202124, 38582098812, 38756398251, 38930100438, 39103205370, 39275713044, 39447623458, 39618936610, 39789652497, 39959771118,
  40129292471, 40298216554, 40466543366, 40634272906, 40801405173, 40967940166, 41133877884, 41299218327, 41463961494, 41628107385,
  41791656000, 41954607339, 42116961402, 42278718189, 42439877700, 42600439937, 42760404900, 42919772589, 43078543006, 43236716151,
  43394292025, 43551270630, 43707651967, 43863436037, 44018622841, 44173212381, 44327204658, 44480599674, 44633397430, 44785597927,
  44937201167, 45088207151, 45238615881, 45388427358, 45537641584, 45686258560, 45834278286, 45981700764, 46128525995, 46274753980,
  46420384720, 46565418215, 46709854465, 46853693471, 46996935232, 47139579749, 47281627021, 47423077047, 47563929825, 47704185355,
  47843843635, 47982904662, 48121368434, 48259234949, 48396504202, 48533176190, 48669250909, 48804728353, 48939608518, 49073891396,
  49207576982, 49340665267, 49473156244, 49605049903, 49736346235, 49867045228, 49997146872, 50126651154, 50255558062, 50383867583,
  50511579703, 50638694408, 50765211683, 50891131514, 51016453885, 51141178781, 51265306187, 51388836087, 51511768465, 51634103305,
  51755840591, 51876980307, 51997522437, 52117466965, 52236813876, 52355563154, 52473714784, 52591268750, 52708225037, 52824583631,
  52940344517, 53055507680, 53170073108, 53284040786, 53397410702, 53510182843, 53622357197, 53733933752, 53844912498, 53955293423,
  54065076518, 54174261772, 54282849177, 54390838724, 54498230406, 54605024215, 54711220145, 54816818189, 54921818343, 55026220602,
  55130024961, 55233231418, 55335839970, 55437850615, 55539263351, 55640078179, 55740295098, 55839914110, 55938935216, 56037358419,
  56135183722, 56232411129, 56329040645, 56425072275, 56520506025, 56615341902, 56709579913, 56803220068, 56896262375, 56988706844,
  57080553485, 57171802310, 57262453331, 57352506561, 57441962013, 57530819701, 57619079640, 57706741845, 57793806332, 57880273118,
  57966142221, 58051413658, 58136087448, 58220163610, 58303642164, 58386523131, 58468806531, 58550492385, 58631580716, 58712071546,
  58791964899, 58871260798, 58949959267, 59028060330, 59105564012, 59182470339, 59258779336, 59334491030, 59409605446, 59484122611,
  59558042552, 59631365297, 59704090872, 59776219305, 59847750623, 59918684854, 59989022026, 60058762167, 60127905304, 60196451465,
  60264400677, 60331752968, 60398508365, 60464666895, 60530228585, 60595193461, 60659561549, 60723332876, 60786507466, 60849085344,
  60911066534, 60972451060, 61033238945, 61093430212, 61153024881, 61212022974, 61270424510, 61328229508, 61385437986, 61442049961,
  61498065448, 61553484462, 61608307016, 61662533123, 61716162792, 61769196033, 61821632853, 61873473258, 61924717252, 61975364837,
  62025416014, 62074870782, 62123729136, 62171991071, 62219656579, 62266725650, 62313198270, 62359074424, 62404354095, 62449037261,
  62493123899, 62536613981, 62579507478, 62621804356, 62663504579, 62704608106, 62745114894, 62785024894, 62824338054, 62863054318,
  62901173624, 62938695908, 62975621099, 63011949121, 63047679894, 63082813332, 63117349342, 63151287825, 63184628677, 63217371786,
  63249517033, 63281064290, 63312013423, 63342364288, 63372116731, 63401270609, 63429825785, 63457782133, 63485139537, 63511897893,
  63538057103, 63563617080, 63588577743, 63612939019, 63636700842, 63659863154, 63682425904, 63704389048, 63725752549, 63746516376,
  63766680506, 63786244922, 63805209613, 63823574574, 63841339806, 63858505316, 63875071117, 63891037227, 63906403669, 63921170473,
  63935337672, 63948905307, 63961873424, 63974242071, 63986011304, 63997181180, 64007751763, 64017723121, 64027095324, 64035868447,
  64044042569, 64051617773, 64058594144, 64064971772, 64070750749, 64075931171, 64080513137, 64084496748, 64087882110, 64090669329,
  64092858515, 64094449780, 64095443240, 64095839012, 64095637213, 64094837964, 64093441387, 64091447605, 64088856744, 64085668929,
  64081884289, 64077502952, 64072525047, 64066950705, 64060780057, 64054013234, 64046650369, 64038691594, 64030137042, 64020986845,
  64011241136, 64000900047, 63989963709, 63978432254, 63966305813, 63953584515, 63940268490, 63926357865, 63911852768, 63896753324,
  63881059657, 63864771889, 63847890141, 63830414532, 63812345179, 63793682196, 63774425699, 63754575806, 63734132632, 63713096290,
  63691466888, 63669244532, 63646429324, 63623021362, 63599020740, 63574427551, 63549241883, 63523463820, 63497093441, 63470130819,
  63442576024, 63414429119, 63385690163, 63356359209, 63326436303, 63295921487, 63264814797, 63233116261, 63200825902, 63167943736,
  63134469772, 63100404015, 63065746461, 63030497100, 62994655914, 62958222876, 62921197951, 62883581096, 62845372260, 62806571382,
  62767178392, 62727193210, 62686615748, 62645445907, 62603683577, 62561328638, 62518380960, 62474840403, 62430706813, 62385980025,
  62340659862, 62294746134, 62248238638, 62201137159, 62153441467, 62105151318, 62056266454, 62006786602, 61956711473, 61906040762,
  61854774148, 61802911293, 61750451841, 61697395418, 61643741631, 61589490068, 61534640296, 61479191863, 61423144294, 61366497092,
  61309249737, 61251401684, 61192952362, 61133901175, 61074247498, 61013990678, 60953130032, 60891664845, 60829594369, 60766917821,
  60703634381, 60639743190, 60575243349, 60510133914, 60444413895, 60378082252, 60311137891, 60243579662, 60175406350, 60106616675,
  60037209279, 59967182721, 59896535468, 59825265877, 59753372175, 59680855755, 59607717991, 59533960238, 59459584194, 59384591705,
  59308984056, 59232762513, 59155928299, 59078482643, 59000426758, 58921761837, 58842489056, 58762609548, 58682124451, 58601034888,
  58519341962, 58437046758, 58354150316, 58270653633, 58186557739, 58101863702, 58016572461, 57930684911, 57844202038, 57757124781,
  57669454090, 57581191036, 57492336473, 57402891210, 57312856065, 57222231894, 57131019478, 57039219579, 56946832939, 56853860282,
  56760302313, 56666159748, 56571433284, 56476123567, 56380231226, 56283756900, 56186701208, 56089064814, 55990848298, 55892052126,
  55792676807, 55692722832, 55592191218, 55491081957, 55389395511, 55287132321, 55184292807, 55080877371, 54976886392, 54872320228,
  54767179217, 54661463642, 54555173798, 54448309959, 54340872378, 54232861285, 54124276889, 54015119341, 53905388805, 53795085423,
  53684209315, 53572760578, 53460739246, 53348145370, 53234978977, 53121240070, 53006928627, 52892044603, 52776587928, 52660558507,
  52543956179, 52426780799, 52309032196, 52190710173, 52071814506, 51952344946, 51832301729, 51711685489, 51590495797, 51468732282,
  51346394457, 51223481805, 51099993870, 50975930075, 50851289812, 50726072998, 50600278958, 50473906987, 50346956345, 50219426259,
  50091315923, 49962624496, 49833351203, 49703495131, 49573055331, 49442030817, 49310420671, 49178223829, 49045439188, 48912065713,
  48778102220, 48643547818, 48508401346, 48372661487, 48236326877, 48099396106, 47961867717, 47823740327, 47685012379, 47545682266,
  47405748328, 47265208851, 47124062197, 46982306540, 46839939993, 46696960610, 46553366583, 46409155944, 46264326355, 46118875727,
  45972801830, 45826102229, 45678774654, 45530816496, 45382225370, 45232998468, 45083133123, 44932626516, 44781475720, 44629677735,
  44477229434, 44324127560, 44170368764, 44015949578, 43860866412, 43705115556, 43548693134, 43391595269, 43233817781, 43075356330,
  42916206403, 42756363305, 42595822144, 42434577825, 42272625025, 42109958188, 41946571501, 41782458941, 41617614100, 41452030244,
  41285700287, 41118616752, 40950771733, 40782156851, 40612763199, 40442581301, 40271600968, 40099811242, 39927200277, 39753755182,
  39579461831, 39404304580, 39228265914, 39051325922, 38873460645, 38695209299, 38516570152, 38337541464, 38158183074, 37978522228,
  37798464505, 37618008101, 37437146929, 37255883413, 37074215694, 36892141891, 36709660105, 36526764028, 36343456111, 36159734393,
  35975596893, 35791041608, 35606061994, 35420651421, 35234816931, 35048565651, 34861876970, 34674744029, 34487183375, 34299188117,
  34110760794, 33921923095, 33732639245, 33542902100, 33352714152, 33162082828, 32970995923, 32779451007, 32587445612, 32394977260,
  32202043431, 32008646680, 31814784457, 31620449009, 31425637680, 31230353058, 31034592454, 30838363789, 30641653680, 30444443141,
  30246740110, 30048541704, 29849938615, 29650756541, 29451075764, 29250893269, 29050206001, 28849010861, 28647304708, 28445084357,
  28242346579, 28039082195, 27835293790, 27630977992, 27426131380, 27220750483, 27014831779, 26808365501, 26601354219, 26393794247,
  26185681855, 25977013232, 25767778052, 25557978869, 25347611716, 25136672532, 24925157205, 24713061556, 24500381336, 24287112225,
  24073242904, 23858775841, 23643706493, 23428030236, 23211742365, 22994838093, 22777400321, 22559497422, 22340948051, 22121761816,
  21901918431, 21681412390, 21460253474, 21238420589, 21015907935, 20792804622, 20569009451, 20344516234, 20119318688, 19893410368,
  19666784711, 19439435032, 19211371620, 18982570305, 18753023956, 18522725249, 18291684730, 18059876710, 17827293389, 17593945466,
  17359805992, 17124924151, 16889253073, 16652764491, 16415449388, 16177298475, 15938302244, 15698471792, 15457776195, 15216205158,
  14973748126, 14730394205, 14486154690, 14240995553, 13994904921, 13747870588, 13499914279, 13251006825, 13001082825, 12750182807,
  12498280278, 12245338101, 11991382113, 11736352130, 11480283551, 11223101954, 10964828513, 10705434407, 10444898782, 10183205697,
  9920330844, 9656248710, 9390940359, 9124382116, 8856549439, 8587418556, 8316957107, 8045161003, 7771974856, 7497366777,
  7221303140, 6943748141, 6664663506, 6384009371, 6101742088, 5817816129, 5532182043, 5244798257, 4955592767, 4664503617,
  4371463599, 4076398987, 3779228855, 3479864502, 3178207041, 2874150521, 2567563371, 2258304028, 1946209622, 1631089545,
  1312719843, 990826708, 665074779, 335036428, 0]

private def c172_out : List Nat :=
[0, 275921443, 551248588, 825981418, 1100119916, 1373664064, 1646613846, 1918969245, 2190730244, 2461896827,
  2732468977, 3002446677, 3271829911, 3540618663, 3808812916, 4076412654, 4343417861, 4609828522, 4875644620, 5140866140,
  5405493066, 5669525382, 5932963073, 6195806123, 6458054517, 6719708240, 6980767277, 7241231613, 7501101232, 7760376120,
  8019056262, 8277141644, 8534632251, 8791528068, 9047829081, 9303535276, 9558646639, 9813163155, 10067084811, 10320411592,
  10573143485, 10825280476, 11076822551, 11327769697, 11578121900, 11827879146, 12077041423, 12325608717, 12573581015, 12820958304,
  13067740571, 13313927803, 13559519987, 13804517111, 14048919161, 14292726125, 14535937991, 14778554746, 15020576377, 15262002873,
  15502834221, 15743070408, 15982711423, 16221757253, 16460207886, 16698063311, 16935323515, 17171988486, 17408058212, 17643532682,
  17878411883, 18112695804, 18346384432, 18579477756, 18811975765, 19043878446, 19275185787, 19505897777, 19736014404, 19965535656,
  20194461521, 20422791987, 20650527042, 20877666675, 21104210873, 21330159625, 21555512918, 21780270741, 22004433081, 22227999927,
  22450971266, 22673347087, 22895127377, 23116312124, 23336901316, 23556894941, 23776292986, 23995095440, 24213302290, 24430913524,
  24647929130, 24864349095, 25080173407, 25295402054, 25510035024, 25724072304, 25937513882, 26150359746, 26362609884, 26574264283,
  26785322931, 26995785816, 27205652926, 27414924249, 27623599772, 27831679483, 28039163371, 28246051423, 28452343628, 28658039973,
  28863140447, 29067645037, 29271553732, 29474866520, 29677583390, 29879704330, 30081229329, 30282158375, 30482491457, 30682228563,
  30881369683, 31079914805, 31277863918, 31475217012, 31671974075, 31868135097, 32063700068, 32258668977, 32453041813, 32646818567,
  32839999228, 33032583787, 33224572233, 33415964557, 33606760750, 33796960802, 33986564703, 34175572445, 34363984019, 34551799416,
  34739018627, 34925641643, 35111668457, 35297099060, 35481933444, 35666171601, 35849813524, 36032859205, 36215308637, 36397161813,
  36578418726, 36759079369, 36939143735, 37118611818, 37297483612, 37475759110, 37653438307, 37830521197, 38007007775, 38182898035,
  38358191973, 38532889583, 38706990860, 38880495800, 39053404399, 39225716653, 39397432557, 39568552108, 39739075302, 39909002136,
  40078332606, 40247066709, 40415204443, 40582745804, 40749690790, 40916039399, 41081791629, 41246947477, 41411506941, 41575470020,
  41738836712, 41901607016, 42063780930, 42225358453, 42386339584, 42546724322, 42706512666, 42865704616, 43024300170, 43182299329,
  43339702091, 43496508457, 43652718426, 43808331998, 43963349173, 44117769950, 44271594330, 44424822312, 44577453896, 44729489083,
  44880927872, 45031770263, 45182016256, 45331665851, 45480719047, 45629175845, 45777036244, 45924300243, 46070967842, 46217039040,
  46362513836, 46507392229, 46651674218, 46795359801, 46938448977, 47080941744, 47222838100, 47364138042, 47504841567, 47644948672,
  47784459354, 47923373608, 48061691431, 48199412817, 48336537762, 48473066260, 48608998304, 48744333888, 48879073004, 49013215644,
  49146761799, 49279711460, 49412064616, 49543821256, 49674981369, 49805544941, 49935511960, 50064882411, 50193656280, 50321833552,
  50449414212, 50576398244, 50702785632, 50828576360, 50953770411, 51078367769, 51202368416, 51325772335, 51448579510, 51570789923,
  51692403557, 51813420395, 51933840419, 52053663613, 52172889960, 52291519443, 52409552046, 52526987753, 52643826548, 52760068415,
  52875713339, 52990761305, 53105212298, 53219066304, 53332323309, 53444983300, 53557046264, 53668512189, 53779381063, 53889652874,
  53999327612, 54108405266, 54216885827, 54324769286, 54432055634, 54538744864, 54644836968, 54750331940, 54855229774, 54959530464,
  55063234007, 55166340398, 55268849634, 55370761713, 55472076633, 55572794393, 55672914993, 55772438433, 55871364715, 55969693840,
  56067425812, 56164560633, 56261098308, 56357038841, 56452382239, 56547128507, 56641277653, 56734829684, 56827784609, 56920142438,
  57011903180, 57103066846, 57193633447, 57283602996, 57372975505, 57461750987, 57549929457, 57637510930, 57724495421, 57810882946,
  57896673521, 57981867164, 58066463893, 58150463726, 58233866682, 58316672781, 58398882043, 58480494488, 58561510138, 58641929014,
  58721751139, 58800976535, 58879605226, 58957637235, 59035072586, 59111911303, 59188153411, 59263798934, 59338847898, 59413300329,
  59487156252, 59560415693, 59633078679, 59705145235, 59776615388, 59847489164, 59917766589, 59987447690, 60056532493, 60125021024,
  60192913309, 60260209374, 60326909244, 60393012946, 60458520504, 60523431943, 60587747287, 60651466560, 60714589786, 60777116987,
  60839048186, 60900383404, 60961122663, 61021265982, 61080813381, 61139764879, 61198120492, 61255880238, 61313044132, 61369612189,
  61425584421, 61480960841, 61535741459, 61589926285, 61643515326, 61696508588, 61748906076, 61800707793, 61851913740, 61902523917,
  61952538320, 62001956945, 62050779785, 62099006831, 62146638071, 62193673491, 62240113075, 62285956803, 62331204654, 62375856602,
  62419912620, 62463372677, 62506236738, 62548504766, 62590176719, 62631252552, 62671732216, 62711615659, 62750902823, 62789593646,
  62827688062, 62865186000, 62902087383, 62938392130, 62974100154, 63009211362, 63043725654, 63077642925, 63110963063, 63143685948,
  63175811452, 63207339440, 63238269768, 63268602282, 63298336837, 63327473297, 63356011535, 63383951434, 63411292889, 63438035803,
  63464180086, 63489725657, 63514672442, 63539020374, 63562769394, 63585919450, 63608470497, 63630422497, 63651775418, 63672529235,
  63692683930, 63712239490, 63731195909, 63749553187, 63767311330, 63784470348, 63801030258, 63816991082, 63832352848, 63847115588,
  63861279341, 63874844150, 63887810063, 63900177133, 63911945416, 63923114974, 63933685873, 63943658182, 63953031973, 63961807324,
  63969984315, 63977563030, 63984543556, 63990925984, 63996710408, 64001896924, 64006485633, 64010476637, 64013870041, 64016665952,
  64018864480, 64020465740, 64021469846, 64021876914, 64021687062, 64020900409, 64019517077, 64017537189, 64014960869, 64011788243,
  64008019437, 64003654579, 63998693796, 63993137218, 63986984974, 63980237194, 63972894009, 63964955548, 63956421943, 63947293323,
  63937569819, 63927251560, 63916338675, 63904831293, 63892729542, 63880033548, 63866743438, 63852859336, 63838381366, 63823309650,
  63807644308, 63791385458, 63774533218, 63757087702, 63739049023, 63720417295, 63701192633, 63681375151, 63660964960, 63639962166,
  63618366873, 63596179181, 63573399186, 63550026980, 63526062655, 63501506296, 63476357986, 63450617802, 63424285816, 63397362096,
  63369846703, 63341739694, 63313041121, 63283751029, 63253869458, 63223396442, 63192332008, 63160676178, 63128428966, 63095590380,
  63062160423, 63028139091, 62993526372, 62958322247, 62922526688, 62886139659, 62849161116, 62811591007, 62773429270, 62734675834,
  62695330619, 62655393535, 62614864483, 62573743352, 62532030022, 62489724362, 62446826232, 62403335477, 62359251932, 62314575420,
  62269305750, 62223442720, 62176986114, 62129935703, 62082291242, 62034052474, 61985219125, 61935790908, 61885767517, 61835148633,
  61783933917, 61732123015, 61679715553, 61626711139, 61573109362, 61518909791, 61464111974, 61408715438, 61352719687, 61296124203,
  61238928442, 61181131836, 61122733789, 61063733680, 61004130857, 60943924640, 60883114316, 60821699140, 60759678332, 60697051076,
  60633816516, 60569973756, 60505521855, 60440459828, 60374786639, 60308501199, 60241602362, 60174088920, 60105959596, 60037213039,
  59967847815, 59897862397, 59827255150, 59756024310, 59684171258, 59611697356, 59538603950, 59464892724, 59390565512, 59315623588,
  59240068207, 59163900583, 59087121937, 59009733470, 58931736368, 58853131797, 58773920880, 58694104748, 58613684513, 58532661271,
  58451036099, 58368810029, 58285984049, 58202559182, 58118536487, 58033916897, 57948701299, 57862890672, 57776485948, 57689488069,
  57601898098, 57513716884, 57424945228, 57335583943, 57245633878, 57155095808, 57063970489, 56972258658, 56879961034, 56787078315,
  56693611212, 56599560417, 56504926572, 56409710299, 56313912234, 56217532991, 56120573228, 56023033521, 55924914333, 55826216169,
  55726939515, 55627085382, 55526653761, 55425645110, 55324059867, 55221898449, 55119161254, 55015848658, 54911961017, 54807498666,
  54702461884, 54596850965, 54490666180, 54383907780, 54276575993, 54168671027, 54060193030, 53951142165, 53841518572, 53731322370,
  53620553654, 53509212459, 53397298833, 53284812803, 53171754371, 53058123515, 52943920190, 52829144325, 52713795824, 52597874528,
  52481380291, 52364312943, 52246672288, 52128458102, 52009670137, 51890308626, 51770374200, 51649866432, 51528784952, 51407129275,
  51284898886, 51162093331, 51038712036, 50914754396, 50790220328, 50665109160, 50539420189, 50413152680, 50286305864, 50158878939,
  50030871067, 49902281477, 49773109261, 49643353474, 49513013135, 49382087330, 49250575001, 49118475050, 48985786448, 48852508015,
  48718638865, 48584177843, 48449123637, 48313474891, 48177230203, 48040388122, 47902947271, 47764906102, 47626263015, 47487016359,
  47347164428, 47206705592, 47065638034, 46923959876, 46781669182, 46638764153, 46495242831, 46351102889, 46206342249, 46060958691,
  45914949792, 45768313294, 45621046601, 45473147339, 45324612715, 45175440074, 45025626611, 44875169414, 44724065497, 44572311749,
  44419904929, 44266841705, 44113118626, 43958732119, 43803678494, 43647953893, 43491554458, 43334476030, 43176714290, 43018264748,
  42859122733, 42699283377, 42538741610, 42377492136, 42215529427, 42052847698, 41889440957, 41725302828, 41560426612, 41394805257,
  41228431325, 41061296950, 40893393796, 40724713001, 40555245138, 40384980070, 40213906895, 40042013829, 39869288048, 39695715500,
  39521280623, 39345965996, 39169751812, 38992614243, 38815092310, 38637184307, 38458888503, 38280203158, 38101188111, 37921870608,
  37742156228, 37562043168, 37381525339, 37200605166, 37019280790, 36837550331, 36655411888, 36472859154, 36289894580, 36106516205,
  35922722048, 35738510107, 35553873836, 35368806606, 35183315459, 34997407522, 34811062184, 34624272586, 34437055275, 34249403360,
  34061319380, 33872825024, 33683884517, 33494490715, 33304646110, 33114358129, 32923614567, 32732412994, 32540750942, 32348625933,
  32156035447, 31962982039, 31769463159, 31575471054, 31381003068, 31186061789, 30990644529, 30794759207, 30598392442, 30401525246,
  30204165559, 30006310496, 29808050751, 29609212020, 29409874586, 29210035434, 29009691509, 28808839712, 28607476902, 28405599894,
  28203205459, 28000284418, 27796839356, 27592866901, 27388363632, 27183326079, 26977750718, 26771627783, 26564959844, 26357743215,
  26149974167, 25941648887, 25732757050, 25523301211, 25313277401, 25102681560, 24891509576, 24679757270, 24467420393, 24254494625,
  24040968647, 23826844927, 23612118922, 23396786008, 23180841480, 22964280551, 22747186122, 22529626566, 22311420539, 22092577647,
  21873077605, 21652914907, 21432099335, 21210609793, 20988440482, 20765680512, 20542228684, 20318078810, 20093224607, 19867659630,
  19641377316, 19414370980, 19186650911, 18958192939, 18728989934, 18499034570, 18268337394, 18036872717, 17804632739, 17571628159,
  17337832029, 17103293531, 16867965796, 16631820557, 16394848797, 16157041228, 15918388340, 15678901231, 15438548977, 15197321283,
  14955207594, 14712197016, 14468300845, 14223485051, 13977737762, 13731046772, 13483433806, 13234869696, 12985289039, 12734732364,
  12483173178, 12230574344, 11976961699, 11722275059, 11466549823, 11209711569, 10951781471, 10692730708, 10432538427, 10171188685,
  9908657175, 9644918384, 9379953376, 9113738476, 8846249142, 8577461602, 8307343496, 8035890735, 7763047932, 7488783196,
  7213062903, 6935851247, 6657109956, 6376799164, 6094875224, 5811292608, 5526001865, 5238961422, 4950099275, 4659353468,
  4366656793, 4071935524, 3775108735, 3476087725, 3174773607, 2871060431, 2564816624, 2255900624, 1944149562, 1629372828,
  1311346470, 989796678, 664388092, 334693084, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 924 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 794 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 116980683 117887510 1000000 tailC_130_1024 794 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 704996709417 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    704996709417 * 906827 ^ 250 ≤ 17 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 17 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 924, (runPrimalTours 924 130 1024 250 (gsInitList180 924)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 924) (b := 130) (epsP := 1024) (s_sub_b := 794) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 116980683) (bp := 117887510) (p := 906827) (q := 1000000)
    (D := 1000000000) (A := 704996709417) (B := 17) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 924 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 754) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 924 170 44000 5 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 754) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 924 170 44000 19 u130 = c170_out := by
  have ha0 : runPrimalTours 924 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 924 170 44000 19 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 924 170 44000 t u130) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 924 170 44000 14 5 u130).trans
        ((congrArg (runPrimalTours 924 170 44000 5) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 924 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 753) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 924 172 44000 1 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 752) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 924 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 924 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 274878357 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 924 W14_D_FIN W14_EPS_172 (runCone 924 w14OuterCone c172_out) = 274878357 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 274878357 D24 (36119877 * 36119877) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 924 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 924 924 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 924 924 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 924, (gsSchedUQ24_180 924 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 924 w14OuterStages = (runPrimalTours 924 172 W14_EPS_172 1 (runPrimalTours 924 171 W14_EPS_172 7 (runPrimalTours 924 170 W14_EPS_172 19 (runPrimalTours 924 130 W14_EPS_PRE 250 (gsInitList180 924))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 924 w14OuterStages = (runPrimalTours 924 172 44000 1 (runPrimalTours 924 171 44000 7 (runPrimalTours 924 170 44000 19 (runPrimalTours 924 130 1024 250 (gsInitList180 924))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 924, (runPrimalTours 924 170 44000 19 (runPrimalTours 924 130 1024 250 (gsInitList180 924))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h_stage0_le r hr
  have h2 : ∀ r ≤ 924, (runPrimalTours 924 171 44000 7 (runPrimalTours 924 170 44000 19 (runPrimalTours 924 130 1024 250 (gsInitList180 924)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 924 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 924) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 924) (le_refl 924)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 924) (le_refl 924)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 274878357 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 924 W14_D_FIN W14_EPS_172
            (runCone 924 w14OuterCone (gsSchedUQ24_180 924 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 924 W14_D_FIN W14_EPS_172 (runCone 924 w14OuterCone c172_out) := hmono_n
      _ = 274878357 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((274878357 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((36119877 * 36119877 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
