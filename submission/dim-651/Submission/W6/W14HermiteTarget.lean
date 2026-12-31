import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 651` Hermite Multiplier (`gamma = 3209081 / 10000 = 320.908100`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x9 -> 171x3 -> 172x16` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `193647787` (`gamma_exact = 320.907775 <= 320.908100`).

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
def W14_GAMMA_NUM : Nat := 3209081
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 9 W14_EPS_172
  , .primal 171 3 W14_EPS_172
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
[0, 1641827200, 3278602624, 4910326272, 6536998144, 8158618240, 9775186560, 11386703104, 12993167872, 14594580864,
  16190942080, 17782251520, 19368509184, 20949715072, 22525869184, 24096971520, 25663022080, 27224020864, 28779967872, 30330863104,
  31876706560, 33417498240, 34953238144, 36483926272, 38009562624, 39530147200, 41045680000, 42556161024, 44061590272, 45561967744,
  47057293440, 48547567360, 50032789504, 51512959872, 52988078464, 54458145280, 55923160320, 57383123584, 58838035072, 60287894784,
  61732702720, 63172458880, 64607163264, 66036815872, 67461416704, 68880965760, 70295463040, 71704908544, 73109302272, 74508644224,
  75902934400, 77292172800, 78676359424, 80055494272, 81429577344, 82798608640, 84162588160, 85521515904, 86875391872, 88224216064,
  89567988480, 90906709120, 92240377984, 93568995072, 94892560384, 96211073920, 97524535680, 98832945664, 100136303872, 101434610304,
  102727864960, 104016067840, 105299218944, 106577318272, 107850365824, 109118361600, 110381305600, 111639197824, 112892038272, 114139826944,
  115382563840, 116620248960, 117852882304, 119080463872, 120302993664, 121520471680, 122732897920, 123940272384, 125142595072, 126339865984,
  127532085120, 128719252480, 129901368064, 131078431872, 132250443904, 133417404160, 134579312640, 135736169344, 136887974272, 138034727424,
  139176428800, 140313078400, 141444676224, 142571222272, 143692716544, 144809159040, 145920549760, 147026888704, 148128175872, 149224411264,
  150315594880, 151401726720, 152482806784, 153558835072, 154629811584, 155695736320, 156756609280, 157812430464, 158863199872, 159908917504,
  160949583360, 161985197440, 163015759744, 164041270272, 165061729024, 166077136000, 167087491200, 168092794624, 169093046272, 170088246144,
  171078394240, 172063490560, 173043535104, 174018527872, 174988468864, 175953358080, 176913195520, 177867981184, 178817715072, 179762397184,
  180702027520, 181636606080, 182566132864, 183490607872, 184410031104, 185324402560, 186233722240, 187137990144, 188037206272, 188931370624,
  189820483200, 190704544000, 191583553024, 192457510272, 193326415744, 194190269440, 195049071360, 195902821504, 196751519872, 197595166464,
  198433761280, 199267304320, 200095795584, 200919235072, 201737622784, 202550958720, 203359242880, 204162475264, 204960655872, 205753784704,
  206541861760, 207324887040, 208102860544, 208875782272, 209643652224, 210406470400, 211164236800, 211916951424, 212664614272, 213407225344,
  214144784640, 214877292160, 215604747904, 216327151872, 217044504064, 217756804480, 218464053120, 219166249984, 219863395072, 220555488384,
  221242529920, 221924519680, 222601457664, 223273343872, 223940178304, 224601960960, 225258691840, 225910370944, 226556998272, 227198573824,
  227835097600, 228466569600, 229092989824, 229714358272, 230330674944, 230941939840, 231548152960, 232149314304, 232745423872, 233336481664,
  233922487680, 234503441920, 235079344384, 235650195072, 236215993984, 236776741120, 237332436480, 237883080064, 238428671872, 238969211904,
  239504700160, 240035136640, 240560521344, 241080854272, 241596135424, 242106364800, 242611542400, 243111668224, 243606742272, 244096764544,
  244581735040, 245061653760, 245536520704, 246006335872, 246471099264, 246930810880, 247385470720, 247835078784, 248279635072, 248719139584,
  249153592320, 249582993280, 250007342464, 250426639872, 250840885504, 251250079360, 251654221440, 252053311744, 252447350272, 252836337024,
  253220272000, 253599155200, 253972986624, 254341766272, 254705494144, 255064170240, 255417794560, 255766367104, 256109887872, 256448356864,
  256781774080, 257110139520, 257433453184, 257751715072, 258064925184, 258373083520, 258676190080, 258974244864, 259267247872, 259555199104,
  259838098560, 260115946240, 260388742144, 260656486272, 260919178624, 261176819200, 261429408000, 261676945024, 261919430272, 262156863744,
  262389245440, 262616575360, 262838853504, 263056079872, 263268254464, 263475377280, 263677448320, 263874467584, 264066435072, 264253350784,
  264435214720, 264612026880, 264783787264, 264950495872, 265112152704, 265268757760, 265420311040, 265566812544, 265708262272, 265844660224,
  265976006400, 266102300800, 266223543424, 266339734272, 266450873344, 266556960640, 266657996160, 266753979904, 266844911872, 266930792064,
  267011620480, 267087397120, 267158121984, 267223795072, 267284416384, 267339985920, 267390503680, 267435969664, 267476383872, 267511746304,
  267542056960, 267567315840, 267587522944, 267602678272, 267612781824, 267617833600, 267617833600, 267612781824, 267602678272, 267587522944,
  267567315840, 267542056960, 267511746304, 267476383872, 267435969664, 267390503680, 267339985920, 267284416384, 267223795072, 267158121984,
  267087397120, 267011620480, 266930792064, 266844911872, 266753979904, 266657996160, 266556960640, 266450873344, 266339734272, 266223543424,
  266102300800, 265976006400, 265844660224, 265708262272, 265566812544, 265420311040, 265268757760, 265112152704, 264950495872, 264783787264,
  264612026880, 264435214720, 264253350784, 264066435072, 263874467584, 263677448320, 263475377280, 263268254464, 263056079872, 262838853504,
  262616575360, 262389245440, 262156863744, 261919430272, 261676945024, 261429408000, 261176819200, 260919178624, 260656486272, 260388742144,
  260115946240, 259838098560, 259555199104, 259267247872, 258974244864, 258676190080, 258373083520, 258064925184, 257751715072, 257433453184,
  257110139520, 256781774080, 256448356864, 256109887872, 255766367104, 255417794560, 255064170240, 254705494144, 254341766272, 253972986624,
  253599155200, 253220272000, 252836337024, 252447350272, 252053311744, 251654221440, 251250079360, 250840885504, 250426639872, 250007342464,
  249582993280, 249153592320, 248719139584, 248279635072, 247835078784, 247385470720, 246930810880, 246471099264, 246006335872, 245536520704,
  245061653760, 244581735040, 244096764544, 243606742272, 243111668224, 242611542400, 242106364800, 241596135424, 241080854272, 240560521344,
  240035136640, 239504700160, 238969211904, 238428671872, 237883080064, 237332436480, 236776741120, 236215993984, 235650195072, 235079344384,
  234503441920, 233922487680, 233336481664, 232745423872, 232149314304, 231548152960, 230941939840, 230330674944, 229714358272, 229092989824,
  228466569600, 227835097600, 227198573824, 226556998272, 225910370944, 225258691840, 224601960960, 223940178304, 223273343872, 222601457664,
  221924519680, 221242529920, 220555488384, 219863395072, 219166249984, 218464053120, 217756804480, 217044504064, 216327151872, 215604747904,
  214877292160, 214144784640, 213407225344, 212664614272, 211916951424, 211164236800, 210406470400, 209643652224, 208875782272, 208102860544,
  207324887040, 206541861760, 205753784704, 204960655872, 204162475264, 203359242880, 202550958720, 201737622784, 200919235072, 200095795584,
  199267304320, 198433761280, 197595166464, 196751519872, 195902821504, 195049071360, 194190269440, 193326415744, 192457510272, 191583553024,
  190704544000, 189820483200, 188931370624, 188037206272, 187137990144, 186233722240, 185324402560, 184410031104, 183490607872, 182566132864,
  181636606080, 180702027520, 179762397184, 178817715072, 177867981184, 176913195520, 175953358080, 174988468864, 174018527872, 173043535104,
  172063490560, 171078394240, 170088246144, 169093046272, 168092794624, 167087491200, 166077136000, 165061729024, 164041270272, 163015759744,
  161985197440, 160949583360, 159908917504, 158863199872, 157812430464, 156756609280, 155695736320, 154629811584, 153558835072, 152482806784,
  151401726720, 150315594880, 149224411264, 148128175872, 147026888704, 145920549760, 144809159040, 143692716544, 142571222272, 141444676224,
  140313078400, 139176428800, 138034727424, 136887974272, 135736169344, 134579312640, 133417404160, 132250443904, 131078431872, 129901368064,
  128719252480, 127532085120, 126339865984, 125142595072, 123940272384, 122732897920, 121520471680, 120302993664, 119080463872, 117852882304,
  116620248960, 115382563840, 114139826944, 112892038272, 111639197824, 110381305600, 109118361600, 107850365824, 106577318272, 105299218944,
  104016067840, 102727864960, 101434610304, 100136303872, 98832945664, 97524535680, 96211073920, 94892560384, 93568995072, 92240377984,
  90906709120, 89567988480, 88224216064, 86875391872, 85521515904, 84162588160, 82798608640, 81429577344, 80055494272, 78676359424,
  77292172800, 75902934400, 74508644224, 73109302272, 71704908544, 70295463040, 68880965760, 67461416704, 66036815872, 64607163264,
  63172458880, 61732702720, 60287894784, 58838035072, 57383123584, 55923160320, 54458145280, 52988078464, 51512959872, 50032789504,
  48547567360, 47057293440, 45561967744, 44061590272, 42556161024, 41045680000, 39530147200, 38009562624, 36483926272, 34953238144,
  33417498240, 31876706560, 30330863104, 28779967872, 27224020864, 25663022080, 24096971520, 22525869184, 20949715072, 19368509184,
  17782251520, 16190942080, 14594580864, 12993167872, 11386703104, 9775186560, 8158618240, 6536998144, 4910326272, 3278602624,
  1641827200, 0]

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
[0, 234715498, 468711519, 701988065, 934545138, 1166382738, 1397500866, 1627899523, 1857578710, 2086538428,
  2314778677, 2542299458, 2769100771, 2995182615, 3220544991, 3445187898, 3669111336, 3892315305, 4114799803, 4336564830,
  4557610385, 4777936466, 4997543072, 5216430201, 5434597852, 5652046022, 5868774710, 6084783913, 6300073629, 6514643856,
  6728494591, 6941625832, 7154037575, 7365729818, 7576702558, 7786955792, 7996489517, 8205303729, 8413398426, 8620773604,
  8827429260, 9033365391, 9238581993, 9443079063, 9646856598, 9849914595, 10052253050, 10253871960, 10454771322, 10654951133,
  10854411390, 11053152090, 11251173231, 11448474809, 11645056822, 11840919268, 12036062145, 12230485450, 12424189181, 12617173337,
  12809437916, 13000982916, 13191808337, 13381914177, 13571300435, 13759967111, 13947914205, 14135141717, 14321649646, 14507437993,
  14692506759, 14876855945, 15060485551, 15243395580, 15425586033, 15607056911, 15787808218, 15967839955, 16147152126, 16325744734,
  16503617782, 16680771274, 16857205213, 17032919604, 17207914452, 17382189761, 17555745536, 17728581783, 17900698507, 18072095714,
  18242773410, 18412731601, 18581970293, 18750489494, 18918289210, 19085369449, 19251730217, 19417371522, 19582293372, 19746495775,
  19909978738, 20072742269, 20234786376, 20396111067, 20556716351, 20716602235, 20875768727, 21034215836, 21191943569, 21348951935,
  21505240941, 21660810594, 21815660903, 21969791874, 22123203514, 22275895829, 22427868826, 22579122511, 22729656889, 22879471965,
  23028567743, 23176944227, 23324601421, 23471539326, 23617757945, 23763257278, 23908037325, 24052098085, 24195439556, 24338061735,
  24479964617, 24621148197, 24761612467, 24901357419, 25040383043, 25178689326, 25316276255, 25453143815, 25589291989, 25724720760,
  25859430109, 25993420017, 26126690464, 26259241428, 26391072888, 26522184823, 26652577210, 26782250027, 26911203251, 27039436860,
  27166950831, 27293745142, 27419819771, 27545174697, 27669809899, 27793725356, 27916921048, 28039396956, 28161153061, 28282189345,
  28402505792, 28522102385, 28640979109, 28759135951, 28876572897, 28993289935, 29109287055, 29224564247, 29339121503, 29452958816,
  29566076180, 29678473591, 29790151046, 29901108543, 30011346082, 30120863664, 30229661291, 30337738968, 30445096700, 30551734494,
  30657652359, 30762850305, 30867328343, 30971086487, 31074124752, 31176443154, 31278041710, 31378920439, 31479079362, 31578518501,
  31677237879, 31775237521, 31872517452, 31969077700, 32064918292, 32160039259, 32254440631, 32348122439, 32441084716, 32533327495,
  32624850811, 32715654700, 32805739197, 32895104339, 32983750164, 33071676710, 33158884015, 33245372119, 33331141061, 33416190880,
  33500521616, 33584133310, 33667026001, 33749199729, 33830654533, 33911390453, 33991407528, 34070705796, 34149285295, 34227146062,
  34304288134, 34380711545, 34456416330, 34531402522, 34605670152, 34679219250, 34752049844, 34824161961, 34895555626, 34966230861,
  35036187686, 35105426119, 35173946175, 35241747866, 35308831201, 35375196186, 35440842824, 35505771113, 35569981049, 35633472623,
  35696245822, 35758300628, 35819637018, 35880254964, 35940154433, 35999335387, 36057797780, 36115541562, 36172566675, 36228873054,
  36284460627, 36339329314, 36393479026, 36446909667, 36499621130, 36551613299, 36602886048, 36653439240, 36703272726, 36752386345,
  36800779922, 36848453268, 36895406179, 36941638435, 36987149797, 37031940046, 37076008979, 37119356412, 37161982176, 37203886119,
  37245068104, 37285528015, 37325265747, 37364281209, 37402574325, 37440145033, 37476993284, 37513119043, 37548522288, 37583203009,
  37617161208, 37650396898, 37682910105, 37714700864, 37745769223, 37776115238, 37805738975, 37834640510, 37862819929, 37890277325,
  37917012800, 37943026464, 37968318434, 37992888835, 38016737799, 38039865465, 38062271977, 38083957485, 38104922145, 38125166119,
  38144689572, 38163492674, 38181575599, 38198938525, 38215581634, 38231505115, 38246709171, 38261194005, 38274959821, 38288006825,
  38300335223, 38311945221, 38322837026, 38333010842, 38342466879, 38351205345, 38359226446, 38366530385, 38373117363, 38378987578,
  38384141225, 38388578495, 38392299575, 38395304648, 38397593892, 38399167481, 38400025583, 38400168360, 38399595968, 38398308558,
  38396306275, 38393589258, 38390157638, 38386011538, 38381151071, 38375576341, 38369287444, 38362284465, 38354567477, 38346136544,
  38336991717, 38327133037, 38316560531, 38305274213, 38293274083, 38280560130, 38267132329, 38252990636, 38238134994, 38222565329,
  38206281548, 38189283544, 38171571188, 38153144336, 38134002821, 38114146457, 38093575038, 38072288334, 38050286093, 38027568040,
  38004133875, 37979983272, 37955115879, 37929531317, 37903229177, 37876209021, 37848470382, 37820012759, 37790835619, 37760938392,
  37730320472, 37698981214, 37666919933, 37634135903, 37600628353, 37566396465, 37531439374, 37495756163, 37459345862, 37422207441,
  37384339812, 37345741821, 37306412245, 37266349788, 37225553076, 37184020650, 37141750958, 37098742349, 37054993063, 37010501217,
  36965264795, 36919281627, 36872549370, 36825065468, 36776832044, 36727851266, 36678125182, 36627655679, 36576444689, 36524494108,
  36471806515, 36418383129, 36364225775, 36309336243, 36253716286, 36197367617, 36140291915, 36082490819, 36023965932, 35964718774,
  35904750872, 35844063717, 35782658762, 35720537421, 35657701071, 35594151002, 35529888516, 35464914875, 35399231304, 35332838988,
  35265739024, 35197932520, 35129420545, 35060204129, 34990284262, 34919661895, 34848337938, 34776313262, 34703588644, 34630164873,
  34556042697, 34481222824, 34405705920, 34329492609, 34252584148, 34174982310, 34096687459, 34017700031, 33938020303, 33857648507,
  33776584948, 33694829767, 33612383059, 33529245604, 33445417398, 33360898389, 33275688477, 33189787514, 33103195302, 33015911593,
  32927936221, 32839268835, 32749909031, 32659856354, 32569110431, 32477670696, 32385536528, 32292707391, 32199182548, 32104961645,
  32010043970, 31914428600, 31818114550, 31721100770, 31623386146, 31524969657, 31425850054, 31326026016, 31225496153, 31124259002,
  31022313197, 30919657122, 30816289081, 30712207298, 30607410179, 30501895916, 30395662213, 30288707104, 30181028434, 30072623779,
  29963490932, 29853627242, 29743030349, 29631697340, 29519625486, 29406811860, 29293253395, 29178946927, 29063889128, 28948076501,
  28831505430, 28714172144, 28596072715, 28477203060, 28357558881, 28237135880, 28115929368, 27993934447, 27871145999, 27747558669,
  27623166850, 27497964673, 27371945978, 27245104303, 27117432857, 26988924582, 26859571922, 26729366902, 26598301095, 26466365572,
  26333550852, 26199846847, 26065242789, 25929727180, 25793287602, 25655910648, 25517581768, 25378285066, 25238003055, 25096716294,
  24954402939, 24811038079, 24666592017, 24521670307, 24376280871, 24230410330, 24084039700, 23937176922, 23789819115, 23642056975,
  23493716201, 23344877080, 23195536599, 23045691706, 22895339305, 22744476259, 22593099385, 22441205458, 22288785302, 22135841505,
  21982370698, 21828369465, 21673834338, 21518761798, 21363142082, 21206977763, 21050265160, 20893000547, 20735180115, 20576793543,
  20417843390, 20258325692, 20098236394, 19937571387, 19776326495, 19614497476, 19452080013, 19289062793, 19125448288, 18961231960,
  18796409190, 18630975278, 18464925443, 18298342591, 18131295100, 17963601632, 17795271799, 17626285322, 17456636700, 17286335721,
  17115361297, 16943707635, 16771463851, 16598528753, 16424896160, 16250559796, 16075513223, 15899749886, 15723263108, 15546063186,
  15368125957, 15189444300, 15010010899, 14829836309, 14648894849, 14467178730, 14284698660, 14101427701, 13917415046, 13732613836,
  13546995815, 13360551978, 13173273047, 12985149526, 12796192525, 12606371133, 12415675068, 12224093790, 12031616418, 11838254264,
  11643973314, 11448761711, 11252607267, 11055531724, 10857505932, 10658464508, 10458448000, 10257429936, 10055373201, 9852303654,
  9648161135, 9442981068, 9236689058, 9029306305, 8820804019, 8611161376, 8400362466, 8188383016, 7975197549, 7760787167,
  7545128236, 7328196257, 7109967505, 6890409669, 6669518713, 6447239306, 6223539619, 5998386094, 5771742997, 5543572133,
  5313833722, 5082484209, 4849478169, 4614766263, 4378307045, 4140028651, 3899869283, 3657761912, 3413633016, 3167401906,
  2918980157, 2668269207, 2415163496, 2159531929, 1901233541, 1640106230, 1375960410, 1108573560, 837674020, 562930012,
  283921069, 0]

private def eVec130 : List Nat :=
[0, 6574816, 13135976, 19683349, 26216805, 32736214, 39241448, 45732377, 52208875, 58670813,
  65118066, 71550507, 77968011, 84370454, 90757711, 97129659, 103486174, 109827135, 116152420, 122461908,
  128755479, 135033012, 141294390, 147539492, 153768202, 159980402, 166175976, 172354807, 178516781, 184661782,
  190789697, 196900412, 202993815, 209069794, 215128237, 221169033, 227192072, 233197245, 239184443, 245153558,
  251104483, 257037110, 262951333, 268847048, 274724149, 280582531, 286422093, 292242730, 298044340, 303826823,
  309590077, 315334003, 321058500, 326763471, 332448816, 338114439, 343760243, 349386132, 354992011, 360577784,
  366143358, 371688640, 377213538, 382717958, 388201810, 393665004, 399107450, 404529058, 409929740, 415309409,
  420667976, 426005357, 431321465, 436616215, 441889524, 447141307, 452371481, 457579966, 462766678, 467931537,
  473074464, 478195378, 483294202, 488370856, 493425265, 498457351, 503467039, 508454252, 513418918, 518360962,
  523280311, 528176893, 533050636, 537901469, 542729322, 547534126, 552315810, 557074309, 561809553, 566521476,
  571210013, 575875097, 580516665, 585134651, 589728994, 594299630, 598846498, 603369536, 607868684, 612343882,
  616795071, 621222193, 625625190, 630004006, 634358583, 638688866, 642994800, 647276331, 651533406, 655765971,
  659973975, 664157366, 668316093, 672450106, 676559355, 680643792, 684703369, 688738039, 692747754, 696732468,
  700692137, 704626715, 708536159, 712420425, 716279470, 720113253, 723921732, 727704866, 731462616, 735194941,
  738901805, 742583167, 746238992, 749869243, 753473883, 757052878, 760606193, 764133794, 767635649, 771111725,
  774561990, 777986413, 781384964, 784757614, 788104334, 791425094, 794719869, 797988632, 801231356, 804448015,
  807638587, 810803046, 813941369, 817053535, 820139520, 823199305, 826232869, 829240192, 832221256, 835176042,
  838104532, 841006710, 843882561, 846732067, 849555215, 852351991, 855122382, 857866374, 860583956, 863275117,
  865939847, 868578134, 871189971, 873775348, 876334259, 878866695, 881372651, 883852121, 886305099, 888731581,
  891131564, 893505045, 895852020, 898172489, 900466450, 902733902, 904974847, 907189284, 909377216, 911538644,
  913673572, 915782002, 917863939, 919919388, 921948353, 923950842, 925926859, 927876413, 929799511, 931696162,
  933566375, 935410159, 937227525, 939018483, 940783045, 942521223, 944233029, 945918476, 947577579, 949210352,
  950816809, 952396966, 953950839, 955478445, 956979800, 958454923, 959903832, 961326545, 962723081, 964093462,
  965437706, 966755836, 968047872, 969313836, 970553751, 971767640, 972955527, 974117435, 975253388, 976363413,
  977447535, 978505778, 979538171, 980544740, 981525512, 982480515, 983409778, 984313330, 985191199, 986043416,
  986870011, 987671014, 988446457, 989196371, 989920789, 990619742, 991293263, 991941386, 992564145, 993161573,
  993733706, 994280577, 994802223, 995298679, 995769981, 996216167, 996637274, 997033341, 997404408, 997750516,
  998071706, 998368020, 998639503, 998886197, 999108147, 999305399, 999478000, 999625996, 999749435, 999848366,
  999922837, 999972900, 999998604, 1000000000, 999977141, 999930079, 999858867, 999763560, 999644211, 999500875,
  999333608, 999142467, 998927507, 998688786, 998426362, 998140293, 997830638, 997497455, 997140806, 996760750,
  996357347, 995930659, 995480748, 995007675, 994511502, 993992294, 993450112, 992885021, 992297085, 991686367,
  991052933, 990396848, 989718177, 989016986, 988293341, 987547309, 986778956, 985988349, 985175555, 984340642,
  983483679, 982604732, 981703871, 980781164, 979836680, 978870488, 977882657, 976873257, 975842358, 974790030,
  973716342, 972621365, 971505170, 970367828, 969209408, 968029983, 966829623, 965608400, 964366385, 963103650,
  961820267, 960516307, 959191842, 957846945, 956481688, 955096143, 953690382, 952264477, 950818502, 949352529,
  947866631, 946360880, 944835350, 943290112, 941725241, 940140809, 938536888, 936913553, 935270876, 933608930,
  931927789, 930227525, 928508211, 926769922, 925012729, 923236706, 921441927, 919628464, 917796390, 915945779,
  914076703, 912189236, 910283451, 908359420, 906417217, 904456914, 902478585, 900482302, 898468138, 896436165,
  894386456, 892319085, 890234122, 888131641, 886011714, 883874414, 881719812, 879547981, 877358992, 875152918,
  872929830, 870689801, 868432901, 866159203, 863868835, 861561927, 859238604, 856898994, 854543222, 852171411,
  849783686, 847380169, 844960980, 842526242, 840076073, 837610592, 835129918, 832634165, 830123452, 827597892,
  825057601, 822502691, 819933275, 817349464, 814751369, 812139100, 809512766, 806872476, 804218336, 801550453,
  798868933, 796173881, 793465400, 790743595, 788008567, 785260419, 782499251, 779725163, 776938256, 774138626,
  771326373, 768501593, 765664383, 762814838, 759953054, 757079124, 754193141, 751295200, 748385390, 745463805,
  742530534, 739585667, 736629294, 733661503, 730682381, 727692017, 724690496, 721677904, 718654327, 715619848,
  712574553, 709518523, 706451842, 703374592, 700286853, 697188707, 694080234, 690961512, 687832621, 684693639,
  681544644, 678385713, 675216922, 672038347, 668850063, 665652145, 662444667, 659227702, 656001324, 652765605,
  649520617, 646266431, 643003118, 639730748, 636449390, 633159115, 629859990, 626552083, 623235463, 619910195,
  616576348, 613233986, 609883175, 606523980, 603156466, 599780696, 596396735, 593004645, 589604488, 586196327,
  582780224, 579356238, 575924432, 572484865, 569037597, 565582687, 562120194, 558650176, 555172691, 551687796,
  548195550, 544696007, 541189224, 537675258, 534154162, 530625993, 527090804, 523548650, 519999583, 516443658,
  512880926, 509311441, 505735254, 502152417, 498562981, 494966996, 491364514, 487755584, 484140255, 480518577,
  476890599, 473256369, 469615936, 465975503, 462335070, 458694637, 455054204, 451413771, 447773338, 444132905,
  440492472, 436852039, 433211606, 429571173, 425930740, 422290307, 418649874, 415009441, 411369008, 407728575,
  404088142, 400447709, 396807276, 393166843, 389526410, 385885977, 382245544, 378605111, 374964678, 371324245,
  367683812, 364043379, 360402946, 356762513, 353122080, 349481647, 345841214, 342200781, 338560348, 334919915,
  331279482, 327639049, 323998616, 320358183, 316717750, 313077317, 309436884, 305796451, 302156018, 298515585,
  294875152, 291234719, 287594286, 283953852, 280313418, 276672984, 273032550, 269392116, 265751682, 262111248,
  258470814, 254830380, 251189946, 247549512, 243909078, 240268644, 236628210, 232987776, 229347342, 225706908,
  222066474, 218426040, 214785606, 211145172, 207504738, 203864304, 200223870, 196583436, 192943002, 189302568,
  185662134, 182021700, 178381266, 174740832, 171100398, 167459964, 163819530, 160179096, 156538662, 152898228,
  149257794, 145617360, 141976926, 138336492, 134696058, 131055624, 127415190, 123774756, 120134322, 116493888,
  112853454, 109213020, 105572586, 101932152, 98291718, 94651284, 91010850, 87370416, 83729982, 80089548,
  76449114, 72808680, 69168246, 65527812, 61887378, 58246944, 54606510, 50966076, 47325642, 43685208,
  40044774, 36404340, 32763906, 29123472, 25483038, 21842604, 18202170, 14561736, 10921302, 7280868,
  3640434, 0]

private def u130 : List Nat :=
[0, 234715499, 468711520, 701988066, 934545139, 1166382739, 1397500867, 1627899524, 1857578711, 2086538429,
  2314778679, 2542299460, 2769100773, 2995182617, 3220544993, 3445187900, 3669111338, 3892315307, 4114799805, 4336564833,
  4557610388, 4777936469, 4997543075, 5216430204, 5434597855, 5652046025, 5868774713, 6084783916, 6300073633, 6514643860,
  6728494595, 6941625836, 7154037579, 7365729822, 7576702562, 7786955796, 7996489521, 8205303733, 8413398431, 8620773609,
  8827429265, 9033365396, 9238581998, 9443079068, 9646856603, 9849914600, 10052253055, 10253871965, 10454771328, 10654951139,
  10854411396, 11053152096, 11251173237, 11448474815, 11645056828, 11840919274, 12036062151, 12230485456, 12424189188, 12617173344,
  12809437923, 13000982923, 13191808344, 13381914184, 13571300442, 13759967118, 13947914212, 14135141724, 14321649653, 14507438001,
  14692506767, 14876855953, 15060485559, 15243395588, 15425586041, 15607056919, 15787808226, 15967839963, 16147152134, 16325744742,
  16503617791, 16680771283, 16857205222, 17032919613, 17207914461, 17382189770, 17555745545, 17728581792, 17900698516, 18072095723,
  18242773419, 18412731610, 18581970303, 18750489504, 18918289220, 19085369459, 19251730227, 19417371532, 19582293382, 19746495785,
  19909978748, 20072742279, 20234786386, 20396111077, 20556716362, 20716602246, 20875768738, 21034215847, 21191943580, 21348951946,
  21505240952, 21660810605, 21815660914, 21969791885, 22123203525, 22275895840, 22427868837, 22579122523, 22729656901, 22879471977,
  23028567755, 23176944239, 23324601433, 23471539338, 23617757957, 23763257290, 23908037337, 24052098097, 24195439568, 24338061747,
  24479964629, 24621148209, 24761612480, 24901357432, 25040383056, 25178689339, 25316276268, 25453143828, 25589292002, 25724720773,
  25859430122, 25993420030, 26126690477, 26259241441, 26391072901, 26522184836, 26652577223, 26782250040, 26911203265, 27039436874,
  27166950845, 27293745156, 27419819785, 27545174711, 27669809913, 27793725370, 27916921062, 28039396970, 28161153075, 28282189359,
  28402505806, 28522102399, 28640979123, 28759135965, 28876572911, 28993289949, 29109287070, 29224564262, 29339121518, 29452958831,
  29566076195, 29678473606, 29790151061, 29901108558, 30011346097, 30120863679, 30229661306, 30337738983, 30445096715, 30551734509,
  30657652374, 30762850320, 30867328358, 30971086502, 31074124767, 31176443169, 31278041725, 31378920455, 31479079378, 31578518517,
  31677237895, 31775237537, 31872517468, 31969077716, 32064918308, 32160039275, 32254440647, 32348122455, 32441084732, 32533327511,
  32624850827, 32715654716, 32805739213, 32895104355, 32983750180, 33071676726, 33158884031, 33245372135, 33331141077, 33416190896,
  33500521632, 33584133326, 33667026017, 33749199745, 33830654549, 33911390470, 33991407545, 34070705813, 34149285312, 34227146079,
  34304288151, 34380711562, 34456416347, 34531402539, 34605670169, 34679219267, 34752049861, 34824161978, 34895555643, 34966230878,
  35036187703, 35105426136, 35173946192, 35241747883, 35308831218, 35375196203, 35440842841, 35505771130, 35569981066, 35633472640,
  35696245839, 35758300645, 35819637035, 35880254981, 35940154450, 35999335404, 36057797797, 36115541579, 36172566692, 36228873071,
  36284460644, 36339329331, 36393479043, 36446909684, 36499621147, 36551613316, 36602886065, 36653439257, 36703272743, 36752386362,
  36800779939, 36848453285, 36895406196, 36941638452, 36987149814, 37031940063, 37076008996, 37119356429, 37161982193, 37203886136,
  37245068121, 37285528032, 37325265764, 37364281226, 37402574342, 37440145050, 37476993301, 37513119060, 37548522305, 37583203026,
  37617161225, 37650396915, 37682910122, 37714700881, 37745769240, 37776115255, 37805738992, 37834640527, 37862819946, 37890277342,
  37917012817, 37943026481, 37968318451, 37992888852, 38016737816, 38039865482, 38062271994, 38083957502, 38104922162, 38125166136,
  38144689589, 38163492691, 38181575616, 38198938542, 38215581651, 38231505132, 38246709188, 38261194022, 38274959838, 38288006842,
  38300335240, 38311945238, 38322837043, 38333010859, 38342466896, 38351205362, 38359226463, 38366530402, 38373117380, 38378987595,
  38384141242, 38388578512, 38392299592, 38395304665, 38397593909, 38399167498, 38400025600, 38400168377, 38399595985, 38398308575,
  38396306292, 38393589275, 38390157655, 38386011555, 38381151088, 38375576358, 38369287461, 38362284482, 38354567494, 38346136561,
  38336991734, 38327133054, 38316560548, 38305274230, 38293274100, 38280560147, 38267132346, 38252990653, 38238135011, 38222565346,
  38206281565, 38189283561, 38171571205, 38153144353, 38134002838, 38114146473, 38093575054, 38072288350, 38050286109, 38027568056,
  38004133891, 37979983288, 37955115895, 37929531333, 37903229193, 37876209037, 37848470398, 37820012775, 37790835635, 37760938408,
  37730320488, 37698981230, 37666919949, 37634135919, 37600628369, 37566396481, 37531439390, 37495756179, 37459345878, 37422207457,
  37384339828, 37345741837, 37306412261, 37266349804, 37225553092, 37184020666, 37141750973, 37098742364, 37054993078, 37010501232,
  36965264810, 36919281642, 36872549385, 36825065483, 36776832059, 36727851281, 36678125197, 36627655694, 36576444704, 36524494123,
  36471806530, 36418383144, 36364225790, 36309336258, 36253716301, 36197367632, 36140291930, 36082490834, 36023965947, 35964718789,
  35904750887, 35844063731, 35782658776, 35720537435, 35657701085, 35594151016, 35529888530, 35464914889, 35399231318, 35332839002,
  35265739038, 35197932534, 35129420559, 35060204143, 34990284276, 34919661909, 34848337952, 34776313276, 34703588658, 34630164887,
  34556042711, 34481222838, 34405705934, 34329492622, 34252584161, 34174982323, 34096687472, 34017700044, 33938020316, 33857648520,
  33776584961, 33694829780, 33612383072, 33529245617, 33445417411, 33360898402, 33275688490, 33189787527, 33103195315, 33015911606,
  32927936234, 32839268848, 32749909044, 32659856366, 32569110443, 32477670708, 32385536540, 32292707403, 32199182560, 32104961657,
  32010043982, 31914428612, 31818114562, 31721100782, 31623386158, 31524969669, 31425850066, 31326026028, 31225496165, 31124259014,
  31022313209, 30919657133, 30816289092, 30712207309, 30607410190, 30501895927, 30395662224, 30288707115, 30181028445, 30072623790,
  29963490943, 29853627253, 29743030360, 29631697351, 29519625497, 29406811871, 29293253406, 29178946938, 29063889139, 28948076511,
  28831505440, 28714172154, 28596072725, 28477203070, 28357558891, 28237135890, 28115929378, 27993934457, 27871146009, 27747558679,
  27623166860, 27497964683, 27371945988, 27245104313, 27117432867, 26988924592, 26859571931, 26729366911, 26598301104, 26466365581,
  26333550861, 26199846856, 26065242798, 25929727189, 25793287611, 25655910657, 25517581777, 25378285075, 25238003064, 25096716303,
  24954402948, 24811038088, 24666592025, 24521670315, 24376280879, 24230410338, 24084039708, 23937176930, 23789819123, 23642056983,
  23493716209, 23344877088, 23195536607, 23045691714, 22895339313, 22744476267, 22593099393, 22441205466, 22288785309, 22135841512,
  21982370705, 21828369472, 21673834345, 21518761805, 21363142089, 21206977770, 21050265167, 20893000554, 20735180122, 20576793550,
  20417843397, 20258325699, 20098236401, 19937571394, 19776326502, 19614497482, 19452080019, 19289062799, 19125448294, 18961231966,
  18796409196, 18630975284, 18464925449, 18298342597, 18131295106, 17963601638, 17795271805, 17626285328, 17456636706, 17286335727,
  17115361303, 16943707640, 16771463856, 16598528758, 16424896165, 16250559801, 16075513228, 15899749891, 15723263113, 15546063191,
  15368125962, 15189444305, 15010010904, 14829836314, 14648894854, 14467178735, 14284698665, 14101427705, 13917415050, 13732613840,
  13546995819, 13360551982, 13173273051, 12985149530, 12796192529, 12606371137, 12415675072, 12224093794, 12031616422, 11838254268,
  11643973318, 11448761715, 11252607271, 11055531727, 10857505935, 10658464511, 10458448003, 10257429939, 10055373204, 9852303657,
  9648161138, 9442981071, 9236689061, 9029306308, 8820804022, 8611161379, 8400362469, 8188383019, 7975197552, 7760787169,
  7545128238, 7328196259, 7109967507, 6890409671, 6669518715, 6447239308, 6223539621, 5998386096, 5771742999, 5543572135,
  5313833724, 5082484211, 4849478171, 4614766265, 4378307047, 4140028652, 3899869284, 3657761913, 3413633017, 3167401907,
  2918980158, 2668269208, 2415163497, 2159531930, 1901233542, 1640106231, 1375960411, 1108573561, 837674021, 562930013,
  283921070, 0]

private def c170_out : List Nat :=
[0, 197603299, 394603193, 590999627, 786792548, 981981903, 1176567640, 1370549707, 1563928053, 1756702628,
  1948873383, 2140440269, 2331403239, 2521762245, 2711517242, 2900668184, 3089215027, 3277157727, 3464496242, 3651230530,
  3837360550, 4022886263, 4207807630, 4392124612, 4575837173, 4758945277, 4941448889, 5123347975, 5304642502, 5485332438,
  5665417752, 5844898413, 6023774393, 6202045664, 6379712199, 6556773972, 6733230957, 6909083131, 7084330471, 7258972955,
  7433010561, 7606443270, 7779271062, 7951493919, 8123111825, 8294124763, 8464532717, 8634335674, 8803533620, 8972126542,
  9140114429, 9307497270, 9474275055, 9640447775, 9806015422, 9970977989, 10135335469, 10299087856, 10462235146, 10624777334,
  10786714418, 10948046394, 11108773261, 11268895018, 11428411664, 11587323199, 11745629624, 11903330941, 12060427152, 12216918259,
  12372804265, 12528085174, 12682760990, 12836831717, 12990297360, 13143157924, 13295413414, 13447063836, 13598109196, 13748549500,
  13898384754, 14047614964, 14196240137, 14344260279, 14491675397, 14638485497, 14784690585, 14930290667, 15075285749, 15219675836,
  15363460934, 15506641047, 15649216180, 15791186337, 15932551522, 16073311737, 16213466984, 16353017265, 16491962581, 16630302932,
  16768038316, 16905168731, 17041694175, 17177614643, 17312930129, 17447640627, 17581746129, 17715246625, 17848142105, 17980432556,
  18112117963, 18243198311, 18373673581, 18503543754, 18632808808, 18761468718, 18889523459, 19016973001, 19143817313, 19270056361,
  19395690109, 19520718517, 19645141542, 19768959139, 19892171259, 20014777849, 20136778854, 20258174213, 20378963863, 20499147736,
  20618725760, 20737697858, 20856063949, 20973823947, 21090977760, 21207525290, 21323466435, 21438801086, 21553529128, 21667650439,
  21781164889, 21894072341, 22006372650, 22118065663, 22229151216, 22339629155, 22449499336, 22558761625, 22667415902, 22775462054,
  22882899978, 22989729578, 23095950767, 23201563465, 23306567602, 23410963114, 23514749945, 23617928047, 23720497378, 23822457905,
  23923809600, 24024552444, 24124686422, 24224211527, 24323127758, 24421435121, 24519133627, 24616223292, 24712704140, 24808576199,
  24903839505, 24998494098, 25092540024, 25185977333, 25278806081, 25371026327, 25462638136, 25553641578, 25644036725, 25733823655,
  25823002449, 25911573192, 25999535974, 26086890887, 26173638027, 26259777494, 26345309391, 26430233825, 26514550904, 26598260740,
  26681363447, 26763859145, 26845747953, 26927029993, 27007705389, 27087774266, 27167236753, 27246092979, 27324343076, 27401987177,
  27479025415, 27555457926, 27631284847, 27706506315, 27781122468, 27855133445, 27928539386, 28001340430, 28073536718, 28145128390,
  28216115586, 28286498446, 28356277110, 28425451717, 28494022406, 28561989315, 28629352582, 28696112343, 28762268733, 28827821887,
  28892771936, 28957119012, 29020863243, 29084004758, 29146543681, 29208480139, 29269814262, 29330546176, 29390676006, 29450203871,
  29509129889, 29567454174, 29625176836, 29682297981, 29738817714, 29794736136, 29850053343, 29904769427, 29958884474, 30012398567,
  30065311782, 30117624190, 30169335858, 30220446846, 30270957208, 30320866993, 30370176244, 30418884996, 30466993280, 30514501118,
  30561408529, 30607715523, 30653422103, 30698528265, 30743033996, 30786939276, 30830244075, 30872948356, 30915052073, 30956555169,
  30997457579, 31037759228, 31077460031, 31116559893, 31155058707, 31192956358, 31230252720, 31266947652, 31303041004, 31338532613,
  31373422303, 31407709885, 31441395157, 31474477904, 31506957895, 31538834886, 31570108617, 31600778812, 31630845181, 31660307416,
  31689165192, 31717418166, 31745065978, 31772108247, 31798544574, 31824374539, 31849597702, 31874213601, 31898221751, 31921621644,
  31944412747, 31966594501, 31988166320, 32009127592, 32029477674, 32049215894, 32068341547, 32086853896, 32104752168, 32122035552,
  32138703199, 32154754218, 32170187674, 32185002584, 32199197916, 32212772584, 32225725444, 32238055287, 32249760837, 32260840741,
  32271293563, 32281117770, 32290311722, 32298873646, 32306804979, 32314107139, 32320781888, 32326831137, 32332256231, 32337058496,
  32341239215, 32344799677, 32347741153, 32350064896, 32351772139, 32352864072, 32353341892, 32353206777, 32352459887, 32351102363,
  32349135301, 32346559751, 32343376799, 32339587566, 32335193046, 32330194186, 32324592025, 32318387555, 32311581778, 32304175817,
  32296170577, 32287566918, 32278365708, 32268567854, 32258174185, 32247185513, 32235602628, 32223426303, 32210657290, 32197296353,
  32183344235, 32168801631, 32153669214, 32137947670, 32121637665, 32104739907, 32087255021, 32069183517, 32050525948, 32031282849,
  32011455283, 31991043282, 31970047351, 31948467973, 31926305611, 31903560707, 31880233681, 31856324933, 31831834842, 31806763729,
  31781111929, 31754879757, 31728067503, 31700675437, 31672703806, 31644152799, 31615022617, 31585313440, 31555025424, 31524158702,
  31492713346, 31460689441, 31428087050, 31394906211, 31361146937, 31326809218, 31291893017, 31256398273, 31220324859, 31183672662,
  31146441544, 31108631341, 31070241861, 31031272886, 30991724686, 30951597932, 30910892225, 30869607225, 30827742473, 30785297482,
  30742271824, 30698664951, 30654476283, 30609705767, 30564352757, 30518416573, 30471896502, 30424791798, 30377101680, 30328825333,
  30279962007, 30230510814, 30180470829, 30129841091, 30078620704, 30026808629, 29974403786, 29921405163, 29867811598, 29813622223,
  29758835900, 29703451332, 29647467176, 29590882043, 29533694495, 29475903169, 29417506527, 29358502981, 29298890888, 29238668553,
  29177834356, 29116386486, 29054323074, 28991642190, 28928342042, 28864420678, 28799875773, 28734705253, 28668906901, 28602478295,
  28535417179, 28467720955, 28399387250, 28330413267, 28260796350, 28190533688, 28119622365, 28048059388, 27975841639, 27902965868,
  27829428732, 27755226770, 27680356395, 27604813903, 27528595421, 27451697074, 27374114685, 27295843913, 27216880245, 27137218985,
  27056855238, 26975783904, 26893999656, 26811496931, 26728269908, 26644312554, 26559618450, 26474180849, 26387992650, 26301046358,
  26213334046, 26124847314, 26035577229, 25945514286, 25854648263, 25762968165, 25670462104, 25577117141, 25482919095, 25387852257,
  25291899040, 25195039444, 25097249399, 24999071553, 24900504166, 24801607077, 24702407532, 24602811110, 24502816008, 24402416137,
  24301613922, 24200407504, 24098795003, 23996774518, 23894339742, 23791493126, 23688232709, 23584556510, 23480462527, 23375944214,
  23270994942, 23165621753, 23059831774, 22953604394, 22846932754, 22739833401, 22632299444, 22524333422, 22415957024, 22307134475,
  22197858631, 22088131984, 21977961961, 21867336357, 21756252742, 21644708648, 21532701597, 21420229069, 21307293619, 21193892697,
  21080018550, 20965668522, 20850845201, 20735545899, 20619778535, 20503529728, 20386780490, 20269538761, 20151801656, 20033659869,
  19914939096, 19795719620, 19675998426, 19555772459, 19435038620, 19313793768, 19192034718, 19069758241, 18946955158, 18823628054,
  18699773557, 18575388246, 18450468651, 18325011248, 18199006271, 18072456290, 17945357619, 17817706529, 17689499207, 17560725328,
  17431387447, 17301481595, 17171003713, 17039949688, 16908315340, 16776096421, 16643288611, 16509880591, 16375874829, 16241266782,
  16106051826, 15970225256, 15833782285, 15696805814, 15559364216, 15421276147, 15282551213, 15143169129, 15003124390, 14862426776,
  14721055192, 14579003839, 14436361828, 14293027958, 14148996042, 14004259797, 13858812778, 13712648422, 13565760044, 13418157933,
  13269817919, 13120732872, 12970895466, 12820316248, 12668969529, 12516847509, 12363960887, 12210282715, 12055862175, 11900652398,
  11744625117, 11587771316, 11430081705, 11271546775, 11112177624, 10951943328, 10790833592, 10628837861, 10465945241, 10302167028,
  10137469192, 9971839861, 9805266829, 9637771821, 9469325669, 9299862970, 9129424253, 8957983025, 8785502149, 8612007462,
  8437438780, 8261831502, 8085111206, 7907299066, 7728366261, 7548291938, 7367060154, 7184646603, 7001025770, 6816178720,
  6630081778, 6442710402, 6254040820, 6064040672, 5872705869, 5679981024, 5485834246, 5290231911, 5093138213, 4894514880,
  4694322046, 4492516064, 4289051406, 4083878621, 3876956136, 3668211947, 3457584098, 3245005381, 3030402070, 2813693239,
  2594790187, 2373594027, 2149998809, 1923872960, 1695074918, 1463441814, 1228783038, 990874638, 749442804, 504152176,
  254575126, 0]

private def c171_out : List Nat :=
[0, 195613179, 390628860, 585047011, 778867601, 972090599, 1164715975, 1356743700, 1548173744, 1739006080,
  1929240679, 2118877515, 2307916561, 2496357792, 2684201182, 2871446707, 3058094344, 3244144070, 3429595863, 3614449702,
  3798705566, 3982363435, 4165423291, 4347885115, 4529748890, 4711014599, 4891682227, 5071751759, 5251223180, 5430096477,
  5608371638, 5786048651, 5963127505, 6139608190, 6315490697, 6490775018, 6665461145, 6839549071, 7013038789, 7185930295,
  7358223584, 7529918653, 7701015499, 7871514119, 8041414512, 8210716677, 8379420615, 8547526326, 8715033812, 8881943075,
  9048254117, 9213966942, 9379081555, 9543597960, 9707516162, 9870836168, 10033557985, 10195681619, 10357207079, 10518134373,
  10678463510, 10838194499, 10997327351, 11155862076, 11313798684, 11471137187, 11627877597, 11784019925, 11939564184, 12094510386,
  12248858545, 12402608673, 12555760783, 12708314889, 12860271004, 13011629141, 13162389315, 13312551538, 13462115824, 13611082187,
  13759450640, 13907221196, 14054393867, 14200968667, 14346945607, 14492324700, 14637105957, 14781289389, 14924875007, 15067862821,
  15210252840, 15352045073, 15493239528, 15633836213, 15773835133, 15913236294, 16052039701, 16190245357, 16327853264, 16464863424,
  16601275836, 16737090499, 16872307410, 17006926565, 17140947959, 17274371583, 17407197429, 17539425486, 17671055741, 17802088179,
  17932522783, 18062359534, 18191598411, 18320239391, 18448282447, 18575727550, 18702574669, 18828823770, 18954474816, 19079527766,
  19203982577, 19327839201, 19451097589, 19573757686, 19695819434, 19817282772, 19938147633, 20058413947, 20178081639, 20297150630,
  20415620834, 20533492161, 20650764516, 20767437797, 20883511897, 20998986702, 21113862091, 21228137936, 21341814102, 21454890445,
  21567366812, 21679243042, 21790518982, 21901194489, 22011269428, 22120743675, 22229617117, 22337889651, 22445561181, 22552631619,
  22659100885, 22764968906, 22870235618, 22974900962, 23078964889, 23182427355, 23285288323, 23387547763, 23489205653, 23590261975,
  23690716719, 23790569880, 23889821460, 23988471467, 24086519913, 24183966817, 24280812202, 24377056098, 24472698541, 24567739572,
  24662179235, 24756017581, 24849254664, 24941890543, 25033925281, 25125358945, 25216191607, 25306423341, 25396054227, 25485084347,
  25573513787, 25661342636, 25748570987, 25835198935, 25921226580, 26006654023, 26091481369, 26175708724, 26259336198, 26342363905,
  26424791959, 26506620476, 26587849573, 26668479371, 26748509991, 26827941556, 26906774191, 26985008021, 27062643174, 27139679778,
  27216117961, 27291957854, 27367199587, 27441843290, 27515889095, 27589337134, 27662187538, 27734440438, 27806095966, 27877154253,
  27947615430, 28017479627, 28086746973, 28155417597, 28223491626, 28290969188, 28357850407, 28424135407, 28489824311, 28554917239,
  28619414310, 28683315641, 28746621347, 28809331544, 28871446350, 28932965882, 28993890251, 29054219568, 29113953938, 29173093464,
  29231638245, 29289588375, 29346943948, 29403705053, 29459871775, 29515444194, 29570422385, 29624806418, 29678596357, 29731792263,
  29784394190, 29836402186, 29887816293, 29938636549, 29988862984, 30038495622, 30087534481, 30135979571, 30183830899, 30231088463,
  30277752255, 30323822258, 30369298447, 30414180789, 30458469244, 30502163762, 30545264284, 30587770742, 30629683059, 30671001148,
  30711724912, 30751854245, 30791389028, 30830329134, 30868674425, 30906424749, 30943579944, 30980139836, 31016104236, 31051472946,
  31086245751, 31120422425, 31154002727, 31186986401, 31219373176, 31251162767, 31282354871, 31312949171, 31342945331, 31372342998,
  31401141801, 31429341350, 31456941236, 31483941029, 31510340280, 31536138517, 31561335247, 31585929952, 31609922090, 31633311094,
  31656096370, 31678277298, 31699853227, 31720823477, 31741187337, 31760944063, 31780092874, 31798632955, 31816563450, 31833883462,
  31850592052, 31866688232, 31882170967, 31897039166, 31911291682, 31924927305, 31937944757, 31950342684, 31962119650, 31973274123,
  31983804466, 31993708909, 32002988855, 32011645689, 32019680776, 32027095824, 32033892690, 32040072669, 32045637036, 32050587025,
  32054923875, 32058648809, 32061763030, 32064267724, 32066164032, 32067453104, 32068136071, 32068214045, 32067688122, 32066559352,
  32064828740, 32062497327, 32059566188, 32056036273, 32051908485, 32047183820, 32041863227, 32035947663, 32029438209, 32022335728,
  32014641037, 32006354964, 31997478374, 31988012055, 31977956779, 31967313296, 31956082339, 31944264622, 31931860869, 31918871784,
  31905298024, 31891140224, 31876399032, 31861075077, 31845169029, 31828681476, 31811612893, 31793963798, 31775734688, 31756926589,
  31737539501, 31717573893, 31697030215, 31675908895, 31654210341, 31631934940, 31609083059, 31585655043, 31561651182, 31537071779,
  31511917115, 31486187450, 31459883023, 31433004049, 31405550686, 31377523106, 31348921459, 31319745871, 31289996445, 31259673224,
  31228776266, 31197305604, 31165261247, 31132643182, 31099451370, 31065685747, 31031346226, 30996432652, 30960944887, 30924882767,
  30888246101, 30851034673, 30813248239, 30774887042, 30735951722, 30696441857, 30656357083, 30615696918, 30574460852, 30532648435,
  30490259096, 30447292234, 30403747772, 30359625041, 30314923342, 30269641941, 30223780071, 30177336933, 30130311691, 30082703576,
  30034511681, 29985735063, 29936372741, 29886423803, 29835887191, 29784761808, 29733046625, 29680740463, 29627842436, 29574351390,
  29520266013, 29465584946, 29410306786, 29354430080, 29297953451, 29240875347, 29183194167, 29124908255, 29066015904, 29006515481,
  28946405163, 28885683071, 28824347263, 28762395936, 28699827128, 28636638505, 28572827984, 28508393339, 28443332140, 28377642123,
  28311320684, 28244365442, 28176773594, 28108542479, 28039669281, 27970151079, 27899984877, 27829167553, 27757695855, 27685566439,
  27612775841, 27539320476, 27465196639, 27390400458, 27314928060, 27238775271, 27161937754, 27084411001, 27006190322, 26927270829,
  26847647431, 26767314810, 26686267414, 26604499434, 26522004852, 26438777264, 26354809940, 26270095798, 26184627366, 26098396742,
  26011395551, 25923614890, 25835045287, 25745676557, 25655497746, 25564497012, 25472661468, 25379976993, 25286427946, 25191996816,
  25096663696, 25000404631, 24903759497, 24806726562, 24709304086, 24611551908, 24513497274, 24415045762, 24316195570, 24216940610,
  24117283306, 24017221799, 23916754208, 23815878634, 23714588768, 23612887062, 23510771556, 23408240267, 23305291194, 23201917792,
  23098113430, 22993885152, 22889240084, 22784157615, 22678630886, 22572676444, 22466287398, 22359466286, 22252234799, 22144557161,
  22036426228, 21927844492, 21818819380, 21709338687, 21599399983, 21489000800, 21378138660, 21266811043, 21155020503, 21042764492,
  20930035256, 20816830139, 20703151729, 20588997337, 20474374884, 20359270987, 20243666660, 20127569841, 20010977647, 19893980770,
  19776404907, 19658330342, 19539754059, 19420673003, 19301084075, 19180984134, 19060369995, 18939238429, 18817580257, 18695398064,
  18572688477, 18449448077, 18325673392, 18201360900, 18076500834, 17951095763, 17825142002, 17698635822, 17571573411, 17443944442,
  17315751471, 17186990530, 17057657558, 16927748443, 16797259006, 16666184998, 16534522099, 16402258989, 16269398138, 16135935002,
  16001864957, 15867183298, 15731885238, 15596053678, 15459756991, 15322813832, 15185233809, 15046996636, 14908096807, 14768544103,
  14628317430, 14487410988, 14345913887, 14203724928, 14060837923, 13917246589, 13772944481, 13627925036, 13482181568, 13335724368,
  13188529264, 13040589127, 12891896632, 12742462325, 12592260517, 12441283408, 12289541696, 12137008434, 11983732805, 11829667938,
  11674785568, 11519076677, 11362531976, 11205141957, 11046917717, 10887828332, 10727863507, 10567012687, 10405264977, 10242631674,
  10079078748, 9914594327, 9749166206, 9582816109, 9415514867, 9247197079, 9077903273, 8907606956, 8736270991, 8563921215,
  8390497443, 8216035075, 8040459690, 7863792460, 7686004566, 7507075153, 7326988280, 7145719639, 6963243717, 6779541578,
  6594589547, 6408363081, 6220838410, 6031983173, 5841793281, 5650213346, 5457211479, 5262754054, 5066805267, 4869326844,
  4670278921, 4469617850, 4267298103, 4063270228, 3857492654, 3649893376, 3440410437, 3228976631, 3015518231, 2799954311,
  2582196170, 2362144921, 2139694613, 1914713675, 1687060544, 1456572350, 1223058485, 986294995, 746008072, 501862355,
  253430216, 0]

private def c172_m0 : List Nat :=
[0, 193661257, 386730437, 579207530, 771092527, 962385420, 1153086200, 1343194859, 1532711391, 1721635789,
  1909968047, 2097708159, 2284856121, 2471411929, 2657375579, 2842747069, 3027526397, 3211713561, 3395308560, 3578311394,
  3760722063, 3942540569, 4123766913, 4304401098, 4484443128, 4663893006, 4842750737, 5021016326, 5198689780, 5375771105,
  5552260308, 5728157397, 5903462382, 6078175271, 6252296075, 6425824804, 6598761470, 6771106085, 6942858662, 7114019214,
  7284587755, 7454564300, 7623948864, 7792741463, 7960942113, 8128550831, 8295567634, 8461992541, 8627825570, 8793066740,
  8957716071, 9121773582, 9285239295, 9448113231, 9610395411, 9772085857, 9933184591, 10093691636, 10253607016, 10412930754,
  10571662873, 10729803398, 10887352353, 11044309763, 11200675653, 11356450047, 11511632971, 11666224450, 11820224509, 11973633174,
  12126450470, 12278676422, 12430311056, 12581354396, 12731806468, 12881667296, 13030936906, 13179615321, 13327702566, 13475198664,
  13622103638, 13768417512, 13914140308, 14059272047, 14203812751, 14347762441, 14491121137, 14633888857, 14776065621, 14917651445,
  15058646347, 15199050342, 15338863445, 15478085669, 15616717027, 15754757530, 15892207187, 16029066008, 16165333999, 16301011166,
  16436097514, 16570593044, 16704497757, 16837811652, 16970534726, 17102666974, 17234208389, 17365158962, 17495518680, 17625287530,
  17754465496, 17883052559, 18011048696, 18138453884, 18265268095, 18391491299, 18517123462, 18642164547, 18766614514, 18890473319,
  19013740915, 19136417250, 19258502268, 19379995910, 19500898111, 19621208802, 19740927910, 19860055356, 19978591055, 20096534918,
  20213886850, 20330646749, 20446814507, 20562390009, 20677373133, 20791763749, 20905561719, 21018766897, 21131379126, 21243398260,
  21354824160, 21465656696, 21575895747, 21685541202, 21794592960, 21903050930, 22010915026, 22118185172, 22224861298, 22330943341,
  22436431246, 22541324964, 22645624453, 22749329678, 22852440611, 22954957229, 23056879515, 23158207460, 23258941059, 23359080313,
  23458625229, 23557575820, 23655932103, 23753694101, 23850861841, 23947435357, 24043414688, 24138799877, 24233590972, 24327788025,
  24421391093, 24514400236, 24606815518, 24698637008, 24789864777, 24880498901, 24970539459, 25059986533, 25148840208, 25237100573,
  25324767719, 25411841740, 25498322734, 25584210801, 25669506043, 25754208564, 25838318470, 25921835873, 26004760884, 26087093615,
  26168834180, 26249982695, 26330539278, 26410504047, 26489877123, 26568658626, 26646848679, 26724447404, 26801454925, 26877871366,
  26953696851, 27028931506, 27103575455, 27177628824, 27251091738, 27323964321, 27396246698, 27467938993, 27539041330, 27609553831,
  27679476618, 27748809812, 27817553532, 27885707898, 27953273026, 28020249032, 28086636030, 28152434132, 28217643449, 28282264088,
  28346296156, 28409739759, 28472595006, 28534862004, 28596540857, 28657631664, 28718134521, 28778049522, 28837376755, 28896116305,
  28954268256, 29011832686, 29068809671, 29125199280, 29181001578, 29236216625, 29290844474, 29344885176, 29398338773, 29451205304,
  29503484801, 29555177290, 29606282790, 29656801315, 29706732872, 29756077462, 29804835079, 29853005711, 29900589338, 29947585933,
  29993995460, 30039817876, 30085053129, 30129701158, 30173761894, 30217235257, 30260121160, 30302419505, 30344130184, 30385253080,
  30425788064, 30465734997, 30505093731, 30543864104, 30582045942, 30619639061, 30656643263, 30693058337, 30728884059, 30764120193,
  30798766487, 30832822675, 30866288476, 30899163595, 30931447720, 30963140523, 30994241659, 31024750765, 31054667461, 31083991348,
  31112722007, 31140859000, 31168401868, 31195350132, 31221703289, 31247460813, 31272622154, 31297186738, 31321153963, 31344523200,
  31367293793, 31389465054, 31411036265, 31432006676, 31452375501, 31472141917, 31491305064, 31509864041, 31527817903, 31545165659,
  31561906269, 31578038640, 31593561622, 31608474003, 31622774504, 31636461770, 31649534366, 31661990761, 31673829320, 31685048278,
  31695649003, 31705632845, 31715001135, 31723755187, 31731896656, 31739427345, 31746348497, 31752661338, 31758367052, 31763466829,
  31767961842, 31771853246, 31775142179, 31777829735, 31779917015, 31781405104, 31782295068, 31782587956, 31782284771, 31781386474,
  31779894061, 31777808562, 31775130882, 31771861881, 31768002511, 31763553677, 31758516294, 31752891398, 31746679811, 31739882309,
  31732499677, 31724532739, 31715982244, 31706848922, 31697133483, 31686836621, 31675959010, 31664501335, 31652464262, 31639848408,
  31626654372, 31612882763, 31598534172, 31583609233, 31568108497, 31552032402, 31535381430, 31518156043, 31500357228, 31481984953,
  31463039653, 31443521742, 31423431614, 31402769644, 31381536185, 31359731570, 31337356112, 31314410068, 31290893708, 31266807282,
  31242151018, 31216925124, 31191129784, 31164765125, 31137831288, 31110328393, 31082256536, 31053615792, 31024406174, 30994627710,
  30964280405, 30933364241, 30901879176, 30869825143, 30837202051, 30804009785, 30770248165, 30735917026, 30701016177, 30665545401,
  30629504457, 30592893076, 30555711472, 30517960256, 30479638982, 30440747261, 30401284589, 30361250433, 30320644320, 30279465656,
  30237713819, 30195388706, 30152489628, 30109015864, 30064966660, 30020341229, 29975138751, 29929358371, 29882999300, 29836060612,
  29788541345, 29740440500, 29691757146, 29642490208, 29592638570, 29542201187, 29491176862, 29439564692, 29387363506, 29334571975,
  29281188726, 29227212340, 29172641351, 29117474366, 29061709820, 29005346097, 28948381530, 28890814397, 28832643053, 28773865665,
  28714480340, 28654485126, 28593878208, 28532657613, 28470820999, 28408366273, 28345291200, 28281593342, 28217270426, 28152319841,
  28086739199, 28020525691, 27953676650, 27886189254, 27818060578, 27749287621, 27679867259, 27609796236, 27539071206, 27467688704,
  27395645144, 27322936821, 27249559864, 27175510401, 27100784260, 27025377108, 26949284443, 26872501579, 26795023635, 26716845528,
  26637961949, 26558367357, 26478055955, 26397021737, 26315258315, 26232758976, 26149516657, 26065523907, 25980772847, 25895255129,
  25808961878, 25721883655, 25634010311, 25545330933, 25455833724, 25365505848, 25274333241, 25182300329, 25089389679, 24995581473,
  24900851871, 24805737905, 24710237869, 24614350032, 24518072654, 24421465574, 24324556038, 24227249625, 24129544532, 24031434670,
  23932922464, 23834006055, 23734683563, 23634953087, 23534808320, 23434251713, 23333281305, 23231895115, 23130091141, 23027862837,
  22925203574, 22822120394, 22718620424, 22614683053, 22510301422, 22405492078, 22300248130, 22194572117, 22088485728, 21981953188,
  21874967353, 21767530715, 21659650701, 21551315106, 21442521500, 21333267415, 21223550373, 21113367854, 21002722413, 20891611500,
  20780027362, 20667967343, 20555434031, 20442424738, 20328947383, 20214988585, 20100529356, 19985577636, 19870130540, 19754278762,
  19637847998, 19520918531, 19403487346, 19285551388, 19167107558, 19048152715, 18928683674, 18808697206, 18688184133, 18567147038,
  18445582550, 18323487248, 18200857662, 18077690268, 17953975300, 17829715328, 17704906666, 17579545585, 17453628272, 17327144402,
  17200096530, 17072480687, 16944292814, 16815528798, 16686184459, 16556255549, 16425737748, 16294619737, 16162903984, 16030585946,
  15897660999, 15764124438, 15629971476, 15495285014, 15360133425, 15224335365, 15087900440, 14950808365, 14813053635, 14674646030,
  14535564456, 14395803112, 14255451110, 14114407249, 13972665342, 13830219106, 13687062096, 13543187749, 13398589380, 13253277278,
  13107227273, 12960432235, 12812884839, 12664595630, 12515538920, 12365706909, 12215110296, 12063722133, 11911591602, 11758671834,
  11604934562, 11450370770, 11294971168, 11138726247, 10981647105, 10823702818, 10664883091, 10505177369, 10344574758, 10183086554,
  10020678727, 9857339405, 9693056382, 9527851383, 9361695240, 9194522550, 9026373842, 8857222623, 8687031756, 8515827078,
  8343548405, 8170231136, 7995800849, 7820278718, 7643635922, 7465851608, 7286909834, 7106786292, 6925455468, 6742898428,
  6559091496, 6374010129, 6187630556, 5999920418, 5810875624, 5620440788, 5428584019, 5235271693, 5040468004, 4844134680,
  4646231855, 4446715883, 4245541234, 4042658458, 3838025982, 3631571802, 3423233962, 3212945254, 3000631952, 2786213130,
  2569600087, 2350693937, 2129388728, 1905552888, 1679044855, 1449701760, 1217332993, 981714602, 742572777, 499572158,
  252285117, 0]

private def c172_out : List Nat :=
[0, 193653032, 386714010, 579182924, 771059765, 962344525, 1153037196, 1343137770, 1532646240, 1721562600,
  1909886844, 2097618966, 2284758963, 2471306830, 2657262564, 2842626162, 3027397622, 3211576943, 3395164125, 3578159167,
  3760562069, 3942372834, 4123591463, 4304217958, 4484252324, 4663694564, 4842544683, 5020802686, 5198468580, 5375542371,
  5552024067, 5727913676, 5903211207, 6077916669, 6252030073, 6425551429, 6598480749, 6770818046, 6942563332, 7113716620,
  7284277925, 7454247261, 7623624644, 7792410090, 7960603615, 8128205236, 8295214970, 8461632836, 8627458853, 8792693039,
  8957335415, 9121386000, 9284844815, 9447711882, 9609987222, 9771670857, 9932762809, 10093263102, 10253171758, 10412488802,
  10571214257, 10729348147, 10886890497, 11043841331, 11200200675, 11355968553, 11511144991, 11665730014, 11819723647, 11973125916,
  12125936846, 12278156463, 12429784792, 12580821858, 12731267686, 12881122301, 13030385728, 13179057991, 13327139115, 13474629123,
  13621528038, 13767835884, 13913552682, 14058678455, 14203213224, 14347157010, 14490509833, 14633271712, 14775442666, 14917022712,
  15058011867, 15198410147, 15338217566, 15477434138, 15616059876, 15754094791, 15891538892, 16028392189, 16164654688, 16300326395,
  16435407315, 16569897449, 16703796799, 16837105363, 16969823138, 17101950119, 17233486299, 17364431669, 17494786218, 17624549931,
  17753722792, 17882304782, 18010295880, 18137696061, 18264505298, 18390723560, 18516350814, 18641387023, 18765832147, 18889686142,
  19012948960, 19135620550, 19257700856, 19379189819, 19500087374, 19620393452, 19740107980, 19859230879, 19977762065, 20095701448,
  20213048932, 20329804417, 20445967794, 20561538948, 20676517757, 20790904091, 20904697813, 21017898776, 21130506824, 21242521810,
  21353943595, 21464772050, 21575007053, 21684648493, 21793696270, 21902150292, 22010010474, 22117276739, 22223949017, 22330027246,
  22435511370, 22540401341, 22644697117, 22748398662, 22851505948, 22954018952, 23055937658, 23157262056, 23257992141, 23358127915,
  23457669385, 23556616563, 23654969466, 23752728117, 23849892545, 23946462782, 24042438867, 24137820844, 24232608760, 24326802667,
  24420402622, 24513408685, 24605820921, 24697639398, 24788864188, 24879495366, 24969533010, 25058977203, 25147828031, 25236085581,
  25323749946, 25410821219, 25497299498, 25583184883, 25668477475, 25753177380, 25837284703, 25920799556, 26003722049, 26086052295,
  26167790408, 26248936504, 26329490700, 26409453116, 26488823871, 26567603086, 26645790883, 26723387384, 26800392714, 26876806996,
  26952630355, 27027862916, 27102504804, 27176556144, 27250017060, 27322887678, 27395168122, 27466858516, 27537958984, 27608469648,
  27678390630, 27747722051, 27816464030, 27884616686, 27952180137, 28019154497, 28085539881, 28151336401, 28216544167, 28281163287,
  28345193867, 28408636013, 28471489835, 28533755439, 28595432929, 28656522404, 28717023961, 28776937692, 28836263687, 28895002030,
  28953152804, 29010716089, 29067691959, 29124080484, 29179881729, 29235095753, 29289722610, 29343762350, 29397215016, 29450080647,
  29502359274, 29554050923, 29605155614, 29655673360, 29705604168, 29754948038, 29803704965, 29851874937, 29899457934, 29946453929,
  29992862886, 30038684761, 30083919503, 30128567050, 30172627334, 30216100275, 30258985785, 30301283766, 30342994111, 30384116701,
  30424651408, 30464598094, 30503956610, 30542726793, 30580908471, 30618501458, 30655505556, 30691920555, 30727746231, 30762982347,
  30797628652, 30831684879, 30865150748, 30898025963, 30930310212, 30962003167, 30993104483, 31023613797, 31053530729, 31082854879,
  31111585829, 31139723141, 31167266356, 31194214994, 31220568552, 31246326505, 31271488303, 31296053370, 31320021106, 31343390881,
  31366162039, 31388333892, 31409905722, 31430876779, 31451246276, 31471013391, 31490177264, 31508736993, 31526691634, 31544040195,
  31560781636, 31576914865, 31592438731, 31607352022, 31621653459, 31635341688, 31648415272, 31660872681, 31672712280, 31683932304,
  31694534120, 31704519078, 31713888510, 31722643729, 31730786390, 31738318295, 31745240688, 31751554795, 31757261799, 31762362890,
  31766859242, 31770752009, 31774042328, 31776731294, 31778820008, 31780309554, 31781200998, 31781495389, 31781193731, 31780296984,
  31778806143, 31776722238, 31774046175, 31770778814, 31766921106, 31762473956, 31757438279, 31751815111, 31745605274, 31738809543,
  31731428703, 31723463579, 31714914919, 31705783452, 31696069890, 31685774926, 31674899233, 31663443497, 31651408383, 31638794509,
  31625602473, 31611832884, 31597486333, 31582563454, 31567064798, 31550990803, 31534341950, 31517118702, 31499322045, 31480951947,
  31462008843, 31442493147, 31422405253, 31401745535, 31380514347, 31358712022, 31336338872, 31313395154, 31289881139, 31265797076,
  31241143193, 31215919697, 31190126773, 31163764548, 31136833163, 31109332737, 31081263367, 31052625127, 31023418030, 30993642105,
  30963297356, 30932383765, 30900901289, 30868849862, 30836229393, 30803039766, 30769280801, 30734952333, 30700054171, 30664586099,
  30628547875, 30591939229, 30554760377, 30517011929, 30478693438, 30439804516, 30400344658, 30360313332, 30319710064, 30278534260,
  30236785298, 30194463075, 30151566903, 30108096059, 30064049790, 30019427309, 29974227795, 29928450394, 29882094316, 29835158635,
  29787642390, 29739544581, 29690864277, 29641600403, 29591751843, 29541317552, 29490296333, 29438687282, 29386489228, 29333700843,
  29280320754, 29226347541, 29171779738, 29116615952, 29060854618, 29004494121, 28947532793, 28889968912, 28831800833, 28773026722,
  28713644687, 28653652776, 28593049174, 28531831907, 28469998633, 28407547260, 28344475552, 28280781071, 28216461544, 28151514360,
  28085937131, 28019727048, 27952881443, 27885397496, 27817272281, 27748502796, 27679085917, 27609018389, 27538296865, 27466917881,
  27394877850, 27322173067, 27248799661, 27174753760, 27100031193, 27024627626, 26948538556, 26871759298, 26794284971, 26716110492,
  26637230552, 26557639609, 26477331866, 26396301318, 26314541576, 26232045928, 26148807310, 26064818271, 25980070933, 25894556947,
  25808267438, 25721192967, 25633323385, 25544647779, 25455154351, 25364830266, 25273661460, 25181632359, 25088725529, 24994921153,
  24900195390, 24805085263, 24709589066, 24613705068, 24517431529, 24420828288, 24323922591, 24226620017, 24128918763, 24030812740,
  23932304373, 23833391803, 23734073150, 23634346513, 23534205585, 23433652817, 23332686248, 23231303897, 23129503762, 23027279297,
  22924623873, 22821544532, 22718048401, 22614114869, 22509737077, 22404931572, 22299691463, 22194019289, 22087936740, 21981408039,
  21874426043, 21766993244, 21659117069, 21550785313, 21441995547, 21332745301, 21223032098, 21112853418, 21002211816, 20891104742,
  20779524443, 20667468264, 20554938791, 20441933337, 20328459821, 20214504862, 20100049472, 19985101591, 19869658334, 19753810395,
  19637383470, 19520457842, 19403030496, 19285098377, 19166658386, 19047707382, 18928242181, 18808259552, 18687750318, 18566717062,
  18445156413, 18323064950, 18200439203, 18077275648, 17953564520, 17829308387, 17704503564, 17579146322, 17453232848, 17326752817,
  17199708784, 17072096780, 16943912746, 16815152569, 16685812069, 16555886998, 16425373036, 16294258864, 16162546950, 16030232751,
  15897311643, 15763778921, 15629629798, 15494947176, 15359799426, 15224005205, 15087574119, 14950485884, 14812734993, 14674331227,
  14535253492, 14395495988, 14255147825, 14114107803, 13972369735, 13829927338, 13686774167, 13542903659, 13398309129, 13253000866,
  13106954700, 12960163501, 12812619944, 12664334574, 12515281703, 12365453531, 12214860757, 12063476433, 11911349741, 11758433812,
  11604700379, 11450140426, 11294744663, 11138503581, 10981428278, 10823487830, 10664671942, 10504970059, 10344371287, 10182886922,
  10020482934, 9857147451, 9692868267, 9527667107, 9361514803, 9194345952, 9026201084, 8857053704, 8686866676, 8515665837,
  8343391003, 8170077573, 7995651125, 7820132833, 7643493876, 7465713401, 7286775466, 7106655763, 6925328778, 6742775577,
  6558972484, 6373894956, 6187519222, 5999812923, 5810771969, 5620340972, 5428488042, 5235179555, 5040379705, 4844050220,
  4646151235, 4446639102, 4245468292, 4042589355, 3837960718, 3631510377, 3423176376, 3212891507, 3000582044, 2786167061,
  2569557857, 2350655546, 2129354176, 1905522175, 1679017982, 1449678726, 1217313798, 981699246, 742561260, 499564480,
  252281278, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 651 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 521 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 105755619 106575430 1000000 tailC_130_1024 521 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 373006661019 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    373006661019 * 819811 ^ 120 ≤ 17 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 17 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 651, (runPrimalTours 651 130 1024 120 (gsInitList180 651)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 651) (b := 130) (epsP := 1024) (s_sub_b := 521) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 105755619) (bp := 106575430) (p := 819811) (q := 1000000)
    (D := 1000000000) (A := 373006661019) (B := 17) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 651 170 44000 9 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 481) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 651 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 480) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 651 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 479) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 651 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 479) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 651 172 44000 16 c171_out = c172_out := by
  have ha0 : runPrimalTours 651 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 651 172 44000 16 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 651 172 44000 t c171_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 651 172 44000 14 2 c171_out).trans
        ((congrArg (runPrimalTours 651 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 651 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 651 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 193647787 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 651 W14_D_FIN W14_EPS_172 (runCone 651 w14OuterCone c172_out) = 193647787 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 193647787 D24 (3209081 * 3209081) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 651 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 651 651 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 651 651 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 651, (gsSchedUQ24_180 651 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 651 w14OuterStages = (runPrimalTours 651 172 W14_EPS_172 16 (runPrimalTours 651 171 W14_EPS_172 3 (runPrimalTours 651 170 W14_EPS_172 9 (runPrimalTours 651 130 W14_EPS_PRE 120 (gsInitList180 651))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 651 w14OuterStages = (runPrimalTours 651 172 44000 16 (runPrimalTours 651 171 44000 3 (runPrimalTours 651 170 44000 9 (runPrimalTours 651 130 1024 120 (gsInitList180 651))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 651, (runPrimalTours 651 170 44000 9 (runPrimalTours 651 130 1024 120 (gsInitList180 651))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h_stage0_le r hr
  have h2 : ∀ r ≤ 651, (runPrimalTours 651 171 44000 3 (runPrimalTours 651 170 44000 9 (runPrimalTours 651 130 1024 120 (gsInitList180 651)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 651 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 651) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 651) (le_refl 651)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 651) (le_refl 651)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 193647787 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 651 W14_D_FIN W14_EPS_172
            (runCone 651 w14OuterCone (gsSchedUQ24_180 651 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 651 W14_D_FIN W14_EPS_172 (runCone 651 w14OuterCone c172_out) := hmono_n
      _ = 193647787 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((193647787 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3209081 * 3209081 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
